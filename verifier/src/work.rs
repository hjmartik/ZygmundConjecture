use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::bundle::{BundleData, inspect_bundle, prepare_inputs};
use crate::error::{AppError, AppResult, ErrorKind, Phase};
use crate::provision::{
    ProvisionOptions, ReuseOptions, ValidatedProvision, run_provisioning,
    validate_reusable_provision,
};
use crate::runtime::{FileLock, RuntimeContext};
use crate::util::{
    create_dir_private, is_dir_nofollow, is_regular_file_nofollow, is_same_or_within,
    normalize_abs_path, read_json_typed_file, save_json_atomic, sha256_str, unique_run_id, utc_now,
};

const WORK_MARKER_FILE: &str = ".zygmund-verify-work.json";

#[derive(Debug, Clone, Serialize, Deserialize)]
struct WorkMarker {
    schema_version: u32,
    tool: String,
    created_utc: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct ProvisionPointer {
    schema_version: u32,
    bundle_manifest_sha256: String,
    build_mathlib: bool,
    rust_toolchain: String,
    receipt_path: String,
    setup_dir: String,
    published_utc: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RunStatusMarker {
    pub schema_version: u32,
    pub run_id: String,
    pub status: String,
    pub started_utc: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub updated_utc: Option<String>,
    pub input_manifest_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub phase: Option<String>,
}

/// Manages the private writable `--work` tree:
/// - `.zygmund-verify-work.json`
/// - `inputs/<manifest_sha256>/` (frozen input snapshot when checking from `--repo`)
/// - `provision/` (exclusive lock, per-generation setup dirs, atomically published pointers)
/// - `runs/<unique-id>/` (exclusive per-attempt directories)
#[derive(Debug, Clone)]
pub struct WorkArea {
    pub root: PathBuf,
}

impl WorkArea {
    /// Open or initialize a safe writable work directory outside `source_root`.
    pub fn open_or_create(work_dir: &Path, source_root: &Path) -> AppResult<Self> {
        // Check symlink_metadata BEFORE canonicalizing so a symlinked --work is never followed.
        match fs::symlink_metadata(work_dir) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                    return Err(AppError::new(
                        ErrorKind::UnsafeDestination,
                        Phase::InputValidation,
                        format!(
                            "Work path {} exists and is not an ordinary directory",
                            work_dir.display()
                        ),
                    ));
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(err) => {
                return Err(AppError::io(
                    Phase::InputValidation,
                    format!("inspect work directory {}", work_dir.display()),
                    err,
                ));
            }
        }

        let abs_work = normalize_abs_path(work_dir);
        let abs_source = normalize_abs_path(source_root);

        if is_same_or_within(&abs_work, &abs_source) {
            return Err(AppError::new(
                ErrorKind::UnsafeDestination,
                Phase::InputValidation,
                format!(
                    "Work directory {} must be outside the read-only input tree {}",
                    abs_work.display(),
                    abs_source.display()
                ),
            )
            .with_hint("Pass --work with a writable directory outside the checkout or archive."));
        }

        match fs::symlink_metadata(&abs_work) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
                    return Err(AppError::new(
                        ErrorKind::UnsafeDestination,
                        Phase::InputValidation,
                        format!(
                            "Work path {} exists and is not an ordinary directory",
                            abs_work.display()
                        ),
                    ));
                }
                let marker_path = abs_work.join(WORK_MARKER_FILE);
                match fs::symlink_metadata(&marker_path) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        let mut entries = fs::read_dir(&abs_work).map_err(|e| {
                            AppError::io(
                                Phase::InputValidation,
                                format!("read directory {}", abs_work.display()),
                                e,
                            )
                        })?;
                        if entries.next().is_some() {
                            return Err(AppError::new(
                                ErrorKind::UnsafeDestination,
                                Phase::InputValidation,
                                format!(
                                    "Refusing to use non-empty unrelated directory {} as --work",
                                    abs_work.display()
                                ),
                            )
                            .with_hint(
                                "Choose a new or empty directory, or an existing zygmund-verify work directory.",
                            ));
                        }
                        write_work_marker(&marker_path)?;
                    }
                    Ok(_) => {
                        if !is_regular_file_nofollow(&marker_path) {
                            return Err(AppError::new(
                                ErrorKind::UnsafeDestination,
                                Phase::InputValidation,
                                format!(
                                    "Work marker {} must be a regular non-symlink file",
                                    marker_path.display()
                                ),
                            ));
                        }
                        let _: WorkMarker = read_json_typed_file(&marker_path).map_err(|e| {
                            AppError::new(
                                ErrorKind::UnsafeDestination,
                                Phase::InputValidation,
                                format!(
                                    "Existing work marker {} is invalid: {}",
                                    marker_path.display(),
                                    e.message
                                ),
                            )
                        })?;
                    }
                    Err(e) => {
                        return Err(AppError::io(
                            Phase::InputValidation,
                            format!("inspect work marker {}", marker_path.display()),
                            e,
                        ));
                    }
                }
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
                if let Some(parent) = abs_work.parent()
                    && !parent.exists()
                {
                    return Err(AppError::new(
                        ErrorKind::UnsafeDestination,
                        Phase::InputValidation,
                        format!(
                            "Parent directory of work path does not exist: {}",
                            parent.display()
                        ),
                    )
                    .with_hint(
                        "Create the parent directory or pass an existing parent via --work.",
                    ));
                }
                create_dir_private(&abs_work, Phase::InputValidation)?;
                write_work_marker(&abs_work.join(WORK_MARKER_FILE))?;
            }
            Err(err) => {
                return Err(AppError::io(
                    Phase::InputValidation,
                    format!("inspect work directory {}", abs_work.display()),
                    err,
                ));
            }
        }

        for subdir in ["inputs", "provision", "runs", "provision/setups"] {
            let p = abs_work.join(subdir);
            match fs::symlink_metadata(&p) {
                Ok(_) => {
                    if !is_dir_nofollow(&p) {
                        return Err(AppError::new(
                            ErrorKind::UnsafeDestination,
                            Phase::InputValidation,
                            format!(
                                "Work subdirectory {} exists and is not an ordinary directory",
                                p.display()
                            ),
                        ));
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    create_dir_private(&p, Phase::InputValidation)?;
                }
                Err(e) => {
                    return Err(AppError::io(
                        Phase::InputValidation,
                        format!("inspect subdirectory {}", p.display()),
                        e,
                    ));
                }
            }
        }

        Ok(Self { root: abs_work })
    }

    /// Ensure a validated prepared input snapshot exists under `work/inputs/<manifest_sha256>/`.
    /// Existing complete snapshots are re-verified before reuse; broken ones are ignored and rebuilt
    /// into a fresh temp directory before atomic placement.
    pub fn ensure_checkout_snapshot(
        &self,
        repo_dir: &Path,
        expected_manifest: &str,
    ) -> AppResult<(PathBuf, BundleData)> {
        let _lock =
            FileLock::acquire_exclusive(&self.root.join("inputs/.lock"), Phase::InputValidation)?;
        let snapshot_dir = self.root.join("inputs").join(expected_manifest);
        if fs::symlink_metadata(&snapshot_dir).is_ok() {
            if is_dir_nofollow(&snapshot_dir)
                && let Ok(existing) = inspect_bundle(&snapshot_dir)
                && existing.manifest_sha256 == expected_manifest
            {
                return Ok((snapshot_dir, existing));
            }
            // Preserve damaged snapshot or unexpected entry by moving it aside cleanly.
            let stale_name = format!("{expected_manifest}.damaged-{}", unique_run_id("old"));
            let stale_path = self.root.join("inputs").join(stale_name);
            fs::rename(&snapshot_dir, &stale_path).map_err(|e| {
                AppError::io(
                    Phase::InputValidation,
                    format!(
                        "move aside damaged snapshot {} -> {}",
                        snapshot_dir.display(),
                        stale_path.display()
                    ),
                    e,
                )
            })?;
        }

        let staging = self
            .root
            .join("inputs")
            .join(format!(".staging-{}", unique_run_id("inputs")));
        let data = prepare_inputs(repo_dir, &staging)?;
        if data.manifest_sha256 != expected_manifest {
            return Err(AppError::input(format!(
                "Prepared snapshot manifest {} differs from expected {}",
                data.manifest_sha256, expected_manifest
            )));
        }
        fs::rename(&staging, &snapshot_dir).map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("commit prepared snapshot {}", snapshot_dir.display()),
                e,
            )
        })?;
        let verified = inspect_bundle(&snapshot_dir)?;
        Ok((snapshot_dir, verified))
    }

    /// Resolve a validated provisioning setup (either reusing a compatible completed setup
    /// or provisioning a fresh setup generation when `allow_downloads` is true).
    pub fn resolve_managed_provision(
        &self,
        bundle_dir: &Path,
        bundle: &BundleData,
        opts: &ProvisionOptions,
        allow_downloads: bool,
        rerun_hint: &str,
        runtime: &RuntimeContext,
    ) -> AppResult<ValidatedProvision> {
        let _lock =
            FileLock::acquire_exclusive(&self.root.join("provision/.lock"), Phase::Provisioning)?;

        let pointer_path = self.pointer_path(&bundle.manifest_sha256, opts);
        let mut reuse_failure_reason = None;

        if pointer_path.exists() {
            match read_json_typed_file::<ProvisionPointer>(&pointer_path) {
                Ok(ptr)
                    if ptr.bundle_manifest_sha256 == bundle.manifest_sha256
                        && ptr.build_mathlib == opts.build_mathlib
                        && ptr.rust_toolchain == opts.rust_toolchain =>
                {
                    let receipt_path = PathBuf::from(&ptr.receipt_path);
                    match validate_reusable_provision(
                        &receipt_path,
                        bundle_dir,
                        bundle,
                        &self.root.join("provision"),
                        ReuseOptions {
                            build_mathlib: Some(opts.build_mathlib),
                            rust_toolchain: Some(&opts.rust_toolchain),
                            timeout_secs: opts.timeout_secs,
                        },
                        runtime,
                    ) {
                        Ok(valid) => return Ok(valid),
                        Err(e)
                            if matches!(
                                e.kind,
                                ErrorKind::Interrupted
                                    | ErrorKind::Timeout
                                    | ErrorKind::SandboxFailed
                                    | ErrorKind::MissingPrerequisite
                                    | ErrorKind::InputInvalid
                            ) =>
                        {
                            return Err(e);
                        }
                        Err(e) => {
                            reuse_failure_reason = Some(e);
                        }
                    }
                }
                Ok(_) => {
                    reuse_failure_reason = Some(AppError::new(
                        ErrorKind::ProvisionFailed,
                        Phase::Provisioning,
                        format!(
                            "Existing setup pointer {} does not match the selected edition/options",
                            pointer_path.display()
                        ),
                    ));
                }
                Err(e) => {
                    reuse_failure_reason = Some(AppError::new(
                        ErrorKind::ProvisionFailed,
                        Phase::Provisioning,
                        format!(
                            "Existing setup pointer {} is unreadable: {}",
                            pointer_path.display(),
                            e.message
                        ),
                    ));
                }
            }
        }

        if !allow_downloads {
            let mut details = if let Some(reason) = &reuse_failure_reason {
                format!(
                    "The existing dependency setup failed offline validation. {}",
                    reason.message
                )
            } else {
                let setups_dir = self.root.join("provision/setups");
                let has_incomplete = fs::read_dir(&setups_dir)
                    .ok()
                    .map(|mut rd| rd.next().is_some())
                    .unwrap_or(false);
                if has_incomplete {
                    format!(
                        "No completed dependency setup matches this edition and toolchain policy in {} (incomplete or incompatible setups exist and cannot be reused).",
                        setups_dir.display()
                    )
                } else {
                    format!(
                        "Pinned dependencies (Lean {}, Mathlib, con-leche, con-ron) have not been provisioned under {}.",
                        bundle.pins.toolchain,
                        self.root.display()
                    )
                }
            };
            details
                .push_str(" Network downloads are disabled unless --allow-downloads is specified.");
            let mut err = AppError::new(ErrorKind::DownloadsRequired, Phase::Provisioning, details)
                .with_hint(format!("Run with downloads enabled:\n    {rerun_hint}"));
            err.log_path = reuse_failure_reason.and_then(|reason| reason.log_path);
            return Err(err);
        }

        if let Some(reason) = &reuse_failure_reason {
            eprintln!(
                "Existing dependency setup failed validation. Creating a fresh generation.\n{reason}"
            );
        }
        let setup_id = unique_run_id("setup");
        let setup_dir = self.root.join("provision/setups").join(&setup_id);
        let validated = run_provisioning(bundle_dir, bundle, &setup_dir, opts, runtime)?;

        let pointer = ProvisionPointer {
            schema_version: 1,
            bundle_manifest_sha256: bundle.manifest_sha256.clone(),
            build_mathlib: opts.build_mathlib,
            rust_toolchain: opts.rust_toolchain.clone(),
            receipt_path: validated.receipt_path.display().to_string(),
            setup_dir: setup_dir.display().to_string(),
            published_utc: utc_now(),
        };
        save_json_atomic(&pointer_path, &pointer, Phase::Provisioning)?;
        Ok(validated)
    }

    /// Allocate a brand-new exclusive run directory under `work/runs/<unique-id>/`
    /// and record an initial `RUN.json` status of `"running"`.
    pub fn allocate_run(&self, input_manifest_sha256: &str) -> AppResult<(String, PathBuf)> {
        let run_id = unique_run_id("run");
        let run_dir = self.root.join("runs").join(&run_id);
        create_dir_private(&run_dir, Phase::Finalization)?;
        create_dir_private(&run_dir.join("logs"), Phase::Finalization)?;
        create_dir_private(&run_dir.join("work"), Phase::Finalization)?;

        let marker = RunStatusMarker {
            schema_version: 1,
            run_id: run_id.clone(),
            status: "running".to_owned(),
            started_utc: utc_now(),
            updated_utc: None,
            input_manifest_sha256: input_manifest_sha256.to_owned(),
            phase: Some(Phase::PlatformPreflight.as_str().to_owned()),
        };
        save_json_atomic(&run_dir.join("RUN.json"), &marker, Phase::Finalization)?;
        Ok((run_id, run_dir))
    }

    pub fn update_run_status(
        run_dir: &Path,
        run_id: &str,
        input_manifest_sha256: &str,
        started_utc: &str,
        status: &str,
        phase: Phase,
    ) {
        let marker = RunStatusMarker {
            schema_version: 1,
            run_id: run_id.to_owned(),
            status: status.to_owned(),
            started_utc: started_utc.to_owned(),
            updated_utc: Some(utc_now()),
            input_manifest_sha256: input_manifest_sha256.to_owned(),
            phase: Some(phase.as_str().to_owned()),
        };
        let _ = save_json_atomic(&run_dir.join("RUN.json"), &marker, phase);
    }

    fn pointer_path(&self, manifest_sha256: &str, opts: &ProvisionOptions) -> PathBuf {
        let policy_key = sha256_str(&format!(
            "{manifest_sha256}|build_mathlib={}|rust={}",
            opts.build_mathlib, opts.rust_toolchain
        ));
        self.root
            .join("provision")
            .join(format!("current-{}.json", &policy_key[..16]))
    }
}

fn write_work_marker(path: &Path) -> AppResult<()> {
    let marker = WorkMarker {
        schema_version: 1,
        tool: env!("CARGO_PKG_NAME").to_owned(),
        created_utc: utc_now(),
    };
    save_json_atomic(path, &marker, Phase::InputValidation)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;

    #[test]
    fn open_or_create_rejects_symlink_work_dir() {
        let base = std::env::temp_dir().join(unique_run_id("work-symlink"));
        fs::create_dir_all(&base).unwrap();
        let real_target = base.join("real-target");
        let source_root = base.join("source");
        let link_work = base.join("work-link");
        fs::create_dir(&real_target).unwrap();
        fs::create_dir(&source_root).unwrap();
        symlink(&real_target, &link_work).unwrap();

        let err = WorkArea::open_or_create(&link_work, &source_root).unwrap_err();
        assert_eq!(err.kind, ErrorKind::UnsafeDestination);
        assert!(!real_target.join(WORK_MARKER_FILE).exists());

        let _ = fs::remove_dir_all(&base);
    }
}
