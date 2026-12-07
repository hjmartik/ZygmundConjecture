use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{BufRead, BufReader};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::Duration;

use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::bundle::{
    AXIOMS, BundleData, SpecIdentity, inspect_bundle, parse_axioms, validate_lean_name,
    validate_name_list,
};
use crate::error::{AppError, AppResult, ErrorKind, Phase};
use crate::provision::{REQUIRED_TOOLCHAIN_BINS, ValidatedProvision};
use crate::reference::{ReferenceStatus, ResolvedIdentity, compare_with_reference};
use crate::runtime::{CommandRunner, RuntimeContext, is_interrupted, progress};
use crate::sandbox::{SandboxBuilder, SandboxMount};
use crate::util::{
    create_dir_private, current_verifier_info, expected_lean_version_from_toolchain,
    parse_json_strict, platform_uname, read_json_typed_file, save_json_atomic, sha256_file,
    sha256_str, utc_now,
};

pub const KERNELS: &[(&str, &str)] = &[
    ("Lean default", "leanchecker"),
    ("Lean paranoid", "leanchecker-paranoid"),
    ("lean4lean", "lean4lean"),
    ("nanoda", "nanoda_bin"),
    ("con-leche", "con-leche"),
    ("con-ron", "con-ron"),
];

pub const SIDECARS: &[&str] = &[
    ".olean",
    ".olean.private",
    ".olean.server",
    ".ir",
    ".ir.sig",
];
const FIXTURE_EXIT: i32 = 43;
const TWO_EXPORTS: &[&str] = &["Challenge", "Solution"];

#[derive(Debug, Clone)]
pub struct VerifyOptions {
    pub jobs: usize,
    pub timeout_secs: u64,
    pub verbose_labels: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct VerifySuccessSummary {
    pub fixture: bool,
    pub run_dir: PathBuf,
    pub pass_receipt_path: PathBuf,
    pub input_manifest_sha256: String,
    pub anchor_source: crate::reference::AnchorSource,
    pub reference_status: ReferenceStatus,
    pub targets: usize,
    pub source_modules: usize,
    pub specification_modules: usize,
    pub specification_declarations: usize,
    pub example_modules: usize,
    pub ordinary_replay_roots: usize,
    pub challenge_sha256: String,
    pub challenge_bytes: u64,
    pub solution_sha256: String,
    pub solution_bytes: u64,
    pub comparator_kernels: BTreeMap<String, bool>,
    pub standalone_justified: BTreeMap<String, usize>,
    pub provision_reused: bool,
}

#[derive(Debug, Clone, Serialize)]
struct ModuleBuildRecord {
    source_sha256: String,
    sidecar_sha256: BTreeMap<String, String>,
    warnings: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
struct ExportRecord {
    sha256: String,
    bytes: u64,
    roots: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
struct ReplayRecord {
    replayed: Vec<String>,
    object_sha256: String,
}

#[derive(Debug, Clone, Serialize)]
struct ComparatorVerdict {
    kernels: BTreeMap<String, bool>,
    challenge_sha256: String,
    solution_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    rejection: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
struct StandaloneVerdict {
    exit: i32,
    justified: Vec<String>,
    challenge_sha256: String,
    solution_sha256: String,
}

#[derive(Debug, Deserialize)]
struct RawInspectedDecl {
    name: String,
    module: String,
    #[serde(rename = "type")]
    decl_type: String,
    value: Option<String>,
    #[serde(rename = "projectReferences")]
    project_references: Vec<String>,
    axioms: Vec<String>,
}

/// Convert a Lean module name into a relative path with the given suffix.
pub fn module_path(module: &str, suffix: &str) -> AppResult<PathBuf> {
    validate_lean_name(module, "module")?;
    let mut p = PathBuf::new();
    let parts: Vec<&str> = module.split('.').collect();
    for (idx, part) in parts.iter().enumerate() {
        if idx + 1 == parts.len() {
            p.push(format!("{part}{suffix}"));
        } else {
            p.push(part);
        }
    }
    Ok(p)
}

/// Collect all `*.lean` files under `root` mapped by Lean module name.
pub fn collect_lean_sources(root: &Path) -> AppResult<BTreeMap<String, PathBuf>> {
    let mut files = BTreeMap::new();
    walk_lean_files(root, root, &mut files)?;
    if files.is_empty() {
        return Err(AppError::new(
            ErrorKind::VerificationFailed,
            Phase::InputValidation,
            format!("No Lean source in {}", root.display()),
        ));
    }
    Ok(files)
}

fn walk_lean_files(root: &Path, dir: &Path, out: &mut BTreeMap<String, PathBuf>) -> AppResult<()> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| AppError::io(Phase::InputValidation, format!("read {}", dir.display()), e))?
        .map(|r| r.map(|e| e.path()))
        .collect::<Result<_, _>>()
        .map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("entry {}", dir.display()),
                e,
            )
        })?;
    entries.sort();
    for path in entries {
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("lstat {}", path.display()),
                e,
            )
        })?;
        if meta.file_type().is_dir() {
            walk_lean_files(root, &path, out)?;
        } else if meta.file_type().is_file()
            && path.extension().and_then(|e| e.to_str()) == Some("lean")
        {
            let rel = path.strip_prefix(root).map_err(|_| {
                AppError::input(format!(
                    "Path {} escaped {}",
                    path.display(),
                    root.display()
                ))
            })?;
            let stem = rel.with_extension("");
            let parts: Vec<String> = stem
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect();
            out.insert(parts.join("."), path);
        }
    }
    Ok(())
}

/// Build intra-edition dependency graph and detect missing local modules.
pub fn dependency_graph(
    files: &BTreeMap<String, PathBuf>,
    project_modules: &BTreeSet<String>,
    built_modules: &BTreeSet<String>,
) -> AppResult<BTreeMap<String, BTreeSet<String>>> {
    let import_re = Regex::new(r"(?m)^(?:(?:public|meta|private) )*import (?:all )?(\S+)")
        .expect("valid import regex");
    let local_prefixes: BTreeSet<&str> = project_modules
        .iter()
        .map(|m| m.split('.').next().unwrap_or(m.as_str()))
        .collect();
    let mut available: BTreeSet<&str> = files.keys().map(String::as_str).collect();
    available.extend(built_modules.iter().map(String::as_str));

    let mut graph = BTreeMap::new();
    for (module, file) in files {
        let content = fs::read_to_string(file).map_err(|e| {
            AppError::io(
                Phase::ProductionBuild,
                format!("read {}", file.display()),
                e,
            )
        })?;
        let mut deps = BTreeSet::new();
        let mut unresolved = BTreeSet::new();
        for cap in import_re.captures_iter(&content) {
            let dep = cap[1].to_owned();
            let prefix = dep.split('.').next().unwrap_or(dep.as_str());
            if local_prefixes.contains(prefix) && !available.contains(dep.as_str()) {
                unresolved.insert(dep.clone());
            }
            if files.contains_key(&dep) {
                deps.insert(dep);
            }
        }
        if !unresolved.is_empty() {
            let list: Vec<String> = unresolved.into_iter().collect();
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::ProductionBuild,
                format!("{module} requires missing local modules: {list:?}"),
            ));
        }
        graph.insert(module.clone(), deps);
    }
    Ok(graph)
}

/// Normalize raw `Inspect.lean` rows into `SpecIdentity` keyed by declaration name.
pub fn normalize_spec_rows(value: Value) -> AppResult<BTreeMap<String, SpecIdentity>> {
    let rows: Vec<RawInspectedDecl> = serde_json::from_value(value).map_err(|e| {
        AppError::new(
            ErrorKind::VerificationFailed,
            Phase::Specification,
            format!("Invalid environment.json schema: {e}"),
        )
    })?;
    let mut out = BTreeMap::new();
    for row in rows {
        if out.contains_key(&row.name) {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::Specification,
                format!("Duplicate inspected declaration {}", row.name),
            ));
        }
        let type_sha256 = sha256_str(&row.decl_type);
        let definition_sha256 = sha256_str(row.value.as_deref().unwrap_or(""));
        out.insert(
            row.name,
            SpecIdentity {
                module: row.module,
                type_sha256,
                definition_sha256,
                project_references: row.project_references,
                axioms: row.axioms,
            },
        );
    }
    Ok(out)
}

pub fn assert_map_equal<V: PartialEq>(
    actual: &BTreeMap<String, V>,
    expected: &BTreeMap<String, V>,
    label: &str,
    phase: Phase,
) -> AppResult<()> {
    let missing: Vec<&String> = expected
        .keys()
        .filter(|k| !actual.contains_key(*k))
        .take(12)
        .collect();
    let added: Vec<&String> = actual
        .keys()
        .filter(|k| !expected.contains_key(*k))
        .take(12)
        .collect();
    let changed: Vec<&String> = actual
        .keys()
        .filter(|k| expected.get(*k).is_some_and(|v| v != &actual[*k]))
        .take(12)
        .collect();
    if !missing.is_empty() || !added.is_empty() || !changed.is_empty() {
        return Err(AppError::new(
            ErrorKind::VerificationFailed,
            phase,
            format!("{label}: missing={missing:?} added={added:?} changed={changed:?}"),
        ));
    }
    Ok(())
}

/// Create the special replay view when a replay root also names a directory prefix.
/// Regular copies are made for the root's 5 sidecars; symlinks pointing to `/original/<rel>`
/// are created for all other object files/directories so `leanchecker` replays only `root`.
pub fn make_replay_view(
    objects: &Path,
    view: &Path,
    root: &str,
    original_mount: &Path,
) -> AppResult<()> {
    let stem = objects.join(module_path(root, "")?);
    let family = root.split('.').next().unwrap_or(root);
    let selected: BTreeSet<PathBuf> = SIDECARS
        .iter()
        .map(|s| {
            let mut os = OsString::from(stem.as_os_str());
            os.push(s);
            PathBuf::from(os)
        })
        .collect();

    create_dir_private(view, Phase::OrdinaryReplay)?;

    let place = |child: &Path, is_dir: bool| -> AppResult<()> {
        let rel = child.strip_prefix(objects).map_err(|_| {
            AppError::new(
                ErrorKind::VerificationFailed,
                Phase::OrdinaryReplay,
                format!("Object {} escaped {}", child.display(), objects.display()),
            )
        })?;
        let dest = view.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                AppError::io(
                    Phase::OrdinaryReplay,
                    format!("mkdir {}", parent.display()),
                    e,
                )
            })?;
        }
        if !is_dir && selected.contains(child) {
            fs::copy(child, &dest).map_err(|e| {
                AppError::io(
                    Phase::OrdinaryReplay,
                    format!("copy {} -> {}", child.display(), dest.display()),
                    e,
                )
            })?;
        } else {
            let link_target = original_mount.join(rel);
            std::os::unix::fs::symlink(&link_target, &dest).map_err(|e| {
                AppError::io(
                    Phase::OrdinaryReplay,
                    format!("symlink {} -> {}", dest.display(), link_target.display()),
                    e,
                )
            })?;
        }
        Ok(())
    };

    for entry in fs::read_dir(objects).map_err(|e| {
        AppError::io(
            Phase::OrdinaryReplay,
            format!("read {}", objects.display()),
            e,
        )
    })? {
        let entry = entry.map_err(|e| {
            AppError::io(
                Phase::OrdinaryReplay,
                format!("entry {}", objects.display()),
                e,
            )
        })?;
        if entry.file_name().to_string_lossy() != family {
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|e| {
                AppError::io(
                    Phase::OrdinaryReplay,
                    format!("lstat {}", path.display()),
                    e,
                )
            })?;
            place(&path, meta.file_type().is_dir())?;
        }
    }

    let family_dir = objects.join(family);
    if family_dir.is_dir() {
        walk_and_place_files(&family_dir, &place)?;
    }
    Ok(())
}

fn walk_and_place_files(dir: &Path, place: &dyn Fn(&Path, bool) -> AppResult<()>) -> AppResult<()> {
    for entry in fs::read_dir(dir)
        .map_err(|e| AppError::io(Phase::OrdinaryReplay, format!("read {}", dir.display()), e))?
    {
        let entry = entry.map_err(|e| {
            AppError::io(Phase::OrdinaryReplay, format!("entry {}", dir.display()), e)
        })?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            AppError::io(
                Phase::OrdinaryReplay,
                format!("lstat {}", path.display()),
                e,
            )
        })?;
        if meta.file_type().is_dir() {
            walk_and_place_files(&path, place)?;
        } else if meta.file_type().is_file() {
            place(&path, false)?;
        }
    }
    Ok(())
}

/// Hardlink-or-copy a directory tree preserving symlinks (used for temporary fixture toolchain copy).
fn copy_tree_hardlink_or_copy(src: &Path, dst: &Path) -> AppResult<()> {
    if is_interrupted() {
        return Err(AppError::new(
            ErrorKind::Interrupted,
            Phase::Controls,
            "Interrupted while copying temporary fixture toolchain",
        ));
    }
    fs::create_dir_all(dst)
        .map_err(|e| AppError::io(Phase::Controls, format!("create dir {}", dst.display()), e))?;
    for entry in fs::read_dir(src)
        .map_err(|e| AppError::io(Phase::Controls, format!("read {}", src.display()), e))?
    {
        let entry = entry
            .map_err(|e| AppError::io(Phase::Controls, format!("entry {}", src.display()), e))?;
        let sp = entry.path();
        let dp = dst.join(entry.file_name());
        let meta = fs::symlink_metadata(&sp)
            .map_err(|e| AppError::io(Phase::Controls, format!("lstat {}", sp.display()), e))?;
        let ft = meta.file_type();
        if ft.is_symlink() {
            let target = fs::read_link(&sp).map_err(|e| {
                AppError::io(Phase::Controls, format!("readlink {}", sp.display()), e)
            })?;
            std::os::unix::fs::symlink(&target, &dp).map_err(|e| {
                AppError::io(Phase::Controls, format!("symlink {}", dp.display()), e)
            })?;
        } else if ft.is_dir() {
            copy_tree_hardlink_or_copy(&sp, &dp)?;
        } else if ft.is_file() && fs::hard_link(&sp, &dp).is_err() {
            fs::copy(&sp, &dp).map_err(|e| {
                AppError::io(
                    Phase::Controls,
                    format!("copy {} -> {}", sp.display(), dp.display()),
                    e,
                )
            })?;
            let perms = meta.permissions();
            let _ = fs::set_permissions(&dp, perms);
        }
    }
    Ok(())
}

/// Drop guard that restores a temporarily replaced checker binary inside the fixture toolchain copy.
struct RestoreBinaryGuard {
    saved: PathBuf,
    target: PathBuf,
    restored: bool,
}

impl RestoreBinaryGuard {
    fn restore_now(&mut self) -> AppResult<()> {
        if !self.restored {
            fs::rename(&self.saved, &self.target).map_err(|e| {
                AppError::io(
                    Phase::Controls,
                    format!(
                        "restore fixture executable {} -> {}",
                        self.saved.display(),
                        self.target.display()
                    ),
                    e,
                )
            })?;
            self.restored = true;
        }
        Ok(())
    }
}

impl Drop for RestoreBinaryGuard {
    fn drop(&mut self) {
        if !self.restored {
            let _ = fs::rename(&self.saved, &self.target);
            self.restored = true;
        }
    }
}

/// Execute the full offline verification run inside an already-allocated exclusive `run_dir`.
///
/// Writes `FAILURE.json` on any error and `PASS.json` atomically ONLY if every mathematical,
/// isolation, control, export, checker, and reference-status requirement succeeds.
#[allow(clippy::too_many_arguments)]
pub fn execute_verification(
    bundle_dir: &Path,
    bundle: &BundleData,
    resolved: &ResolvedIdentity,
    provision: &ValidatedProvision,
    run_dir: &Path,
    opts: &VerifyOptions,
    runtime: &RuntimeContext,
    repo_manifest_path: Option<&Path>,
) -> AppResult<VerifySuccessSummary> {
    let outcome = VerificationSession::run(
        bundle_dir,
        bundle,
        resolved,
        provision,
        run_dir,
        opts,
        runtime,
        repo_manifest_path,
    );

    outcome.map_err(|mut err| {
        if let Err(record_error) = write_verification_failure(
            run_dir,
            &bundle.manifest_sha256,
            resolved.anchor_source,
            runtime,
            &err,
        ) {
            err.message.push_str(&format!(
                ". Recording the failure also failed: {record_error}"
            ));
        }
        err
    })
}

pub(crate) fn write_verification_failure(
    run_dir: &Path,
    manifest_sha256: &str,
    anchor_source: crate::reference::AnchorSource,
    runtime: &RuntimeContext,
    err: &AppError,
) -> AppResult<()> {
    let failure_path = run_dir.join("FAILURE.json");
    // Reference mismatch already writes its verdicts and evidence into this record.
    if failure_path.exists() {
        return Ok(());
    }
    let status = if err.kind == ErrorKind::Interrupted {
        "interrupted"
    } else {
        "failed"
    };
    save_json_atomic(
        &failure_path,
        &json!({
            "schema_version": 1,
            "verifier": current_verifier_info(),
            "run_kind": runtime.run_kind(),
            "status": status,
            "error_kind": err.kind.as_str(),
            "phase": err.phase.as_str(),
            "utc": utc_now(),
            "error": err.message,
            "log": err.log_path.as_ref().map(|p| p.display().to_string()),
            "hint": err.hint,
            "bundle_manifest_sha256": manifest_sha256,
            "anchor_source": anchor_source,
        }),
        err.phase,
    )
}

fn native_verifier_identity(executable: &Path, phase: Phase) -> AppResult<Value> {
    // The Linux /proc/self/exe link identifies the running image even if its path was replaced.
    let path = fs::read_link(executable)
        .map_err(|e| AppError::io(phase, "identify the running verifier executable", e))?;
    let sha256 = sha256_file(executable).map_err(|e| e.with_phase(phase))?;
    Ok(json!({
        "name": env!("CARGO_PKG_NAME"),
        "version": env!("CARGO_PKG_VERSION"),
        "executable": path.display().to_string(),
        "sha256": sha256,
    }))
}

fn verifier_identity(runtime: &RuntimeContext, phase: Phase) -> AppResult<Value> {
    if runtime.is_production {
        native_verifier_identity(Path::new("/proc/self/exe"), phase)
    } else {
        Ok(current_verifier_info())
    }
}

fn schedule_module_builds(
    graph: &BTreeMap<String, BTreeSet<String>>,
    completed: &mut BTreeMap<String, ModuleBuildRecord>,
    phase: Phase,
    jobs: usize,
    runner: &CommandRunner,
    build: impl Fn(&str) -> AppResult<ModuleBuildRecord> + Sync,
    report_progress: impl Fn(usize),
) -> AppResult<()> {
    let mut waiting: BTreeSet<_> = graph.keys().map(String::as_str).collect();
    thread::scope(|scope| {
        let mut running: BTreeMap<
            &str,
            thread::ScopedJoinHandle<'_, AppResult<ModuleBuildRecord>>,
        > = BTreeMap::new();
        let result = (|| {
            loop {
                if is_interrupted() {
                    return Err(AppError::new(
                        ErrorKind::Interrupted,
                        phase,
                        "Interrupted during module build",
                    ));
                }
                let finished: Vec<_> = running
                    .iter()
                    .filter_map(|(&module, handle)| handle.is_finished().then_some(module))
                    .collect();
                for module in finished {
                    let handle = running.remove(module).expect("finished module was running");
                    let record = match handle.join() {
                        Ok(result) => result?,
                        Err(panic) => {
                            let detail = panic
                                .downcast_ref::<&str>()
                                .copied()
                                .or_else(|| panic.downcast_ref::<String>().map(String::as_str))
                                .unwrap_or("unknown panic payload");
                            return Err(AppError::new(
                                ErrorKind::VerificationFailed,
                                phase,
                                format!("Build worker for {module} panicked: {detail}"),
                            ));
                        }
                    };
                    completed.insert(module.to_owned(), record);
                    report_progress(completed.len());
                }

                let ready: Vec<_> = waiting
                    .iter()
                    .copied()
                    .filter(|module| graph[*module].iter().all(|dep| completed.contains_key(dep)))
                    .take(jobs.saturating_sub(running.len()))
                    .collect();
                for module in ready {
                    let build = &build;
                    let handle = thread::Builder::new()
                        .name(format!("lean-{module}"))
                        .spawn_scoped(scope, move || build(module))
                        .map_err(|e| {
                            AppError::io(phase, format!("start build worker for {module}"), e)
                        })?;
                    running.insert(module, handle);
                    waiting.remove(module);
                }
                if running.is_empty() {
                    if waiting.is_empty() {
                        return Ok(());
                    }
                    let stuck: Vec<_> = waiting.iter().take(12).collect();
                    return Err(AppError::new(
                        ErrorKind::VerificationFailed,
                        phase,
                        format!("Module import cycle or unresolved dependency: {stuck:?}"),
                    ));
                }
                thread::sleep(Duration::from_millis(5));
            }
        })();
        if result.is_err() {
            runner.cancel();
            for (module, handle) in running {
                if let Ok(Ok(record)) = handle.join() {
                    completed.insert(module.to_owned(), record);
                }
            }
        }
        result
    })
}

struct VerificationSession<'a> {
    bundle_dir: &'a Path,
    bundle: &'a BundleData,
    resolved: &'a ResolvedIdentity,
    provision: &'a ValidatedProvision,
    run_dir: &'a Path,
    scratch_dir: PathBuf,
    opts: &'a VerifyOptions,
    runtime: &'a RuntimeContext,
    runner: CommandRunner,
    sandbox: SandboxBuilder,
    tools_record: Value,
    toolchain_hashes: BTreeMap<String, String>,
    standalone_hashes: BTreeMap<String, String>,
    expected_lean_version: String,
}

impl<'a> VerificationSession<'a> {
    #[allow(clippy::too_many_arguments)]
    fn run(
        bundle_dir: &'a Path,
        bundle: &'a BundleData,
        resolved: &'a ResolvedIdentity,
        provision: &'a ValidatedProvision,
        run_dir: &'a Path,
        opts: &'a VerifyOptions,
        runtime: &'a RuntimeContext,
        repo_manifest_path: Option<&Path>,
    ) -> AppResult<VerifySuccessSummary> {
        runtime.check_unprivileged_linux(Phase::PlatformPreflight)?;

        let scratch_dir = run_dir.join("work");
        let host_home = scratch_dir.join("host-home");
        let host_tmp = scratch_dir.join("host-tmp");
        create_dir_private(&host_home, Phase::PlatformPreflight)?;
        create_dir_private(&host_tmp, Phase::PlatformPreflight)?;

        let mut env = BTreeMap::new();
        env.insert(
            "PATH".to_owned(),
            format!(
                "{}:/usr/bin:/bin",
                provision.lean_prefix.join("bin").display()
            ),
        );
        env.insert("HOME".to_owned(), host_home.display().to_string());
        env.insert("TMPDIR".to_owned(), host_tmp.display().to_string());
        env.insert(
            "LEAN_SYSROOT".to_owned(),
            provision.lean_prefix.display().to_string(),
        );
        env.insert("LEAN_ABORT_ON_PANIC".to_owned(), "1".to_owned());
        env.insert(
            "COMPARATOR_BWRAP".to_owned(),
            provision.bwrap.display().to_string(),
        );
        env.insert("LANG".to_owned(), "C.UTF-8".to_owned());
        env.insert("LC_ALL".to_owned(), "C.UTF-8".to_owned());

        let runner = CommandRunner::new(
            run_dir.to_path_buf(),
            run_dir.join("logs"),
            run_dir.join("commands.jsonl"),
            env,
            opts.timeout_secs,
            opts.verbose_labels,
        );

        let expected_lean_version = expected_lean_version_from_toolchain(&bundle.pins.toolchain)?;
        let verifier = verifier_identity(runtime, Phase::PlatformPreflight)?;

        // Verify all required Lean/kernel binaries exist and hash them.
        let mut toolchain_hashes = BTreeMap::new();
        for tool in REQUIRED_TOOLCHAIN_BINS {
            let p = provision.lean_prefix.join("bin").join(tool);
            if !p.is_file() {
                return Err(AppError::new(
                    ErrorKind::ProvisionFailed,
                    Phase::PlatformPreflight,
                    format!("Missing pinned Lean toolchain executable: {}", p.display()),
                ));
            }
            toolchain_hashes.insert((*tool).to_owned(), sha256_file(&p)?);
        }
        if provision
            .receipt
            .toolchain_sha256
            .as_ref()
            .is_some_and(|pinned| *pinned != toolchain_hashes)
        {
            return Err(AppError::new(
                ErrorKind::ProvisionFailed,
                Phase::PlatformPreflight,
                "Pinned Lean toolchain executables changed after provisioning validation",
            ));
        }

        let lean_version_out = runner.execute(
            Phase::PlatformPreflight,
            "lean-version",
            &[
                provision.lean_prefix.join("bin/lean").display().to_string(),
                "--version".to_owned(),
            ],
            None,
            None,
            None,
            0,
        )?;
        let lean_ver = lean_version_out.log_text.trim();
        if !lean_ver.contains(&format!("version {expected_lean_version}"))
            || !lean_ver.contains(&format!("commit {}", bundle.pins.lean_revision))
        {
            return Err(AppError::new(
                ErrorKind::ProvisionFailed,
                Phase::PlatformPreflight,
                format!("Wrong Lean compiler version or revision: {lean_ver}"),
            )
            .with_log(&lean_version_out.log_path));
        }

        let bwrap_ver_out = runner.execute(
            Phase::PlatformPreflight,
            "bubblewrap-version",
            &[
                provision.bwrap.display().to_string(),
                "--version".to_owned(),
            ],
            None,
            None,
            None,
            0,
        )?;

        let mut standalone_hashes = BTreeMap::new();
        let mut standalone_json = serde_json::Map::new();
        for (name, path) in &provision.standalone {
            let digest = sha256_file(path)?;
            if provision
                .receipt
                .checkers
                .get(name)
                .is_none_or(|checker| checker.sha256 != digest)
            {
                return Err(AppError::new(
                    ErrorKind::ProvisionFailed,
                    Phase::PlatformPreflight,
                    format!(
                        "Pinned standalone checker {name} changed after provisioning validation"
                    ),
                ));
            }
            let rev = bundle.pins.checkers[name].revision.clone();
            standalone_hashes.insert(name.clone(), digest.clone());
            standalone_json.insert(name.clone(), json!({ "sha256": digest, "revision": rev }));
        }

        let tools_record = json!({
            "verifier": verifier,
            "run_kind": runtime.run_kind(),
            "provisioning_script_sha256": provision.receipt.provisioning_script_sha256,
            "toolchain": toolchain_hashes,
            "standalone": standalone_json,
            "installation": provision.receipt_sha256,
            "bubblewrap": {
                "path": provision.bwrap.display().to_string(),
                "sha256": sha256_file(&provision.bwrap)?,
                "version": bwrap_ver_out.log_text.trim(),
            }
        });
        save_json_atomic(
            &run_dir.join("TOOLS.json"),
            &tools_record,
            Phase::PlatformPreflight,
        )?;

        let package_names: Vec<String> = bundle
            .lock
            .packages
            .iter()
            .map(|p| p.name.clone())
            .collect();
        let sandbox = SandboxBuilder::new(
            provision.bwrap.clone(),
            provision.lean_prefix.clone(),
            provision.package_root.clone(),
            &package_names,
        );

        let session = Self {
            bundle_dir,
            bundle,
            resolved,
            provision,
            run_dir,
            scratch_dir,
            opts,
            runtime,
            runner,
            sandbox,
            tools_record,
            toolchain_hashes,
            standalone_hashes,
            expected_lean_version,
        };

        session.execute_all(repo_manifest_path)
    }

    fn execute_all(&self, repo_manifest_path: Option<&Path>) -> AppResult<VerifySuccessSummary> {
        // Phase 3/7: Sandbox boundary and 17 qualification controls
        progress(
            3,
            7,
            "Sandbox and checker controls",
            "testing isolation boundary",
        );
        self.sandbox
            .run_isolation_boundary_probe(&self.scratch_dir, &self.runner, self.runtime)?;
        self.run_controls()?;

        // Phase 4/7: Specification build, fingerprint inspection, Challenge compile and export
        let exports_dir = self.run_dir.join("exports");
        create_dir_private(&exports_dir, Phase::Export)?;

        progress(
            4,
            7,
            "Specification build and fingerprints",
            &format!(
                "{} modules, {} declarations",
                self.bundle.snapshot.specification_sources.len(),
                self.bundle.identities.len()
            ),
        );
        let spec_objects = self.build_edition("spec", Phase::Specification, None)?;
        self.recompute_spec_fingerprints(&spec_objects)?;
        self.compile_case("Challenge", &spec_objects, Phase::Specification)?;
        let challenge_export = self.export_case("Challenge", &spec_objects, &exports_dir)?;

        // Phase 5/7: Production proofs, optional examples, PublicInterface, Solution + axioms
        progress(
            5,
            7,
            "Proof and example builds",
            &format!(
                "{} production modules, {} example modules",
                self.bundle.snapshot.sources.len(),
                self.bundle.snapshot.example_sources.len()
            ),
        );
        let prod_objects = self.build_edition("src", Phase::ProductionBuild, None)?;
        if !self.bundle.snapshot.example_sources.is_empty() {
            self.build_edition("examples", Phase::ExamplesBuild, Some(&prod_objects))?;
        }
        self.compile_public_interface(&prod_objects)?;
        self.compile_case("Solution", &prod_objects, Phase::SolutionAxioms)?;

        // Phase 6/7: Ordinary kernel replay + Solution export
        let replay_roots = &self.bundle.snapshot.replay_roots;
        validate_name_list(replay_roots, "ordinary replay roots")?;
        progress(
            6,
            7,
            "Ordinary kernel replay and Solution export",
            &format!("{} replay roots", replay_roots.len()),
        );
        self.replay(&prod_objects, replay_roots)?;
        let solution_export = self.export_case("Solution", &prod_objects, &exports_dir)?;

        let mut export_pair = BTreeMap::new();
        export_pair.insert("Challenge".to_owned(), challenge_export.clone());
        export_pair.insert("Solution".to_owned(), solution_export.clone());
        save_json_atomic(
            &self.run_dir.join("export-pair.json"),
            &export_pair,
            Phase::Export,
        )?;

        // Phase 7/7: Paranoid Comparator (6 kernels), standalone con-leche & con-ron, final recheck
        progress(
            7,
            7,
            "Independent comparison",
            &format!(
                "{} targets across Comparator (6 kernels), con-leche, con-ron",
                self.bundle.targets.len()
            ),
        );
        let comparator_verdict = self.check_comparator(
            &exports_dir,
            &self.bundle_dir.join("case/comparator.json"),
            None,
            "comparator",
            None,
            None,
            Phase::Comparison,
        )?;
        let mut standalone_verdicts = BTreeMap::new();
        for name in self.provision.standalone.keys() {
            let v = self.standalone_check(
                name,
                &exports_dir,
                &self.bundle.targets,
                None,
                Phase::Comparison,
            )?;
            standalone_verdicts.insert(name.clone(), v);
        }

        // Verify every checker consumed the exact exported pair.
        if comparator_verdict.challenge_sha256 != challenge_export.sha256
            || comparator_verdict.solution_sha256 != solution_export.sha256
        {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::Comparison,
                "comparator consumed a different export pair",
            ));
        }
        for (name, verdict) in &standalone_verdicts {
            if verdict.challenge_sha256 != challenge_export.sha256
                || verdict.solution_sha256 != solution_export.sha256
            {
                return Err(AppError::new(
                    ErrorKind::VerificationFailed,
                    Phase::Comparison,
                    format!("{name} consumed a different export pair"),
                ));
            }
        }

        // Recheck bundle manifest and all 805 file hashes before finalizing.
        let rechecked = inspect_bundle(self.bundle_dir)?;
        if rechecked.hashes != self.bundle.hashes
            || rechecked.manifest_sha256 != self.bundle.manifest_sha256
        {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::Finalization,
                "Sealed input bundle changed during verification",
            ));
        }
        if let Some(repo_manifest) = repo_manifest_path {
            let repo_sha = sha256_file(repo_manifest)?;
            if repo_sha != self.bundle.manifest_sha256 {
                return Err(AppError::new(
                    ErrorKind::VerificationFailed,
                    Phase::Finalization,
                    "Checkout SHA256SUMS changed during verification",
                ));
            }
        }

        let mut verdicts_json = serde_json::Map::new();
        verdicts_json.insert(
            "comparator".to_owned(),
            serde_json::to_value(&comparator_verdict).expect("serialize comparator verdict"),
        );
        let mut standalone_counts = BTreeMap::new();
        for (name, v) in &standalone_verdicts {
            standalone_counts.insert(name.clone(), v.justified.len());
            verdicts_json.insert(
                name.clone(),
                serde_json::to_value(v).expect("serialize standalone verdict"),
            );
        }

        let mut evidence_sha256 = BTreeMap::new();
        for fname in [
            "commands.jsonl",
            "controls.json",
            "ordinary-replay.json",
            "spec-fingerprint-readback.json",
            "solution-axioms.json",
            "challenge-obligations.json",
            "export-pair.json",
        ] {
            evidence_sha256.insert(fname.to_owned(), sha256_file(&self.run_dir.join(fname))?);
        }

        // Compare fresh exports against any applicable published Linux reference.
        let (ref_status, ref_details) = compare_with_reference(
            self.resolved,
            &challenge_export.sha256,
            &solution_export.sha256,
            &self.bundle.targets,
        );

        let provision_summary = json!({
            "receipt_path": self.provision.receipt_path.display().to_string(),
            "receipt_sha256": self.provision.receipt_sha256,
            "commands_sha256": self.provision.receipt.commands_sha256,
            "reused": self.provision.reused,
            "reuse_probe": self.provision.reuse_probe,
        });

        if ref_status == ReferenceStatus::Mismatch {
            // Retain fresh checker outcomes and evidence, write FAILURE.json, do NOT write PASS.json!
            let failure_path = self.run_dir.join("FAILURE.json");
            save_json_atomic(
                &failure_path,
                &json!({
                    "schema_version": 1,
                    "verifier": current_verifier_info(),
                    "run_kind": self.runtime.run_kind(),
                    "status": "reference_mismatch",
                    "error_kind": ErrorKind::ReferenceMismatch.as_str(),
                    "phase": Phase::ReferenceComparison.as_str(),
                    "utc": utc_now(),
                    "error": "Fresh verification succeeded locally, but its exports or target scope did not match the published Linux reference record",
                    "bundle_manifest_sha256": self.bundle.manifest_sha256,
                    "anchor_source": self.resolved.anchor_source,
                    "reference_status": ref_status,
                    "reference_comparison": ref_details,
                    "evidence_sha256": evidence_sha256,
                    "verdicts": Value::Object(verdicts_json),
                    "export_pair": export_pair,
                    "provision": provision_summary,
                }),
                Phase::ReferenceComparison,
            )?;
            return Err(AppError::new(
                ErrorKind::ReferenceMismatch,
                Phase::ReferenceComparison,
                format!(
                    "Fresh checks passed, but exports/targets mismatched the published Linux reference (fresh Challenge={}, Solution={})",
                    challenge_export.sha256, solution_export.sha256
                ),
            )
            .with_log(&failure_path)
            .with_hint("Inspect FAILURE.json and export-pair.json to compare fresh digests against the published record."));
        }

        let mut target_map_by_name = serde_json::Map::new();
        for (target_name, row) in self
            .bundle
            .targets
            .iter()
            .zip(self.bundle.target_map.targets.iter())
        {
            target_map_by_name.insert(
                target_name.clone(),
                serde_json::to_value(row).expect("serialize target row"),
            );
        }

        let example_modules: Vec<String> = self
            .bundle
            .snapshot
            .example_sources
            .keys()
            .cloned()
            .collect();

        let fixture = !self.runtime.is_production;
        let verifier = verifier_identity(self.runtime, Phase::Finalization)?;
        if self.runtime.is_production
            && verifier["sha256"] != self.tools_record["verifier"]["sha256"]
        {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::Finalization,
                "The running verifier executable changed during verification",
            ));
        }

        if is_interrupted() {
            return Err(AppError::new(
                ErrorKind::Interrupted,
                Phase::Finalization,
                "Interrupted before committing PASS.json",
            ));
        }

        let pass_path = self.run_dir.join(if fixture {
            "FIXTURE-PASS.json"
        } else {
            "PASS.json"
        });
        save_json_atomic(
            &pass_path,
            &json!({
                "schema_version": 1,
                "verifier": verifier,
                "run_kind": self.runtime.run_kind(),
                "verification_policy": crate::reference::VERIFICATION_POLICY,
                "status": if fixture { "fixture_pass" } else { "pass" },
                "completed_utc": utc_now(),
                "platform": platform_uname(),
                "bundle_manifest_sha256": self.bundle.manifest_sha256,
                "anchor_source": self.resolved.anchor_source,
                "reference_status": ref_status,
                "reference_comparison": ref_details,
                "provision": provision_summary,
                "snapshot_sha256": sha256_file(&self.bundle_dir.join("SNAPSHOT.json"))?,
                "evidence_sha256": evidence_sha256,
                "prepared_tools": self.tools_record,
                "proof_targets": self.bundle.targets,
                "target_map": Value::Object(target_map_by_name),
                "source_modules": self.bundle.snapshot.sources.len(),
                "example_modules": example_modules,
                "specification_modules": self.bundle.snapshot.specification_sources.len(),
                "specification_declarations": self.bundle.identities.len(),
                "ordinary_replay_roots": replay_roots,
                "verdicts": Value::Object(verdicts_json),
                "export_pair": export_pair,
            }),
            Phase::Finalization,
        )?;

        Ok(VerifySuccessSummary {
            fixture,
            run_dir: self.run_dir.to_path_buf(),
            pass_receipt_path: pass_path,
            input_manifest_sha256: self.bundle.manifest_sha256.clone(),
            anchor_source: self.resolved.anchor_source,
            reference_status: ref_status,
            targets: self.bundle.targets.len(),
            source_modules: self.bundle.snapshot.sources.len(),
            specification_modules: self.bundle.snapshot.specification_sources.len(),
            specification_declarations: self.bundle.identities.len(),
            example_modules: self.bundle.snapshot.example_sources.len(),
            ordinary_replay_roots: replay_roots.len(),
            challenge_sha256: challenge_export.sha256,
            challenge_bytes: challenge_export.bytes,
            solution_sha256: solution_export.sha256,
            solution_bytes: solution_export.bytes,
            comparator_kernels: comparator_verdict.kernels,
            standalone_justified: standalone_counts,
            provision_reused: self.provision.reused,
        })
    }

    fn run_controls(&self) -> AppResult<()> {
        let mut checks = serde_json::Map::new();
        let fixtures = self.bundle_dir.join("case/controls");
        let total_controls = 17usize;
        let mut completed = 0usize;

        // 1..6: Standalone checker controls (2 checkers x 3 fixtures)
        for tool in self.provision.standalone.keys() {
            for (key, record) in &self.bundle.controls {
                completed += 1;
                progress(
                    3,
                    7,
                    "Sandbox and checker controls",
                    &format!("{completed}/{total_controls} ({tool}-{key})"),
                );
                let v = self.standalone_check(
                    tool,
                    &fixtures.join(key),
                    std::slice::from_ref(&record.target),
                    Some(key),
                    Phase::Controls,
                )?;
                checks.insert(
                    format!("{tool}-{key}"),
                    serde_json::to_value(v).expect("serialize standalone control"),
                );
            }
        }

        // 7..9: Comparator fixture controls (3 fixtures)
        for (key, record) in &self.bundle.controls {
            completed += 1;
            let label = format!("comparator-{key}");
            progress(
                3,
                7,
                "Sandbox and checker controls",
                &format!("{completed}/{total_controls} ({label})"),
            );
            let target = &record.target;
            let cfg = self.scratch_dir.join(format!("comparator-{key}.json"));
            save_json_atomic(
                &cfg,
                &json!({
                    "challenge_module": "Challenge",
                    "solution_module": "Solution",
                    "definition_names": [],
                    "theorem_names": [target],
                    "permitted_axioms": AXIOMS,
                }),
                Phase::Controls,
            )?;
            let rejection = match key.as_str() {
                "positive" => None,
                "statement-mismatch" => Some(format!(
                    "error: Challenge and solution theorem statement do not match: '{target}'"
                )),
                "definition-mismatch" => Some(
                    "error: Const does not match between challenge and target 'compareFixtureValue'"
                        .to_owned(),
                ),
                other => {
                    return Err(AppError::new(
                        ErrorKind::ControlFailed,
                        Phase::Controls,
                        format!("Unexpected control key {other}"),
                    ));
                }
            };
            let v = self.check_comparator(
                &fixtures.join(key),
                &cfg,
                None,
                &label,
                None,
                rejection.as_deref(),
                Phase::Controls,
            )?;
            checks.insert(
                label,
                serde_json::to_value(v).expect("serialize comparator control"),
            );
        }

        // 10..12: Admitted proof (sorryAx) controls
        let positive_pair = fixtures.join("positive");
        let positive_cfg = self.scratch_dir.join("comparator-positive.json");
        let positive_target = &self.bundle.controls["positive"].target;

        let admitted_dir = self.scratch_dir.join("admitted-proof");
        create_dir_private(&admitted_dir, Phase::Controls)?;
        for role in TWO_EXPORTS {
            fs::copy(
                positive_pair.join("Challenge.ndjson"),
                admitted_dir.join(format!("{role}.ndjson")),
            )
            .map_err(|e| {
                AppError::io(Phase::Controls, format!("copy admitted {role}.ndjson"), e)
            })?;
        }

        completed += 1;
        progress(
            3,
            7,
            "Sandbox and checker controls",
            &format!("{completed}/{total_controls} (comparator-admitted-proof)"),
        );
        let admitted_comp = self.check_comparator(
            &admitted_dir,
            &positive_cfg,
            None,
            "comparator-admitted-proof",
            None,
            Some("error: Illegal axiom detected: 'sorryAx'"),
            Phase::Controls,
        )?;
        checks.insert(
            "comparator-admitted-proof".to_owned(),
            serde_json::to_value(admitted_comp).expect("serialize admitted comparator"),
        );

        for tool in self.provision.standalone.keys() {
            completed += 1;
            let label = format!("{tool}-admitted-proof");
            progress(
                3,
                7,
                "Sandbox and checker controls",
                &format!("{completed}/{total_controls} ({label})"),
            );
            let v = self.standalone_check(
                tool,
                &admitted_dir,
                std::slice::from_ref(positive_target),
                Some("admitted-proof"),
                Phase::Controls,
            )?;
            checks.insert(
                label,
                serde_json::to_value(v).expect("serialize admitted standalone"),
            );
        }

        // 13..17: Five external kernel process-failure slot controls
        let controls_toolchain = self.scratch_dir.join("fixture-toolchain");
        copy_tree_hardlink_or_copy(&self.provision.lean_prefix, &controls_toolchain)?;

        for &(kernel, bin_name) in KERNELS {
            if kernel == "Lean default" {
                continue;
            }
            completed += 1;
            let label = format!("comparator-process-failure-{bin_name}");
            progress(
                3,
                7,
                "Sandbox and checker controls",
                &format!("{completed}/{total_controls} ({label})"),
            );
            let target_bin = controls_toolchain.join("bin").join(bin_name);
            if !target_bin.is_file() {
                return Err(AppError::new(
                    ErrorKind::ControlFailed,
                    Phase::Controls,
                    format!("Missing checker slot {}", target_bin.display()),
                ));
            }
            let saved_bin = controls_toolchain
                .join("bin")
                .join(format!("{bin_name}.real"));
            fs::rename(&target_bin, &saved_bin).map_err(|e| {
                AppError::io(
                    Phase::Controls,
                    format!("move fixture slot {}", target_bin.display()),
                    e,
                )
            })?;
            let mut guard = RestoreBinaryGuard {
                saved: saved_bin,
                target: target_bin.clone(),
                restored: false,
            };
            let stub = format!(
                "#!/bin/sh\nprintf '%s\\n' 'ZYGMUND-CHECKER-CONTROL {kernel}' >&2\nexit {FIXTURE_EXIT}\n"
            );
            fs::write(&target_bin, stub.as_bytes()).map_err(|e| {
                AppError::io(
                    Phase::Controls,
                    format!("write fixture stub {}", target_bin.display()),
                    e,
                )
            })?;
            fs::set_permissions(&target_bin, fs::Permissions::from_mode(0o755)).map_err(|e| {
                AppError::io(
                    Phase::Controls,
                    format!("chmod fixture stub {}", target_bin.display()),
                    e,
                )
            })?;

            let check_res = self.check_comparator(
                &positive_pair,
                &positive_cfg,
                Some(&controls_toolchain),
                &label,
                Some(kernel),
                None,
                Phase::Controls,
            );
            guard.restore_now()?;
            let v = check_res?;
            checks.insert(
                label,
                serde_json::to_value(v).expect("serialize slot control"),
            );
        }

        // Verify neither the real toolchain nor the restored fixture toolchain copy was altered.
        for (name, expected_sha) in &self.toolchain_hashes {
            let real_sha = sha256_file(&self.provision.lean_prefix.join("bin").join(name))?;
            let copy_sha = sha256_file(&controls_toolchain.join("bin").join(name))?;
            if &real_sha != expected_sha || &copy_sha != expected_sha {
                return Err(AppError::new(
                    ErrorKind::ControlFailed,
                    Phase::Controls,
                    format!("Checker process control changed trusted executable {name}"),
                ));
            }
        }

        save_json_atomic(
            &self.run_dir.join("controls.json"),
            &Value::Object(checks),
            Phase::Controls,
        )?;
        Ok(())
    }

    fn build_edition(
        &self,
        edition: &str,
        phase: Phase,
        library: Option<&Path>,
    ) -> AppResult<PathBuf> {
        let source_dir = self.bundle_dir.join(edition);
        let files = collect_lean_sources(&source_dir)?;
        let expected_map = match edition {
            "spec" => &self.bundle.snapshot.specification_sources,
            "src" => &self.bundle.snapshot.sources,
            "examples" => &self.bundle.snapshot.example_sources,
            _ => unreachable!("known edition"),
        };
        if files.len() != expected_map.len() || !files.keys().all(|k| expected_map.contains_key(k))
        {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                phase,
                format!("Wrong source module inventory for {edition}"),
            ));
        }

        let mut project_modules: BTreeSet<String> =
            self.bundle.snapshot.sources.keys().cloned().collect();
        project_modules.extend(self.bundle.snapshot.example_sources.keys().cloned());
        let built_modules: BTreeSet<String> = if edition == "examples" {
            self.bundle.snapshot.sources.keys().cloned().collect()
        } else {
            BTreeSet::new()
        };

        let graph = dependency_graph(&files, &project_modules, &built_modules)
            .map_err(|e| e.with_phase(phase))?;
        let strict_modules: BTreeSet<&str> = self
            .bundle
            .snapshot
            .warnings_as_errors
            .iter()
            .map(String::as_str)
            .collect();

        let objects_dir = self.scratch_dir.join(format!("{edition}-objects"));
        create_dir_private(&objects_dir, phase)?;
        for module in files.keys() {
            let target = objects_dir.join(module_path(module, ".lean")?);
            if let Some(parent) = target.parent() {
                fs::create_dir_all(parent)
                    .map_err(|e| AppError::io(phase, format!("mkdir {}", parent.display()), e))?;
            }
        }

        let admit_re = Regex::new(r"(?i)warning:.*\b(sorry|admit)\b").expect("valid admit regex");
        let (phase_idx, phase_title) = match edition {
            "spec" => (4, "Specification build"),
            "src" => (5, "Production proof build"),
            "examples" => (5, "Optional example build"),
            _ => unreachable!("known edition"),
        };
        let mut completed = BTreeMap::new();
        let build_result = schedule_module_builds(
            &graph,
            &mut completed,
            phase,
            self.opts.jobs,
            &self.runner,
            |module| {
                self.compile_single_module(
                    edition,
                    phase,
                    module,
                    &files[module],
                    &source_dir,
                    &objects_dir,
                    library,
                    edition != "src" || strict_modules.contains(module),
                    &admit_re,
                )
            },
            |count| {
                if count == files.len() || count == 1 || count.is_multiple_of(25) {
                    progress(
                        phase_idx,
                        7,
                        phase_title,
                        &format!("{count}/{} modules", files.len()),
                    );
                }
            },
        );
        let record_result = save_json_atomic(
            &self.run_dir.join(format!("{edition}-build.json")),
            &completed,
            phase,
        );
        if let Err(mut err) = build_result {
            if let Err(record_error) = record_result {
                err.message.push_str(&format!(
                    ". Recording the partial build also failed: {record_error}"
                ));
            }
            return Err(err);
        }
        record_result?;
        Ok(objects_dir)
    }

    #[allow(clippy::too_many_arguments)]
    fn compile_single_module(
        &self,
        edition: &str,
        phase: Phase,
        module: &str,
        source_file: &Path,
        source_dir: &Path,
        objects_dir: &Path,
        library: Option<&Path>,
        strict: bool,
        admit_re: &Regex,
    ) -> AppResult<ModuleBuildRecord> {
        let relative = crate::util::path_to_posix(&module_path(module, ".lean")?)?;
        let outfile = crate::util::path_to_posix(&module_path(module, ".olean")?)?;
        let mount = SandboxMount {
            source: Some(source_dir.to_path_buf()),
            objects: Some(objects_dir.to_path_buf()),
            objects_writable: true,
            library: library.map(Path::to_path_buf),
            ..Default::default()
        };
        let inner = vec![
            "/lean/bin/lean".to_owned(),
            "-DautoImplicit=false".to_owned(),
            format!("-DwarningAsError={}", if strict { "true" } else { "false" }),
            "--root=/src".to_owned(),
            "-o".to_owned(),
            format!("/objects/{outfile}"),
            format!("/src/{relative}"),
        ];
        let argv = self.sandbox.build_argv(&inner, &mount);
        let outcome = self.runner.execute(
            phase,
            &format!("build-{edition}-{module}"),
            &argv,
            None,
            None,
            None,
            0,
        )?;
        if admit_re.is_match(&outcome.log_text) {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                phase,
                format!("Admission (sorry/admit) warning in source {module}"),
            )
            .with_log(&outcome.log_path));
        }

        let stem = objects_dir.join(module_path(module, "")?);
        let mut sidecars = BTreeMap::new();
        for suffix in SIDECARS {
            let mut os = OsString::from(stem.as_os_str());
            os.push(suffix);
            let p = PathBuf::from(os);
            if !p.is_file() {
                return Err(AppError::new(
                    ErrorKind::VerificationFailed,
                    phase,
                    format!("Missing native module sidecar {suffix} for {module}"),
                )
                .with_log(&outcome.log_path));
            }
            sidecars.insert((*suffix).to_owned(), sha256_file(&p)?);
        }

        let source_sha = sha256_file(source_file)?;
        let expected_key = format!("{edition}/{relative}");
        if self.bundle.hashes.get(&expected_key).map(String::as_str) != Some(source_sha.as_str()) {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                phase,
                format!("Source changed during build: {module}"),
            ));
        }

        let warnings: Vec<String> = outcome
            .log_text
            .lines()
            .filter(|l| l.contains("warning:"))
            .map(ToOwned::to_owned)
            .collect();

        Ok(ModuleBuildRecord {
            source_sha256: source_sha,
            sidecar_sha256: sidecars,
            warnings,
        })
    }

    fn recompute_spec_fingerprints(&self, spec_objects: &Path) -> AppResult<()> {
        let case_dir = self.scratch_dir.join("inspection");
        create_dir_private(&case_dir, Phase::Specification)?;
        let inspect_dst = case_dir.join("Inspect.lean");
        fs::copy(self.bundle_dir.join("case/Inspect.lean"), &inspect_dst)
            .map_err(|e| AppError::io(Phase::Specification, "copy Inspect.lean", e))?;
        if sha256_file(&inspect_dst)? != self.bundle.hashes["case/Inspect.lean"] {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::Specification,
                "Inspect source drift",
            ));
        }

        let mount = SandboxMount {
            objects: Some(spec_objects.to_path_buf()),
            objects_writable: true,
            case: Some(case_dir),
            cwd: "/objects".to_owned(),
            ..Default::default()
        };
        let argv = self.sandbox.build_argv(
            &[
                "/lean/bin/lean".to_owned(),
                "-DautoImplicit=false".to_owned(),
                "-DwarningAsError=true".to_owned(),
                "/case/Inspect.lean".to_owned(),
            ],
            &mount,
        );
        self.runner.execute(
            Phase::Specification,
            "specification-inspection",
            &argv,
            None,
            None,
            None,
            0,
        )?;

        let index_src = spec_objects.join("environment.json");
        let raw_val = crate::util::read_json_file_strict(&index_src)
            .map_err(|e| e.with_phase(Phase::Specification))?;
        let actual = normalize_spec_rows(raw_val)?;
        assert_map_equal(
            &actual,
            &self.bundle.identities,
            "Fresh specification fingerprint differences",
            Phase::Specification,
        )?;

        fs::rename(&index_src, self.run_dir.join("environment.json"))
            .map_err(|e| AppError::io(Phase::Specification, "move environment.json", e))?;
        save_json_atomic(
            &self.run_dir.join("spec-fingerprint-readback.json"),
            &actual,
            Phase::Specification,
        )?;
        Ok(())
    }

    fn compile_public_interface(&self, prod_objects: &Path) -> AppResult<()> {
        let dir = self.scratch_dir.join("public-interface");
        create_dir_private(&dir, Phase::PublicInterface)?;
        let src = self.bundle_dir.join("case/PublicInterface.lean");
        let dst = dir.join("PublicInterface.lean");
        fs::copy(&src, &dst)
            .map_err(|e| AppError::io(Phase::PublicInterface, "copy PublicInterface.lean", e))?;
        if sha256_file(&dst)? != self.bundle.hashes["case/PublicInterface.lean"] {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::PublicInterface,
                "PublicInterface source drift",
            ));
        }

        let mount = SandboxMount {
            objects: Some(prod_objects.to_path_buf()),
            objects_writable: false,
            case: Some(dir),
            ..Default::default()
        };
        let argv = self.sandbox.build_argv(
            &[
                "/lean/bin/lean".to_owned(),
                "-DwarningAsError=true".to_owned(),
                "-DautoImplicit=false".to_owned(),
                "--root=/case".to_owned(),
                "/case/PublicInterface.lean".to_owned(),
            ],
            &mount,
        );
        self.runner.execute(
            Phase::PublicInterface,
            "public-interface",
            &argv,
            None,
            None,
            None,
            0,
        )?;
        Ok(())
    }

    fn compile_case(&self, role: &str, objects: &Path, phase: Phase) -> AppResult<()> {
        let case_dir = self.scratch_dir.join(role.to_lowercase());
        create_dir_private(&case_dir, phase)?;
        let src = self.bundle_dir.join(format!("case/{role}.lean"));
        let dst = case_dir.join(format!("{role}.lean"));
        fs::copy(&src, &dst).map_err(|e| AppError::io(phase, format!("copy {role}.lean"), e))?;
        if sha256_file(&dst)? != self.bundle.hashes[&format!("case/{role}.lean")] {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                phase,
                format!("{role} source drift"),
            ));
        }

        let mount = SandboxMount {
            objects: Some(objects.to_path_buf()),
            objects_writable: true,
            case: Some(case_dir),
            ..Default::default()
        };
        let argv = self.sandbox.build_argv(
            &[
                "/lean/bin/lean".to_owned(),
                "-DautoImplicit=false".to_owned(),
                format!(
                    "-DwarningAsError={}",
                    if role == "Solution" { "true" } else { "false" }
                ),
                "--root=/case".to_owned(),
                "-o".to_owned(),
                format!("/objects/{role}.olean"),
                format!("/case/{role}.lean"),
            ],
            &mount,
        );
        let outcome = self.runner.execute(
            phase,
            &format!("compile-{role}"),
            &argv,
            None,
            None,
            None,
            0,
        )?;

        if role == "Challenge" {
            let source = fs::read_to_string(&src)
                .map_err(|e| AppError::io(phase, "read frozen Challenge", e))?;
            let locations = crate::challenge::check_obligations(
                &source,
                &self.bundle.targets,
                &outcome.log_text,
            )
            .map_err(|e| e.with_log(&outcome.log_path))?;
            save_json_atomic(
                &self.run_dir.join("challenge-obligations.json"),
                &locations,
                phase,
            )?;
        } else {
            let rows = parse_axioms(&outcome.log_text)
                .map_err(|e| e.with_phase(phase).with_log(&outcome.log_path))?;
            let expected: BTreeMap<String, Vec<String>> = self
                .bundle
                .axioms
                .iter()
                .map(|(k, v)| {
                    let mut s = v.clone();
                    s.sort();
                    (k.clone(), s)
                })
                .collect();
            assert_map_equal(&rows, &expected, "Fresh proof axiom readback", phase)
                .map_err(|e| e.with_log(&outcome.log_path))?;
            let allowed: BTreeSet<&str> = AXIOMS.iter().copied().collect();
            for (target, axioms) in &rows {
                for ax in axioms {
                    if !allowed.contains(ax.as_str()) {
                        return Err(AppError::new(
                            ErrorKind::VerificationFailed,
                            phase,
                            format!("Disallowed axiom {ax:?} in {target}"),
                        )
                        .with_log(&outcome.log_path));
                    }
                }
            }
            save_json_atomic(&self.run_dir.join("solution-axioms.json"), &rows, phase)?;
        }
        Ok(())
    }

    fn export_case(
        &self,
        role: &str,
        objects: &Path,
        exports_dir: &Path,
    ) -> AppResult<ExportRecord> {
        let mut roots =
            Vec::with_capacity(self.bundle.targets.len() + self.bundle.builtin_roots.len());
        roots.extend(self.bundle.targets.iter().cloned());
        roots.extend(self.bundle.builtin_roots.iter().cloned());

        let root_set: BTreeSet<&str> = roots.iter().map(String::as_str).collect();
        if root_set.len() != roots.len() || !AXIOMS.iter().all(|a| root_set.contains(a)) {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::Export,
                "Invalid frozen export roots (duplicate or missing required axiom root)",
            ));
        }

        let output_path = exports_dir.join(format!("{role}.ndjson"));
        let mut inner = vec![
            "/lean/bin/leanexport".to_owned(),
            role.to_owned(),
            "--".to_owned(),
        ];
        inner.extend(roots.iter().cloned());

        let mount = SandboxMount {
            objects: Some(objects.to_path_buf()),
            objects_writable: false,
            ..Default::default()
        };
        let argv = self.sandbox.build_argv(&inner, &mount);
        let outcome = self.runner.execute(
            Phase::Export,
            &format!("export-{role}"),
            &argv,
            None,
            None,
            Some(&output_path),
            0,
        )?;

        let meta = fs::metadata(&output_path).map_err(|e| {
            AppError::io(Phase::Export, format!("stat {}", output_path.display()), e)
        })?;
        if meta.len() == 0 {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::Export,
                format!("Empty {role} export"),
            )
            .with_log(&outcome.log_path));
        }

        let file = File::open(&output_path).map_err(|e| {
            AppError::io(Phase::Export, format!("open {}", output_path.display()), e)
        })?;
        let mut first_line = String::new();
        BufReader::new(file)
            .read_line(&mut first_line)
            .map_err(|e| {
                AppError::io(
                    Phase::Export,
                    format!("read header {}", output_path.display()),
                    e,
                )
            })?;
        let header = parse_json_strict(first_line.trim(), &format!("{role}.ndjson header"))
            .map_err(|e| e.with_phase(Phase::Export).with_log(&outcome.log_path))?;
        let lean_meta = header
            .get("meta")
            .and_then(|m| m.get("lean"))
            .ok_or_else(|| {
                AppError::new(
                    ErrorKind::VerificationFailed,
                    Phase::Export,
                    format!("Missing meta.lean header in {role} export"),
                )
                .with_log(&outcome.log_path)
            })?;
        let githash = lean_meta
            .get("githash")
            .and_then(Value::as_str)
            .unwrap_or("");
        let version = lean_meta
            .get("version")
            .and_then(Value::as_str)
            .unwrap_or("");
        if githash != self.bundle.pins.lean_revision || version != self.expected_lean_version {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                Phase::Export,
                format!(
                    "Wrong exporter metadata for {role}: version={version:?} githash={githash:?}"
                ),
            )
            .with_log(&outcome.log_path));
        }

        fs::set_permissions(&output_path, fs::Permissions::from_mode(0o444)).map_err(|e| {
            AppError::io(
                Phase::Export,
                format!("chmod 0444 {}", output_path.display()),
                e,
            )
        })?;

        Ok(ExportRecord {
            sha256: sha256_file(&output_path)?,
            bytes: meta.len(),
            roots,
        })
    }

    fn replay(&self, prod_objects: &Path, roots: &[String]) -> AppResult<()> {
        let mut receipts = BTreeMap::new();
        let replaying_re = Regex::new(r"(?m)^replaying (\S+)").expect("valid replay regex");
        let total = roots.len();

        for (idx, root) in roots.iter().enumerate() {
            if is_interrupted() {
                return Err(AppError::new(
                    ErrorKind::Interrupted,
                    Phase::OrdinaryReplay,
                    format!("Interrupted before ordinary replay of {root}"),
                ));
            }
            let main_olean = prod_objects.join(module_path(root, ".olean")?);
            if !main_olean.is_file() {
                return Err(AppError::new(
                    ErrorKind::VerificationFailed,
                    Phase::OrdinaryReplay,
                    format!("Replay target is absent: {root}"),
                ));
            }
            let stem_dir = main_olean.with_extension("");
            let mount = if stem_dir.is_dir() {
                let view = self.scratch_dir.join(format!("replay-{root}"));
                make_replay_view(prod_objects, &view, root, Path::new("/original"))?;
                SandboxMount {
                    objects: Some(view),
                    objects_writable: false,
                    extra: vec![(prod_objects.to_path_buf(), "/original".to_owned(), false)],
                    ..Default::default()
                }
            } else {
                SandboxMount {
                    objects: Some(prod_objects.to_path_buf()),
                    objects_writable: false,
                    ..Default::default()
                }
            };
            let argv = self.sandbox.build_argv(
                &[
                    "/lean/bin/leanchecker".to_owned(),
                    "--verbose".to_owned(),
                    root.clone(),
                ],
                &mount,
            );
            let outcome = self.runner.execute(
                Phase::OrdinaryReplay,
                &format!("replay-{root}"),
                &argv,
                None,
                None,
                None,
                0,
            )?;
            let names: Vec<String> = replaying_re
                .captures_iter(&outcome.log_text)
                .map(|c| c[1].to_owned())
                .collect();
            if names != vec![root.clone()] {
                return Err(AppError::new(
                    ErrorKind::VerificationFailed,
                    Phase::OrdinaryReplay,
                    format!("Exact replay selection failed for {root}: {names:?}"),
                )
                .with_log(&outcome.log_path));
            }
            receipts.insert(
                root.clone(),
                ReplayRecord {
                    replayed: names,
                    object_sha256: sha256_file(&main_olean)?,
                },
            );
            if idx + 1 == total || (idx + 1) % 20 == 0 {
                progress(
                    6,
                    7,
                    "Ordinary kernel replay",
                    &format!("{}/{total} roots", idx + 1),
                );
            }
        }
        save_json_atomic(
            &self.run_dir.join("ordinary-replay.json"),
            &receipts,
            Phase::OrdinaryReplay,
        )?;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn check_comparator(
        &self,
        pair_dir: &Path,
        cfg: &Path,
        tools_override: Option<&Path>,
        label: &str,
        expected_slot_failure: Option<&str>,
        expected_rejection: Option<&str>,
        phase: Phase,
    ) -> AppResult<ComparatorVerdict> {
        let tools = tools_override.unwrap_or(&self.provision.lean_prefix);
        let challenge_path = pair_dir.join("Challenge.ndjson");
        let solution_path = pair_dir.join("Solution.ndjson");
        let orig_c = sha256_file(&challenge_path)?;
        let orig_s = sha256_file(&solution_path)?;

        let mut env = self.runner.default_env.clone();
        env.insert("LEAN_SYSROOT".to_owned(), tools.display().to_string());
        env.insert(
            "PATH".to_owned(),
            format!("{}:/usr/bin:/bin", tools.join("bin").display()),
        );

        let expected_exit = if expected_slot_failure.is_some() || expected_rejection.is_some() {
            1
        } else {
            0
        };
        let argv = vec![
            tools.join("bin/lake").display().to_string(),
            "comparator".to_owned(),
            "--paranoid".to_owned(),
            "--config".to_owned(),
            cfg.display().to_string(),
            "--challenge-from-export".to_owned(),
            challenge_path.display().to_string(),
            "--solution-from-export".to_owned(),
            solution_path.display().to_string(),
        ];

        let err_kind = if phase == Phase::Controls {
            ErrorKind::ControlFailed
        } else {
            ErrorKind::VerificationFailed
        };

        let outcome = self
            .runner
            .execute(phase, label, &argv, None, Some(&env), None, expected_exit)
            .map_err(|mut e| {
                if phase == Phase::Controls && e.kind == ErrorKind::VerificationFailed {
                    e.kind = ErrorKind::ControlFailed;
                }
                e
            })?;

        if orig_c != sha256_file(&challenge_path)? || orig_s != sha256_file(&solution_path)? {
            return Err(AppError::new(
                err_kind,
                phase,
                format!("Comparator input changed during {label}"),
            )
            .with_log(&outcome.log_path));
        }

        let log = &outcome.log_text;
        let mut passed = BTreeMap::new();
        for &(kernel, _) in KERNELS {
            passed.insert(
                kernel.to_owned(),
                log.contains(&format!("{kernel} kernel accepts the solution")),
            );
        }

        if let Some(rej) = expected_rejection {
            let has_line = log.lines().any(|line| line == rej);
            if !has_line || log.contains("Your solution is okay!") {
                return Err(AppError::new(
                    err_kind,
                    phase,
                    format!("{label}: expected rejection line {rej:?} without acceptance"),
                )
                .with_log(&outcome.log_path));
            }
        } else if let Some(failed_kernel) = expected_slot_failure {
            let marker = format!("ZYGMUND-CHECKER-CONTROL {failed_kernel}");
            let exit_msg = format!("{failed_kernel} exited with {FIXTURE_EXIT}");
            if !log.contains(&marker) || !log.contains(&exit_msg) {
                return Err(AppError::new(
                    err_kind,
                    phase,
                    format!("{label}: checker probe for {failed_kernel} did not execute with exit {FIXTURE_EXIT}"),
                )
                .with_log(&outcome.log_path));
            }
            let isolated =
                !passed[failed_kernel] && passed.iter().all(|(k, ok)| k == failed_kernel || *ok);
            if !isolated {
                return Err(AppError::new(
                    err_kind,
                    phase,
                    format!(
                        "{label}: checker failure was not isolated to selected slot {failed_kernel}"
                    ),
                )
                .with_log(&outcome.log_path));
            }
        } else if !passed.values().all(|&ok| ok) || !log.contains("Your solution is okay!") {
            return Err(AppError::new(
                err_kind,
                phase,
                format!("{label}: missing paranoid kernel acceptance across all six kernels"),
            )
            .with_log(&outcome.log_path));
        }

        Ok(ComparatorVerdict {
            kernels: passed,
            challenge_sha256: orig_c,
            solution_sha256: orig_s,
            rejection: expected_rejection.map(ToOwned::to_owned),
        })
    }

    fn standalone_check(
        &self,
        name: &str,
        pair_dir: &Path,
        target_names: &[String],
        fixture: Option<&str>,
        phase: Phase,
    ) -> AppResult<StandaloneVerdict> {
        let key = match fixture {
            None => name.to_owned(),
            Some(f) => format!("{name}-{f}"),
        };
        let want = match fixture {
            None => 0,
            Some("admitted-proof") => 2,
            Some(f) => self.bundle.controls[f].exit,
        };
        let err_kind = if phase == Phase::Controls {
            ErrorKind::ControlFailed
        } else {
            ErrorKind::VerificationFailed
        };

        let challenge_path = pair_dir.join("Challenge.ndjson");
        let solution_path = pair_dir.join("Solution.ndjson");
        let before_c = sha256_file(&challenge_path)?;
        let before_s = sha256_file(&solution_path)?;

        let exe = &self.provision.standalone[name];
        if sha256_file(exe)? != self.standalone_hashes[name] {
            return Err(AppError::new(
                err_kind,
                phase,
                format!("Changed standalone binary {name}"),
            ));
        }

        let mount = SandboxMount {
            pairs: Some(pair_dir.to_path_buf()),
            extra: vec![(exe.clone(), "/checker".to_owned(), false)],
            ..Default::default()
        };
        let inner = vec![
            "/checker".to_owned(),
            "--verified".to_owned(),
            format!("--jobs={}", self.opts.jobs),
            "--compare".to_owned(),
            "/exports/Challenge.ndjson".to_owned(),
            "/exports/Solution.ndjson".to_owned(),
        ];
        let argv = self.sandbox.build_argv(&inner, &mount);
        let outcome = self
            .runner
            .execute(phase, &key, &argv, None, None, None, want)
            .map_err(|mut e| {
                if phase == Phase::Controls && e.kind == ErrorKind::VerificationFailed {
                    e.kind = ErrorKind::ControlFailed;
                }
                e
            })?;

        if before_c != sha256_file(&challenge_path)? || before_s != sha256_file(&solution_path)? {
            return Err(AppError::new(
                err_kind,
                phase,
                format!("Standalone input changed during {key}"),
            )
            .with_log(&outcome.log_path));
        }

        let log = &outcome.log_text;
        if !log.contains("(--verified)") {
            return Err(AppError::new(
                err_kind,
                phase,
                format!("{key} failed to report verified mode (--verified)"),
            )
            .with_log(&outcome.log_path));
        }

        let justified_re = Regex::new(&format!(
            r"(?m)^{}: (?:theorem|axiom) (.*?) justified by the solution$",
            regex::escape(name)
        ))
        .expect("valid justified regex");
        let mut justified: Vec<String> = justified_re
            .captures_iter(log)
            .map(|c| c[1].to_owned())
            .collect();
        justified.sort();

        match fixture {
            Some("admitted-proof") => {
                let target = &target_names[0];
                if !log.contains(&format!("use of the sorryAx axiom in value of {target} "))
                    || !justified.is_empty()
                {
                    return Err(AppError::new(
                        err_kind,
                        phase,
                        format!("{key} must decline the admitted solution specifically for sorryAx with no justified theorems"),
                    )
                    .with_log(&outcome.log_path));
                }
            }
            Some("statement-mismatch") => {
                let target = &target_names[0];
                if !log.contains(&format!("the solution's {target} has another type")) {
                    return Err(AppError::new(
                        err_kind,
                        phase,
                        format!("Wrong rejection reason in {key} (expected statement mismatch for {target})"),
                    )
                    .with_log(&outcome.log_path));
                }
            }
            Some("definition-mismatch") => {
                let target = &target_names[0];
                if !log.contains(&format!("axiom {target} is not justified"))
                    || !log.contains("type reads compareFixtureValue")
                {
                    return Err(AppError::new(
                        err_kind,
                        phase,
                        format!("Wrong rejection reason in {key} (expected definition mismatch for {target})"),
                    )
                    .with_log(&outcome.log_path));
                }
            }
            Some(other) => {
                if other != "positive" {
                    return Err(AppError::new(
                        err_kind,
                        phase,
                        format!("Unknown control fixture {other}"),
                    ));
                }
                let mut expected_sorted = target_names.to_vec();
                expected_sorted.sort();
                if justified != expected_sorted {
                    return Err(AppError::new(
                        err_kind,
                        phase,
                        format!("{key}: unexpected theorem justification list: {justified:?}"),
                    )
                    .with_log(&outcome.log_path));
                }
            }
            None => {
                // Exact target-name multiset equality (sorted vectors must match element-by-element).
                let mut expected_sorted = target_names.to_vec();
                expected_sorted.sort();
                if justified != expected_sorted {
                    return Err(AppError::new(
                        err_kind,
                        phase,
                        format!(
                            "{key}: unexpected theorem justification multiset (got {} justified, expected {})",
                            justified.len(),
                            expected_sorted.len()
                        ),
                    )
                    .with_log(&outcome.log_path));
                }
            }
        }

        Ok(StandaloneVerdict {
            exit: want,
            justified,
            challenge_sha256: before_c,
            solution_sha256: before_s,
        })
    }
}

/// Helper for tests: read and strictly parse a written JSON receipt.
#[doc(hidden)]
pub fn read_receipt_for_test(path: &Path) -> AppResult<Value> {
    read_json_typed_file(path)
}

#[cfg(test)]
mod runtime_tests {
    use super::*;
    use std::sync::mpsc;
    use std::time::Instant;

    #[test]
    fn worker_panic_cancels_sibling_and_records_failure() {
        let phase = Phase::ProductionBuild;
        let run_dir = std::env::temp_dir().join(crate::util::unique_run_id("worker-panic"));
        create_dir_private(&run_dir, phase).expect("create fixture run directory");
        let dir = run_dir.clone();
        let (result_tx, result_rx) = mpsc::channel();
        let test_run = thread::spawn(move || {
            let runner = CommandRunner::new(
                dir.clone(),
                dir.clone(),
                dir.join("commands.jsonl"),
                BTreeMap::new(),
                30,
                false,
            );
            let graph = BTreeMap::from([
                ("Panic".to_owned(), BTreeSet::new()),
                ("Sibling".to_owned(), BTreeSet::new()),
            ]);
            let err = schedule_module_builds(
                &graph,
                &mut BTreeMap::new(),
                phase,
                2,
                &runner,
                |module| {
                    if module == "Panic" {
                        let deadline = Instant::now() + Duration::from_secs(2);
                        while Instant::now() < deadline {
                            if fs::read_to_string(dir.join("sibling.log"))
                                .is_ok_and(|log| log.contains("sibling started"))
                            {
                                panic!("controlled module build panic");
                            }
                            thread::sleep(Duration::from_millis(5));
                        }
                        return Err(AppError::new(
                            ErrorKind::VerificationFailed,
                            phase,
                            "sibling did not start",
                        ));
                    }
                    runner.execute(
                        phase,
                        "sibling",
                        &[
                            "/bin/sh".to_owned(),
                            "-c".to_owned(),
                            "printf 'sibling started\\n'; exec /bin/sleep 30".to_owned(),
                        ],
                        None,
                        None,
                        None,
                        0,
                    )?;
                    unreachable!("sibling is cancelled before its command completes");
                },
                |_| {},
            )
            .expect_err("worker panic must fail verification");
            let mut runtime = RuntimeContext::production();
            runtime.is_production = false;
            write_verification_failure(
                &dir,
                "test edition",
                crate::reference::AnchorSource::None,
                &runtime,
                &err,
            )
            .expect("write failure receipt");
            result_tx.send(()).expect("report completion");
        });
        result_rx
            .recv_timeout(Duration::from_secs(4))
            .expect("panic should stop the scheduler promptly");
        test_run.join().expect("join scheduler fixture");
        let receipt =
            read_receipt_for_test(&run_dir.join("FAILURE.json")).expect("read failure receipt");
        assert_eq!(receipt["error_kind"], "verification_failed");
        assert_eq!(receipt["phase"], "production-build");
        assert!(
            receipt["error"]
                .as_str()
                .is_some_and(|msg| msg.contains("worker for Panic panicked"))
        );
        let journal = fs::read_to_string(run_dir.join("commands.jsonl")).expect("read journal");
        assert!(journal.contains("\"exit\":\"cancelled\""));
        assert!(!run_dir.join("FIXTURE-PASS.json").exists());
        assert!(!run_dir.join("PASS.json").exists());
    }

    #[test]
    fn native_receipts_require_a_readable_executable() {
        let path = std::env::temp_dir().join(crate::util::unique_run_id("missing-verifier"));
        let err = native_verifier_identity(&path, Phase::Finalization)
            .expect_err("unreadable executable cannot supply a release identity");
        assert_eq!(err.phase, Phase::Finalization);
        assert!(
            err.message
                .contains("identify the running verifier executable")
        );
    }
}
