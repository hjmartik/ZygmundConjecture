use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::bundle::{BundleData, upstream_imports, validate_lean_name};
use crate::error::{AppError, AppResult, ErrorKind, Phase};
use crate::runtime::{
    CommandOutcome, CommandRunner, RuntimeContext, assert_clean_git_checkout, run_scrubbed_capture,
};
use crate::sandbox::{SandboxBuilder, SandboxMount};
use crate::util::{
    create_dir_private, current_verifier_info, expected_lean_version_from_toolchain,
    is_executable_file, is_hex64, is_regular_file_nofollow, is_same_or_within, parse_json_strict,
    platform_uname, read_json_typed_file, relative_path_between, save_json_atomic, sha256_file,
    unique_run_id, utc_now, validate_relative_path, write_text_atomic,
};

pub const REQUIRED_TOOLCHAIN_BINS: &[&str] = &[
    "con-leche",
    "con-ron",
    "lake",
    "lean",
    "lean4lean",
    "leanchecker",
    "leanchecker-paranoid",
    "leanexport",
    "nanoda_bin",
];

const PREREQ_INSTALL_HINT: &str = "Install missing Linux prerequisites, for example on Ubuntu/Debian:\n    sudo apt-get update && sudo apt-get install -y bubblewrap git elan build-essential curl ca-certificates zstd gzip pkg-config\n  and install Rustup with a toolchain (e.g. `rustup toolchain install stable`).";
const PROVISION_SCHEMA_VERSION: u32 = 2;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProvisionCheckerRecord {
    pub url: String,
    pub revision: String,
    pub source: String,
    pub executable: String,
    pub sha256: String,
    pub lock_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rustc: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cargo: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rust_toolchain: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lean: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProvisionReceipt {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub schema_version: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub verifier: Option<Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub provisioning_script_sha256: Option<String>,
    pub utc: String,
    pub platform: Value,
    pub lean: String,
    pub lean_prefix: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub toolchain_sha256: Option<BTreeMap<String, String>>,
    pub package_root: String,
    pub package_revisions: BTreeMap<String, String>,
    pub mathlib_manifest_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mathlib_source_build: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub rust_toolchain: Option<String>,
    pub checkers: BTreeMap<String, ProvisionCheckerRecord>,
    pub commands_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub commands_journal_sha256: Option<String>,
    pub bundle_manifest_sha256: String,
}

#[derive(Debug, Clone)]
pub struct ProvisionOptions {
    pub rust_toolchain: String,
    pub build_mathlib: bool,
    pub timeout_secs: u64,
}

pub struct ReuseOptions<'a> {
    pub build_mathlib: Option<bool>,
    pub rust_toolchain: Option<&'a str>,
    pub timeout_secs: u64,
}

#[derive(Debug, Clone)]
pub struct ValidatedProvision {
    pub receipt_path: PathBuf,
    pub receipt_sha256: String,
    pub receipt: ProvisionReceipt,
    pub lean_prefix: PathBuf,
    pub package_root: PathBuf,
    pub standalone: BTreeMap<String, PathBuf>,
    pub bwrap: PathBuf,
    pub reused: bool,
    pub reuse_probe: Option<PathBuf>,
}

#[derive(Debug, Deserialize)]
struct MathlibManifest {
    packages: Vec<MathlibPackageEntry>,
    #[serde(rename = "packagesDir")]
    packages_dir: String,
}

#[derive(Debug, Deserialize)]
struct MathlibPackageEntry {
    name: String,
    rev: String,
}

#[derive(Debug)]
struct HostTools {
    elan: PathBuf,
    rustup: PathBuf,
    bwrap: PathBuf,
    git: PathBuf,
}

struct ProvisionExec<'a> {
    runner: &'a CommandRunner,
    journal_path: &'a Path,
    commands_json_path: &'a Path,
}

fn provision_err(message: impl Into<String>) -> AppError {
    AppError::new(ErrorKind::ProvisionFailed, Phase::Provisioning, message)
}

fn remap_provision_err(mut err: AppError) -> AppError {
    err.phase = Phase::Provisioning;
    if err.kind == ErrorKind::InputInvalid || err.kind == ErrorKind::Io {
        err.kind = ErrorKind::ProvisionFailed;
    }
    err
}

fn sha256_provision_file(path: &Path, label: &str) -> AppResult<String> {
    if !path.is_file() {
        return Err(provision_err(format!(
            "Expected regular file for {label}: {}",
            path.display()
        )));
    }
    sha256_file(path).map_err(remap_provision_err)
}

fn check_lean_version_output(
    output: &str,
    toolchain: &str,
    expected_revision: &str,
) -> AppResult<()> {
    let expected_ver =
        expected_lean_version_from_toolchain(toolchain).map_err(remap_provision_err)?;
    let ver_needle = format!("version {expected_ver}");
    let rev_needle = format!("commit {expected_revision}");
    if !output.contains(&ver_needle) || !output.contains(&rev_needle) {
        return Err(provision_err(format!(
            "Wrong Lean compiler version or revision (expected {ver_needle:?} and {rev_needle:?}): {}",
            output.trim()
        )));
    }
    Ok(())
}

fn check_provision_policy_compatibility(
    receipt: &ProvisionReceipt,
    expected_build_mathlib: Option<bool>,
    expected_rust_toolchain: Option<&str>,
) -> AppResult<()> {
    if let Some(want_source_build) = expected_build_mathlib {
        match receipt.mathlib_source_build {
            Some(actual) if actual != want_source_build => {
                return Err(provision_err(format!(
                    "Incompatible Mathlib provisioning policy: receipt recorded mathlib_source_build={actual}, requested {want_source_build}"
                )));
            }
            None if want_source_build => {
                return Err(provision_err(
                    "Provisioning receipt does not confirm a Mathlib source build (`--build-mathlib` was requested)",
                ));
            }
            _ => {}
        }
    }

    if let Some(want_rust) = expected_rust_toolchain {
        let top_rust = receipt.rust_toolchain.as_deref();
        let con_ron_rust = receipt
            .checkers
            .get("con-ron")
            .and_then(|c| c.rust_toolchain.as_deref());
        if top_rust.is_none() && con_ron_rust.is_none() {
            return Err(provision_err(format!(
                "Provisioning receipt does not record a Rust toolchain (requested {want_rust:?})"
            )));
        }
        if let Some(actual) = top_rust
            && actual != want_rust
        {
            return Err(provision_err(format!(
                "Incompatible Rust toolchain in provisioning receipt: recorded {actual:?}, requested {want_rust:?}"
            )));
        }
        if let Some(actual) = con_ron_rust
            && actual != want_rust
        {
            return Err(provision_err(format!(
                "Incompatible Rust toolchain recorded for standalone con-ron: recorded {actual:?}, requested {want_rust:?}"
            )));
        }
    }

    Ok(())
}

fn locate_host_tools(runtime: &RuntimeContext) -> AppResult<HostTools> {
    let elan = runtime.which("elan");
    let rustup = runtime.which("rustup");
    let bwrap = runtime.which("bwrap");
    let git = runtime.which("git");

    let mut missing = Vec::new();
    if elan.is_none() {
        missing.push("elan");
    }
    if rustup.is_none() {
        missing.push("rustup");
    }
    if bwrap.is_none() {
        missing.push("bwrap");
    }
    if git.is_none() {
        missing.push("git");
    }
    if !missing.is_empty() {
        return Err(AppError::new(
            ErrorKind::MissingPrerequisite,
            Phase::Provisioning,
            format!(
                "Missing required host prerequisite(s): {}",
                missing.join(", ")
            ),
        )
        .with_hint(PREREQ_INSTALL_HINT));
    }

    Ok(HostTools {
        elan: elan.unwrap(),
        rustup: rustup.unwrap(),
        bwrap: bwrap.unwrap(),
        git: git.unwrap(),
    })
}

fn read_command_journal(journal_path: &Path) -> AppResult<Vec<Value>> {
    let mut rows: Vec<Value> = Vec::new();
    let text = fs::read_to_string(journal_path).map_err(|e| {
        AppError::io(
            Phase::Provisioning,
            format!("read {}", journal_path.display()),
            e,
        )
    })?;
    for (idx, line) in text.lines().enumerate() {
        rows.push(
            parse_json_strict(
                line,
                &format!("{} line {}", journal_path.display(), idx + 1),
            )
            .map_err(remap_provision_err)?,
        );
    }
    Ok(rows)
}

fn sync_commands_json(journal_path: &Path, commands_json_path: &Path) -> AppResult<()> {
    let rows = if journal_path.exists() {
        read_command_journal(journal_path)?
    } else {
        Vec::new()
    };
    save_json_atomic(commands_json_path, &rows, Phase::Provisioning)
}

fn require_evidence_hash(path: &Path, expected: &str) -> AppResult<()> {
    if !is_regular_file_nofollow(path) {
        return Err(provision_err(format!(
            "Missing or non-regular provisioning evidence {}",
            path.display()
        )));
    }
    let actual = sha256_provision_file(path, "provisioning evidence")?;
    if actual != expected {
        return Err(provision_err(format!(
            "Provisioning evidence {} SHA-256 mismatch (expected {expected}, found {actual})",
            path.display()
        )));
    }
    Ok(())
}

fn validate_command_evidence(receipt: &ProvisionReceipt, setup: &Path) -> AppResult<()> {
    let commands = setup.join("COMMANDS.json");
    let journal = setup.join("commands.jsonl");
    if !is_hex64(&receipt.commands_sha256) {
        return Err(provision_err("Invalid provisioning commands_sha256 digest"));
    }
    if receipt.schema_version.is_none() {
        // The Python receipt has no JSONL journal. A copied historical receipt may
        // omit the adjacent COMMANDS.json; check its binding whenever it is present.
        if commands.symlink_metadata().is_ok() {
            require_evidence_hash(&commands, &receipt.commands_sha256)?;
        }
        return Ok(());
    }

    let expected_journal = receipt.commands_journal_sha256.as_deref().ok_or_else(|| {
        provision_err("Rust provisioning receipt is missing the commands.jsonl SHA-256")
    })?;
    require_evidence_hash(&journal, expected_journal)?;
    require_evidence_hash(&commands, &receipt.commands_sha256)?;
    let rows = read_command_journal(&journal)?;
    let summary: Vec<Value> = read_json_typed_file(&commands).map_err(remap_provision_err)?;
    if rows.is_empty() || rows != summary {
        return Err(provision_err(
            "Provisioning commands.jsonl and COMMANDS.json differ or are empty",
        ));
    }
    for row in rows {
        let log = row["log"]
            .as_str()
            .ok_or_else(|| provision_err("Missing provisioning journal log path"))?;
        let rel_log = validate_relative_path(log).map_err(remap_provision_err)?;
        if !rel_log.starts_with("logs") {
            return Err(provision_err(format!(
                "Provisioning log path is outside logs/: {log}"
            )));
        }
        let digest = row["log_sha256"].as_str().ok_or_else(|| {
            provision_err(format!("Missing provisioning journal digest for {log}"))
        })?;
        require_evidence_hash(&setup.join(rel_log), digest)?;
    }
    Ok(())
}

impl ProvisionExec<'_> {
    fn run_step(
        &self,
        label: &str,
        argv: &[String],
        cwd: Option<&Path>,
        env_override: Option<&BTreeMap<String, String>>,
    ) -> AppResult<CommandOutcome> {
        let res = self
            .runner
            .execute(Phase::Provisioning, label, argv, cwd, env_override, None, 0);
        let sync_res = sync_commands_json(self.journal_path, self.commands_json_path);
        match res {
            Ok(outcome) => {
                sync_res?;
                Ok(outcome)
            }
            Err(mut err) => {
                if err.kind == ErrorKind::VerificationFailed {
                    err.kind = ErrorKind::ProvisionFailed;
                }
                Err(err)
            }
        }
    }

    fn checkout_pinned_repo(
        &self,
        git_bin: &Path,
        name: &str,
        url: &str,
        revision: &str,
        parent: &Path,
    ) -> AppResult<PathBuf> {
        validate_single_segment_name(name, "repository")?;
        let dest = parent.join(name);
        let git = git_bin.to_string_lossy().into_owned();
        let dest_str = dest.to_string_lossy().into_owned();

        self.run_step(
            &format!("init-{name}"),
            &[git.clone(), "init".to_owned(), dest_str],
            None,
            None,
        )?;
        self.run_step(
            &format!("remote-{name}"),
            &[
                git.clone(),
                "remote".to_owned(),
                "add".to_owned(),
                "origin".to_owned(),
                url.to_owned(),
            ],
            Some(&dest),
            None,
        )?;
        self.run_step(
            &format!("fetch-{name}"),
            &[
                git.clone(),
                "fetch".to_owned(),
                "--depth=1".to_owned(),
                "--no-tags".to_owned(),
                "origin".to_owned(),
                revision.to_owned(),
            ],
            Some(&dest),
            None,
        )?;
        self.run_step(
            &format!("checkout-{name}"),
            &[
                git.clone(),
                "checkout".to_owned(),
                "--detach".to_owned(),
                "FETCH_HEAD".to_owned(),
            ],
            Some(&dest),
            None,
        )?;
        let rev_out = self.run_step(
            &format!("revision-{name}"),
            &[git, "rev-parse".to_owned(), "HEAD".to_owned()],
            Some(&dest),
            None,
        )?;
        let actual_rev = rev_out.log_text.trim();
        if actual_rev != revision {
            return Err(provision_err(format!(
                "Wrong detached checkout for {name}: expected {revision}, got {actual_rev}"
            ))
            .with_log(rev_out.log_path));
        }
        Ok(dest)
    }
}

fn validate_single_segment_name(name: &str, kind: &str) -> AppResult<()> {
    validate_relative_path(name)
        .map_err(|_| provision_err(format!("Unsafe {kind} name: {name:?}")))?;
    if name.contains('/') {
        return Err(provision_err(format!(
            "{kind} name must be a single path segment: {name:?}"
        )));
    }
    Ok(())
}

fn link_mathlib_dependencies(
    packages_dir: &Path,
    all_pins: &BTreeMap<String, String>,
) -> AppResult<String> {
    let mathlib = packages_dir.join("mathlib");
    let mathlib_lock = mathlib.join("lake-manifest.json");
    let mathlib_pins: MathlibManifest =
        read_json_typed_file(&mathlib_lock).map_err(remap_provision_err)?;

    let mut mathlib_deps = BTreeMap::new();
    for entry in &mathlib_pins.packages {
        validate_single_segment_name(&entry.name, "Mathlib dependency")?;
        if mathlib_deps
            .insert(entry.name.clone(), entry.rev.clone())
            .is_some()
        {
            return Err(provision_err(format!(
                "Duplicate package {:?} in Mathlib lake-manifest.json",
                entry.name
            )));
        }
    }

    let expected_deps: BTreeMap<String, String> = all_pins
        .iter()
        .filter(|(k, _)| k.as_str() != "mathlib")
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    if mathlib_deps != expected_deps {
        return Err(provision_err(
            "Mathlib's own manifest and the library's dependency lock differ",
        ));
    }

    let relative_packages = validate_relative_path(&mathlib_pins.packages_dir).map_err(|_| {
        provision_err(format!(
            "Unexpected Mathlib packages directory: {:?}",
            mathlib_pins.packages_dir
        ))
    })?;
    let dependency_links = mathlib.join(&relative_packages);
    if dependency_links.exists() || dependency_links.symlink_metadata().is_ok() {
        return Err(provision_err(format!(
            "Mathlib packages directory already exists: {}",
            dependency_links.display()
        )));
    }
    if let Some(parent) = dependency_links.parent() {
        fs::create_dir_all(parent).map_err(|e| {
            AppError::io(
                Phase::Provisioning,
                format!("create {}", parent.display()),
                e,
            )
        })?;
    }
    fs::create_dir(&dependency_links).map_err(|e| {
        AppError::io(
            Phase::Provisioning,
            format!("create {}", dependency_links.display()),
            e,
        )
    })?;

    for name in mathlib_deps.keys() {
        let target = packages_dir.join(name);
        let rel = relative_path_between(&target, &dependency_links);
        let link_path = dependency_links.join(name);
        symlink(&rel, &link_path).map_err(|e| {
            AppError::io(
                Phase::Provisioning,
                format!(
                    "create dependency symlink {} -> {}",
                    link_path.display(),
                    rel.display()
                ),
                e,
            )
        })?;
    }

    sha256_provision_file(&mathlib_lock, "Mathlib lake-manifest.json")
}

fn find_missing_mathlib_imports(mathlib_dir: &Path, needed: &BTreeSet<String>) -> Vec<String> {
    let olean_root = mathlib_dir.join(".lake/build/lib/lean");
    let mut missing = Vec::new();
    for name in needed {
        if name != "Mathlib" && !name.starts_with("Mathlib.") {
            continue;
        }
        let module_path: PathBuf = name.split('.').collect();
        if !olean_root
            .join(module_path.with_extension("olean"))
            .is_file()
        {
            missing.push(name.clone());
        }
    }
    missing
}

fn find_missing_dependency_imports<'a>(
    packages_dir: &Path,
    package_names: impl Iterator<Item = &'a str>,
    needed: &BTreeSet<String>,
) -> Vec<String> {
    let mut targets = Vec::new();
    for name in package_names.filter(|&name| name != "mathlib") {
        let package = packages_dir.join(name);
        for module in needed {
            let path: PathBuf = module.split('.').collect();
            if package.join(path.with_extension("lean")).is_file()
                && !package
                    .join(".lake/build/lib/lean")
                    .join(path.with_extension("olean"))
                    .is_file()
            {
                targets.push(format!("@{name}/+{module}"));
            }
        }
    }
    targets
}

fn required_upstream_imports(
    bundle_dir: &Path,
    bundle: &BundleData,
) -> AppResult<BTreeSet<String>> {
    let imports = upstream_imports(bundle_dir, &bundle.snapshot)?;
    for module in &imports {
        validate_lean_name(module, "upstream import probe")?;
    }
    Ok(imports)
}

fn toolchain_hashes(lean_prefix: &Path) -> AppResult<BTreeMap<String, String>> {
    REQUIRED_TOOLCHAIN_BINS
        .iter()
        .map(|&name| {
            let path = lean_prefix.join("bin").join(name);
            if !is_executable_file(&path) {
                return Err(provision_err(format!(
                    "Missing or non-executable pinned toolchain binary: {}",
                    path.display()
                )));
            }
            Ok((name.to_owned(), sha256_provision_file(&path, name)?))
        })
        .collect()
}

fn validate_provision_receipt(
    receipt_path: &Path,
    bundle: &BundleData,
    runtime: &RuntimeContext,
    expected_build_mathlib: Option<bool>,
    expected_rust_toolchain: Option<&str>,
    timeout_secs: u64,
) -> AppResult<ValidatedProvision> {
    if !receipt_path.is_file() {
        return Err(provision_err(format!(
            "Provisioning receipt not found or not a regular file: {}",
            receipt_path.display()
        )));
    }
    let canonical_receipt = fs::canonicalize(receipt_path).map_err(|e| {
        AppError::new(
            ErrorKind::ProvisionFailed,
            Phase::Provisioning,
            format!(
                "Resolve provisioning receipt {}: {e}",
                receipt_path.display()
            ),
        )
    })?;

    let receipt: ProvisionReceipt =
        read_json_typed_file(&canonical_receipt).map_err(remap_provision_err)?;
    let receipt_sha256 = sha256_file(&canonical_receipt).map_err(remap_provision_err)?;
    match receipt.schema_version {
        Some(PROVISION_SCHEMA_VERSION) => {}
        None if receipt.verifier.is_none()
            && receipt
                .provisioning_script_sha256
                .as_deref()
                .is_some_and(is_hex64) => {}
        _ => {
            return Err(provision_err(format!(
                "Unsupported provisioning receipt schema in {}. A Rust setup needs current binary and journal identities.",
                canonical_receipt.display()
            )));
        }
    }
    let setup_dir = canonical_receipt
        .parent()
        .expect("regular receipt has a parent");
    validate_command_evidence(&receipt, setup_dir)?;

    if receipt.bundle_manifest_sha256 != bundle.manifest_sha256 {
        return Err(provision_err(format!(
            "The provisioning receipt belongs to another sealed bundle (receipt {}, expected {})",
            receipt.bundle_manifest_sha256, bundle.manifest_sha256
        )));
    }

    let mut expected_packages = BTreeMap::new();
    for pkg in &bundle.lock.packages {
        expected_packages.insert(pkg.name.clone(), pkg.rev.clone());
    }
    if receipt.package_revisions != expected_packages {
        return Err(provision_err(
            "The provisioned package map differs from the frozen lock",
        ));
    }

    check_provision_policy_compatibility(
        &receipt,
        expected_build_mathlib,
        expected_rust_toolchain,
    )?;

    let lean_prefix = fs::canonicalize(Path::new(&receipt.lean_prefix)).map_err(|e| {
        provision_err(format!(
            "Provisioned lean_prefix {} is unavailable: {e}",
            receipt.lean_prefix
        ))
    })?;
    if !lean_prefix.is_dir() {
        return Err(provision_err(format!(
            "Provisioned lean_prefix is not a directory: {}",
            lean_prefix.display()
        )));
    }

    let package_root = fs::canonicalize(Path::new(&receipt.package_root)).map_err(|e| {
        provision_err(format!(
            "Provisioned package_root {} is unavailable: {e}",
            receipt.package_root
        ))
    })?;
    if !package_root.is_dir() {
        return Err(provision_err(format!(
            "Provisioned package_root is not a directory: {}",
            package_root.display()
        )));
    }

    let mathlib_manifest = package_root.join("mathlib").join("lake-manifest.json");
    let actual_mathlib_manifest_sha =
        sha256_provision_file(&mathlib_manifest, "Mathlib lake-manifest.json")?;
    if actual_mathlib_manifest_sha != receipt.mathlib_manifest_sha256 {
        return Err(provision_err(format!(
            "Provisioned Mathlib manifest changed (expected {}, found {actual_mathlib_manifest_sha})",
            receipt.mathlib_manifest_sha256
        )));
    }

    let mathlib_objects = package_root.join("mathlib/.lake/build/lib/lean/Mathlib");
    if !mathlib_objects.is_dir() {
        return Err(provision_err(format!(
            "Missing native Mathlib objects in provisioned package root: {}",
            mathlib_objects.display()
        )));
    }

    let git_bin = runtime.which("git").ok_or_else(|| {
        AppError::new(
            ErrorKind::MissingPrerequisite,
            Phase::Provisioning,
            "Required host tool `git` was not found in PATH",
        )
        .with_hint(PREREQ_INSTALL_HINT)
    })?;
    let bwrap_raw = runtime.which("bwrap").ok_or_else(|| {
        AppError::new(
            ErrorKind::MissingPrerequisite,
            Phase::Provisioning,
            "Required host tool `bwrap` (Bubblewrap) was not found in PATH",
        )
        .with_hint(PREREQ_INSTALL_HINT)
    })?;
    let bwrap = fs::canonicalize(&bwrap_raw).map_err(|e| {
        AppError::new(
            ErrorKind::MissingPrerequisite,
            Phase::Provisioning,
            format!("Resolve Bubblewrap executable {}: {e}", bwrap_raw.display()),
        )
        .with_hint(PREREQ_INSTALL_HINT)
    })?;
    if !is_executable_file(&bwrap) {
        return Err(AppError::new(
            ErrorKind::MissingPrerequisite,
            Phase::Provisioning,
            format!(
                "Bubblewrap path is not an executable file: {}",
                bwrap.display()
            ),
        )
        .with_hint(PREREQ_INSTALL_HINT));
    }

    let path_env = runtime.path_var();
    for pkg in &bundle.lock.packages {
        let pkg_dir = package_root.join(&pkg.name);
        if !pkg_dir.is_dir() {
            return Err(provision_err(format!(
                "Missing provisioned package directory: {}",
                pkg_dir.display()
            )));
        }
        assert_clean_git_checkout(
            Phase::Provisioning,
            &git_bin,
            &pkg_dir,
            &pkg.rev,
            &path_env,
            timeout_secs,
        )?;
    }

    let actual_toolchain = toolchain_hashes(&lean_prefix)?;
    if receipt.schema_version.is_some() {
        let expected_toolchain = receipt.toolchain_sha256.as_ref().ok_or_else(|| {
            provision_err(
                "Rust provisioning receipt is missing its toolchain executable SHA-256 map",
            )
        })?;
        for (name, digest) in &actual_toolchain {
            if expected_toolchain.get(name) != Some(digest) {
                return Err(provision_err(format!(
                    "Pinned toolchain executable {name} has a missing or mismatched SHA-256 in the provisioning receipt"
                )));
            }
        }
        if expected_toolchain.len() != actual_toolchain.len() {
            return Err(provision_err(
                "Unexpected toolchain executable in the provisioning receipt",
            ));
        }
    }

    let lean_bin = lean_prefix.join("bin").join("lean");
    let mut lean_env = BTreeMap::new();
    let lean_path_env = if runtime.path_override.is_some() {
        format!(
            "{}:{}:/usr/bin:/bin",
            lean_prefix.join("bin").display(),
            path_env
        )
    } else {
        format!("{}:/usr/bin:/bin", lean_prefix.join("bin").display())
    };
    lean_env.insert("PATH".to_owned(), lean_path_env);
    lean_env.insert(
        "LEAN_SYSROOT".to_owned(),
        lean_prefix.to_string_lossy().into_owned(),
    );
    lean_env.insert("LEAN_ABORT_ON_PANIC".to_owned(), "1".to_owned());
    lean_env.insert("LANG".to_owned(), "C.UTF-8".to_owned());
    lean_env.insert("LC_ALL".to_owned(), "C.UTF-8".to_owned());

    let (code, stdout, stderr) = run_scrubbed_capture(
        Phase::Provisioning,
        &lean_bin,
        &["--version"],
        None,
        &lean_env,
        timeout_secs,
    )?;
    if code != 0 {
        return Err(provision_err(format!(
            "{} --version exited with {code}: {}",
            lean_bin.display(),
            stderr.trim()
        )));
    }
    check_lean_version_output(&stdout, &bundle.pins.toolchain, &bundle.pins.lean_revision)?;

    for required_checker in ["con-leche", "con-ron"] {
        if !bundle.pins.checkers.contains_key(required_checker) {
            return Err(provision_err(format!(
                "Bundle pin manifest is missing required standalone checker {required_checker:?}"
            )));
        }
    }
    if receipt.checkers.len() != bundle.pins.checkers.len() {
        return Err(provision_err(format!(
            "Provisioning receipt checker count mismatch (expected {}, found {})",
            bundle.pins.checkers.len(),
            receipt.checkers.len()
        )));
    }

    let mut standalone = BTreeMap::new();
    for (name, pin) in &bundle.pins.checkers {
        let record = receipt.checkers.get(name).ok_or_else(|| {
            provision_err(format!(
                "Provisioning receipt is missing standalone checker {name:?}"
            ))
        })?;
        if record.revision != pin.revision || record.url != pin.url {
            return Err(provision_err(format!(
                "Standalone checker {name} has an unexpected pin (expected {} @ {}, found {} @ {})",
                pin.url, pin.revision, record.url, record.revision
            )));
        }
        let exe_path = fs::canonicalize(Path::new(&record.executable)).map_err(|e| {
            provision_err(format!(
                "Standalone checker {name} executable {} is unavailable: {e}",
                record.executable
            ))
        })?;
        if !is_executable_file(&exe_path) {
            return Err(provision_err(format!(
                "Standalone checker {name} is not an executable file: {}",
                exe_path.display()
            )));
        }
        let actual_exe_sha = sha256_provision_file(&exe_path, name)?;
        if actual_exe_sha != record.sha256 {
            return Err(provision_err(format!(
                "Standalone checker {name} SHA-256 mismatch (expected {}, found {actual_exe_sha})",
                record.sha256
            )));
        }

        let bundled_path = fs::canonicalize(lean_prefix.join("bin").join(name)).map_err(|e| {
            provision_err(format!(
                "Resolve bundled {name} under {}: {e}",
                lean_prefix.display()
            ))
        })?;
        if exe_path == bundled_path {
            return Err(provision_err(format!(
                "Standalone checker {name} is the bundled executable ({})",
                exe_path.display()
            )));
        }

        let source_path = Path::new(&record.source);
        if !source_path.is_dir() {
            return Err(provision_err(format!(
                "Standalone checker {name} source directory is missing: {}",
                source_path.display()
            )));
        }
        assert_clean_git_checkout(
            Phase::Provisioning,
            &git_bin,
            source_path,
            &pin.revision,
            &path_env,
            timeout_secs,
        )?;

        let lock_name = if name == "con-ron" {
            "Cargo.lock"
        } else {
            "lake-manifest.json"
        };
        let lock_path = source_path.join(lock_name);
        let actual_lock_sha = sha256_provision_file(&lock_path, lock_name)?;
        if actual_lock_sha != record.lock_sha256 {
            return Err(provision_err(format!(
                "Source build lock changed for {name} (expected {}, found {actual_lock_sha})",
                record.lock_sha256
            )));
        }

        standalone.insert(name.clone(), exe_path);
    }

    Ok(ValidatedProvision {
        receipt_path: canonical_receipt,
        receipt_sha256,
        receipt,
        lean_prefix,
        package_root,
        standalone,
        bwrap,
        reused: true,
        reuse_probe: None,
    })
}

fn check_upstream_imports(
    exec: &ProvisionExec<'_>,
    label: &str,
    bundle: &BundleData,
    needed: &BTreeSet<String>,
    lean_prefix: &Path,
    package_root: &Path,
    bwrap: &Path,
) -> AppResult<()> {
    let work = &exec.runner.root_dir;
    let source = work.join("upstream-probe");
    if !source.exists() {
        create_dir_private(&source, Phase::Provisioning)?;
        let mut probe = String::new();
        for module in needed {
            probe.push_str("import ");
            probe.push_str(module);
            probe.push('\n');
        }
        write_text_atomic(
            &source.join("UpstreamImports.lean"),
            &probe,
            Phase::Provisioning,
        )?;
    }
    let packages: Vec<_> = bundle
        .lock
        .packages
        .iter()
        .map(|p| p.name.clone())
        .collect();
    let sandbox = SandboxBuilder::new(
        bwrap.to_path_buf(),
        lean_prefix.to_path_buf(),
        package_root.to_path_buf(),
        &packages,
    );
    let argv = sandbox.build_argv(
        &[
            "/lean/bin/lean".to_owned(),
            "-DwarningAsError=true".to_owned(),
            "/src/UpstreamImports.lean".to_owned(),
        ],
        &SandboxMount {
            source: Some(source),
            ..SandboxMount::default()
        },
    );
    exec.run_step(label, &argv, None, None).map_err(|mut err| {
        if err.kind == ErrorKind::ProvisionFailed {
            let mut diagnostics = Vec::new();
            if let Some(log) = &err.log_path
                && let Ok(file) = fs::File::open(log)
            {
                let _ = file.take(4096).read_to_end(&mut diagnostics);
            }
            let diagnostic = String::from_utf8_lossy(&diagnostics);
            err.message = format!(
                "Pinned upstream imports failed in the offline Lean probe ({}).\n{}",
                err.message,
                diagnostic.trim()
            );
        }
        err
    })?;
    Ok(())
}

pub fn validate_reusable_provision(
    receipt_path: &Path,
    bundle_dir: &Path,
    bundle: &BundleData,
    evidence_root: &Path,
    opts: ReuseOptions<'_>,
    runtime: &RuntimeContext,
) -> AppResult<ValidatedProvision> {
    let mut validated = validate_provision_receipt(
        receipt_path,
        bundle,
        runtime,
        opts.build_mathlib,
        opts.rust_toolchain,
        opts.timeout_secs,
    )?;
    let needed = required_upstream_imports(bundle_dir, bundle)?;
    let work = evidence_root.join(unique_run_id("reuse"));
    create_dir_private(&work, Phase::Provisioning)?;
    let logs = work.join("logs");
    create_dir_private(&logs, Phase::Provisioning)?;
    let journal = work.join("commands.jsonl");
    let commands = work.join("COMMANDS.json");
    let runner = CommandRunner::new(
        work.clone(),
        logs,
        journal.clone(),
        BTreeMap::from([("PATH".to_owned(), runtime.path_var())]),
        opts.timeout_secs,
        false,
    );
    let exec = ProvisionExec {
        runner: &runner,
        journal_path: &journal,
        commands_json_path: &commands,
    };
    let preflight = SandboxBuilder::run_preflight(&validated.bwrap, &runner);
    let synced = sync_commands_json(&journal, &commands);
    preflight?;
    synced?;
    check_upstream_imports(
        &exec,
        "check-upstream-imports",
        bundle,
        &needed,
        &validated.lean_prefix,
        &validated.package_root,
        &validated.bwrap,
    )?;
    validated.reuse_probe = Some(work);
    Ok(validated)
}

pub fn run_provisioning(
    bundle_dir: &Path,
    bundle: &BundleData,
    setup_dir: &Path,
    opts: &ProvisionOptions,
    runtime: &RuntimeContext,
) -> AppResult<ValidatedProvision> {
    runtime.check_unprivileged_linux(Phase::Provisioning)?;

    if opts.rust_toolchain.trim().is_empty()
        || opts.rust_toolchain.bytes().any(|b| b <= 32 || b == 127)
    {
        return Err(AppError::cli(format!(
            "Invalid --rust-toolchain value: {:?}",
            opts.rust_toolchain
        )));
    }

    let canonical_bundle = fs::canonicalize(bundle_dir).map_err(|e| {
        AppError::io(
            Phase::Provisioning,
            format!("resolve bundle {}", bundle_dir.display()),
            e,
        )
    })?;
    let needed = required_upstream_imports(&canonical_bundle, bundle)?;
    if is_same_or_within(setup_dir, &canonical_bundle) {
        return Err(AppError::new(
            ErrorKind::UnsafeDestination,
            Phase::Provisioning,
            format!(
                "Provisioning output {} belongs outside the sealed bundle {}",
                setup_dir.display(),
                canonical_bundle.display()
            ),
        ));
    }
    if setup_dir.exists() || setup_dir.symlink_metadata().is_ok() {
        return Err(AppError::new(
            ErrorKind::UnsafeDestination,
            Phase::Provisioning,
            format!(
                "Provisioning directory already exists and will not be overwritten: {}",
                setup_dir.display()
            ),
        ));
    }

    let tools = locate_host_tools(runtime)?;

    create_dir_private(setup_dir, Phase::Provisioning)?;
    let work = fs::canonicalize(setup_dir).map_err(|e| {
        AppError::io(
            Phase::Provisioning,
            format!("resolve setup directory {}", setup_dir.display()),
            e,
        )
    })?;

    let logs_dir = work.join("logs");
    let cargo_home = work.join("cargo-home");
    let packages_dir = work.join("packages");
    let checker_sources = work.join("checker-sources");
    let standalone_dir = work.join("standalone");
    for dir in [
        &logs_dir,
        &cargo_home,
        &packages_dir,
        &checker_sources,
        &standalone_dir,
    ] {
        fs::create_dir(dir).map_err(|e| {
            AppError::io(Phase::Provisioning, format!("create {}", dir.display()), e)
        })?;
    }

    let mut env: BTreeMap<String, String> = BTreeMap::new();
    for (k, v) in std::env::vars() {
        if k.starts_with("LEAN_")
            || k.starts_with("LAKE_")
            || k.starts_with("ELAN_")
            || k.starts_with("GIT_")
            || k.starts_with("CARGO_")
            || k.starts_with("MATHLIB_CACHE_")
        {
            continue;
        }
        env.insert(k, v);
    }
    let base_path = runtime.path_var();
    env.insert("PATH".to_owned(), base_path.clone());
    env.insert("GIT_TERMINAL_PROMPT".to_owned(), "0".to_owned());
    env.insert("GIT_CONFIG_NOSYSTEM".to_owned(), "1".to_owned());
    env.insert("GIT_CONFIG_GLOBAL".to_owned(), "/dev/null".to_owned());
    env.insert(
        "ELAN_HOME".to_owned(),
        work.join("elan-home").to_string_lossy().into_owned(),
    );
    env.insert(
        "CARGO_HOME".to_owned(),
        cargo_home.to_string_lossy().into_owned(),
    );
    env.insert(
        "MATHLIB_CACHE_DIR".to_owned(),
        work.join("mathlib-cache").to_string_lossy().into_owned(),
    );
    env.entry("TZ".to_owned())
        .or_insert_with(|| "UTC".to_owned());

    let journal_path = work.join("commands.jsonl");
    let commands_json_path = work.join("COMMANDS.json");
    let runner = CommandRunner::new(
        work.clone(),
        logs_dir,
        journal_path.clone(),
        env.clone(),
        opts.timeout_secs,
        true,
    );
    let exec = ProvisionExec {
        runner: &runner,
        journal_path: &journal_path,
        commands_json_path: &commands_json_path,
    };

    // Run Bubblewrap preflight BEFORE any network downloads.
    let preflight_res = SandboxBuilder::run_preflight(&tools.bwrap, &runner);
    let _ = sync_commands_json(&journal_path, &commands_json_path);
    preflight_res?;

    // 1. Install pinned Lean toolchain via Elan.
    let tool = &bundle.pins.toolchain;
    let elan_str = tools.elan.to_string_lossy().into_owned();
    exec.run_step(
        "install-pinned-lean",
        &[
            elan_str.clone(),
            "toolchain".to_owned(),
            "install".to_owned(),
            tool.clone(),
        ],
        None,
        None,
    )?;

    // 2. Locate installed Lean prefix.
    let mut lean_env = env.clone();
    lean_env.insert("ELAN_TOOLCHAIN".to_owned(), tool.clone());
    let lean_path_out = exec.run_step(
        "lean-path",
        &[elan_str, "which".to_owned(), "lean".to_owned()],
        None,
        Some(&lean_env),
    )?;
    let lean_path_raw = lean_path_out.log_text.trim();
    if lean_path_raw.is_empty() {
        return Err(provision_err("`elan which lean` returned empty output")
            .with_log(lean_path_out.log_path));
    }
    let lean_exe = fs::canonicalize(Path::new(lean_path_raw)).map_err(|e| {
        provision_err(format!(
            "Failed to resolve Lean executable {lean_path_raw:?}: {e}"
        ))
        .with_log(lean_path_out.log_path.clone())
    })?;
    let lean_prefix = lean_exe
        .parent()
        .and_then(|p| p.parent())
        .ok_or_else(|| {
            provision_err(format!(
                "Unexpected Lean executable layout (cannot derive prefix): {}",
                lean_exe.display()
            ))
        })?
        .to_path_buf();
    let lake = lean_prefix.join("bin").join("lake");
    let lake_str = lake.to_string_lossy().into_owned();
    lean_env.insert(
        "PATH".to_owned(),
        format!("{}:{}", lean_prefix.join("bin").display(), base_path),
    );
    lean_env.insert(
        "LEAN_SYSROOT".to_owned(),
        lean_prefix.to_string_lossy().into_owned(),
    );

    // 3. Verify Lean compiler version and commit revision.
    let version_out = exec.run_step(
        "lean-version",
        &[
            lean_prefix.join("bin/lean").to_string_lossy().into_owned(),
            "--version".to_owned(),
        ],
        None,
        Some(&lean_env),
    )?;
    let version = version_out.log_text.trim().to_owned();
    check_lean_version_output(&version, tool, &bundle.pins.lean_revision)
        .map_err(|e| e.with_log(version_out.log_path))?;
    let toolchain_sha256 = toolchain_hashes(&lean_prefix)?;

    // 4. Checkout all pinned Lean packages.
    let mut all_pins = BTreeMap::new();
    for pkg in &bundle.lock.packages {
        if all_pins.insert(pkg.name.clone(), pkg.rev.clone()).is_some() {
            return Err(provision_err(format!(
                "Duplicate package {:?} in frozen lake-manifest.json",
                pkg.name
            )));
        }
        exec.checkout_pinned_repo(&tools.git, &pkg.name, &pkg.url, &pkg.rev, &packages_dir)?;
    }
    if !all_pins.contains_key("mathlib") {
        return Err(provision_err(
            "Frozen package lock is missing required package \"mathlib\"",
        ));
    }

    // 5. Validate Mathlib's internal lake-manifest.json and link its 8 dependencies.
    let mathlib = packages_dir.join("mathlib");
    let mathlib_manifest_sha256 = link_mathlib_dependencies(&packages_dir, &all_pins)?;

    // 6. Build Mathlib from source or fetch its official cache.
    if opts.build_mathlib {
        exec.run_step(
            "native-mathlib-build",
            &[lake_str.clone(), "build".to_owned(), "Mathlib".to_owned()],
            Some(&mathlib),
            Some(&lean_env),
        )?;
    } else {
        exec.run_step(
            "official-mathlib-cache",
            &[
                lake_str.clone(),
                "exe".to_owned(),
                "cache".to_owned(),
                "get".to_owned(),
            ],
            Some(&mathlib),
            Some(&lean_env),
        )?;
    }
    // 7. Upstream import probe (including any example-only imports).
    let missing = find_missing_mathlib_imports(&mathlib, &needed);
    if !missing.is_empty() {
        let mut build_argv = Vec::with_capacity(2 + missing.len());
        build_argv.push(lake_str.clone());
        build_argv.push("build".to_owned());
        build_argv.extend(missing);
        exec.run_step(
            "build-missing-mathlib-imports",
            &build_argv,
            Some(&mathlib),
            Some(&lean_env),
        )?;
    }
    let missing = find_missing_dependency_imports(
        &packages_dir,
        all_pins.keys().map(String::as_str),
        &needed,
    );
    if !missing.is_empty() {
        let mut argv = vec![lake_str.clone(), "build".to_owned()];
        argv.extend(missing);
        exec.run_step(
            "build-missing-dependency-imports",
            &argv,
            Some(&mathlib),
            Some(&lean_env),
        )?;
    }
    check_upstream_imports(
        &exec,
        "check-upstream-imports",
        bundle,
        &needed,
        &lean_prefix,
        &packages_dir,
        &tools.bwrap,
    )?;

    // 8. Build standalone checkers (con-leche and con-ron in sorted order).
    let rustup_str = tools.rustup.to_string_lossy().into_owned();
    let git_str = tools.git.to_string_lossy().into_owned();
    let mut checker_receipts = BTreeMap::new();

    for (name, pin) in &bundle.pins.checkers {
        if name != "con-ron" && name != "con-leche" {
            return Err(provision_err(format!(
                "Unsupported standalone checker in pin manifest: {name:?}"
            )));
        }
        let folder =
            exec.checkout_pinned_repo(&tools.git, name, &pin.url, &pin.revision, &checker_sources)?;

        let (executable, lockfile, rustc_ver, cargo_ver, rust_tc, lean_ver) = if name == "con-ron" {
            let target = work.join("con-ron-target");
            let rust_out = exec.run_step(
                "rust-version",
                &[
                    rustup_str.clone(),
                    "run".to_owned(),
                    opts.rust_toolchain.clone(),
                    "rustc".to_owned(),
                    "--version".to_owned(),
                    "--verbose".to_owned(),
                ],
                None,
                None,
            )?;
            let cargo_out = exec.run_step(
                "cargo-version",
                &[
                    rustup_str.clone(),
                    "run".to_owned(),
                    opts.rust_toolchain.clone(),
                    "cargo".to_owned(),
                    "--version".to_owned(),
                    "--verbose".to_owned(),
                ],
                None,
                None,
            )?;
            exec.run_step(
                "build-con-ron",
                &[
                    rustup_str.clone(),
                    "run".to_owned(),
                    opts.rust_toolchain.clone(),
                    "cargo".to_owned(),
                    "build".to_owned(),
                    "--locked".to_owned(),
                    "--release".to_owned(),
                    "--package".to_owned(),
                    "con-ron".to_owned(),
                    "--bin".to_owned(),
                    "con-ron".to_owned(),
                    "--target-dir".to_owned(),
                    target.to_string_lossy().into_owned(),
                ],
                Some(&folder),
                None,
            )?;
            (
                target.join("release").join("con-ron"),
                folder.join("Cargo.lock"),
                Some(rust_out.log_text.trim().to_owned()),
                Some(cargo_out.log_text.trim().to_owned()),
                Some(opts.rust_toolchain.clone()),
                None,
            )
        } else {
            let tc_path = folder.join("lean-toolchain");
            let tc_text = fs::read_to_string(&tc_path).map_err(|e| {
                AppError::io(
                    Phase::Provisioning,
                    format!("read {}", tc_path.display()),
                    e,
                )
            })?;
            if tc_text.trim() != tool {
                return Err(provision_err(format!(
                    "Standalone con-leche's Lean pin differs (found {:?}, expected {tool:?})",
                    tc_text.trim()
                )));
            }
            exec.run_step(
                "build-con-leche",
                &[lake_str.clone(), "build".to_owned(), "con-leche".to_owned()],
                Some(&folder),
                Some(&lean_env),
            )?;
            (
                folder.join(".lake/build/bin/con-leche"),
                folder.join("lake-manifest.json"),
                None,
                None,
                None,
                Some(version.clone()),
            )
        };

        if !executable.is_file() {
            return Err(provision_err(format!(
                "Built standalone checker executable is missing: {}",
                executable.display()
            )));
        }
        let dest = standalone_dir.join(name);
        fs::copy(&executable, &dest).map_err(|e| {
            AppError::io(
                Phase::Provisioning,
                format!("copy {} to {}", executable.display(), dest.display()),
                e,
            )
        })?;
        if !is_executable_file(&dest) {
            return Err(provision_err(format!(
                "Missing executable permission on standalone Linux checker: {name}"
            )));
        }
        exec.run_step(
            &format!("verify-clean-{name}"),
            &[
                git_str.clone(),
                "diff-index".to_owned(),
                "--quiet".to_owned(),
                "HEAD".to_owned(),
                "--".to_owned(),
            ],
            Some(&folder),
            None,
        )?;

        let dest_sha = sha256_provision_file(&dest, name)?;
        let lock_sha = sha256_provision_file(&lockfile, &format!("{name} lockfile"))?;
        checker_receipts.insert(
            name.clone(),
            ProvisionCheckerRecord {
                url: pin.url.clone(),
                revision: pin.revision.clone(),
                source: folder.to_string_lossy().into_owned(),
                executable: dest.to_string_lossy().into_owned(),
                sha256: dest_sha,
                lock_sha256: lock_sha,
                rustc: rustc_ver,
                cargo: cargo_ver,
                rust_toolchain: rust_tc,
                lean: lean_ver,
            },
        );
    }

    // 9. Write PROVISION.json atomically and validate it before returning.
    let commands_sha256 = sha256_provision_file(&commands_json_path, "COMMANDS.json")?;
    let commands_journal_sha256 = sha256_provision_file(&journal_path, "commands.jsonl")?;
    let platform_val = serde_json::to_value(platform_uname()).unwrap_or(Value::Null);
    let receipt = ProvisionReceipt {
        schema_version: Some(PROVISION_SCHEMA_VERSION),
        verifier: Some(current_verifier_info()),
        provisioning_script_sha256: None,
        utc: utc_now(),
        platform: platform_val,
        lean: version,
        lean_prefix: lean_prefix.to_string_lossy().into_owned(),
        toolchain_sha256: Some(toolchain_sha256),
        package_root: packages_dir.to_string_lossy().into_owned(),
        package_revisions: all_pins,
        mathlib_manifest_sha256,
        mathlib_source_build: Some(opts.build_mathlib),
        rust_toolchain: Some(opts.rust_toolchain.clone()),
        checkers: checker_receipts,
        commands_sha256,
        commands_journal_sha256: Some(commands_journal_sha256),
        bundle_manifest_sha256: bundle.manifest_sha256.clone(),
    };

    let receipt_path = work.join("PROVISION.json");
    let pending_receipt = work.join("PROVISION.pending.json");
    save_json_atomic(&pending_receipt, &receipt, Phase::Provisioning)?;

    let mut validated = validate_provision_receipt(
        &pending_receipt,
        bundle,
        runtime,
        Some(opts.build_mathlib),
        Some(&opts.rust_toolchain),
        opts.timeout_secs,
    )?;
    fs::rename(&pending_receipt, &receipt_path).map_err(|e| {
        AppError::io(
            Phase::Provisioning,
            format!("commit {}", receipt_path.display()),
            e,
        )
    })?;
    validated.receipt_path = receipt_path;
    validated.reused = false;
    Ok(validated)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::{parse_json_typed, unique_run_id};

    struct TestDir(PathBuf);

    impl TestDir {
        fn new(prefix: &str) -> Self {
            let dir = std::env::temp_dir().join(unique_run_id(prefix));
            fs::create_dir_all(&dir).expect("create test temp dir");
            Self(dir)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TestDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn sample_legacy_receipt() -> ProvisionReceipt {
        let json = r#"{
            "provisioning_script_sha256": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
            "utc": "2026-09-01T00:00:00+00:00",
            "platform": {"system": "Linux", "machine": "x86_64"},
            "lean": "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 0123456789abcdef0123456789abcdef01234567, Release)",
            "lean_prefix": "/opt/lean",
            "package_root": "/opt/packages",
            "package_revisions": {"mathlib": "1111111111111111111111111111111111111111"},
            "mathlib_manifest_sha256": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
            "checkers": {
                "con-leche": {
                    "url": "https://example.invalid/con-leche",
                    "revision": "2222222222222222222222222222222222222222",
                    "source": "/opt/checker-sources/con-leche",
                    "executable": "/opt/standalone/con-leche",
                    "sha256": "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc",
                    "lock_sha256": "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd",
                    "lean": "Lean (version 4.36.0, commit 0123456789abcdef0123456789abcdef01234567)"
                },
                "con-ron": {
                    "url": "https://example.invalid/con-ron",
                    "revision": "3333333333333333333333333333333333333333",
                    "source": "/opt/checker-sources/con-ron",
                    "executable": "/opt/standalone/con-ron",
                    "sha256": "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee",
                    "lock_sha256": "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
                    "rustc": "rustc 1.100.0",
                    "cargo": "cargo 1.100.0",
                    "rust_toolchain": "stable"
                }
            },
            "commands_sha256": "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef",
            "bundle_manifest_sha256": "abcdef1234567890abcdef1234567890abcdef1234567890abcdef1234567890"
        }"#;
        parse_json_typed(json, "legacy PROVISION.json").expect("parse legacy receipt")
    }

    #[test]
    fn required_toolchain_bins_are_sorted_and_complete() {
        assert_eq!(REQUIRED_TOOLCHAIN_BINS.len(), 9);
        let mut sorted = REQUIRED_TOOLCHAIN_BINS.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(REQUIRED_TOOLCHAIN_BINS, sorted.as_slice());
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"lean"));
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"lake"));
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"leanexport"));
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"leanchecker"));
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"leanchecker-paranoid"));
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"lean4lean"));
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"nanoda_bin"));
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"con-leche"));
        assert!(REQUIRED_TOOLCHAIN_BINS.contains(&"con-ron"));
    }

    #[test]
    fn policy_compatibility_checks_mathlib_and_rust_toolchain() {
        let mut receipt = sample_legacy_receipt();
        assert!(receipt.schema_version.is_none());
        assert!(receipt.mathlib_source_build.is_none());

        // Legacy receipt without mathlib_source_build: allowed when not demanding source build,
        // rejected when --build-mathlib is explicitly requested.
        assert!(check_provision_policy_compatibility(&receipt, None, Some("stable")).is_ok());
        assert!(
            check_provision_policy_compatibility(&receipt, Some(false), Some("stable")).is_ok()
        );
        let err =
            check_provision_policy_compatibility(&receipt, Some(true), Some("stable")).unwrap_err();
        assert_eq!(err.kind, ErrorKind::ProvisionFailed);

        // Wrong rust toolchain is rejected even on legacy receipt (via checkers["con-ron"]).
        let err =
            check_provision_policy_compatibility(&receipt, None, Some("1.100.1")).unwrap_err();
        assert_eq!(err.kind, ErrorKind::ProvisionFailed);

        // Explicit mathlib_source_build recorded in Rust receipt must match requested policy.
        receipt.mathlib_source_build = Some(true);
        receipt.rust_toolchain = Some("stable".to_owned());
        assert!(check_provision_policy_compatibility(&receipt, Some(true), Some("stable")).is_ok());
        let err = check_provision_policy_compatibility(&receipt, Some(false), Some("stable"))
            .unwrap_err();
        assert_eq!(err.kind, ErrorKind::ProvisionFailed);

        // Receipt omitting rust_toolchain everywhere must fail when an explicit toolchain is required.
        receipt.rust_toolchain = None;
        if let Some(con_ron) = receipt.checkers.get_mut("con-ron") {
            con_ron.rust_toolchain = None;
        }
        let err = check_provision_policy_compatibility(&receipt, None, Some("stable")).unwrap_err();
        assert_eq!(err.kind, ErrorKind::ProvisionFailed);
    }

    #[test]
    fn check_lean_version_validates_version_and_commit() {
        let rev = "0123456789abcdef0123456789abcdef01234567";
        let good =
            format!("Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit {rev}, Release)");
        assert!(check_lean_version_output(&good, "leanprover/lean4:v4.36.0", rev).is_ok());

        let wrong_ver = format!("Lean (version 4.35.0, commit {rev})");
        assert!(check_lean_version_output(&wrong_ver, "leanprover/lean4:v4.36.0", rev).is_err());

        let wrong_rev = "Lean (version 4.36.0, commit deadbeefdeadbeefdeadbeefdeadbeefdeadbeef)";
        assert!(check_lean_version_output(wrong_rev, "leanprover/lean4:v4.36.0", rev).is_err());
    }

    #[test]
    fn link_mathlib_dependencies_creates_relative_symlinks_and_rejects_bad_manifest() {
        let td = TestDir::new("zygmund-mathlib-links");
        let packages = td.path().join("packages");
        fs::create_dir_all(packages.join("mathlib")).unwrap();
        fs::create_dir_all(packages.join("batteries")).unwrap();
        fs::create_dir_all(packages.join("Qq")).unwrap();

        let manifest = r#"{
            "packagesDir": ".lake/packages",
            "packages": [
                {"name": "batteries", "rev": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"},
                {"name": "Qq", "rev": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"}
            ]
        }"#;
        fs::write(packages.join("mathlib/lake-manifest.json"), manifest).unwrap();

        let mut all_pins = BTreeMap::new();
        all_pins.insert(
            "mathlib".to_owned(),
            "cccccccccccccccccccccccccccccccccccccccc".to_owned(),
        );
        all_pins.insert(
            "batteries".to_owned(),
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_owned(),
        );
        all_pins.insert(
            "Qq".to_owned(),
            "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb".to_owned(),
        );

        let sha = link_mathlib_dependencies(&packages, &all_pins).expect("link deps");
        assert!(is_hex64(&sha));

        let bat_link = packages.join("mathlib/.lake/packages/batteries");
        assert_eq!(
            fs::read_link(&bat_link).unwrap(),
            PathBuf::from("../../../batteries")
        );
        let qq_link = packages.join("mathlib/.lake/packages/Qq");
        assert_eq!(
            fs::read_link(&qq_link).unwrap(),
            PathBuf::from("../../../Qq")
        );

        // Calling again fails because .lake/packages already exists.
        assert!(link_mathlib_dependencies(&packages, &all_pins).is_err());

        // Unsafe packagesDir is rejected.
        let td_bad = TestDir::new("zygmund-mathlib-bad");
        let pkg_bad = td_bad.path().join("packages");
        fs::create_dir_all(pkg_bad.join("mathlib")).unwrap();
        let bad_manifest = r#"{
            "packagesDir": "../escape",
            "packages": [
                {"name": "batteries", "rev": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"},
                {"name": "Qq", "rev": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"}
            ]
        }"#;
        fs::write(pkg_bad.join("mathlib/lake-manifest.json"), bad_manifest).unwrap();
        assert!(link_mathlib_dependencies(&pkg_bad, &all_pins).is_err());
    }

    #[test]
    fn find_missing_mathlib_imports_detects_missing_oleans() {
        let td = TestDir::new("zygmund-missing-imports");
        let mathlib = td.path().join("mathlib");
        fs::create_dir_all(mathlib.join(".lake/build/lib/lean/Mathlib/Analysis")).unwrap();
        fs::write(
            mathlib.join(".lake/build/lib/lean/Mathlib/Analysis/Foo.olean"),
            b"fake-olean",
        )
        .unwrap();

        let needed: BTreeSet<String> = [
            "Lean",
            "Batteries.Data.List",
            "Mathlib.Analysis.Foo",
            "Mathlib.MeasureTheory.Bar",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();

        let missing = find_missing_mathlib_imports(&mathlib, &needed);
        assert_eq!(missing, vec!["Mathlib.MeasureTheory.Bar".to_owned()]);
    }

    #[test]
    fn locate_host_tools_reports_all_missing_with_install_hint() {
        let td = TestDir::new("zygmund-empty-path");
        let mut rt = RuntimeContext::production();
        rt.is_production = false;
        rt.path_override = Some(td.path().to_string_lossy().into_owned());

        let err = locate_host_tools(&rt).unwrap_err();
        assert_eq!(err.kind, ErrorKind::MissingPrerequisite);
        assert_eq!(err.phase, Phase::Provisioning);
        for tool in ["elan", "rustup", "bwrap", "git"] {
            assert!(
                err.message.contains(tool),
                "expected {tool} in error message: {}",
                err.message
            );
        }
        let hint = err.hint.as_deref().unwrap_or("");
        assert!(hint.contains("apt-get"));
        assert!(hint.contains("rustup"));
    }

    #[test]
    fn sync_commands_json_converts_jsonl_to_array() {
        let td = TestDir::new("zygmund-sync-cmds");
        let journal = td.path().join("commands.jsonl");
        let cmds_json = td.path().join("COMMANDS.json");
        fs::write(
            &journal,
            "{\"label\":\"step1\",\"exit\":0}\n{\"label\":\"step2\",\"exit\":1}\n",
        )
        .unwrap();

        sync_commands_json(&journal, &cmds_json).expect("sync commands");
        let parsed: Vec<Value> = read_json_typed_file(&cmds_json).expect("read COMMANDS.json");
        assert_eq!(parsed.len(), 2);
        assert_eq!(parsed[0]["label"], "step1");
        assert_eq!(parsed[1]["label"], "step2");
    }
}
