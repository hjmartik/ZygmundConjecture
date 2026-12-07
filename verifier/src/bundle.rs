use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::error::{AppError, AppResult, ErrorKind, Phase};
use crate::util;

pub const AXIOMS: &[&str] = &["Classical.choice", "Quot.sound", "propext"];
pub const CHECKERS: &[&str] = &["con-leche", "con-ron"];
pub const CONTROLS: &[&str] = &["definition-mismatch", "positive", "statement-mismatch"];

const EXPECTED_TOOLCHAIN: &str = "leanprover/lean4:v4.36.0";
const COMPARISON_ROLES: &[&str] = &["Challenge", "Solution", "Inspect", "PublicInterface"];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckerPin {
    pub url: String,
    pub revision: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinManifest {
    pub toolchain: String,
    pub lean_revision: String,
    pub mathlib_revision: String,
    pub checkers: BTreeMap<String, CheckerPin>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ComparatorConfig {
    pub challenge_module: String,
    pub solution_module: String,
    pub definition_names: Vec<String>,
    pub theorem_names: Vec<String>,
    pub permitted_axioms: Vec<String>,
    #[serde(default)]
    pub external_kernels: Option<Value>,
    #[serde(default)]
    pub enable_nanoda: Option<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TargetRow {
    pub contract: String,
    pub export: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_module: Option<String>,
    #[serde(flatten)]
    pub extra: BTreeMap<String, Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TargetMap {
    pub imports: Vec<String>,
    pub targets: Vec<TargetRow>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ControlExpected {
    pub target: String,
    pub exit: i32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpecIdentity {
    pub module: String,
    pub type_sha256: String,
    pub definition_sha256: String,
    #[serde(rename = "projectReferences")]
    pub project_references: Vec<String>,
    pub axioms: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LakePackageLock {
    pub name: String,
    #[serde(rename = "type")]
    pub kind: String,
    pub rev: String,
    pub url: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LakeManifest {
    pub packages: Vec<LakePackageLock>,
    #[serde(rename = "packagesDir", default)]
    pub packages_dir: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Snapshot {
    pub targets_sha256: String,
    pub lake_manifest_sha256: String,
    pub sources: BTreeMap<String, String>,
    #[serde(default)]
    pub example_sources: BTreeMap<String, String>,
    pub specification_sources: BTreeMap<String, String>,
    pub specification_declarations: usize,
    pub replay_roots: Vec<String>,
    pub warnings_as_errors: Vec<String>,
    pub comparison_sources: BTreeMap<String, String>,
}

#[derive(Debug, Clone)]
pub struct BundleData {
    pub manifest_sha256: String,
    pub hashes: BTreeMap<String, String>,
    pub pins: PinManifest,
    pub comparator: ComparatorConfig,
    pub targets: Vec<String>,
    pub target_map: TargetMap,
    pub axioms: BTreeMap<String, Vec<String>>,
    pub controls: BTreeMap<String, ControlExpected>,
    pub identities: BTreeMap<String, SpecIdentity>,
    pub builtin_roots: Vec<String>,
    pub lock: LakeManifest,
    pub snapshot: Snapshot,
}

fn lean_name_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\A[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z0-9_']+)*\z")
            .expect("valid Lean name regex")
    })
}

fn package_name_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\A[A-Za-z][A-Za-z0-9_-]*\z").expect("valid package name regex"))
}

fn axioms_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?m)^'([^\r\n]+)' (?:depends on axioms:[ \t\r\n]*\[([^\]]*)\]|does not depend on any axioms)[ \t\r]*$",
        )
        .expect("valid axioms regex")
    })
}

fn import_line_regex() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?m)^(?:(?:public|meta|private) )*import (?:all )?(\S+)")
            .expect("valid import regex")
    })
}

fn require(condition: bool, message: impl Into<String>) -> AppResult<()> {
    if condition {
        Ok(())
    } else {
        Err(AppError::input(message))
    }
}

fn is_falsy_json(value: Option<&Value>) -> bool {
    match value {
        None | Some(Value::Null) => true,
        Some(Value::Bool(b)) => !b,
        Some(Value::Array(arr)) => arr.is_empty(),
        Some(Value::Object(obj)) => obj.is_empty(),
        Some(Value::String(s)) => s.is_empty(),
        Some(Value::Number(n)) => {
            n.as_i64() == Some(0) || n.as_u64() == Some(0) || n.as_f64() == Some(0.0)
        }
    }
}

pub fn validate_lean_name(name: &str, label: &str) -> AppResult<()> {
    require(
        lean_name_regex().is_match(name),
        format!("Invalid Lean identifier {name:?} in {label}"),
    )
}

pub fn validate_name_list(values: &[String], label: &str) -> AppResult<()> {
    require(!values.is_empty(), format!("Empty list in {label}"))?;
    let mut seen = BTreeSet::new();
    for name in values {
        validate_lean_name(name, label)?;
        require(
            seen.insert(name.as_str()),
            format!("Duplicate entry {name:?} in {label}"),
        )?;
    }
    Ok(())
}

pub fn parse_axioms(text: &str) -> AppResult<BTreeMap<String, Vec<String>>> {
    let mut result = BTreeMap::new();
    for caps in axioms_regex().captures_iter(text) {
        let name = caps
            .get(1)
            .expect("capture group 1 always matches")
            .as_str();
        require(
            !result.contains_key(name),
            format!("Duplicate axiom readback for {name}"),
        )?;
        let mut axioms = match caps.get(2) {
            Some(listing) => listing
                .as_str()
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_owned)
                .collect::<Vec<_>>(),
            None => Vec::new(),
        };
        axioms.sort();
        result.insert(name.to_owned(), axioms);
    }
    Ok(result)
}

pub fn read_manifest(manifest_path: &Path) -> AppResult<BTreeMap<String, String>> {
    require(
        util::is_regular_file_nofollow(manifest_path),
        format!(
            "Expected a regular non-symlink SHA256SUMS file: {}",
            manifest_path.display()
        ),
    )?;
    let text = fs::read_to_string(manifest_path).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("read {}", manifest_path.display()),
            e,
        )
    })?;

    let mut expected = BTreeMap::new();
    for line in text.lines() {
        let (digest, name) = line
            .split_once("  ")
            .ok_or_else(|| AppError::input(format!("Invalid SHA256SUMS row {line:?}")))?;
        require(
            util::is_hex64(digest),
            format!("Invalid SHA256SUMS digest in row {line:?}"),
        )?;
        let rel = util::validate_relative_path(name)?;
        let posix = util::path_to_posix(&rel)?;
        require(
            posix == name,
            format!("Non-canonical relative path {name:?}"),
        )?;
        require(
            name != "SHA256SUMS" && !expected.contains_key(name),
            format!("Duplicate or recursive hash: {name}"),
        )?;
        expected.insert(posix, digest.to_owned());
    }
    require(!expected.is_empty(), "Empty SHA256SUMS")?;
    Ok(expected)
}

fn walk_bundle_files(root: &Path, dir: &Path, actual: &mut BTreeSet<String>) -> AppResult<()> {
    let entries = fs::read_dir(dir).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("read directory {}", dir.display()),
            e,
        )
    })?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("read entry in {}", dir.display()),
                e,
            )
        })?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("stat {}", path.display()),
                e,
            )
        })?;
        let ft = meta.file_type();
        if ft.is_dir() {
            walk_bundle_files(root, &path, actual)?;
        } else if ft.is_file() {
            let rel = path.strip_prefix(root).map_err(|e| {
                AppError::input(format!("Path prefix error for {}: {e}", path.display()))
            })?;
            actual.insert(util::path_to_posix(rel)?);
        } else {
            return Err(AppError::input(format!(
                "Input is not a regular file: {}",
                path.display()
            )));
        }
    }
    Ok(())
}

fn modules_in(hashes: &BTreeMap<String, String>, tree: &str) -> BTreeMap<String, String> {
    let prefix = format!("{tree}/");
    let mut out = BTreeMap::new();
    for (name, digest) in hashes {
        if let Some(rest) = name.strip_prefix(&prefix)
            && let Some(stem) = rest.strip_suffix(".lean")
        {
            out.insert(stem.replace('/', "."), digest.clone());
        }
    }
    out
}

fn source_for(repo_dir: &Path, name: &str) -> AppResult<PathBuf> {
    util::validate_relative_path(name)?;
    if let Some(rest) = name
        .strip_prefix("src/")
        .or_else(|| name.strip_prefix("spec/"))
        .or_else(|| name.strip_prefix("examples/"))
    {
        return Ok(repo_dir.join("lean").join(rest));
    }
    if let Some(rest) = name.strip_prefix("case/") {
        return Ok(repo_dir.join("verification/comparator").join(rest));
    }
    if name == "PIN.json" || name == "SNAPSHOT.json" {
        return Ok(repo_dir.join("verification/inputs").join(name));
    }
    Err(AppError::input(format!(
        "Unknown verification input: {name}"
    )))
}

fn walk_checkout_lean_sources(
    lean_root: &Path,
    dir: &Path,
    out: &mut BTreeSet<String>,
) -> AppResult<()> {
    let entries = fs::read_dir(dir).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("read directory {}", dir.display()),
            e,
        )
    })?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("read entry in {}", dir.display()),
                e,
            )
        })?;
        let path = entry.path();
        let file_name = entry.file_name();
        let name_str = file_name.to_str().ok_or_else(|| {
            AppError::input(format!("Non-UTF-8 path entry under {}", dir.display()))
        })?;
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("stat {}", path.display()),
                e,
            )
        })?;
        let ft = meta.file_type();
        if ft.is_dir() {
            if !name_str.starts_with('.') {
                walk_checkout_lean_sources(lean_root, &path, out)?;
            }
        } else if ft.is_file() {
            if name_str.ends_with(".lean") {
                let rel = path.strip_prefix(lean_root).map_err(|e| {
                    AppError::input(format!("Path prefix error for {}: {e}", path.display()))
                })?;
                out.insert(util::path_to_posix(rel)?);
            }
        } else if ft.is_symlink() {
            if name_str.ends_with(".lean") {
                return Err(AppError::input(format!(
                    "Symlink Lean source is not allowed: {}",
                    path.display()
                )));
            }
            if !name_str.starts_with('.') {
                return Err(AppError::input(format!(
                    "Symlink is not allowed in Lean source tree: {}",
                    path.display()
                )));
            }
        } else if name_str.ends_with(".lean") {
            return Err(AppError::input(format!(
                "Non-regular Lean source file is not allowed: {}",
                path.display()
            )));
        }
    }
    Ok(())
}

fn validate_bundle_contents(
    manifest_sha256: String,
    hashes: BTreeMap<String, String>,
    resolve: impl Fn(&str) -> AppResult<PathBuf>,
    bundle_dir_for_lake_check: Option<&Path>,
) -> AppResult<BundleData> {
    let resolve_listed = |name: &str| -> AppResult<PathBuf> {
        require(
            hashes.contains_key(name),
            format!("Required verification input missing from SHA256SUMS: {name}"),
        )?;
        resolve(name)
    };

    // 1. PIN.json
    let pins: PinManifest = util::read_json_typed_file(&resolve_listed("PIN.json")?)?;
    require(
        pins.toolchain == EXPECTED_TOOLCHAIN,
        format!(
            "Unexpected Lean toolchain {:?}; expected {EXPECTED_TOOLCHAIN:?}",
            pins.toolchain
        ),
    )?;
    require(
        util::is_hex40(&pins.lean_revision),
        format!("Invalid Lean revision {:?}", pins.lean_revision),
    )?;
    require(
        util::is_hex40(&pins.mathlib_revision),
        format!("Invalid Mathlib revision {:?}", pins.mathlib_revision),
    )?;
    let expected_checkers: BTreeSet<&str> = CHECKERS.iter().copied().collect();
    let actual_checkers: BTreeSet<&str> = pins.checkers.keys().map(String::as_str).collect();
    require(
        actual_checkers == expected_checkers,
        "Both standalone checkers must be pinned",
    )?;
    for (name, pin) in &pins.checkers {
        let expected_url = format!("https://github.com/leanprover/{name}.git");
        require(
            pin.url == expected_url && util::is_hex40(&pin.revision),
            format!("Invalid checker pin {name}"),
        )?;
    }

    // 2. case/comparator.json
    let comparator: ComparatorConfig =
        util::read_json_typed_file(&resolve_listed("case/comparator.json")?)?;
    require(
        comparator.challenge_module == "Challenge" && comparator.solution_module == "Solution",
        "Wrong comparison modules",
    )?;
    require(
        comparator.definition_names.is_empty(),
        "Use named theorem targets for all definition anchors",
    )?;
    require(
        is_falsy_json(comparator.external_kernels.as_ref())
            && matches!(comparator.enable_nanoda, None | Some(false)),
        "The six standard kernels run from the pinned Lean distribution",
    )?;
    validate_name_list(&comparator.permitted_axioms, "permitted_axioms")?;
    let expected_axioms: BTreeSet<&str> = AXIOMS.iter().copied().collect();
    let permitted_axioms: BTreeSet<&str> = comparator
        .permitted_axioms
        .iter()
        .map(String::as_str)
        .collect();
    require(
        permitted_axioms == expected_axioms,
        "Wrong comparator axiom allowlist",
    )?;
    validate_name_list(&comparator.theorem_names, "theorem_names")?;
    require(
        comparator
            .theorem_names
            .iter()
            .all(|t| t.starts_with("ZygmundChecked.")),
        "Wrong target namespace",
    )?;
    let targets = comparator.theorem_names.clone();

    // 3. case/TARGETS.json
    let target_map_path = resolve_listed("case/TARGETS.json")?;
    let target_map_raw = util::read_json_file_strict(&target_map_path)?;
    if let Some(raw_targets) = target_map_raw.get("targets").and_then(Value::as_array) {
        for (idx, item) in raw_targets.iter().enumerate() {
            if let Some(obj) = item.as_object()
                && let Some(pm_val) = obj.get("proof_module")
            {
                require(
                    pm_val.is_string(),
                    format!("Target entry {idx} has non-string proof_module"),
                )?;
            }
        }
    }
    let target_map: TargetMap = serde_json::from_value(target_map_raw).map_err(|e| {
        AppError::input(format!(
            "Schema error in {}: {e}",
            target_map_path.display()
        ))
    })?;
    let expected_targets: Vec<String> = target_map
        .targets
        .iter()
        .map(|row| row.export.clone())
        .collect();
    validate_name_list(&expected_targets, "TARGETS.json")?;
    require(
        targets == expected_targets,
        "Comparator and TARGETS.json differ in targets or order",
    )?;
    let contract_names: Vec<String> = target_map
        .targets
        .iter()
        .map(|row| row.contract.clone())
        .collect();
    validate_name_list(&contract_names, "Specification targets")?;

    // 4. case/AXIOMS.json
    let axioms: BTreeMap<String, Vec<String>> =
        util::read_json_typed_file(&resolve_listed("case/AXIOMS.json")?)?;
    let target_set: BTreeSet<&str> = targets.iter().map(String::as_str).collect();
    let axiom_keys: BTreeSet<&str> = axioms.keys().map(String::as_str).collect();
    require(
        axiom_keys == target_set,
        "Expected axiom target names differ from comparator scope",
    )?;
    for (target, axiom_names) in &axioms {
        let mut seen = BTreeSet::new();
        for axiom in axiom_names {
            require(
                seen.insert(axiom.as_str()) && expected_axioms.contains(axiom.as_str()),
                format!("Bad axiom row: {target}"),
            )?;
        }
    }

    // 5. case/CONTROL-EXPECTED.json
    let controls: BTreeMap<String, ControlExpected> =
        util::read_json_typed_file(&resolve_listed("case/CONTROL-EXPECTED.json")?)?;
    let expected_controls: BTreeSet<&str> = CONTROLS.iter().copied().collect();
    let actual_controls: BTreeSet<&str> = controls.keys().map(String::as_str).collect();
    require(
        actual_controls == expected_controls,
        "Missing or unexpected standalone comparison fixture",
    )?;
    for (key, row) in &controls {
        validate_lean_name(&row.target, &format!("{key} target"))?;
        let expected_exit = if key == "positive" { 0 } else { 1 };
        require(
            row.exit == expected_exit,
            format!(
                "Wrong control exit for {key}: got {}, expected {expected_exit}",
                row.exit
            ),
        )?;
        for role in ["Challenge", "Solution"] {
            let control_export = format!("case/controls/{key}/{role}.ndjson");
            require(
                hashes.contains_key(&control_export),
                format!("Absent control export for {key}: {control_export}"),
            )?;
        }
    }

    // 6. case/spec-identities.json.gz
    let identities_path = resolve_listed("case/spec-identities.json.gz")?;
    let identities_raw = util::read_json_file_strict(&identities_path)?;
    let identities: BTreeMap<String, SpecIdentity> = serde_json::from_value(identities_raw)
        .map_err(|e| {
            AppError::input(format!(
                "Schema error in {}: {e}",
                identities_path.display()
            ))
        })?;
    require(
        !identities.is_empty(),
        "Missing specification fingerprint index",
    )?;
    for (name, identity) in &identities {
        require(
            util::is_hex64(&identity.type_sha256)
                && util::is_hex64(&identity.definition_sha256)
                && identity
                    .axioms
                    .iter()
                    .all(|a| expected_axioms.contains(a.as_str())),
            format!("Invalid specification fingerprint for {name}"),
        )?;
    }

    // 7. case/builtin-roots.txt
    let builtin_roots_path = resolve_listed("case/builtin-roots.txt")?;
    let builtin_text = fs::read_to_string(&builtin_roots_path).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("read {}", builtin_roots_path.display()),
            e,
        )
    })?;
    let builtin_roots: Vec<String> = builtin_text.lines().map(str::to_owned).collect();
    validate_name_list(&builtin_roots, "export builtins")?;

    // 8. src/ and spec/ toolchain, lakefile, no .lake, identical lake-manifest.json
    for root_name in ["src", "spec"] {
        let toolchain_rel = format!("{root_name}/lean-toolchain");
        let toolchain_path = resolve_listed(&toolchain_rel)?;
        let toolchain_text = fs::read_to_string(&toolchain_path).map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("read {}", toolchain_path.display()),
                e,
            )
        })?;
        require(
            toolchain_text.trim() == pins.toolchain,
            format!("Wrong toolchain declaration in {toolchain_rel}"),
        )?;

        let lakefile_rel = format!("{root_name}/lakefile.toml");
        let lakefile_path = resolve_listed(&lakefile_rel)?;
        require(
            util::is_regular_file_nofollow(&lakefile_path),
            format!("Missing Lake configuration in {lakefile_rel}"),
        )?;

        if let Some(bundle_dir) = bundle_dir_for_lake_check {
            let dot_lake = bundle_dir.join(root_name).join(".lake");
            match fs::symlink_metadata(&dot_lake) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Ok(_) => {
                    return Err(AppError::input(format!(
                        "Bundled native output in {}",
                        dot_lake.display()
                    )));
                }
                Err(e) => {
                    return Err(AppError::io(
                        Phase::InputValidation,
                        format!("stat {}", dot_lake.display()),
                        e,
                    ));
                }
            }
        }
    }

    let src_lock_path = resolve_listed("src/lake-manifest.json")?;
    let spec_lock_path = resolve_listed("spec/lake-manifest.json")?;
    require(
        hashes.get("src/lake-manifest.json") == hashes.get("spec/lake-manifest.json")
            && util::sha256_file(&src_lock_path)? == util::sha256_file(&spec_lock_path)?,
        "Production and reviewed specification package locks differ",
    )?;

    // 9. src/lake-manifest.json
    let lock: LakeManifest = util::read_json_typed_file(&src_lock_path)?;
    let mut package_names = BTreeSet::new();
    for package in &lock.packages {
        require(
            package.kind == "git"
                && package_name_regex().is_match(&package.name)
                && util::is_hex40(&package.rev)
                && package.url.starts_with("https://github.com/")
                && package_names.insert(package.name.as_str()),
            format!("Invalid package lock entry {:?}", package.name),
        )?;
        if package.name == "mathlib" {
            require(
                package.rev == pins.mathlib_revision,
                "Mathlib package revision differs",
            )?;
        }
    }
    require(package_names.contains("mathlib"), "Missing Mathlib lock")?;

    // 10. SNAPSHOT.json
    let snapshot_path = resolve_listed("SNAPSHOT.json")?;
    let snapshot_raw = util::read_json_file_strict(&snapshot_path)?;
    let has_example_sources_key = snapshot_raw.get("example_sources").is_some();
    let snapshot: Snapshot = serde_json::from_value(snapshot_raw).map_err(|e| {
        AppError::input(format!("Schema error in {}: {e}", snapshot_path.display()))
    })?;

    require(
        hashes.get("case/TARGETS.json") == Some(&snapshot.targets_sha256),
        "Different target map",
    )?;
    let production_sources = modules_in(&hashes, "src");
    require(
        !production_sources.is_empty() && production_sources == snapshot.sources,
        "Production module inventory differs from the frozen snapshot",
    )?;

    let examples = modules_in(&hashes, "examples");
    if has_example_sources_key || !examples.is_empty() {
        require(
            examples == snapshot.example_sources
                && examples.contains_key("ZygmundExamples")
                && examples
                    .keys()
                    .all(|name| name == "ZygmundExamples" || name.starts_with("ZygmundExamples."))
                && !production_sources
                    .keys()
                    .any(|name| name.split('.').next() == Some("ZygmundExamples")),
            "Examples must build as a separate library",
        )?;
    }

    validate_name_list(&target_map.imports, "Proof imports")?;
    for imp in &target_map.imports {
        require(
            production_sources.contains_key(imp),
            format!("A comparison import is missing from the proof library: {imp}"),
        )?;
    }

    validate_name_list(&snapshot.replay_roots, "ordinary replay roots")?;
    for root in &snapshot.replay_roots {
        require(
            production_sources.contains_key(root),
            format!("Replay root outside the frozen source inventory: {root}"),
        )?;
    }

    validate_name_list(&snapshot.warnings_as_errors, "warnings-as-errors modules")?;
    for module in &snapshot.warnings_as_errors {
        require(
            production_sources.contains_key(module),
            format!("Unknown warnings-as-errors module: {module}"),
        )?;
    }

    for role in COMPARISON_ROLES {
        let key = format!("case/{role}.lean");
        let file_hash = hashes.get(&key);
        let snap_hash = snapshot.comparison_sources.get(*role);
        require(
            file_hash.is_some() && file_hash == snap_hash,
            format!("{role} differs from the frozen comparison sources"),
        )?;
    }

    require(
        hashes.get("src/lake-manifest.json") == Some(&snapshot.lake_manifest_sha256),
        "Different dependency lock",
    )?;

    let spec_sources = modules_in(&hashes, "spec");
    require(
        !spec_sources.is_empty() && spec_sources == snapshot.specification_sources,
        "Specification module inventory differs from the frozen snapshot",
    )?;
    for (name, digest) in &spec_sources {
        require(
            production_sources.get(name) == Some(digest),
            format!("Independent specification and public copies differ for {name}"),
        )?;
    }

    require(
        snapshot.specification_declarations == identities.len(),
        format!(
            "Specification declaration count differs: snapshot has {}, index has {}",
            snapshot.specification_declarations,
            identities.len()
        ),
    )?;
    for contract in &contract_names {
        require(
            identities.contains_key(contract),
            format!("Comparison target missing from the specification: {contract}"),
        )?;
    }
    for (name, id) in &identities {
        require(
            spec_sources.contains_key(&id.module),
            format!(
                "Fingerprint for {name} refers to a module outside the independent specification: {}",
                id.module
            ),
        )?;
    }
    for row in &target_map.targets {
        if let Some(ref pm) = row.proof_module {
            require(
                production_sources.contains_key(pm),
                format!(
                    "Target {} refers to a missing proof module: {pm}",
                    row.export
                ),
            )?;
        }
    }

    Ok(BundleData {
        manifest_sha256,
        hashes,
        pins,
        comparator,
        targets,
        target_map,
        axioms,
        controls,
        identities,
        builtin_roots,
        lock,
        snapshot,
    })
}

pub fn inspect_bundle(bundle_dir: &Path) -> AppResult<BundleData> {
    require(
        util::is_dir_nofollow(bundle_dir),
        format!(
            "Expected an extracted bundle directory (not a symlink): {}",
            bundle_dir.display()
        ),
    )?;
    let manifest_path = bundle_dir.join("SHA256SUMS");
    let expected = read_manifest(&manifest_path)?;

    let mut actual = BTreeSet::new();
    walk_bundle_files(bundle_dir, bundle_dir, &mut actual)?;
    actual.remove("SHA256SUMS");

    let expected_keys: BTreeSet<String> = expected.keys().cloned().collect();
    if actual != expected_keys {
        let missing: Vec<&String> = expected_keys.difference(&actual).collect();
        let unlisted: Vec<&String> = actual.difference(&expected_keys).collect();
        return Err(AppError::input(format!(
            "Bundle inventory differs: missing {missing:?}, unlisted {unlisted:?}"
        )));
    }

    for (name, digest) in &expected {
        let path = bundle_dir.join(name);
        let actual_digest = util::sha256_file(&path)?;
        require(
            actual_digest == *digest,
            format!("SHA-256 mismatch: {name}"),
        )?;
    }

    let manifest_sha256 = util::sha256_file(&manifest_path)?;
    validate_bundle_contents(
        manifest_sha256,
        expected,
        |name| Ok(bundle_dir.join(name)),
        Some(bundle_dir),
    )
}

pub fn inspect_checkout(repo_dir: &Path) -> AppResult<BundleData> {
    require(
        repo_dir.is_dir(),
        format!(
            "Expected a repository checkout directory: {}",
            repo_dir.display()
        ),
    )?;
    let manifest_path = repo_dir.join("verification/inputs/SHA256SUMS");
    let expected = read_manifest(&manifest_path)?;

    let lean_dir = repo_dir.join("lean");
    require(
        util::is_dir_nofollow(&lean_dir),
        format!(
            "Expected a non-symlink lean/ directory in checkout: {}",
            lean_dir.display()
        ),
    )?;
    let mut current_sources = BTreeSet::new();
    walk_checkout_lean_sources(&lean_dir, &lean_dir, &mut current_sources)?;

    let listed_sources: BTreeSet<String> = expected
        .keys()
        .filter_map(|name| {
            if name.ends_with(".lean") {
                name.strip_prefix("src/")
                    .or_else(|| name.strip_prefix("examples/"))
                    .map(str::to_owned)
            } else {
                None
            }
        })
        .collect();
    if current_sources != listed_sources {
        let missing: Vec<&String> = listed_sources.difference(&current_sources).collect();
        let extra: Vec<&String> = current_sources.difference(&listed_sources).collect();
        return Err(AppError::input(format!(
            "Public Lean source inventory differs from the frozen inputs: missing {missing:?}, extra {extra:?}"
        )));
    }

    let mut hashed_paths: BTreeMap<PathBuf, String> = BTreeMap::new();
    for (name, digest) in &expected {
        let source = source_for(repo_dir, name)?;
        require(
            util::is_regular_file_nofollow(&source),
            format!(
                "Expected an ordinary non-symlink source file for {name}: {}",
                source.display()
            ),
        )?;
        let actual_digest = match hashed_paths.get(&source) {
            Some(cached) => cached.clone(),
            None => {
                let d = util::sha256_file(&source)?;
                hashed_paths.insert(source.clone(), d.clone());
                d
            }
        };
        require(
            actual_digest == *digest,
            format!("SHA-256 mismatch for {name} ({})", source.display()),
        )?;
    }

    let manifest_sha256 = util::sha256_file(&manifest_path)?;
    validate_bundle_contents(
        manifest_sha256,
        expected,
        |name| source_for(repo_dir, name),
        None,
    )
}

fn copy_file_exact_new(src: &Path, dst: &Path) -> AppResult<()> {
    let mut reader = File::open(src)
        .map_err(|e| AppError::io(Phase::InputValidation, format!("open {}", src.display()), e))?;
    let mut writer = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(dst)
        .map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("create {}", dst.display()),
                e,
            )
        })?;
    io::copy(&mut reader, &mut writer).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("copy {} to {}", src.display(), dst.display()),
            e,
        )
    })?;
    Ok(())
}

pub fn prepare_inputs(repo_dir: &Path, dest_dir: &Path) -> AppResult<BundleData> {
    match fs::symlink_metadata(dest_dir) {
        Ok(_) => {
            return Err(AppError::new(
                ErrorKind::UnsafeDestination,
                Phase::InputValidation,
                format!(
                    "Destination already exists; choose a new directory: {}",
                    dest_dir.display()
                ),
            ));
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => {
            return Err(AppError::io(
                Phase::InputValidation,
                format!("inspect destination {}", dest_dir.display()),
                e,
            ));
        }
    }

    if util::is_same_or_within(dest_dir, repo_dir) {
        return Err(AppError::new(
            ErrorKind::UnsafeDestination,
            Phase::InputValidation,
            format!(
                "Destination {} must be outside the checkout {}",
                dest_dir.display(),
                repo_dir.display()
            ),
        ));
    }

    // Validate the checkout completely before creating dest_dir.
    let checked = inspect_checkout(repo_dir)?;

    fs::create_dir(dest_dir).map_err(|e| {
        if e.kind() == io::ErrorKind::AlreadyExists {
            AppError::new(
                ErrorKind::UnsafeDestination,
                Phase::InputValidation,
                format!(
                    "Destination already exists; choose a new directory: {}",
                    dest_dir.display()
                ),
            )
        } else {
            AppError::io(
                Phase::InputValidation,
                format!("create destination {}", dest_dir.display()),
                e,
            )
        }
    })?;

    for (name, digest) in &checked.hashes {
        let src_path = source_for(repo_dir, name)?;
        require(
            util::is_regular_file_nofollow(&src_path),
            format!("Expected an ordinary source file: {}", src_path.display()),
        )?;
        let dst_path = dest_dir.join(name);
        if let Some(parent) = dst_path.parent() {
            fs::create_dir_all(parent).map_err(|e| {
                AppError::io(
                    Phase::InputValidation,
                    format!("create parent directory {}", parent.display()),
                    e,
                )
            })?;
        }
        copy_file_exact_new(&src_path, &dst_path)?;
        let copied_digest = util::sha256_file(&dst_path)?;
        require(
            copied_digest == *digest,
            format!(
                "Different from the frozen input after copy: {}",
                src_path.display()
            ),
        )?;
    }

    let manifest_src = repo_dir.join("verification/inputs/SHA256SUMS");
    let manifest_dst = dest_dir.join("SHA256SUMS");
    copy_file_exact_new(&manifest_src, &manifest_dst)?;
    let copied_manifest_sha = util::sha256_file(&manifest_dst)?;
    require(
        copied_manifest_sha == checked.manifest_sha256,
        "SHA256SUMS changed during preparation",
    )?;

    let verified = inspect_bundle(dest_dir)?;
    require(
        verified.manifest_sha256 == checked.manifest_sha256,
        "Prepared bundle manifest SHA-256 differs from checked checkout manifest",
    )?;
    Ok(verified)
}

fn collect_lean_imports(dir: &Path, needed: &mut BTreeSet<String>) -> AppResult<()> {
    let entries = fs::read_dir(dir).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("read directory {}", dir.display()),
            e,
        )
    })?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("read entry in {}", dir.display()),
                e,
            )
        })?;
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("stat {}", path.display()),
                e,
            )
        })?;
        let ft = meta.file_type();
        if ft.is_dir() {
            collect_lean_imports(&path, needed)?;
        } else if ft.is_file() {
            if path.extension().and_then(|e| e.to_str()) == Some("lean") {
                let text = fs::read_to_string(&path).map_err(|e| {
                    AppError::io(
                        Phase::InputValidation,
                        format!("read {}", path.display()),
                        e,
                    )
                })?;
                for caps in import_line_regex().captures_iter(&text) {
                    if let Some(m) = caps.get(1) {
                        needed.insert(m.as_str().to_owned());
                    }
                }
            }
        } else {
            return Err(AppError::input(format!(
                "Non-regular file encountered while scanning imports: {}",
                path.display()
            )));
        }
    }
    Ok(())
}

pub fn upstream_imports(bundle_dir: &Path, snapshot: &Snapshot) -> AppResult<BTreeSet<String>> {
    let mut needed = BTreeSet::new();
    needed.insert("Lean".to_owned());

    for tree in ["src", "examples", "case"] {
        let tree_dir = bundle_dir.join(tree);
        match fs::symlink_metadata(&tree_dir) {
            Ok(meta) if meta.file_type().is_dir() => {
                collect_lean_imports(&tree_dir, &mut needed)?;
            }
            Ok(_) => {
                return Err(AppError::input(format!(
                    "Expected a non-symlink directory for {tree}: {}",
                    tree_dir.display()
                )));
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(AppError::io(
                    Phase::InputValidation,
                    format!("stat {}", tree_dir.display()),
                    e,
                ));
            }
        }
    }

    for module in snapshot.sources.keys() {
        needed.remove(module);
    }
    for module in snapshot.example_sources.keys() {
        needed.remove(module);
    }
    Ok(needed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use std::os::unix::fs::symlink;
    use std::process::{Command, Stdio};

    struct TempDir {
        path: PathBuf,
    }

    impl TempDir {
        fn new(prefix: &str) -> Self {
            let path = std::env::temp_dir().join(util::unique_run_id(prefix));
            fs::create_dir_all(&path).expect("create temp dir");
            Self { path }
        }

        fn path(&self) -> &Path {
            &self.path
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    fn write_file(path: &Path, bytes: &[u8]) {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent");
        }
        fs::write(path, bytes).expect("write fixture file");
    }

    fn gzip_bytes(input: &[u8]) -> Vec<u8> {
        let mut child = Command::new("gzip")
            .arg("-c")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn gzip -c");
        {
            let mut stdin = child.stdin.take().expect("stdin");
            stdin.write_all(input).expect("write gzip input");
        }
        let output = child.wait_with_output().expect("wait gzip");
        assert!(output.status.success(), "gzip -c failed");
        output.stdout
    }

    fn hex40(ch: char) -> String {
        std::iter::repeat_n(ch, 40).collect()
    }

    fn hex64(ch: char) -> String {
        std::iter::repeat_n(ch, 64).collect()
    }

    /// Build a minimal valid synthetic checkout and return its root directory.
    fn build_minimal_checkout(root: &Path) -> BTreeMap<String, String> {
        let lean_rev = hex40('1');
        let mathlib_rev = hex40('2');
        let con_leche_rev = hex40('3');
        let con_ron_rev = hex40('4');

        let spec_src = b"import Mathlib.Data.Nat.Basic\ndef specProp : Prop := True\n";
        let proof_src = b"import Zygmund.Spec\npublic import all Init.Core\ntheorem myProof : specProp := trivial\n";
        let example_src = b"import Zygmund\nimport Mathlib.Analysis.Normed.Field.Basic\n";
        let challenge_src = b"import Zygmund.Spec\n";
        let solution_src = b"import Zygmund\n";
        let inspect_src = b"import Lean\n";
        let pub_iface_src = b"import Zygmund\n";
        let toolchain = b"leanprover/lean4:v4.36.0\n";
        let lakefile = b"name = \"zygmund\"\n";
        let lake_manifest = serde_json::json!({
            "version": "1.3.0",
            "packagesDir": ".lake/packages",
            "packages": [
                {
                    "name": "mathlib",
                    "type": "git",
                    "rev": mathlib_rev,
                    "url": "https://github.com/leanprover-community/mathlib4.git"
                }
            ]
        })
        .to_string();

        let pin_json = serde_json::json!({
            "toolchain": EXPECTED_TOOLCHAIN,
            "lean_revision": lean_rev,
            "mathlib_revision": mathlib_rev,
            "checkers": {
                "con-leche": {
                    "url": "https://github.com/leanprover/con-leche.git",
                    "revision": con_leche_rev
                },
                "con-ron": {
                    "url": "https://github.com/leanprover/con-ron.git",
                    "revision": con_ron_rev
                }
            }
        })
        .to_string();

        let comparator_json = serde_json::json!({
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "definition_names": [],
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "theorem_names": ["ZygmundChecked.Main"]
        })
        .to_string();

        let targets_json = serde_json::json!({
            "imports": ["Zygmund"],
            "targets": [
                {
                    "contract": "Zygmund.Spec.Main",
                    "export": "ZygmundChecked.Main",
                    "proof": "myProof",
                    "proof_module": "Zygmund"
                }
            ]
        })
        .to_string();

        let axioms_json = serde_json::json!({
            "ZygmundChecked.Main": ["Classical.choice", "propext"]
        })
        .to_string();

        let controls_json = serde_json::json!({
            "positive": { "target": "addition_commutes", "exit": 0 },
            "statement-mismatch": { "target": "addition_commutes", "exit": 1 },
            "definition-mismatch": { "target": "compareFixture", "exit": 1 }
        })
        .to_string();

        let identities_json = serde_json::json!({
            "Zygmund.Spec.Main": {
                "module": "Zygmund.Spec",
                "type_sha256": hex64('a'),
                "definition_sha256": hex64('b'),
                "projectReferences": [],
                "axioms": []
            }
        })
        .to_string();
        let identities_gz = gzip_bytes(identities_json.as_bytes());
        let builtin_roots = b"propext\nClassical.choice\nQuot.sound\n";
        let dummy_ndjson = b"{\"meta\":{}}\n";

        let spec_sha = util::sha256_bytes(spec_src);
        let proof_sha = util::sha256_bytes(proof_src);
        let example_sha = util::sha256_bytes(example_src);
        let challenge_sha = util::sha256_bytes(challenge_src);
        let solution_sha = util::sha256_bytes(solution_src);
        let inspect_sha = util::sha256_bytes(inspect_src);
        let pub_iface_sha = util::sha256_bytes(pub_iface_src);
        let targets_sha = util::sha256_str(&targets_json);
        let lake_manifest_sha = util::sha256_str(&lake_manifest);

        let snapshot_json = serde_json::json!({
            "targets_sha256": targets_sha,
            "lake_manifest_sha256": lake_manifest_sha,
            "sources": {
                "Zygmund": proof_sha,
                "Zygmund.Spec": spec_sha
            },
            "example_sources": {
                "ZygmundExamples": example_sha
            },
            "specification_sources": {
                "Zygmund.Spec": spec_sha
            },
            "specification_declarations": 1,
            "replay_roots": ["Zygmund"],
            "warnings_as_errors": ["Zygmund", "Zygmund.Spec"],
            "comparison_sources": {
                "Challenge": challenge_sha,
                "Solution": solution_sha,
                "Inspect": inspect_sha,
                "PublicInterface": pub_iface_sha
            }
        })
        .to_string();

        // Write checkout files
        write_file(&root.join("lean/Zygmund.lean"), proof_src);
        write_file(&root.join("lean/Zygmund/Spec.lean"), spec_src);
        write_file(&root.join("lean/ZygmundExamples.lean"), example_src);
        write_file(&root.join("lean/lean-toolchain"), toolchain);
        write_file(&root.join("lean/lakefile.toml"), lakefile);
        write_file(
            &root.join("lean/lake-manifest.json"),
            lake_manifest.as_bytes(),
        );

        write_file(
            &root.join("verification/comparator/comparator.json"),
            comparator_json.as_bytes(),
        );
        write_file(
            &root.join("verification/comparator/TARGETS.json"),
            targets_json.as_bytes(),
        );
        write_file(
            &root.join("verification/comparator/AXIOMS.json"),
            axioms_json.as_bytes(),
        );
        write_file(
            &root.join("verification/comparator/CONTROL-EXPECTED.json"),
            controls_json.as_bytes(),
        );
        write_file(
            &root.join("verification/comparator/spec-identities.json.gz"),
            &identities_gz,
        );
        write_file(
            &root.join("verification/comparator/builtin-roots.txt"),
            builtin_roots,
        );
        write_file(
            &root.join("verification/comparator/Challenge.lean"),
            challenge_src,
        );
        write_file(
            &root.join("verification/comparator/Solution.lean"),
            solution_src,
        );
        write_file(
            &root.join("verification/comparator/Inspect.lean"),
            inspect_src,
        );
        write_file(
            &root.join("verification/comparator/PublicInterface.lean"),
            pub_iface_src,
        );
        for key in CONTROLS {
            for role in ["Challenge", "Solution"] {
                write_file(
                    &root.join(format!(
                        "verification/comparator/controls/{key}/{role}.ndjson"
                    )),
                    dummy_ndjson,
                );
            }
        }

        write_file(
            &root.join("verification/inputs/PIN.json"),
            pin_json.as_bytes(),
        );
        write_file(
            &root.join("verification/inputs/SNAPSHOT.json"),
            snapshot_json.as_bytes(),
        );

        let bundle_entries = [
            "PIN.json",
            "SNAPSHOT.json",
            "case/AXIOMS.json",
            "case/CONTROL-EXPECTED.json",
            "case/Challenge.lean",
            "case/Inspect.lean",
            "case/PublicInterface.lean",
            "case/Solution.lean",
            "case/TARGETS.json",
            "case/builtin-roots.txt",
            "case/comparator.json",
            "case/controls/definition-mismatch/Challenge.ndjson",
            "case/controls/definition-mismatch/Solution.ndjson",
            "case/controls/positive/Challenge.ndjson",
            "case/controls/positive/Solution.ndjson",
            "case/controls/statement-mismatch/Challenge.ndjson",
            "case/controls/statement-mismatch/Solution.ndjson",
            "case/spec-identities.json.gz",
            "examples/ZygmundExamples.lean",
            "spec/Zygmund/Spec.lean",
            "spec/lake-manifest.json",
            "spec/lakefile.toml",
            "spec/lean-toolchain",
            "src/Zygmund.lean",
            "src/Zygmund/Spec.lean",
            "src/lake-manifest.json",
            "src/lakefile.toml",
            "src/lean-toolchain",
        ];

        let mut manifest_lines = Vec::new();
        let mut hashes = BTreeMap::new();
        for name in bundle_entries {
            let src = source_for(root, name).expect("valid fixture source");
            let digest = util::sha256_file(&src).expect("sha256");
            manifest_lines.push(format!("{digest}  {name}"));
            hashes.insert(name.to_owned(), digest);
        }
        let manifest_text = manifest_lines.join("\n") + "\n";
        write_file(
            &root.join("verification/inputs/SHA256SUMS"),
            manifest_text.as_bytes(),
        );
        hashes
    }

    fn rewrite_bundle_manifest(bundle_dir: &Path) {
        let mut files = BTreeSet::new();
        walk_bundle_files(bundle_dir, bundle_dir, &mut files).expect("walk");
        files.remove("SHA256SUMS");
        let mut lines = Vec::new();
        for name in files {
            let digest = util::sha256_file(&bundle_dir.join(&name)).expect("hash");
            lines.push(format!("{digest}  {name}"));
        }
        write_file(
            &bundle_dir.join("SHA256SUMS"),
            (lines.join("\n") + "\n").as_bytes(),
        );
    }

    #[test]
    fn lean_name_and_list_validation() {
        assert!(validate_lean_name("Zygmund.Spec", "t").is_ok());
        assert!(validate_lean_name("_foo.bar'1", "t").is_ok());
        assert!(validate_lean_name("", "t").is_err());
        assert!(validate_lean_name("1abc", "t").is_err());
        assert!(validate_lean_name("A..B", "t").is_err());
        assert!(validate_lean_name("A.B\n", "t").is_err());
        assert!(validate_lean_name("A B", "t").is_err());

        assert!(validate_name_list(&[], "empty").is_err());
        assert!(validate_name_list(&["A".into(), "A".into()], "dup").is_err());
        assert!(validate_name_list(&["A".into(), "B.C".into()], "ok").is_ok());
    }

    #[test]
    fn parse_axioms_handles_all_formats_and_rejects_duplicates() {
        let sample = "\
'ZygmundChecked.A' depends on axioms: [propext, Classical.choice, Quot.sound]
'ZygmundChecked.B' depends on axioms:
  [Quot.sound,
   propext]
'ZygmundChecked.C' does not depend on any axioms
unrelated log line
";
        let parsed = parse_axioms(sample).expect("parse axioms");
        assert_eq!(
            parsed.get("ZygmundChecked.A"),
            Some(&vec![
                "Classical.choice".to_owned(),
                "Quot.sound".to_owned(),
                "propext".to_owned(),
            ])
        );
        assert_eq!(
            parsed.get("ZygmundChecked.B"),
            Some(&vec!["Quot.sound".to_owned(), "propext".to_owned()])
        );
        assert_eq!(parsed.get("ZygmundChecked.C"), Some(&Vec::new()));

        let dup = "\
'ZygmundChecked.A' does not depend on any axioms
'ZygmundChecked.A' depends on axioms: [propext]
";
        assert!(parse_axioms(dup).is_err());
    }

    #[test]
    fn read_manifest_rejects_bad_rows_and_symlinks() {
        let tmp = TempDir::new("manifest-test");
        let m = tmp.path().join("SHA256SUMS");

        // Valid
        write_file(&m, format!("{}  PIN.json\n", hex64('a')).as_bytes());
        assert_eq!(read_manifest(&m).expect("valid").len(), 1);

        // Empty
        write_file(&m, b"");
        assert!(read_manifest(&m).is_err());

        // Self entry
        write_file(&m, format!("{}  SHA256SUMS\n", hex64('a')).as_bytes());
        assert!(read_manifest(&m).is_err());

        // Duplicate
        write_file(
            &m,
            format!("{}  PIN.json\n{}  PIN.json\n", hex64('a'), hex64('b')).as_bytes(),
        );
        assert!(read_manifest(&m).is_err());

        // Uppercase hex
        write_file(&m, format!("{}  PIN.json\n", hex64('A')).as_bytes());
        assert!(read_manifest(&m).is_err());

        // Path traversal
        write_file(&m, format!("{}  ../escape\n", hex64('a')).as_bytes());
        assert!(read_manifest(&m).is_err());

        // Symlink manifest rejected
        let link = tmp.path().join("LINK_SUMS");
        write_file(&m, format!("{}  PIN.json\n", hex64('a')).as_bytes());
        symlink(&m, &link).expect("symlink");
        assert!(read_manifest(&link).is_err());
    }

    #[test]
    fn checkout_prepare_bundle_roundtrip_and_upstream_imports() {
        let tmp = TempDir::new("bundle-roundtrip");
        let repo = tmp.path().join("repo with spaces");
        let dest = tmp.path().join("prepared bundle");
        let expected_hashes = build_minimal_checkout(&repo);

        // .lake is allowed inside a checkout's lean/ directory.
        write_file(&repo.join("lean/.lake/build/ignored.lean"), b"-- ignored\n");

        let checked = inspect_checkout(&repo).expect("inspect checkout");
        assert_eq!(checked.hashes.len(), expected_hashes.len());
        assert_eq!(checked.targets, vec!["ZygmundChecked.Main"]);
        assert_eq!(checked.identities.len(), 1);

        let prepared = prepare_inputs(&repo, &dest).expect("prepare inputs");
        assert_eq!(prepared.manifest_sha256, checked.manifest_sha256);
        assert_eq!(prepared.hashes, checked.hashes);
        assert!(!dest.join("src/.lake").exists());

        // Upstream imports scan
        let imports = upstream_imports(&dest, &prepared.snapshot).expect("upstream imports");
        assert!(imports.contains("Lean"));
        assert!(imports.contains("Mathlib.Data.Nat.Basic"));
        assert!(imports.contains("Init.Core"));
        assert!(imports.contains("Mathlib.Analysis.Normed.Field.Basic"));
        assert!(!imports.contains("Zygmund"));
        assert!(!imports.contains("Zygmund.Spec"));
        assert!(!imports.contains("ZygmundExamples"));
    }

    #[test]
    fn prepare_rejects_existing_and_in_repo_destinations_and_bad_checkout() {
        let tmp = TempDir::new("prepare-safety");
        let repo = tmp.path().join("repo");
        build_minimal_checkout(&repo);

        // Destination inside repo rejected
        let inside = repo.join("out");
        let err = prepare_inputs(&repo, &inside).unwrap_err();
        assert_eq!(err.kind, ErrorKind::UnsafeDestination);
        assert!(!inside.exists());

        // Existing destination preserved untouched
        let existing = tmp.path().join("existing");
        write_file(&existing.join("keep.txt"), b"original");
        let err = prepare_inputs(&repo, &existing).unwrap_err();
        assert_eq!(err.kind, ErrorKind::UnsafeDestination);
        assert_eq!(
            fs::read(existing.join("keep.txt")).expect("keep"),
            b"original"
        );

        // Broken symlink at destination rejected
        let broken = tmp.path().join("broken-link");
        symlink(tmp.path().join("nonexistent-target"), &broken).expect("broken symlink");
        let err = prepare_inputs(&repo, &broken).unwrap_err();
        assert_eq!(err.kind, ErrorKind::UnsafeDestination);

        // Bad checkout fails BEFORE creating dest_dir
        write_file(&repo.join("lean/Extra.lean"), b"-- extra\n");
        let fresh = tmp.path().join("should-not-exist");
        assert!(prepare_inputs(&repo, &fresh).is_err());
        assert!(!fresh.exists());
    }

    #[test]
    fn inspect_bundle_rejects_tampering_symlinks_and_cross_check_failures() {
        let tmp = TempDir::new("bundle-neg");
        let repo = tmp.path().join("repo");
        build_minimal_checkout(&repo);

        // 1. Tampered file fails SHA-256 check
        let b1 = tmp.path().join("b1");
        prepare_inputs(&repo, &b1).expect("prepare b1");
        write_file(&b1.join("case/builtin-roots.txt"), b"changed\n");
        assert!(inspect_bundle(&b1).is_err());

        // 2. Unlisted file fails inventory check
        let b2 = tmp.path().join("b2");
        prepare_inputs(&repo, &b2).expect("prepare b2");
        write_file(&b2.join("extra.txt"), b"unlisted");
        let err = inspect_bundle(&b2).unwrap_err();
        assert!(err.message.contains("extra.txt"));

        // 3. Symlink bundle root rejected
        let b3 = tmp.path().join("b3");
        prepare_inputs(&repo, &b3).expect("prepare b3");
        let b3_link = tmp.path().join("b3-link");
        symlink(&b3, &b3_link).expect("symlink");
        assert!(inspect_bundle(&b3_link).is_err());

        // 4. Symlink inside bundle rejected
        let b4 = tmp.path().join("b4");
        prepare_inputs(&repo, &b4).expect("prepare b4");
        symlink(b4.join("PIN.json"), b4.join("evil-link")).expect("symlink");
        assert!(inspect_bundle(&b4).is_err());

        // 5. Empty src/.lake directory rejected even with valid manifest
        let b5 = tmp.path().join("b5");
        prepare_inputs(&repo, &b5).expect("prepare b5");
        fs::create_dir(b5.join("src/.lake")).expect("mkdir .lake");
        assert!(inspect_bundle(&b5).is_err());

        // 6. Spec and src copy divergence rejected even when SHA256SUMS is updated
        let b6 = tmp.path().join("b6");
        prepare_inputs(&repo, &b6).expect("prepare b6");
        write_file(&b6.join("spec/Zygmund/Spec.lean"), b"-- altered spec\n");
        rewrite_bundle_manifest(&b6);
        assert!(inspect_bundle(&b6).is_err());

        // 7. enable_nanoda: true rejected even when SHA256SUMS is updated
        let b7 = tmp.path().join("b7");
        prepare_inputs(&repo, &b7).expect("prepare b7");
        let bad_comp = serde_json::json!({
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "definition_names": [],
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "theorem_names": ["ZygmundChecked.Main"],
            "enable_nanoda": true
        })
        .to_string();
        write_file(&b7.join("case/comparator.json"), bad_comp.as_bytes());
        rewrite_bundle_manifest(&b7);
        assert!(inspect_bundle(&b7).is_err());

        // 8. Symlink Lean file inside checkout rejected
        let repo_link = tmp.path().join("repo-symlink");
        build_minimal_checkout(&repo_link);
        fs::remove_file(repo_link.join("lean/Zygmund.lean")).expect("rm");
        symlink(
            repo_link.join("lean/Zygmund/Spec.lean"),
            repo_link.join("lean/Zygmund.lean"),
        )
        .expect("symlink");
        assert!(inspect_checkout(&repo_link).is_err());
    }
}
