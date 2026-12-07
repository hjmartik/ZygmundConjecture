use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Component, Path, PathBuf};

use serde::Serialize;
use serde_json::{Map, Value};

use crate::bundle::BundleData;
use crate::error::{AppError, AppResult, Phase};
use crate::provision::{ProvisionReceipt, REQUIRED_TOOLCHAIN_BINS};
use crate::util;
use crate::verify::KERNELS;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum AnchorSource {
    Explicit,
    Checkout,
    None,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum ReferenceStatus {
    Pending,
    Unavailable,
    Available,
    Matched,
    Mismatch,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
struct PublishedLinuxReference {
    input_manifest_sha256: String,
    challenge_sha256: String,
    solution_sha256: String,
    targets: Vec<String>,
    receipt_path: String,
    receipt_sha256: String,
}

#[derive(Debug, Clone)]
pub struct ResolvedIdentity {
    pub manifest_sha256: String,
    pub anchor_source: AnchorSource,
    pub initial_reference_status: ReferenceStatus,
    published_reference: Option<PublishedLinuxReference>,
}

fn validate_explicit_manifest(
    bundle: &BundleData,
    expect_manifest: Option<&str>,
) -> AppResult<bool> {
    match expect_manifest {
        Some(hex) => {
            if !util::is_hex64(hex) {
                return Err(AppError::cli(format!(
                    "Invalid --expect-manifest value {hex:?}: expected 64 lowercase hexadecimal characters"
                )));
            }
            if hex != bundle.manifest_sha256 {
                return Err(AppError::input(format!(
                    "Input manifest SHA-256 mismatch: expected {hex}, actual {}",
                    bundle.manifest_sha256
                )));
            }
            Ok(true)
        }
        None => Ok(false),
    }
}

fn extract_export_hashes(obj: &Map<String, Value>, label: &str) -> AppResult<(String, String)> {
    if let (Some(exports), Some(pair)) = (obj.get("exports"), obj.get("export_pair"))
        && exports != pair
    {
        return Err(AppError::input(format!(
            "Conflicting exports and export_pair in {label}"
        )));
    }
    let exports_val = obj
        .get("exports")
        .or_else(|| obj.get("export_pair"))
        .ok_or_else(|| AppError::input(format!("Missing exports/export_pair in {label}")))?;
    let exports = exports_val
        .as_object()
        .ok_or_else(|| AppError::input(format!("Malformed exports/export_pair in {label}")))?;

    let read_role = |role: &str| -> AppResult<String> {
        let entry = exports
            .get(role)
            .and_then(Value::as_object)
            .ok_or_else(|| AppError::input(format!("Missing {role} export entry in {label}")))?;
        let sha = entry
            .get("sha256")
            .and_then(Value::as_str)
            .ok_or_else(|| AppError::input(format!("Missing {role}.sha256 in {label}")))?;
        if !util::is_hex64(sha) {
            return Err(AppError::input(format!(
                "Invalid {role}.sha256 in {label}: {sha:?}"
            )));
        }
        Ok(sha.to_owned())
    };

    Ok((read_role("Challenge")?, read_role("Solution")?))
}

fn resolve_regular_file_no_symlinks(root: &Path, rel: &Path) -> AppResult<PathBuf> {
    let components: Vec<Component<'_>> = rel.components().collect();
    if components.is_empty() {
        return Err(AppError::input("Empty relative receipt path"));
    }
    let mut cur = root.to_path_buf();
    for (idx, comp) in components.iter().enumerate() {
        match comp {
            Component::Normal(seg) => cur.push(seg),
            _ => {
                return Err(AppError::input(format!(
                    "Unsafe path component in {}",
                    rel.display()
                )));
            }
        }
        let meta = fs::symlink_metadata(&cur).map_err(|e| {
            AppError::input(format!(
                "Published receipt path {} is not accessible ({}): {e}",
                rel.display(),
                cur.display()
            ))
        })?;
        let ft = meta.file_type();
        let is_last = idx + 1 == components.len();
        if is_last {
            if !ft.is_file() {
                return Err(AppError::input(format!(
                    "Published receipt must be a regular non-symlink file: {}",
                    rel.display()
                )));
            }
        } else if !ft.is_dir() {
            return Err(AppError::input(format!(
                "Published receipt traverses a non-directory or symlink component: {}",
                cur.display()
            )));
        }
    }
    Ok(cur)
}

pub const VERIFICATION_POLICY: &str = "zygmund-linux-paranoid-v1";

// Identities of the reviewed public Python driver and its companion scripts.
const PYTHON_VERIFY_SHA256: &str =
    "3d75c6b7ab722ea447194cf90b55f8bdc62a093a95f8f83a44ff0b31e3a8622c";
const PYTHON_BUNDLE_SHA256: &str =
    "1d6c1194db82c26a94ebf9b6eaea71fff64960e6132aec713e59d2f17d7d1154";
const PYTHON_PROVISION_SHA256: &str =
    "2c94df46af91d102ff1f869cbb00b3cc980d08ea016bf7fc2ce7d3cd96284e74";
const EVIDENCE: &[&str] = &[
    "commands.jsonl",
    "controls.json",
    "ordinary-replay.json",
    "spec-fingerprint-readback.json",
    "solution-axioms.json",
    "export-pair.json",
];

fn receipt_field(condition: bool, field: &str) -> AppResult<()> {
    if condition {
        Ok(())
    } else {
        Err(AppError::input(format!(
            "Published Linux reference has invalid or missing {field}"
        )))
    }
}

fn digest_string<'a>(value: &'a Value, field: &str) -> AppResult<&'a str> {
    value.as_str().filter(|s| util::is_hex64(s)).ok_or_else(|| {
        AppError::input(format!(
            "Published Linux reference requires a SHA-256 in {field}"
        ))
    })
}

fn bound_text(path: &Path, expected: &str) -> AppResult<String> {
    let bytes = fs::read(path).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("read {}", path.display()),
            e,
        )
    })?;
    let actual = util::sha256_bytes(&bytes);
    if actual != expected {
        return Err(AppError::input(format!(
            "Published Linux evidence SHA-256 mismatch for {}: expected {expected}, actual {actual}",
            path.display()
        )));
    }
    String::from_utf8(bytes).map_err(|e| {
        AppError::input(format!(
            "Invalid UTF-8 in published evidence {}: {e}",
            path.display()
        ))
    })
}

fn validate_driver(receipt: &Value, tools: &Value) -> AppResult<()> {
    if receipt.get("schema_version").is_none() && receipt.get("run_kind").is_none() {
        let scripts = &tools["verification_scripts"];
        receipt_field(
            scripts["verify_guest.py"] == PYTHON_VERIFY_SHA256
                && scripts["bundle.py"] == PYTHON_BUNDLE_SHA256
                && tools["provisioning_script_sha256"] == PYTHON_PROVISION_SHA256,
            "reviewed public Python verification script identities",
        )
    } else {
        receipt_field(
            receipt["schema_version"] == 1 && receipt["run_kind"] == "native-linux",
            "native Linux run kind and receipt schema",
        )?;
        receipt_field(
            receipt["verification_policy"] == VERIFICATION_POLICY,
            "verification_policy",
        )?;
        let verifier = &receipt["verifier"];
        receipt_field(
            verifier["name"] == "zygmund-verify"
                && verifier["version"].as_str().is_some_and(|s| !s.is_empty())
                && verifier["executable"]
                    .as_str()
                    .is_some_and(|s| Path::new(s).is_absolute()),
            "verifier identity",
        )?;
        digest_string(&verifier["sha256"], "verifier.sha256")?;
        receipt_field(
            tools["verifier"] == *verifier,
            "consistent verifier executable identity",
        )?;
        Ok(())
    }
}

// Historical receipts describe another filesystem. Normalize their recorded absolute
// paths lexically, without looking up paths or following symlinks on this host.
fn recorded_absolute_path(path: &str) -> Option<PathBuf> {
    let path = Path::new(path);
    if !path.is_absolute() || path.as_os_str().as_encoded_bytes().contains(&0) {
        return None;
    }
    let mut normalized = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                normalized.pop();
            }
            _ => normalized.push(component.as_os_str()),
        }
    }
    Some(normalized)
}

fn validate_tool_pins(
    receipt: &Value,
    tools: &Value,
    provision: &ProvisionReceipt,
    installation: &str,
    bundle: &BundleData,
) -> AppResult<()> {
    let expected_lean = util::expected_lean_version_from_toolchain(&bundle.pins.toolchain)?;
    receipt_field(
        provision.bundle_manifest_sha256 == bundle.manifest_sha256
            && provision.platform["system"] == "Linux"
            && provision.platform["machine"] == receipt["platform"]["machine"]
            && provision
                .lean
                .contains(&format!("version {expected_lean},"))
            && provision
                .lean
                .contains(&format!("commit {},", bundle.pins.lean_revision)),
        "provisioned edition, Linux platform or Lean compiler pin",
    )?;
    let packages: BTreeMap<_, _> = bundle
        .lock
        .packages
        .iter()
        .map(|p| (p.name.clone(), p.rev.clone()))
        .collect();
    receipt_field(
        provision.package_revisions == packages
            && provision.package_revisions.get("mathlib") == Some(&bundle.pins.mathlib_revision)
            && util::is_hex64(&provision.mathlib_manifest_sha256),
        "provisioned package lock and Mathlib pin",
    )?;
    if receipt.get("schema_version").is_some() {
        receipt_field(
            receipt["provision"]["receipt_sha256"] == installation
                && receipt["provision"]["commands_sha256"] == provision.commands_sha256,
            "Rust provisioning receipt and journal bindings",
        )?;
    }
    receipt_field(
        tools["provisioning_script_sha256"]
            == serde_json::to_value(&provision.provisioning_script_sha256)
                .expect("serialize script hash")
            && util::is_hex64(&provision.commands_sha256),
        "provisioning script and journal identities",
    )?;
    let bundled = &tools["toolchain"];
    receipt_field(
        bundled
            .as_object()
            .is_some_and(|e| e.len() == REQUIRED_TOOLCHAIN_BINS.len()),
        "complete bundled executable identities",
    )?;
    for name in REQUIRED_TOOLCHAIN_BINS {
        digest_string(&bundled[*name], &format!("prepared_tools.toolchain.{name}"))?;
    }
    let lean_prefix = recorded_absolute_path(&provision.lean_prefix)
        .filter(|path| path.parent().is_some())
        .ok_or_else(|| {
            AppError::input(
                "Published Linux provisioning receipt has an invalid absolute Lean prefix",
            )
        })?;
    let standalone = &tools["standalone"];
    receipt_field(
        provision.checkers.len() == bundle.pins.checkers.len()
            && standalone
                .as_object()
                .is_some_and(|e| e.len() == bundle.pins.checkers.len()),
        "complete standalone executable identities",
    )?;
    for (name, pin) in &bundle.pins.checkers {
        let prepared = &standalone[name];
        let record = provision.checkers.get(name).ok_or_else(|| {
            AppError::input(format!(
                "Published Linux provisioning receipt is missing {name}"
            ))
        })?;
        receipt_field(
            record.revision == pin.revision
                && record.url == pin.url
                && prepared["revision"] == pin.revision
                && prepared["sha256"] == record.sha256
                && recorded_absolute_path(&record.executable).is_some_and(|path| {
                    path.parent().is_some() && path != lean_prefix.join("bin").join(name)
                })
                && util::is_hex64(&record.sha256)
                && util::is_hex64(&record.lock_sha256),
            &format!("provisioned {name} source pin and standalone executable identity"),
        )?;
    }
    let bwrap = &tools["bubblewrap"];
    digest_string(&bwrap["sha256"], "prepared_tools.bubblewrap.sha256")?;
    receipt_field(
        bwrap["path"]
            .as_str()
            .is_some_and(|s| Path::new(s).is_absolute())
            && bwrap["version"]
                .as_str()
                .is_some_and(|s| s.starts_with("bubblewrap ")),
        "Bubblewrap path and version",
    )
}

fn validate_export_pair(
    receipt: &Value,
    claimed: &(String, String),
    bundle: &BundleData,
) -> AppResult<()> {
    let pair = &receipt["export_pair"];
    let roots: Vec<_> = bundle.targets.iter().chain(&bundle.builtin_roots).collect();
    let roots = serde_json::to_value(roots).expect("serialize export roots");
    receipt_field(
        pair.as_object().is_some_and(|entries| entries.len() == 2),
        "receipt export pair",
    )?;
    for (role, digest) in [("Challenge", &claimed.0), ("Solution", &claimed.1)] {
        let entry = &pair[role];
        receipt_field(
            entry["sha256"] == *digest
                && entry["bytes"].as_u64().is_some_and(|n| n > 0)
                && entry["roots"] == roots,
            &format!("{role} export identity, size or complete roots"),
        )?;
    }
    Ok(())
}

fn validate_verdicts(
    receipt: &Value,
    claimed: &(String, String),
    bundle: &BundleData,
) -> AppResult<()> {
    let verdicts = &receipt["verdicts"];
    receipt_field(
        verdicts
            .as_object()
            .is_some_and(|v| v.len() == 1 + bundle.pins.checkers.len()),
        "required checker verdicts",
    )?;
    let mut justified = bundle.targets.clone();
    justified.sort_unstable();
    let justified = serde_json::to_value(justified).expect("serialize justified targets");
    for name in std::iter::once("comparator").chain(bundle.pins.checkers.keys().map(String::as_str))
    {
        let verdict = &verdicts[name];
        receipt_field(
            verdict["challenge_sha256"] == claimed.0 && verdict["solution_sha256"] == claimed.1,
            &format!("{name} verdict export bindings"),
        )?;
        if name == "comparator" {
            let kernels = &verdict["kernels"];
            receipt_field(
                verdict.get("rejection").is_none()
                    && verdict.get("exit").is_none_or(|exit| *exit == 0)
                    && kernels
                        .as_object()
                        .is_some_and(|k| k.len() == KERNELS.len())
                    && KERNELS.iter().all(|(name, _)| kernels[*name] == true),
                "all six paranoid Comparator kernel acceptances",
            )?;
        } else {
            receipt_field(
                verdict["exit"] == 0 && verdict["justified"] == justified,
                &format!("{name} success and complete justified target list"),
            )?;
        }
    }
    Ok(())
}

fn validate_control_verdicts(controls: &Value, bundle: &BundleData) -> AppResult<()> {
    let expected_count =
        (bundle.pins.checkers.len() + 1) * (bundle.controls.len() + 1) + KERNELS.len() - 1;
    receipt_field(
        controls
            .as_object()
            .is_some_and(|v| v.len() == expected_count),
        "complete checker control outcomes",
    )?;
    let verify_pair = |row: &Value, fixture: &str, label: &str| {
        let source_fixture = if fixture == "admitted-proof" {
            "positive"
        } else {
            fixture
        };
        let challenge = &bundle.hashes[&format!("case/controls/{source_fixture}/Challenge.ndjson")];
        let solution = if fixture == "admitted-proof" {
            challenge
        } else {
            &bundle.hashes[&format!("case/controls/{source_fixture}/Solution.ndjson")]
        };
        receipt_field(
            row["challenge_sha256"] == *challenge && row["solution_sha256"] == *solution,
            &format!("{label} control export binding"),
        )
    };
    for fixture in bundle
        .controls
        .keys()
        .map(String::as_str)
        .chain(["admitted-proof"])
    {
        let label = format!("comparator-{fixture}");
        let comparator = &controls[&label];
        verify_pair(comparator, fixture, &label)?;
        let rejection = match fixture {
            "positive" => None,
            "statement-mismatch" => Some(format!(
                "error: Challenge and solution theorem statement do not match: '{}'",
                bundle.controls[fixture].target,
            )),
            "definition-mismatch" => Some(
                "error: Const does not match between challenge and target 'compareFixtureValue'"
                    .to_owned(),
            ),
            "admitted-proof" => Some("error: Illegal axiom detected: 'sorryAx'".to_owned()),
            _ => {
                return Err(AppError::input(format!(
                    "Unknown published control fixture {fixture}"
                )));
            }
        };
        let kernels = &comparator["kernels"];
        receipt_field(
            comparator["rejection"].as_str() == rejection.as_deref()
                && kernels
                    .as_object()
                    .is_some_and(|v| v.len() == KERNELS.len())
                && KERNELS.iter().all(|(name, _)| {
                    kernels[*name]
                        .as_bool()
                        .is_some_and(|ok| fixture != "positive" || ok)
                }),
            &format!("{label} expected control verdict"),
        )?;
        for checker in bundle.pins.checkers.keys() {
            let label = format!("{checker}-{fixture}");
            let row = &controls[&label];
            verify_pair(row, fixture, &label)?;
            let expected = if fixture == "admitted-proof" {
                2
            } else {
                bundle.controls[fixture].exit
            };
            let justified = match fixture {
                "positive" => {
                    row["justified"] == serde_json::json!([bundle.controls[fixture].target])
                }
                "admitted-proof" => row["justified"].as_array().is_some_and(Vec::is_empty),
                _ => row["justified"].as_array().is_some(),
            };
            receipt_field(
                row["exit"] == expected && justified,
                &format!("{label} expected control verdict"),
            )?;
        }
    }
    for &(failed, bin) in KERNELS.iter().filter(|(name, _)| *name != "Lean default") {
        let label = format!("comparator-process-failure-{bin}");
        let row = &controls[&label];
        verify_pair(row, "positive", &label)?;
        let kernels = &row["kernels"];
        receipt_field(
            kernels
                .as_object()
                .is_some_and(|v| v.len() == KERNELS.len())
                && KERNELS
                    .iter()
                    .all(|(name, _)| kernels[*name] == (*name != failed)),
            &format!("{label} expected isolated kernel failure"),
        )?;
    }
    Ok(())
}

fn validate_command_journal(journal: &str, bwrap: &Value, bundle: &BundleData) -> AppResult<()> {
    let mut commands = BTreeMap::new();
    for line in journal.lines() {
        let row = util::parse_json_strict(line, "published commands.jsonl")?;
        let name = row["label"]
            .as_str()
            .ok_or_else(|| AppError::input("Published command journal row has no label"))?;
        let exit = row["exit"].as_i64();
        receipt_field(
            exit.is_some() && exit == row["expected_exit"].as_i64(),
            &format!("successful expected exit for journal command {name}"),
        )?;
        digest_string(&row["log_sha256"], &format!("{name} journal log identity"))?;
        receipt_field(
            !commands.contains_key(name),
            &format!("unique journal command {name}"),
        )?;
        commands.insert(name.to_owned(), row);
    }
    let command_args = |name: &str, exit: i64| -> AppResult<&[Value]> {
        let row = commands.get(name).filter(|row| row["exit"] == exit);
        row.and_then(|row| row["argv"].as_array())
            .map(Vec::as_slice)
            .ok_or_else(|| {
                AppError::input(format!(
                    "Published Linux journal lacks {name} with exit {exit}"
                ))
            })
    };
    let sandbox_args = [
        "--unshare-all",
        "--unshare-user",
        "--disable-userns",
        "--die-with-parent",
        "--new-session",
        "--cap-drop",
        "ALL",
        "--clearenv",
    ];
    let sandboxed = |args: &[Value]| {
        args.first() == Some(&bwrap["path"])
            && args
                .get(1..=sandbox_args.len())
                .is_some_and(|flags| flags == sandbox_args)
    };
    let boundary = command_args("sandbox-boundary", 0)?;
    receipt_field(
        sandboxed(boundary) && boundary.iter().any(|arg| *arg == "sandbox-probe"),
        "successful Bubblewrap isolation boundary probe",
    )?;
    let comparator = command_args("comparator", 0)?;
    receipt_field(
        comparator
            .get(1..3)
            .is_some_and(|flags| flags == ["comparator", "--paranoid"])
            && comparator.iter().any(|a| *a == "--challenge-from-export")
            && comparator.iter().any(|a| *a == "--solution-from-export"),
        "successful paranoid Comparator export command",
    )?;
    for checker in bundle.pins.checkers.keys() {
        let args = command_args(checker, 0)?;
        receipt_field(
            sandboxed(args)
                && args.iter().any(|a| *a == "--verified")
                && args.iter().any(|a| *a == "--compare"),
            &format!("sandboxed {checker} verified comparison command"),
        )?;
        for (fixture, expected) in &bundle.controls {
            command_args(&format!("{checker}-{fixture}"), i64::from(expected.exit))?;
        }
        command_args(&format!("{checker}-admitted-proof"), 2)?;
    }
    for (fixture, expected) in &bundle.controls {
        command_args(&format!("comparator-{fixture}"), i64::from(expected.exit))?;
    }
    command_args("comparator-admitted-proof", 1)?;
    for (_, bin) in KERNELS.iter().filter(|(name, _)| *name != "Lean default") {
        command_args(&format!("comparator-process-failure-{bin}"), 1)?;
    }
    Ok(())
}

fn parse_independent_linux_object(
    repo_dir: &Path,
    bundle: &BundleData,
    ind_obj: &Map<String, Value>,
    checkout_manifest_present: bool,
) -> AppResult<(ReferenceStatus, Option<PublishedLinuxReference>)> {
    let ind = Value::Object(ind_obj.clone());
    let manifest = digest_string(
        &ind["input_manifest_sha256"],
        "independent_linux.input_manifest_sha256",
    )?;
    if manifest != bundle.manifest_sha256 {
        return Ok((ReferenceStatus::Unavailable, None));
    }
    match ind["status"].as_str() {
        Some("pending") => return Ok((ReferenceStatus::Pending, None)),
        Some("unavailable" | "failed" | "mismatch") => {
            return Ok((ReferenceStatus::Unavailable, None));
        }
        Some("pass" | "passed") => {}
        _ => {
            return Err(AppError::input(
                "Malformed independent_linux.status in RESULTS.json",
            ));
        }
    }
    receipt_field(
        checkout_manifest_present,
        "current_inputs edition binding in RESULTS.json",
    )?;
    receipt_field(
        ind.get("platform").is_none_or(|v| *v == "Linux")
            && ind.get("sandbox").is_none_or(|v| *v == "bubblewrap")
            && ind
                .get("verification_policy")
                .is_none_or(|v| *v == VERIFICATION_POLICY)
            && ind
                .get("toolchain")
                .is_none_or(|v| *v == bundle.pins.toolchain)
            && ind
                .get("lean_revision")
                .is_none_or(|v| *v == bundle.pins.lean_revision)
            && ind
                .get("mathlib_revision")
                .is_none_or(|v| *v == bundle.pins.mathlib_revision),
        "release platform, sandbox, verification policy or dependency pins",
    )?;
    if let Some(checkers) = ind.get("checkers") {
        receipt_field(
            checkers
                .as_object()
                .is_some_and(|entries| entries.len() == bundle.pins.checkers.len())
                && bundle.pins.checkers.iter().all(|(name, pin)| {
                    let entry = &checkers[name];
                    entry == &pin.revision
                        || (entry["revision"] == pin.revision
                            && entry.get("url").is_none_or(|url| *url == pin.url))
                }),
            "release standalone checker pins",
        )?;
    }
    let claimed = extract_export_hashes(ind_obj, "RESULTS.json independent_linux")?;
    let target_json = serde_json::to_value(&bundle.targets).expect("serialize targets");
    let target_count = bundle.targets.len();
    receipt_field(
        ind.get("comparison_targets")
            .is_none_or(|v| *v == target_count)
            && ind
                .get("targets")
                .is_none_or(|v| *v == target_count || *v == target_json),
        "release comparison target scope",
    )?;

    let receipt_path = ind["receipt_path"].as_str().ok_or_else(|| {
        AppError::input("RESULTS.json independent_linux requires a receipt_path for claimed pass")
    })?;
    let receipt_sha = digest_string(&ind["receipt_sha256"], "independent_linux.receipt_sha256")?;
    let relative = util::validate_relative_path(receipt_path)?;
    let path = resolve_regular_file_no_symlinks(repo_dir, &relative)?;
    let receipt = util::parse_json_strict(&bound_text(&path, receipt_sha)?, receipt_path)?;
    let companion = |name: &str| {
        let rel = relative
            .parent()
            .expect("validated receipt path parent")
            .join(name);
        resolve_regular_file_no_symlinks(repo_dir, &rel)
    };
    receipt_field(receipt["status"] == "pass", "successful receipt status")?;
    receipt_field(
        receipt["platform"]["system"] == "Linux"
            && ["machine", "release"].iter().all(|s| {
                receipt["platform"][*s]
                    .as_str()
                    .is_some_and(|v| !v.is_empty())
            }),
        "Linux platform identity",
    )?;
    receipt_field(
        receipt["bundle_manifest_sha256"] == manifest
            && receipt
                .get("input_manifest_sha256")
                .is_none_or(|v| *v == manifest)
            && bundle
                .hashes
                .get("SNAPSHOT.json")
                .is_some_and(|hash| receipt["snapshot_sha256"] == *hash),
        "receipt edition and frozen snapshot bindings",
    )?;
    let target_map: Map<String, Value> = bundle
        .targets
        .iter()
        .zip(&bundle.target_map.targets)
        .map(|(name, row)| {
            (
                name.to_owned(),
                serde_json::to_value(row).expect("serialize target row"),
            )
        })
        .collect();
    receipt_field(
        target_map.len() == target_count
            && receipt["proof_targets"] == target_json
            && receipt["target_map"] == Value::Object(target_map),
        "complete ordered proof_targets and target_map identities",
    )?;
    receipt_field(
        receipt["source_modules"] == bundle.snapshot.sources.len()
            && receipt["example_modules"]
                == serde_json::to_value(bundle.snapshot.example_sources.keys().collect::<Vec<_>>())
                    .expect("serialize example modules")
            && receipt["specification_modules"] == bundle.snapshot.specification_sources.len()
            && receipt["specification_declarations"] == bundle.identities.len()
            && receipt["ordinary_replay_roots"]
                == serde_json::to_value(&bundle.snapshot.replay_roots)
                    .expect("serialize replay roots"),
        "receipt source, specification, example and replay scopes",
    )?;
    validate_export_pair(&receipt, &claimed, bundle)?;
    validate_verdicts(&receipt, &claimed, bundle)?;

    let tools = &receipt["prepared_tools"];
    validate_driver(&receipt, tools)?;
    let installation = digest_string(&tools["installation"], "prepared_tools.installation")?;
    let provision = util::parse_json_typed(
        &bound_text(&companion("PROVISION.json")?, installation)?,
        "published PROVISION.json",
    )?;
    validate_tool_pins(&receipt, tools, &provision, installation, bundle)?;

    let evidence = &receipt["evidence_sha256"];
    for name in EVIDENCE {
        let expected = digest_string(&evidence[*name], &format!("evidence_sha256.{name}"))?;
        let text = bound_text(&companion(name)?, expected)?;
        match *name {
            "commands.jsonl" => validate_command_journal(&text, &tools["bubblewrap"], bundle)?,
            "controls.json" => {
                validate_control_verdicts(&util::parse_json_strict(&text, name)?, bundle)?
            }
            "export-pair.json" => receipt_field(
                util::parse_json_strict(&text, name)? == receipt["export_pair"],
                "export-pair evidence matching the receipt",
            )?,
            _ => {}
        }
    }
    Ok((
        ReferenceStatus::Available,
        Some(PublishedLinuxReference {
            input_manifest_sha256: manifest.to_owned(),
            challenge_sha256: claimed.0,
            solution_sha256: claimed.1,
            targets: bundle.targets.clone(),
            receipt_path: receipt_path.to_owned(),
            receipt_sha256: receipt_sha.to_owned(),
        }),
    ))
}

pub fn resolve_checkout_identity(
    repo_dir: &Path,
    bundle: &BundleData,
    expect_manifest: Option<&str>,
    require_anchor: bool,
) -> AppResult<ResolvedIdentity> {
    let has_explicit = validate_explicit_manifest(bundle, expect_manifest)?;

    let results_path = repo_dir.join("verification/RESULTS.json");
    let (anchor_source, initial_reference_status, published_reference) = match fs::symlink_metadata(
        &results_path,
    ) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => (
            if has_explicit {
                AnchorSource::Explicit
            } else {
                AnchorSource::None
            },
            ReferenceStatus::Unavailable,
            None,
        ),
        Err(e) => {
            return Err(AppError::io(
                Phase::InputValidation,
                format!("stat {}", results_path.display()),
                e,
            ));
        }
        Ok(meta) => {
            if !meta.file_type().is_file() {
                return Err(AppError::input(format!(
                    "Expected a regular non-symlink RESULTS.json file: {}",
                    results_path.display()
                )));
            }
            let path =
                resolve_regular_file_no_symlinks(repo_dir, Path::new("verification/RESULTS.json"))?;
            let raw = util::read_json_file_strict(&path)?;
            let root_obj = raw
                .as_object()
                .ok_or_else(|| AppError::input("RESULTS.json must be a JSON object"))?;

            // Only read current_inputs.input_manifest_sha256; never search the document or
            // consult stale top-level / local / previous_local_inputs digests.
            let mut checkout_manifest_present = false;
            let mut current_full_comparison: Option<&str> = None;
            if let Some(ci_val) = root_obj.get("current_inputs") {
                let ci_obj = ci_val.as_object().ok_or_else(|| {
                    AppError::input(
                        "Malformed current_inputs in RESULTS.json: expected JSON object",
                    )
                })?;
                if let Some(digest_val) = ci_obj.get("input_manifest_sha256") {
                    let digest = digest_val.as_str().ok_or_else(|| {
                        AppError::input(
                            "Malformed current_inputs.input_manifest_sha256 in RESULTS.json",
                        )
                    })?;
                    if !util::is_hex64(digest) {
                        return Err(AppError::input(format!(
                            "Malformed current_inputs.input_manifest_sha256 in RESULTS.json: {digest:?}"
                        )));
                    }
                    if digest != bundle.manifest_sha256 {
                        return Err(AppError::input(format!(
                            "Checkout RESULTS.json current_inputs.input_manifest_sha256 ({digest}) conflicts with actual SHA256SUMS digest ({})",
                            bundle.manifest_sha256
                        )));
                    }
                    if let Some(expected_hex) = expect_manifest
                        && digest != expected_hex
                    {
                        return Err(AppError::input(format!(
                            "Checkout RESULTS.json current_inputs.input_manifest_sha256 ({digest}) conflicts with --expect-manifest ({expected_hex})"
                        )));
                    }
                    checkout_manifest_present = true;
                }
                if let Some(fc) = ci_obj.get("full_comparison").and_then(Value::as_str) {
                    current_full_comparison = Some(fc);
                }
            }

            let anchor = if has_explicit {
                AnchorSource::Explicit
            } else if checkout_manifest_present {
                AnchorSource::Checkout
            } else {
                AnchorSource::None
            };

            let (ref_status, pub_ref) = match root_obj.get("independent_linux") {
                Some(Value::String(s)) if s == "pending" => (ReferenceStatus::Pending, None),
                Some(Value::String(other)) => {
                    return Err(AppError::input(format!(
                        "Malformed independent_linux field in RESULTS.json: unexpected string {other:?}"
                    )));
                }
                Some(Value::Object(ind_obj)) => parse_independent_linux_object(
                    repo_dir,
                    bundle,
                    ind_obj,
                    checkout_manifest_present,
                )?,
                None | Some(Value::Null) => {
                    if current_full_comparison
                        .is_some_and(|s| s.to_ascii_lowercase().contains("pending"))
                    {
                        (ReferenceStatus::Pending, None)
                    } else {
                        (ReferenceStatus::Unavailable, None)
                    }
                }
                Some(_) => {
                    return Err(AppError::input(
                        "Malformed independent_linux field in RESULTS.json",
                    ));
                }
            };

            (anchor, ref_status, pub_ref)
        }
    };

    if require_anchor && anchor_source == AnchorSource::None {
        return Err(AppError::input(
            "No checkout input manifest identity is available; pass --expect-manifest <64-hex-sha256>",
        )
        .with_hint(
            "Supply --expect-manifest HEX matching the edition's SHA256SUMS digest.",
        ));
    }

    Ok(ResolvedIdentity {
        manifest_sha256: bundle.manifest_sha256.clone(),
        anchor_source,
        initial_reference_status,
        published_reference,
    })
}

pub fn resolve_archive_identity(
    bundle: &BundleData,
    expect_manifest: Option<&str>,
    require_anchor: bool,
) -> AppResult<ResolvedIdentity> {
    let has_explicit = validate_explicit_manifest(bundle, expect_manifest)?;
    let anchor_source = if has_explicit {
        AnchorSource::Explicit
    } else {
        AnchorSource::None
    };

    if require_anchor && anchor_source == AnchorSource::None {
        return Err(AppError::input(
            "A prepared input archive has no independent trust anchor; pass --expect-manifest <64-hex-sha256>",
        )
        .with_hint(
            "Obtain the edition's SHA256SUMS digest independently and pass --expect-manifest HEX.",
        ));
    }

    Ok(ResolvedIdentity {
        manifest_sha256: bundle.manifest_sha256.clone(),
        anchor_source,
        initial_reference_status: ReferenceStatus::Unavailable,
        published_reference: None,
    })
}

pub fn compare_with_reference(
    resolved: &ResolvedIdentity,
    challenge_sha256: &str,
    solution_sha256: &str,
    targets: &[String],
) -> (ReferenceStatus, Option<Value>) {
    let Some(ref reference) = resolved.published_reference else {
        return (resolved.initial_reference_status, None);
    };

    let challenge_matched = reference.challenge_sha256 == challenge_sha256;
    let solution_matched = reference.solution_sha256 == solution_sha256;
    let target_count_matched = reference.targets.len() == targets.len();
    let targets_matched = reference.targets == targets;

    let matched = challenge_matched && solution_matched && target_count_matched && targets_matched;
    let status = if matched {
        ReferenceStatus::Matched
    } else {
        ReferenceStatus::Mismatch
    };

    let details = serde_json::json!({
        "input_manifest_sha256": reference.input_manifest_sha256,
        "matched": matched,
        "challenge_sha256": {
            "expected": reference.challenge_sha256,
            "actual": challenge_sha256,
            "matched": challenge_matched,
        },
        "solution_sha256": {
            "expected": reference.solution_sha256,
            "actual": solution_sha256,
            "matched": solution_matched,
        },
        "target_count": {
            "expected": reference.targets.len(),
            "actual": targets.len(),
            "matched": target_count_matched,
        },
        "targets_matched": targets_matched,
        "receipt_path": reference.receipt_path,
        "receipt_sha256": reference.receipt_sha256,
    });

    (status, Some(details))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    use crate::bundle::{
        CheckerPin, ComparatorConfig, LakeManifest, PinManifest, Snapshot, TargetMap,
    };
    use crate::error::ErrorKind;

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

    fn hex40(ch: char) -> String {
        std::iter::repeat_n(ch, 40).collect()
    }

    fn hex64(ch: char) -> String {
        std::iter::repeat_n(ch, 64).collect()
    }

    fn write_file(path: &Path, text: &str) {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent");
        }
        fs::write(path, text).expect("write file");
    }

    fn dummy_bundle(manifest_sha256: &str) -> BundleData {
        let mut checkers = BTreeMap::new();
        checkers.insert(
            "con-leche".to_owned(),
            CheckerPin {
                url: "https://github.com/leanprover/con-leche.git".to_owned(),
                revision: hex40('3'),
            },
        );
        checkers.insert(
            "con-ron".to_owned(),
            CheckerPin {
                url: "https://github.com/leanprover/con-ron.git".to_owned(),
                revision: hex40('4'),
            },
        );
        BundleData {
            manifest_sha256: manifest_sha256.to_owned(),
            hashes: BTreeMap::new(),
            pins: PinManifest {
                toolchain: "leanprover/lean4:v4.36.0".to_owned(),
                lean_revision: hex40('1'),
                mathlib_revision: hex40('2'),
                checkers,
            },
            comparator: ComparatorConfig {
                challenge_module: "Challenge".to_owned(),
                solution_module: "Solution".to_owned(),
                definition_names: Vec::new(),
                theorem_names: vec!["ZygmundChecked.Main".to_owned()],
                permitted_axioms: vec![
                    "Classical.choice".to_owned(),
                    "Quot.sound".to_owned(),
                    "propext".to_owned(),
                ],
                external_kernels: None,
                enable_nanoda: None,
            },
            targets: vec!["ZygmundChecked.Main".to_owned()],
            target_map: TargetMap {
                imports: vec!["Zygmund".to_owned()],
                targets: Vec::new(),
            },
            axioms: BTreeMap::new(),
            controls: BTreeMap::new(),
            identities: BTreeMap::new(),
            builtin_roots: Vec::new(),
            lock: LakeManifest {
                packages: Vec::new(),
                packages_dir: None,
            },
            snapshot: Snapshot {
                targets_sha256: hex64('9'),
                lake_manifest_sha256: hex64('8'),
                sources: BTreeMap::new(),
                example_sources: BTreeMap::new(),
                specification_sources: BTreeMap::new(),
                specification_declarations: 0,
                replay_roots: Vec::new(),
                warnings_as_errors: Vec::new(),
                comparison_sources: BTreeMap::new(),
            },
        }
    }

    #[test]
    fn checkout_pending_ignores_stale_top_level_and_local_digests() {
        let tmp = TempDir::new("ref-pending");
        let current = hex64('a');
        let stale = hex64('5');
        let bundle = dummy_bundle(&current);

        let results = serde_json::json!({
            "current_inputs": {
                "full_comparison": "pending independent Linux run",
                "input_manifest_sha256": current
            },
            "independent_linux": "pending",
            "input_manifest_sha256": stale,
            "local": {
                "platform": "macOS",
                "sandbox": "disabled",
                "exports": {
                    "Challenge": { "sha256": hex64('c') },
                    "Solution": { "sha256": hex64('d') }
                }
            },
            "previous_local_inputs": {
                "input_manifest_sha256": hex64('2')
            }
        });
        write_file(
            &tmp.path().join("verification/RESULTS.json"),
            &results.to_string(),
        );

        // Checkout anchor resolves cleanly as Pending
        let resolved =
            resolve_checkout_identity(tmp.path(), &bundle, None, true).expect("checkout anchor");
        assert_eq!(resolved.anchor_source, AnchorSource::Checkout);
        assert_eq!(resolved.initial_reference_status, ReferenceStatus::Pending);
        assert!(resolved.published_reference.is_none());

        // Matching explicit anchor overrides anchor_source to Explicit
        let explicit = resolve_checkout_identity(tmp.path(), &bundle, Some(&current), true)
            .expect("explicit anchor");
        assert_eq!(explicit.anchor_source, AnchorSource::Explicit);
        assert_eq!(explicit.initial_reference_status, ReferenceStatus::Pending);

        // Stale top-level digest offered as --expect-manifest MUST fail
        let err = resolve_checkout_identity(tmp.path(), &bundle, Some(&stale), false).unwrap_err();
        assert_eq!(err.kind, ErrorKind::InputInvalid);

        // Non-hex --expect-manifest returns CLI error (exit code 2)
        let err = resolve_checkout_identity(tmp.path(), &bundle, Some("not-a-hex-digest"), false)
            .unwrap_err();
        assert_eq!(err.kind, ErrorKind::InvalidInvocation);
        assert_eq!(err.exit_code(), 2);

        // Compare preserves Pending when no reference is published
        let (status, details) =
            compare_with_reference(&resolved, &hex64('c'), &hex64('d'), &bundle.targets);
        assert_eq!(status, ReferenceStatus::Pending);
        assert!(details.is_none());
    }

    #[test]
    fn checkout_conflicting_current_inputs_and_missing_results_handling() {
        let tmp = TempDir::new("ref-conflict");
        let current = hex64('a');
        let other = hex64('b');
        let bundle = dummy_bundle(&current);

        // Missing RESULTS.json: allowed when require_anchor=false, rejected when require_anchor=true
        let unanchored =
            resolve_checkout_identity(tmp.path(), &bundle, None, false).expect("unanchored");
        assert_eq!(unanchored.anchor_source, AnchorSource::None);
        assert_eq!(
            unanchored.initial_reference_status,
            ReferenceStatus::Unavailable
        );
        assert!(resolve_checkout_identity(tmp.path(), &bundle, None, true).is_err());
        let anchored =
            resolve_checkout_identity(tmp.path(), &bundle, Some(&current), true).expect("anchored");
        assert_eq!(anchored.anchor_source, AnchorSource::Explicit);

        // Conflicting current_inputs.input_manifest_sha256 fails even with matching explicit anchor
        let conflict = serde_json::json!({
            "current_inputs": { "input_manifest_sha256": other },
            "independent_linux": "pending"
        });
        write_file(
            &tmp.path().join("verification/RESULTS.json"),
            &conflict.to_string(),
        );
        assert!(resolve_checkout_identity(tmp.path(), &bundle, Some(&current), true).is_err());

        // Malformed independent_linux string rejected
        let bad_ind = serde_json::json!({
            "current_inputs": { "input_manifest_sha256": current },
            "independent_linux": "unexpected-word"
        });
        write_file(
            &tmp.path().join("verification/RESULTS.json"),
            &bad_ind.to_string(),
        );
        assert!(resolve_checkout_identity(tmp.path(), &bundle, None, false).is_err());
    }

    #[test]
    fn stale_or_unavailable_reference_does_not_supply_exports() {
        let tmp = TempDir::new("ref-inapplicable");
        let current = hex64('a');
        let bundle = dummy_bundle(&current);

        for reference in [
            Value::Null,
            serde_json::json!({"input_manifest_sha256": hex64('9'), "status": "pass"}),
            serde_json::json!({"input_manifest_sha256": current, "status": "failed"}),
        ] {
            let results = serde_json::json!({
                "current_inputs": { "input_manifest_sha256": current },
                "independent_linux": reference,
            });
            write_file(
                &tmp.path().join("verification/RESULTS.json"),
                &results.to_string(),
            );
            let resolved = resolve_checkout_identity(tmp.path(), &bundle, None, true)
                .expect("resolved edition without an applicable prior result");
            let (status, details) =
                compare_with_reference(&resolved, &hex64('c'), &hex64('d'), &bundle.targets);
            assert_eq!(status, ReferenceStatus::Unavailable);
            assert!(details.is_none());
        }
    }

    #[test]
    fn archive_identity_anchor_rules() {
        let current = hex64('a');
        let bundle = dummy_bundle(&current);

        let inspect_ok = resolve_archive_identity(&bundle, None, false).expect("inspect ok");
        assert_eq!(inspect_ok.anchor_source, AnchorSource::None);
        assert_eq!(
            inspect_ok.initial_reference_status,
            ReferenceStatus::Unavailable
        );
        assert!(inspect_ok.published_reference.is_none());

        // require_anchor=true without explicit anchor must fail
        assert!(resolve_archive_identity(&bundle, None, true).is_err());

        // Matching explicit anchor succeeds, still Unavailable
        let anchored = resolve_archive_identity(&bundle, Some(&current), true).expect("anchored");
        assert_eq!(anchored.anchor_source, AnchorSource::Explicit);
        assert_eq!(
            anchored.initial_reference_status,
            ReferenceStatus::Unavailable
        );

        // Wrong explicit anchor fails
        assert_eq!(
            resolve_archive_identity(&bundle, Some(&hex64('0')), true)
                .unwrap_err()
                .kind,
            ErrorKind::InputInvalid
        );
    }
}
