use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

use serde_json::Value;
use zygmund_verify::util::{sha256_bytes, sha256_file, sha256_str, unique_run_id};

const STALE_MANIFEST_SHA: &str = "54d546f9d02661283cf27812d6d519050f9e2cd729adf276c996ce1b5b0acc24";

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_zygmund-verify")
}

/// Without a supplied release, exercise the same binary against our self-contained checkout.
fn checkout_under_test(temp: &TestDir) -> (PathBuf, String) {
    match (
        std::env::var_os("ZYGMUND_TEST_CHECKOUT"),
        std::env::var("ZYGMUND_TEST_MANIFEST"),
    ) {
        (Some(path), Ok(digest)) => (PathBuf::from(path), digest),
        (None, Err(std::env::VarError::NotPresent)) => {
            let path = temp.path().join("test checkout");
            let digest = build_small_checkout(&path);
            (path, digest)
        }
        _ => panic!("Set both ZYGMUND_TEST_CHECKOUT and ZYGMUND_TEST_MANIFEST for release parity"),
    }
}

fn run_bin(args: &[&str]) -> Output {
    Command::new(bin_path())
        .args(args)
        .output()
        .expect("execute zygmund-verify binary")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

struct TestDir {
    path: PathBuf,
}

impl TestDir {
    fn new(prefix: &str) -> Self {
        let raw = std::env::temp_dir().join(unique_run_id(prefix));
        fs::create_dir_all(&raw).expect("create test temp dir");
        let path = fs::canonicalize(&raw).unwrap_or(raw);
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn count_files_recursive(dir: &Path) -> usize {
    let mut count = 0;
    for entry in fs::read_dir(dir).expect("read_dir") {
        let entry = entry.expect("dir entry");
        let meta = fs::symlink_metadata(entry.path()).expect("lstat");
        if meta.file_type().is_dir() {
            count += count_files_recursive(&entry.path());
        } else {
            count += 1;
        }
    }
    count
}

fn copy_dir_recursive(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).expect("create dst dir");
    for entry in fs::read_dir(src).expect("read_dir src") {
        let entry = entry.expect("dir entry");
        let sp = entry.path();
        let dp = dst.join(entry.file_name());
        let meta = fs::symlink_metadata(&sp).expect("lstat src");
        if meta.file_type().is_dir() {
            copy_dir_recursive(&sp, &dp);
        } else if meta.file_type().is_file() && fs::hard_link(&sp, &dp).is_err() {
            fs::copy(&sp, &dp).expect("copy file");
        }
    }
}

/// Replace a file safely without modifying any hardlinked source copy.
fn replace_file(path: &Path, content: &[u8]) {
    let _ = fs::remove_file(path);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent");
    }
    fs::write(path, content).expect("write file");
}

fn gzip_bytes(input: &[u8]) -> Vec<u8> {
    let mut child = Command::new("gzip")
        .arg("-c")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn gzip -c");
    {
        let mut stdin = child.stdin.take().expect("gzip stdin");
        stdin.write_all(input).expect("write gzip stdin");
    }
    let output = child.wait_with_output().expect("wait gzip");
    assert!(output.status.success(), "gzip -c failed");
    output.stdout
}

fn write_file(path: &Path, bytes: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dir");
    }
    fs::write(path, bytes).expect("write file");
}

fn hex40(ch: char) -> String {
    std::iter::repeat_n(ch, 40).collect()
}

fn hex64(ch: char) -> String {
    std::iter::repeat_n(ch, 64).collect()
}

/// Build a tiny valid synthetic checkout at `root` (e.g. a path containing spaces)
/// and return its `SHA256SUMS` digest.
fn build_small_checkout(root: &Path) -> String {
    let lean_rev = hex40('1');
    let mathlib_rev = hex40('2');
    let con_leche_rev = hex40('3');
    let con_ron_rev = hex40('4');

    let spec_src = b"import Mathlib.Data.Nat.Basic\ndef specProp : Prop := True\n";
    let proof_src = b"import Zygmund.Spec\ntheorem mainProof : specProp := trivial\n";
    let example_src = b"import Zygmund\n";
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
        "toolchain": "leanprover/lean4:v4.36.0",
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
                "proof": "mainProof",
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

    let snapshot_json = serde_json::json!({
        "targets_sha256": sha256_str(&targets_json),
        "lake_manifest_sha256": sha256_str(&lake_manifest),
        "sources": {
            "Zygmund": sha256_bytes(proof_src),
            "Zygmund.Spec": sha256_bytes(spec_src)
        },
        "example_sources": {
            "ZygmundExamples": sha256_bytes(example_src)
        },
        "specification_sources": {
            "Zygmund.Spec": sha256_bytes(spec_src)
        },
        "specification_declarations": 1,
        "replay_roots": ["Zygmund"],
        "warnings_as_errors": ["Zygmund", "Zygmund.Spec"],
        "comparison_sources": {
            "Challenge": sha256_bytes(challenge_src),
            "Solution": sha256_bytes(solution_src),
            "Inspect": sha256_bytes(inspect_src),
            "PublicInterface": sha256_bytes(pub_iface_src)
        }
    })
    .to_string();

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
    for key in ["definition-mismatch", "positive", "statement-mismatch"] {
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

    let entries: BTreeMap<&str, PathBuf> = BTreeMap::from([
        ("PIN.json", root.join("verification/inputs/PIN.json")),
        (
            "SNAPSHOT.json",
            root.join("verification/inputs/SNAPSHOT.json"),
        ),
        (
            "case/AXIOMS.json",
            root.join("verification/comparator/AXIOMS.json"),
        ),
        (
            "case/CONTROL-EXPECTED.json",
            root.join("verification/comparator/CONTROL-EXPECTED.json"),
        ),
        (
            "case/Challenge.lean",
            root.join("verification/comparator/Challenge.lean"),
        ),
        (
            "case/Inspect.lean",
            root.join("verification/comparator/Inspect.lean"),
        ),
        (
            "case/PublicInterface.lean",
            root.join("verification/comparator/PublicInterface.lean"),
        ),
        (
            "case/Solution.lean",
            root.join("verification/comparator/Solution.lean"),
        ),
        (
            "case/TARGETS.json",
            root.join("verification/comparator/TARGETS.json"),
        ),
        (
            "case/builtin-roots.txt",
            root.join("verification/comparator/builtin-roots.txt"),
        ),
        (
            "case/comparator.json",
            root.join("verification/comparator/comparator.json"),
        ),
        (
            "case/controls/definition-mismatch/Challenge.ndjson",
            root.join("verification/comparator/controls/definition-mismatch/Challenge.ndjson"),
        ),
        (
            "case/controls/definition-mismatch/Solution.ndjson",
            root.join("verification/comparator/controls/definition-mismatch/Solution.ndjson"),
        ),
        (
            "case/controls/positive/Challenge.ndjson",
            root.join("verification/comparator/controls/positive/Challenge.ndjson"),
        ),
        (
            "case/controls/positive/Solution.ndjson",
            root.join("verification/comparator/controls/positive/Solution.ndjson"),
        ),
        (
            "case/controls/statement-mismatch/Challenge.ndjson",
            root.join("verification/comparator/controls/statement-mismatch/Challenge.ndjson"),
        ),
        (
            "case/controls/statement-mismatch/Solution.ndjson",
            root.join("verification/comparator/controls/statement-mismatch/Solution.ndjson"),
        ),
        (
            "case/spec-identities.json.gz",
            root.join("verification/comparator/spec-identities.json.gz"),
        ),
        (
            "examples/ZygmundExamples.lean",
            root.join("lean/ZygmundExamples.lean"),
        ),
        (
            "spec/Zygmund/Spec.lean",
            root.join("lean/Zygmund/Spec.lean"),
        ),
        (
            "spec/lake-manifest.json",
            root.join("lean/lake-manifest.json"),
        ),
        ("spec/lakefile.toml", root.join("lean/lakefile.toml")),
        ("spec/lean-toolchain", root.join("lean/lean-toolchain")),
        ("src/Zygmund.lean", root.join("lean/Zygmund.lean")),
        ("src/Zygmund/Spec.lean", root.join("lean/Zygmund/Spec.lean")),
        (
            "src/lake-manifest.json",
            root.join("lean/lake-manifest.json"),
        ),
        ("src/lakefile.toml", root.join("lean/lakefile.toml")),
        ("src/lean-toolchain", root.join("lean/lean-toolchain")),
    ]);

    let mut manifest_lines = Vec::with_capacity(entries.len());
    for (name, path) in &entries {
        let digest = sha256_file(path).expect("sha256");
        manifest_lines.push(format!("{digest}  {name}"));
    }
    let manifest_text = manifest_lines.join("\n") + "\n";
    let manifest_path = root.join("verification/inputs/SHA256SUMS");
    write_file(&manifest_path, manifest_text.as_bytes());
    let manifest_sha = sha256_file(&manifest_path).expect("sha256 manifest");

    let results_json = serde_json::json!({
        "current_inputs": {
            "full_comparison": "pending independent Linux run",
            "input_manifest_sha256": manifest_sha
        },
        "independent_linux": "pending"
    })
    .to_string();
    write_file(
        &root.join("verification/RESULTS.json"),
        results_json.as_bytes(),
    );
    manifest_sha
}

fn assert_no_forbidden_commands(text: &str, label: &str) {
    let lower = text.to_ascii_lowercase();
    assert!(
        !lower.contains("compare-local"),
        "{label} must not advertise compare-local: {text}"
    );
    let words: BTreeSet<&str> = lower
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '-')
        .collect();
    assert!(
        !words.contains("site"),
        "{label} must not advertise `site` command: {text}"
    );
}

#[test]
fn cli_help_and_version_advertise_only_linux_commands() {
    let top = run_bin(&["--help"]);
    assert_eq!(top.status.code(), Some(0));
    let top_text = stdout_str(&top);
    assert!(top_text.contains("check"));
    assert!(top_text.contains("inspect"));
    assert!(top_text.contains("prepare"));
    assert!(top_text.contains("--allow-downloads"));
    assert!(top_text.contains("EXIT CODES"));
    assert_no_forbidden_commands(&top_text, "--help");

    let check = run_bin(&["check", "--help"]);
    assert_eq!(check.status.code(), Some(0));
    let check_text = stdout_str(&check);
    for needle in [
        "--allow-downloads",
        "--expect-manifest",
        "--provision",
        "--build-mathlib",
        "--rust-toolchain",
        "EXIT CODES",
    ] {
        assert!(
            check_text.contains(needle),
            "check --help missing {needle}: {check_text}"
        );
    }
    assert_no_forbidden_commands(&check_text, "check --help");

    let inspect = run_bin(&["inspect", "--help"]);
    assert_eq!(inspect.status.code(), Some(0));
    let inspect_text = stdout_str(&inspect);
    assert!(inspect_text.contains("--repo"));
    assert!(inspect_text.contains("--inputs"));
    assert!(inspect_text.contains("--expect-manifest"));
    assert_no_forbidden_commands(&inspect_text, "inspect --help");

    let prepare = run_bin(&["prepare", "--help"]);
    assert_eq!(prepare.status.code(), Some(0));
    let prepare_text = stdout_str(&prepare);
    assert!(prepare_text.contains("--repo"));
    assert!(prepare_text.contains("--out"));
    assert!(prepare_text.contains("--expect-manifest"));
    assert_no_forbidden_commands(&prepare_text, "prepare --help");

    let version = run_bin(&["--version"]);
    assert_eq!(version.status.code(), Some(0));
    let ver_text = stdout_str(&version);
    assert!(
        ver_text.trim().starts_with("zygmund-verify "),
        "unexpected --version output: {ver_text}"
    );
}

#[test]
fn cli_invalid_invocations_exit_code_2() {
    let cases: &[&[&str]] = &[
        &[],
        &["unknown-subcommand"],
        &["compare-local"],
        &["site"],
        &["check", "--repo", ".", "--inputs", "/tmp"],
        &["inspect", "--repo", ".", "--inputs", "/tmp"],
        &["check", "--jobs", "0"],
        &["check", "--timeout", "0"],
        &["check", "--expect-manifest", "nothex"],
        &["inspect", "--expect-manifest", "nothex"],
        &["prepare", "--expect-manifest", "nothex", "--out", "/tmp/x"],
        &["prepare"],
        &["check", "--rust-toolchain", "bad/toolchain"],
    ];

    for argv in cases {
        let out = run_bin(argv);
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit code 2 for {argv:?}, got {:?}, stderr: {}",
            out.status.code(),
            stderr_str(&out)
        );
    }
}

#[test]
fn edition_inspect_and_stale_digest_rejection() {
    let td = TestDir::new("inspect-edition");
    let (repo, digest) = checkout_under_test(&td);
    let repo_str = repo.to_string_lossy();

    let ok = run_bin(&["inspect", "--repo", &repo_str]);
    assert_eq!(
        ok.status.code(),
        Some(0),
        "inspect real checkout failed: {}",
        stderr_str(&ok)
    );
    let parsed: Value = serde_json::from_str(&stdout_str(&ok)).expect("valid JSON stdout");
    assert_eq!(parsed["input_manifest_sha256"], digest.as_str());
    let snapshot: Value =
        serde_json::from_slice(&fs::read(repo.join("verification/inputs/SNAPSHOT.json")).unwrap())
            .unwrap();
    let target_list: Value = serde_json::from_slice(
        &fs::read(repo.join("verification/comparator/TARGETS.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(
        parsed["files"],
        fs::read_to_string(repo.join("verification/inputs/SHA256SUMS"))
            .unwrap()
            .lines()
            .count()
    );
    assert_eq!(
        parsed["targets"],
        target_list["targets"].as_array().unwrap().len()
    );
    assert_eq!(
        parsed["specification_declarations"],
        snapshot["specification_declarations"]
    );
    for (inventory, field) in [
        ("production_modules", "sources"),
        ("specification_modules", "specification_sources"),
        ("example_modules", "example_sources"),
    ] {
        assert_eq!(
            parsed[inventory],
            snapshot[field].as_object().unwrap().len()
        );
    }
    assert_eq!(
        parsed["replay_roots"],
        snapshot["replay_roots"].as_array().unwrap().len()
    );
    let release: Value =
        serde_json::from_slice(&fs::read(repo.join("verification/RESULTS.json")).unwrap()).unwrap();
    let reference = &release["independent_linux"];
    if reference == "pending" {
        assert_eq!(parsed["reference_status"], "pending");
    } else if reference["input_manifest_sha256"] == digest
        && matches!(reference["status"].as_str(), Some("pass" | "passed"))
    {
        assert_eq!(parsed["reference_status"], "available");
    }
    assert_eq!(parsed["anchor_source"], "checkout");
    assert_eq!(parsed["verified_proofs"], false);

    // Explicit current anchor also succeeds and records anchor_source == "explicit".
    let explicit = run_bin(&["inspect", "--repo", &repo_str, "--expect-manifest", &digest]);
    assert_eq!(explicit.status.code(), Some(0));
    let explicit_val: Value = serde_json::from_str(&stdout_str(&explicit)).expect("valid JSON");
    assert_eq!(explicit_val["anchor_source"], "explicit");
    assert_eq!(explicit_val["reference_status"], parsed["reference_status"]);
    assert_eq!(explicit_val["verified_proofs"], false);

    // Offering the stale 292-target top-level digest in RESULTS.json MUST fail with exit 1.
    let stale = run_bin(&[
        "inspect",
        "--repo",
        &repo_str,
        "--expect-manifest",
        STALE_MANIFEST_SHA,
    ]);
    assert_eq!(
        stale.status.code(),
        Some(1),
        "stale digest should fail with exit 1, stdout: {}, stderr: {}",
        stdout_str(&stale),
        stderr_str(&stale)
    );
    assert!(
        stderr_str(&stale).contains("mismatch"),
        "expected mismatch diagnostic: {}",
        stderr_str(&stale)
    );
}

#[test]
fn checkout_path_with_spaces_inspect_and_prepare() {
    let td = TestDir::new("zygmund-spaces-checkout");
    let repo = td.path().join("release checkout with spaces");
    let manifest_sha = build_small_checkout(&repo);
    let repo_str = repo.to_string_lossy();

    let inspect = run_bin(&["inspect", "--repo", &repo_str]);
    assert_eq!(
        inspect.status.code(),
        Some(0),
        "inspect space-path checkout failed: {}",
        stderr_str(&inspect)
    );
    let parsed: Value = serde_json::from_str(&stdout_str(&inspect)).expect("valid JSON");
    assert_eq!(parsed["input_manifest_sha256"], manifest_sha);
    assert_eq!(parsed["anchor_source"], "checkout");
    assert_eq!(parsed["reference_status"], "pending");
    assert_eq!(parsed["verified_proofs"], false);

    let out_parent = td.path().join("prepared with spaces");
    fs::create_dir_all(&out_parent).expect("create out parent");
    let out_dir = out_parent.join("sealed inputs");
    let out_str = out_dir.to_string_lossy();

    let prep = run_bin(&[
        "prepare",
        "--repo",
        &repo_str,
        "--out",
        &out_str,
        "--expect-manifest",
        &manifest_sha,
    ]);
    assert_eq!(
        prep.status.code(),
        Some(0),
        "prepare space-path checkout failed: {}",
        stderr_str(&prep)
    );

    let inspect_archive = run_bin(&["inspect", "--inputs", &out_str]);
    assert_eq!(inspect_archive.status.code(), Some(0));
    let arch_val: Value = serde_json::from_str(&stdout_str(&inspect_archive)).expect("valid JSON");
    assert_eq!(arch_val["input_manifest_sha256"], manifest_sha);
    assert_eq!(arch_val["anchor_source"], "none");
    assert_eq!(arch_val["reference_status"], "unavailable");
}

#[test]
fn edition_prepare_with_spaces_collision_and_tampering() {
    let td = TestDir::new("zygmund-real-prepare");
    let (repo, digest) = checkout_under_test(&td);
    let repo_str = repo.to_string_lossy();

    let parent_with_spaces = td.path().join("with spaces");
    fs::create_dir_all(&parent_with_spaces).expect("create parent with spaces");
    let prepared_dir = parent_with_spaces.join("inputs");
    let prepared_str = prepared_dir.to_string_lossy();

    let prep = run_bin(&[
        "prepare",
        "--repo",
        &repo_str,
        "--out",
        &prepared_str,
        "--expect-manifest",
        &digest,
    ]);
    assert_eq!(
        prep.status.code(),
        Some(0),
        "prepare failed: {}",
        stderr_str(&prep)
    );
    assert!(stdout_str(&prep).contains(digest.as_str()));
    let entries = fs::read_to_string(repo.join("verification/inputs/SHA256SUMS"))
        .unwrap()
        .lines()
        .count();
    assert_eq!(count_files_recursive(&prepared_dir), entries + 1);

    // Inspect prepared archive without anchor -> reference_status == "unavailable", anchor_source == "none".
    let ins_none = run_bin(&["inspect", "--inputs", &prepared_str]);
    assert_eq!(
        ins_none.status.code(),
        Some(0),
        "inspect archive failed: {}",
        stderr_str(&ins_none)
    );
    let val_none: Value = serde_json::from_str(&stdout_str(&ins_none)).expect("valid JSON");
    assert_eq!(val_none["input_manifest_sha256"], digest.as_str());
    assert_eq!(val_none["files"], entries);

    assert_eq!(val_none["reference_status"], "unavailable");
    assert_eq!(val_none["anchor_source"], "none");
    assert_eq!(val_none["verified_proofs"], false);

    // Inspect prepared archive with explicit anchor -> anchor_source == "explicit", reference_status == "unavailable".
    let ins_exp = run_bin(&[
        "inspect",
        "--inputs",
        &prepared_str,
        "--expect-manifest",
        &digest,
    ]);
    assert_eq!(ins_exp.status.code(), Some(0));
    let val_exp: Value = serde_json::from_str(&stdout_str(&ins_exp)).expect("valid JSON");
    assert_eq!(val_exp["anchor_source"], "explicit");
    assert_eq!(val_exp["reference_status"], "unavailable");
    assert_eq!(val_exp["verified_proofs"], false);

    // Collision preservation: preparing into existing directory fails exit 1 and leaves SHA256SUMS untouched.
    let orig_sums = fs::read(prepared_dir.join("SHA256SUMS")).expect("read SHA256SUMS");
    let collision = run_bin(&["prepare", "--repo", &repo_str, "--out", &prepared_str]);
    assert_eq!(collision.status.code(), Some(1));
    assert_eq!(
        fs::read(prepared_dir.join("SHA256SUMS")).expect("read SHA256SUMS after collision"),
        orig_sums
    );

    // Tamper 1: altered file (`case/builtin-roots.txt`) -> exit 1.
    {
        let copy = td.path().join("tamper-altered");
        copy_dir_recursive(&prepared_dir, &copy);
        replace_file(&copy.join("case/builtin-roots.txt"), b"propext\n");
        let res = run_bin(&["inspect", "--inputs", &copy.to_string_lossy()]);
        assert_eq!(res.status.code(), Some(1));
        assert!(stderr_str(&res).contains("case/builtin-roots.txt"));
    }

    // Tamper 2: missing file -> exit 1.
    {
        let copy = td.path().join("tamper-missing");
        copy_dir_recursive(&prepared_dir, &copy);
        fs::remove_file(copy.join("case/builtin-roots.txt")).expect("remove file");
        let res = run_bin(&["inspect", "--inputs", &copy.to_string_lossy()]);
        assert_eq!(res.status.code(), Some(1));
        assert!(stderr_str(&res).contains("case/builtin-roots.txt"));
    }

    // Tamper 3: extra unlisted file -> exit 1.
    {
        let copy = td.path().join("tamper-extra");
        copy_dir_recursive(&prepared_dir, &copy);
        replace_file(&copy.join("unlisted-extra.txt"), b"extra\n");
        let res = run_bin(&["inspect", "--inputs", &copy.to_string_lossy()]);
        assert_eq!(res.status.code(), Some(1));
        assert!(stderr_str(&res).contains("unlisted-extra.txt"));
    }

    // Tamper 4: symlink inside bundle -> exit 1.
    {
        let copy = td.path().join("tamper-symlink");
        copy_dir_recursive(&prepared_dir, &copy);
        let outside = td.path().join("outside-target.txt");
        fs::write(
            &outside,
            fs::read(prepared_dir.join("case/builtin-roots.txt")).expect("read builtin-roots"),
        )
        .expect("write outside target");
        let target_in_bundle = copy.join("case/builtin-roots.txt");
        fs::remove_file(&target_in_bundle).expect("unlink");
        symlink(&outside, &target_in_bundle).expect("create symlink");
        let res = run_bin(&["inspect", "--inputs", &copy.to_string_lossy()]);
        assert_eq!(res.status.code(), Some(1));
        assert!(stderr_str(&res).contains("not a regular file"));
    }

    // Tamper 5: duplicate JSON key in `PIN.json` (re-hashed in `SHA256SUMS`) -> exit 1.
    {
        let copy = td.path().join("tamper-dup-json");
        copy_dir_recursive(&prepared_dir, &copy);
        let dup_pin = r#"{
  "checkers": {
    "con-leche": {
      "revision": "bc6676101c488e21ce71a317b33905534d497e14",
      "url": "https://github.com/leanprover/con-leche.git"
    },
    "con-ron": {
      "revision": "6fd8fee454dd71398ed7975ff3517058b5f5d8b6",
      "url": "https://github.com/leanprover/con-ron.git"
    }
  },
  "lean_revision": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
  "mathlib_revision": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
  "toolchain": "leanprover/lean4:v4.36.0",
  "toolchain": "leanprover/lean4:v4.36.0"
}
"#;
        replace_file(&copy.join("PIN.json"), dup_pin.as_bytes());
        let new_pin_sha = sha256_file(&copy.join("PIN.json")).expect("hash dup PIN");
        let sums_text = fs::read_to_string(copy.join("SHA256SUMS")).expect("read SHA256SUMS");
        let updated: Vec<String> = sums_text
            .lines()
            .map(|line| {
                if line.ends_with("  PIN.json") {
                    format!("{new_pin_sha}  PIN.json")
                } else {
                    line.to_owned()
                }
            })
            .collect();
        replace_file(
            &copy.join("SHA256SUMS"),
            (updated.join("\n") + "\n").as_bytes(),
        );

        let res = run_bin(&["inspect", "--inputs", &copy.to_string_lossy()]);
        assert_eq!(res.status.code(), Some(1));
        assert!(
            stderr_str(&res).contains("Duplicate JSON key"),
            "expected duplicate JSON key error, got: {}",
            stderr_str(&res)
        );
    }

    // Tamper 6: unsafe path in `SHA256SUMS` (`../escape`) -> exit 1.
    {
        let copy = td.path().join("tamper-unsafe-path");
        copy_dir_recursive(&prepared_dir, &copy);
        let mut sums_text = fs::read_to_string(copy.join("SHA256SUMS")).expect("read SHA256SUMS");
        sums_text.push_str(&format!("{}  ../escape\n", hex64('a')));
        replace_file(&copy.join("SHA256SUMS"), sums_text.as_bytes());

        let res = run_bin(&["inspect", "--inputs", &copy.to_string_lossy()]);
        assert_eq!(res.status.code(), Some(1));
        assert!(
            stderr_str(&res).contains("../escape")
                || stderr_str(&res).contains("Unsafe relative path"),
            "expected unsafe path error, got: {}",
            stderr_str(&res)
        );
    }
}

#[cfg(not(target_os = "linux"))]
#[test]
fn non_linux_host_check_refused_with_linux_diagnostic_and_no_pass() {
    let td = TestDir::new("zygmund-nonlinux");
    let (repo, _) = checkout_under_test(&td);
    let work = td.path().join("work");

    let out = run_bin(&[
        "check",
        "--repo",
        &repo.to_string_lossy(),
        "--work",
        &work.to_string_lossy(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    let combined = format!("{}\n{}", stdout_str(&out), stderr_str(&out)).to_ascii_lowercase();
    assert!(
        combined.contains("linux"),
        "expected Linux diagnostic on non-Linux host, got: {combined}"
    );
    assert!(
        !work.join("PASS.json").exists(),
        "non-Linux refusal must not create PASS.json"
    );
    assert!(
        !work.exists(),
        "non-Linux refusal should fail before creating --work directory"
    );
}
