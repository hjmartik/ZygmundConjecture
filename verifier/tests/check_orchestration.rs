//! Fixture orchestration tests for the real `zygmund-verify check` entry point.
//!
//! All tests in this file run the production `cli::run_with_runtime` / `verify.rs` /
//! `provision.rs` / `work.rs` / `sandbox.rs` / `reference.rs` / `bundle.rs` logic
//! against deterministic POSIX child-process fixture scripts. Fixture evidence is
//! strictly for orchestration testing and never constitutes real Linux proof verification.

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::RwLock;

use serde_json::{Value, json};
use zygmund_verify::cli::run_with_runtime;
use zygmund_verify::runtime::{
    RuntimeContext, reset_interrupt_flag_for_test, set_interrupt_flag_for_test,
};
use zygmund_verify::util::{sha256_bytes, sha256_file, sha256_str, unique_run_id};
use zygmund_verify::verify::read_receipt_for_test;

static TEST_LOCK: RwLock<()> = RwLock::new(());

const LEAN_REV: &str = "1111111111111111111111111111111111111111";
const MATHLIB_REV: &str = "2222222222222222222222222222222222222222";
const CON_LECHE_REV: &str = "3333333333333333333333333333333333333333";
const CON_RON_REV: &str = "4444444444444444444444444444444444444444";
const BATTERIES_REV: &str = "5555555555555555555555555555555555555555";

struct InterruptResetGuard;

impl Drop for InterruptResetGuard {
    fn drop(&mut self) {
        reset_interrupt_flag_for_test();
    }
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

fn write_file(path: &Path, bytes: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent");
    }
    fs::write(path, bytes).expect("write file");
}

fn write_exec(path: &Path, script: &str) {
    write_file(path, script.as_bytes());
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod 755");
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

/// Complete isolated fixture harness: synthetic mini-checkout + fixture toolchain/host binaries.
struct FixtureHarness {
    _td: TestDir,
    repo_dir: PathBuf,
    manifest_sha256: String,
    cfg_dir: PathBuf,
    fixture_bin: PathBuf,
}

impl FixtureHarness {
    fn new(prefix: &str) -> Self {
        let td = TestDir::new(prefix);
        let root = td.path();
        let repo_dir = root.join("mini-checkout");
        let cfg_dir = root.join("fixture-cfg");
        let fixture_bin = root.join("fixture-bin");
        let toolchain_bin = root.join("fixture-toolchain/bin");
        let standalone_src = root.join("fixture-standalone-src");

        fs::create_dir_all(&cfg_dir).expect("create cfg_dir");
        fs::create_dir_all(&fixture_bin).expect("create fixture_bin");
        fs::create_dir_all(&toolchain_bin).expect("create toolchain_bin");
        fs::create_dir_all(&standalone_src).expect("create standalone_src");

        let manifest_sha256 = build_mini_checkout(&repo_dir);
        install_fixture_scripts(&cfg_dir, &fixture_bin, &toolchain_bin, &standalone_src);

        Self {
            _td: td,
            repo_dir,
            manifest_sha256,
            cfg_dir,
            fixture_bin,
        }
    }

    fn root(&self) -> &Path {
        self._td.path()
    }

    fn runtime(&self) -> RuntimeContext {
        RuntimeContext {
            is_production: false,
            os_override: Some("Linux".to_owned()),
            euid_override: Some(1000),
            path_override: Some(format!("{}:/usr/bin:/bin", self.fixture_bin.display())),
            host_net_ns_override: Some("net:[fixture-host-ns]".to_owned()),
        }
    }

    fn set_knob(&self, name: &str, value: &str) {
        write_file(&self.cfg_dir.join(name), value.as_bytes());
    }

    fn clear_knob(&self, name: &str) {
        let _ = fs::remove_file(self.cfg_dir.join(name));
    }

    fn run_cli(&self, rt: &RuntimeContext, args: &[&str]) -> (i32, String, String) {
        let mut argv = Vec::with_capacity(args.len() + 1);
        argv.push("zygmund-verify".to_owned());
        for a in args {
            argv.push((*a).to_owned());
        }
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let code = run_with_runtime(&argv, rt, &mut stdout, &mut stderr);
        (
            code,
            String::from_utf8_lossy(&stdout).into_owned(),
            String::from_utf8_lossy(&stderr).into_owned(),
        )
    }
}

fn build_mini_checkout(root: &Path) -> String {
    let spec_base_src = b"import Mathlib.Data.Nat.Basic\ndef specBase : Prop := True\n";
    let spec_src = b"import Zygmund.Spec.Base\ndef specMain : Prop := specBase\n";
    let prod_root_src = b"import Zygmund.Spec\ntheorem firstProof : specBase := trivial\ntheorem secondProof : specMain := trivial\n";
    let example_src = b"import Zygmund\nimport Mathlib.Analysis.Normed.Field.Basic\n";
    let challenge_src = b"import Zygmund.Spec\npublic theorem ZygmundChecked.First : specBase := by sorry\npublic theorem ZygmundChecked.Second : specMain := by sorry\n";
    let solution_src = b"import Zygmund\n";
    let inspect_src = b"import Lean\n";
    let pub_iface_src = b"import Zygmund\n";
    let toolchain = b"leanprover/lean4:v4.36.0\n";
    let lakefile = b"name = \"zygmund\"\n";

    let lake_manifest = json!({
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": [
            {
                "name": "batteries",
                "type": "git",
                "rev": BATTERIES_REV,
                "url": "https://github.com/leanprover-community/batteries.git"
            },
            {
                "name": "mathlib",
                "type": "git",
                "rev": MATHLIB_REV,
                "url": "https://github.com/leanprover-community/mathlib4.git"
            }
        ]
    })
    .to_string();

    let pin_json = json!({
        "toolchain": "leanprover/lean4:v4.36.0",
        "lean_revision": LEAN_REV,
        "mathlib_revision": MATHLIB_REV,
        "checkers": {
            "con-leche": {
                "url": "https://github.com/leanprover/con-leche.git",
                "revision": CON_LECHE_REV
            },
            "con-ron": {
                "url": "https://github.com/leanprover/con-ron.git",
                "revision": CON_RON_REV
            }
        }
    })
    .to_string();

    let comparator_json = json!({
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "definition_names": [],
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "theorem_names": ["ZygmundChecked.First", "ZygmundChecked.Second"]
    })
    .to_string();

    let targets_json = json!({
        "imports": ["Zygmund"],
        "targets": [
            {
                "contract": "Zygmund.Spec.First",
                "export": "ZygmundChecked.First",
                "proof": "firstProof",
                "proof_module": "Zygmund"
            },
            {
                "contract": "Zygmund.Spec.Second",
                "export": "ZygmundChecked.Second",
                "proof": "secondProof",
                "proof_module": "Zygmund"
            }
        ]
    })
    .to_string();

    let axioms_json = json!({
        "ZygmundChecked.First": ["Classical.choice", "propext"],
        "ZygmundChecked.Second": []
    })
    .to_string();

    let controls_json = json!({
        "positive": { "target": "addition_commutes", "exit": 0 },
        "statement-mismatch": { "target": "addition_commutes", "exit": 1 },
        "definition-mismatch": { "target": "compareFixture", "exit": 1 }
    })
    .to_string();

    let identities_json = json!({
        "Zygmund.Spec.First": {
            "module": "Zygmund.Spec.Base",
            "type_sha256": sha256_str("Prop"),
            "definition_sha256": sha256_str("True"),
            "projectReferences": [],
            "axioms": []
        },
        "Zygmund.Spec.Second": {
            "module": "Zygmund.Spec",
            "type_sha256": sha256_str("Prop"),
            "definition_sha256": sha256_str(""),
            "projectReferences": ["Zygmund.Spec.First"],
            "axioms": ["propext"]
        }
    })
    .to_string();
    let identities_gz = gzip_bytes(identities_json.as_bytes());
    let builtin_roots = b"propext\nClassical.choice\nQuot.sound\nEq\n";

    let snapshot_json = json!({
        "targets_sha256": sha256_str(&targets_json),
        "lake_manifest_sha256": sha256_str(&lake_manifest),
        "sources": {
            "Zygmund": sha256_bytes(prod_root_src),
            "Zygmund.Spec": sha256_bytes(spec_src),
            "Zygmund.Spec.Base": sha256_bytes(spec_base_src)
        },
        "example_sources": {
            "ZygmundExamples": sha256_bytes(example_src)
        },
        "specification_sources": {
            "Zygmund.Spec": sha256_bytes(spec_src),
            "Zygmund.Spec.Base": sha256_bytes(spec_base_src)
        },
        "specification_declarations": 2,
        "replay_roots": ["Zygmund", "Zygmund.Spec.Base"],
        "warnings_as_errors": ["Zygmund", "Zygmund.Spec", "Zygmund.Spec.Base"],
        "comparison_sources": {
            "Challenge": sha256_bytes(challenge_src),
            "Solution": sha256_bytes(solution_src),
            "Inspect": sha256_bytes(inspect_src),
            "PublicInterface": sha256_bytes(pub_iface_src)
        }
    })
    .to_string();

    write_file(&root.join("lean/Zygmund.lean"), prod_root_src);
    write_file(&root.join("lean/Zygmund/Spec.lean"), spec_src);
    write_file(&root.join("lean/Zygmund/Spec/Base.lean"), spec_base_src);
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

    let control_files: &[(&str, &str, &str)] = &[
        (
            "positive",
            "Challenge",
            "{\"control\":\"positive\",\"role\":\"Challenge\",\"target\":\"addition_commutes\"}\n",
        ),
        (
            "positive",
            "Solution",
            "{\"control\":\"positive\",\"role\":\"Solution\",\"target\":\"addition_commutes\"}\n",
        ),
        (
            "statement-mismatch",
            "Challenge",
            "{\"control\":\"statement-mismatch\",\"role\":\"Challenge\",\"target\":\"addition_commutes\"}\n",
        ),
        (
            "statement-mismatch",
            "Solution",
            "{\"control\":\"statement-mismatch\",\"role\":\"Solution\",\"target\":\"addition_commutes\"}\n",
        ),
        (
            "definition-mismatch",
            "Challenge",
            "{\"control\":\"definition-mismatch\",\"role\":\"Challenge\",\"target\":\"compareFixture\"}\n",
        ),
        (
            "definition-mismatch",
            "Solution",
            "{\"control\":\"definition-mismatch\",\"role\":\"Solution\",\"target\":\"compareFixture\"}\n",
        ),
    ];
    for &(key, role, content) in control_files {
        write_file(
            &root.join(format!(
                "verification/comparator/controls/{key}/{role}.ndjson"
            )),
            content.as_bytes(),
        );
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
            "spec/Zygmund/Spec/Base.lean",
            root.join("lean/Zygmund/Spec/Base.lean"),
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
            "src/Zygmund/Spec/Base.lean",
            root.join("lean/Zygmund/Spec/Base.lean"),
        ),
        (
            "src/lake-manifest.json",
            root.join("lean/lake-manifest.json"),
        ),
        ("src/lakefile.toml", root.join("lean/lakefile.toml")),
        ("src/lean-toolchain", root.join("lean/lean-toolchain")),
    ]);

    let mut lines = Vec::with_capacity(entries.len());
    for (name, path) in &entries {
        let digest = sha256_file(path).expect("hash checkout input");
        lines.push(format!("{digest}  {name}"));
    }
    let manifest_path = root.join("verification/inputs/SHA256SUMS");
    write_file(&manifest_path, (lines.join("\n") + "\n").as_bytes());
    let manifest_sha = sha256_file(&manifest_path).expect("hash manifest");

    let results_json = json!({
        "current_inputs": {
            "full_comparison": "pending independent Linux run",
            "input_manifest_sha256": manifest_sha
        },
        "independent_linux": "pending",
        "input_manifest_sha256": "54d546f9d02661283cf27812d6d519050f9e2cd729adf276c996ce1b5b0acc24"
    })
    .to_string();
    write_file(
        &root.join("verification/RESULTS.json"),
        results_json.as_bytes(),
    );

    manifest_sha
}

fn standalone_checker_script(cfg_dir: &Path, tool_name: &str) -> String {
    let cfg = cfg_dir.display();
    format!(
        r#"#!/bin/sh
set -eu
CFG_DIR='{cfg}'
TOOL='{tool_name}'

c_path=""
s_path=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --verified|--jobs=*) shift ;;
    --compare)
      c_path="$2"
      s_path="$3"
      shift 3
      ;;
    *) shift ;;
  esac
done

printf '%s: verified mode (--verified)\n' "$TOOL"

if cmp -s "$c_path" "$s_path" && grep -q '"control":"positive"' "$c_path"; then
  if [ "$TOOL" = "con-leche" ] && [ -f "$CFG_DIR/bad_admitted_exit" ]; then
    printf '%s: use of the sorryAx axiom in value of addition_commutes (wrong exit)\n' "$TOOL"
    exit 1
  fi
  if [ "$TOOL" = "con-leche" ] && [ -f "$CFG_DIR/bad_admitted_reason" ]; then
    printf '%s: declined without naming expected axiom\n' "$TOOL"
    exit 2
  fi
  printf '%s: use of the sorryAx axiom in value of addition_commutes (rejected)\n' "$TOOL"
  exit 2
fi

if grep -q '"control":"statement-mismatch"' "$c_path"; then
  if [ "$TOOL" = "con-leche" ] && [ -f "$CFG_DIR/bad_stmt_reason" ]; then
    printf '%s: generic type error without expected wording\n' "$TOOL"
    exit 1
  fi
  printf "%s: the solution's addition_commutes has another type\n" "$TOOL"
  exit 1
fi

if grep -q '"control":"definition-mismatch"' "$c_path"; then
  printf '%s: axiom compareFixture is not justified because type reads compareFixtureValue\n' "$TOOL"
  exit 1
fi

if grep -q '"control":"positive"' "$c_path"; then
  printf '%s: theorem addition_commutes justified by the solution\n' "$TOOL"
  exit 0
fi

if [ "$TOOL" = "con-ron" ] && [ -f "$CFG_DIR/bad_con_ron_omit_target" ]; then
  printf '%s: theorem ZygmundChecked.First justified by the solution\n' "$TOOL"
  exit 0
fi

if [ "$TOOL" = "con-ron" ] && [ -f "$CFG_DIR/bad_con_ron_dup_target" ]; then
  printf '%s: theorem ZygmundChecked.First justified by the solution\n' "$TOOL"
  printf '%s: theorem ZygmundChecked.First justified by the solution\n' "$TOOL"
  exit 0
fi

printf '%s: theorem ZygmundChecked.First justified by the solution\n' "$TOOL"
printf '%s: theorem ZygmundChecked.Second justified by the solution\n' "$TOOL"
exit 0
"#
    )
}

fn install_fixture_scripts(
    cfg_dir: &Path,
    fixture_bin: &Path,
    toolchain_bin: &Path,
    standalone_src: &Path,
) {
    let cfg = cfg_dir.display();
    let lean_bin = toolchain_bin.join("lean");
    let standalone_con_leche = standalone_src.join("con-leche");
    let standalone_con_ron = standalone_src.join("con-ron");

    write_exec(
        &standalone_con_leche,
        &standalone_checker_script(cfg_dir, "con-leche"),
    );
    write_exec(
        &standalone_con_ron,
        &standalone_checker_script(cfg_dir, "con-ron"),
    );

    // 1. bwrap fixture: checks isolation flags, handles preflight & sandbox-boundary, remaps mounts.
    let bwrap_script = format!(
        r#"#!/bin/sh
set -eu
CFG_DIR='{cfg}'

if [ "${{1:-}}" = "--version" ]; then
  printf 'bubblewrap 0.9.0-fixture\n'
  exit 0
fi

HAS_UNSHARE_ALL=0
HAS_UNSHARE_USER=0
HAS_DISABLE_USERNS=0
HAS_CAP_DROP_ALL=0
HAS_CLEARENV=0
IS_ROOT_RO=0

M_LEAN=""
M_PACKAGES=""
M_SRC=""
M_SRC_RO=0
M_OBJECTS=""
M_CASE=""
M_EXPORTS=""
M_LIBRARY=""
M_CHECKER=""
M_ORIGINAL=""
SET_HOME=""
CHDIR_VAL=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --)
      shift
      break
      ;;
    --unshare-all) HAS_UNSHARE_ALL=1; shift ;;
    --unshare-user) HAS_UNSHARE_USER=1; shift ;;
    --disable-userns) HAS_DISABLE_USERNS=1; shift ;;
    --die-with-parent|--new-session) shift ;;
    --clearenv) HAS_CLEARENV=1; shift ;;
    --cap-drop)
      if [ "${{2:-}}" = "ALL" ]; then HAS_CAP_DROP_ALL=1; fi
      shift 2
      ;;
    --proc|--dev|--tmpfs|--dir) shift 2 ;;
    --chdir)
      CHDIR_VAL="$2"
      shift 2
      ;;
    --setenv)
      if [ "$2" = "HOME" ]; then SET_HOME="$3"; fi
      shift 3
      ;;
    --ro-bind)
      src="$2"
      dst="$3"
      shift 3
      case "$dst" in
        /) if [ "$src" = "/" ]; then IS_ROOT_RO=1; fi ;;
        /lean) M_LEAN="$src" ;;
        /packages) M_PACKAGES="$src" ;;
        /src) M_SRC="$src"; M_SRC_RO=1 ;;
        /objects) M_OBJECTS="$src" ;;
        /case) M_CASE="$src" ;;
        /exports) M_EXPORTS="$src" ;;
        /library) M_LIBRARY="$src" ;;
        /checker) M_CHECKER="$src" ;;
        /original) M_ORIGINAL="$src" ;;
      esac
      ;;
    --bind)
      src="$2"
      dst="$3"
      shift 3
      case "$dst" in
        /objects) M_OBJECTS="$src" ;;
        /src) M_SRC="$src"; M_SRC_RO=0 ;;
      esac
      ;;
    *)
      printf 'unexpected bwrap flag: %s\n' "$1" >&2
      exit 97
      ;;
  esac
done

if [ "$HAS_UNSHARE_ALL" -ne 1 ] || [ "$HAS_UNSHARE_USER" -ne 1 ] || [ "$HAS_DISABLE_USERNS" -ne 1 ] || [ "$HAS_CAP_DROP_ALL" -ne 1 ]; then
  printf 'missing required bwrap isolation flags\n' >&2
  exit 96
fi

if [ "$IS_ROOT_RO" -eq 1 ] && [ "${{1:-}}" = "/bin/true" ]; then
  if [ -f "$CFG_DIR/fail_preflight" ]; then
    printf 'bwrap: setting up uid map: Permission denied\n' >&2
    exit 1
  fi
  exit 0
fi

if [ "$HAS_CLEARENV" -ne 1 ]; then
  printf 'missing --clearenv in sandboxed bwrap invocation\n' >&2
  exit 95
fi

if [ "${{1:-}}" = "/bin/sh" ] && [ "${{4:-}}" = "sandbox-probe" ]; then
  if [ -f "$CFG_DIR/fail_boundary" ]; then
    printf 'fixture boundary probe failure\n' >&2
    exit 1
  fi
  sentinel="$5"
  host_net="$6"
  if [ "$M_SRC_RO" -ne 1 ] || [ ! -f "$M_SRC/inside" ]; then
    printf 'boundary probe missing ro /src/inside\n' >&2
    exit 1
  fi
  if [ "$SET_HOME" != "/tmp/home" ]; then
    printf 'boundary probe wrong HOME: %s\n' "$SET_HOME" >&2
    exit 1
  fi
  if [ -z "$host_net" ]; then
    printf 'boundary probe missing host_net\n' >&2
    exit 1
  fi
  case "$sentinel" in
    "$M_SRC"/*)
      printf 'sentinel unexpectedly inside /src\n' >&2
      exit 1
      ;;
  esac
  if [ ! -f "$sentinel" ]; then
    printf 'sentinel missing on host\n' >&2
    exit 1
  fi
  exit 0
fi

map_arg() {{
  val="$1"
  case "$val" in
    --root=/src) printf '%s' "--root=$M_SRC" ;;
    --root=/case) printf '%s' "--root=$M_CASE" ;;
    /checker) printf '%s' "$M_CHECKER" ;;
    /lean) printf '%s' "$M_LEAN" ;;
    /lean/*) printf '%s' "$M_LEAN/${{val#/lean/}}" ;;
    /packages) printf '%s' "$M_PACKAGES" ;;
    /packages/*) printf '%s' "$M_PACKAGES/${{val#/packages/}}" ;;
    /src) printf '%s' "$M_SRC" ;;
    /src/*) printf '%s' "$M_SRC/${{val#/src/}}" ;;
    /objects) printf '%s' "$M_OBJECTS" ;;
    /objects/*) printf '%s' "$M_OBJECTS/${{val#/objects/}}" ;;
    /case) printf '%s' "$M_CASE" ;;
    /case/*) printf '%s' "$M_CASE/${{val#/case/}}" ;;
    /exports) printf '%s' "$M_EXPORTS" ;;
    /exports/*) printf '%s' "$M_EXPORTS/${{val#/exports/}}" ;;
    /library) printf '%s' "$M_LIBRARY" ;;
    /library/*) printf '%s' "$M_LIBRARY/${{val#/library/}}" ;;
    /original) printf '%s' "$M_ORIGINAL" ;;
    /original/*) printf '%s' "$M_ORIGINAL/${{val#/original/}}" ;;
    *) printf '%s' "$val" ;;
  esac
}}

if [ -n "$CHDIR_VAL" ]; then
  mapped_cwd="$(map_arg "$CHDIR_VAL")"
  cd "$mapped_cwd"
fi

n=$#
i=0
while [ "$i" -lt "$n" ]; do
  arg="$1"
  shift
  mapped="$(map_arg "$arg")"
  set -- "$@" "$mapped"
  i=$((i + 1))
done

export PATH="$M_LEAN/bin:/usr/bin:/bin"
export LEAN_SYSROOT="$M_LEAN"
export BWRAP_PACKAGES="$M_PACKAGES"
export BWRAP_OBJECTS="$M_OBJECTS"
export BWRAP_ORIGINAL="$M_ORIGINAL"
export BWRAP_SRC="$M_SRC"
export BWRAP_CASE="$M_CASE"
export BWRAP_EXPORTS="$M_EXPORTS"

exec "$@"
"#
    );
    write_exec(&fixture_bin.join("bwrap"), &bwrap_script);

    // 2. elan fixture
    let elan_script = format!(
        r#"#!/bin/sh
set -eu
CFG_DIR='{cfg}'
LEAN_BIN='{lean}'

if [ -f "$CFG_DIR/forbid_online" ]; then
  printf 'ERROR: online elan invocation forbidden\n' >&2
  exit 99
fi

case "${{1:-}}" in
  toolchain)
    mkdir -p "$ELAN_HOME"
    cp -R "${{LEAN_BIN%/bin/lean}}" "$ELAN_HOME/toolchain"
    printf 'info: toolchain installed (fixture)\n'
    exit 0
    ;;
  which)
    printf '%s\n' "$ELAN_HOME/toolchain/bin/lean"
    exit 0
    ;;
  *)
    printf 'unexpected elan command: %s\n' "$*" >&2
    exit 1
    ;;
esac
"#,
        lean = lean_bin.display()
    );
    write_exec(&fixture_bin.join("elan"), &elan_script);

    // 3. git fixture
    let git_script = format!(
        r#"#!/bin/sh
set -eu
CFG_DIR='{cfg}'
DIR="."
if [ "${{1:-}}" = "-C" ]; then
  DIR="$2"
  shift 2
fi
cmd="${{1:-}}"
shift || true
case "$cmd" in
  init)
    mkdir -p "$1/.git"
    ;;
  remote)
    printf '%s\n' "$3" > "$DIR/.git/fixture_url"
    ;;
  fetch)
    if [ -f "$CFG_DIR/forbid_online" ]; then
      printf 'ERROR: online git fetch forbidden\n' >&2
      exit 99
    fi
    rev=""
    for a in "$@"; do rev="$a"; done
    printf '%s\n' "$rev" > "$DIR/.git/fixture_fetch_head"
    ;;
  checkout)
    cp "$DIR/.git/fixture_fetch_head" "$DIR/.git/fixture_head"
    base="$(basename "$PWD")"
    if [ "$DIR" != "." ]; then
      base="$(basename "$DIR")"
    fi
    case "$base" in
      mathlib)
        cat > "$DIR/lake-manifest.json" <<'EOF'
{{
  "packagesDir": ".lake/packages",
  "packages": [
    {{"name": "batteries", "rev": "{BATTERIES_REV}"}}
  ]
}}
EOF
        ;;
      con-leche)
        printf '%s\n' 'leanprover/lean4:v4.36.0' > "$DIR/lean-toolchain"
        printf '%s\n' '{{"version":"1.0.0","packages":[]}}' > "$DIR/lake-manifest.json"
        ;;
      con-ron)
        printf '%s\n' '# fixture Cargo.lock' > "$DIR/Cargo.lock"
        ;;
    esac
    ;;
  rev-parse)
    if [ -f "$CFG_DIR/block_git_inspection" ]; then
      (
        trap 'touch "$CFG_DIR/git_descendant_terminated"; exit 0' TERM
        touch "$CFG_DIR/git_inspection_started"
        /bin/sleep 30
      ) &
      exit 0
    fi
    cat "$DIR/.git/fixture_head"
    ;;
  diff-index)
    if [ -f "$DIR/.git/fixture_dirty" ]; then
      printf 'dirty fixture checkout\n' >&2
      exit 1
    fi
    exit 0
    ;;
  *)
    printf 'unexpected fixture git command: %s\n' "$cmd" >&2
    exit 1
    ;;
esac
"#
    );
    write_exec(&fixture_bin.join("git"), &git_script);

    // 4. rustup fixture
    let rustup_script = format!(
        r#"#!/bin/sh
set -eu
CFG_DIR='{cfg}'
STANDALONE_CON_RON='{con_ron}'

if [ -f "$CFG_DIR/forbid_online" ]; then
  printf 'ERROR: online rustup invocation forbidden\n' >&2
  exit 99
fi

if [ "${{1:-}}" != "run" ]; then
  printf 'unexpected rustup command: %s\n' "$*" >&2
  exit 1
fi
shift 2
tool="${{1:-}}"
shift || true

case "$tool" in
  rustc)
    printf 'rustc 1.100.0 (fixture)\nrelease: 1.100.0\n'
    exit 0
    ;;
  cargo)
    if [ "${{1:-}}" = "--version" ]; then
      printf 'cargo 1.100.0 (fixture)\nrelease: 1.100.0\n'
      exit 0
    fi
    target_dir=""
    while [ "$#" -gt 0 ]; do
      if [ "$1" = "--target-dir" ]; then
        target_dir="$2"
        shift 2
      else
        shift
      fi
    done
    if [ -z "$target_dir" ]; then
      printf 'missing --target-dir in cargo build\n' >&2
      exit 1
    fi
    mkdir -p "$target_dir/release"
    cp "$STANDALONE_CON_RON" "$target_dir/release/con-ron"
    chmod 755 "$target_dir/release/con-ron"
    exit 0
    ;;
  *)
    printf 'unexpected rustup tool: %s\n' "$tool" >&2
    exit 1
    ;;
esac
"#,
        con_ron = standalone_con_ron.display()
    );
    write_exec(&fixture_bin.join("rustup"), &rustup_script);

    // 5. lean fixture
    let lean_script = format!(
        r#"#!/bin/sh
set -eu
CFG_DIR='{cfg}'

if [ "${{1:-}}" = "--version" ]; then
  printf 'Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit {LEAN_REV}, Release)\n'
  exit 0
fi

out_olean=""
src_file=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    -o)
      out_olean="$2"
      shift 2
      ;;
    -*)
      shift
      ;;
    *)
      src_file="$1"
      shift
      ;;
  esac
done

case "$src_file" in
  *UpstreamImports.lean)
    if [ ! -f "$src_file" ]; then
      printf 'missing UpstreamImports.lean\n' >&2
      exit 1
    fi
    if [ -f "$CFG_DIR/sleep_upstream_probe_secs" ]; then
      sleep "$(cat "$CFG_DIR/sleep_upstream_probe_secs")"
    fi
    while read -r kind name; do
      case "$kind $name" in
        'import Mathlib.'*)
          obj="$(printf '%s' "$name" | tr '.' '/')"
          if [ ! -f "$BWRAP_PACKAGES/mathlib/.lake/build/lib/lean/$obj.olean" ]; then
            printf 'missing upstream object %s\n' "$name" >&2
            exit 1
          fi
          if [ ! -f "$BWRAP_PACKAGES/batteries/.lake/build/lib/lean/Batteries/Util.olean" ]; then
            printf 'missing transitive upstream object Batteries.Util\n' >&2
            exit 1
          fi
          ;;
      esac
    done < "$src_file"
    exit 0
    ;;
esac

if [ -f "$CFG_DIR/sleep_lean_secs" ]; then
  secs="$(cat "$CFG_DIR/sleep_lean_secs")"
  sleep "$secs"
fi

case "$src_file" in
  *Inspect.lean)
    cat > environment.json <<'EOF'
[
  {{
    "name": "Zygmund.Spec.First",
    "module": "Zygmund.Spec.Base",
    "type": "Prop",
    "value": "True",
    "projectReferences": [],
    "axioms": []
  }},
  {{
    "name": "Zygmund.Spec.Second",
    "module": "Zygmund.Spec",
    "type": "Prop",
    "value": null,
    "projectReferences": ["Zygmund.Spec.First"],
    "axioms": ["propext"]
  }}
]
EOF
    exit 0
    ;;
  *PublicInterface.lean)
    exit 0
    ;;
esac

if [ -n "$out_olean" ]; then
  stem="${{out_olean%.olean}}"
  for ext in .olean .olean.private .olean.server .ir .ir.sig; do
    printf 'fixture-sidecar %s %s\n' "$src_file" "$ext" > "${{stem}}${{ext}}"
  done
fi

case "$src_file" in
  *Challenge.lean)
    printf '/case/Challenge.lean:2:15: warning: declaration uses `sorry`\n'
    if [ -f "$CFG_DIR/duplicate_challenge" ]; then
      printf '/case/Challenge.lean:2:15: warning: declaration uses `sorry`\n'
    else
      printf '/case/Challenge.lean:3:15: warning: declaration uses `sorry`\n'
    fi
    ;;
  *Solution.lean)
    printf "'ZygmundChecked.First' depends on axioms: [propext, Classical.choice]\n"
    printf "'ZygmundChecked.Second' does not depend on any axioms\n"
    ;;
esac
exit 0
"#
    );
    write_exec(&lean_bin, &lean_script);

    // 6. lake fixture (handles cache get, build, con-leche build, and paranoid comparator)
    let lake_script = format!(
        r#"#!/bin/sh
set -eu
CFG_DIR='{cfg}'
STANDALONE_CON_LECHE='{con_leche}'

sub="${{1:-}}"
shift || true

case "$sub" in
  exe)
    if [ -f "$CFG_DIR/forbid_online" ]; then
      printf 'ERROR: online lake exe cache get forbidden\n' >&2
      exit 99
    fi
    mkdir -p .lake/build/lib/lean/Mathlib/Data/Nat
    printf 'cached-olean\n' > .lake/build/lib/lean/Mathlib/Data/Nat/Basic.olean
    mkdir -p ../batteries/.lake/build/lib/lean/Batteries
    printf 'cached-batteries\n' > ../batteries/.lake/build/lib/lean/Batteries/Util.olean
    exit 0
    ;;
  build)
    if [ -f "$CFG_DIR/forbid_online" ]; then
      printf 'ERROR: online lake build forbidden\n' >&2
      exit 99
    fi
    if [ "${{1:-}}" = "con-leche" ]; then
      mkdir -p .lake/build/bin
      cp "$STANDALONE_CON_LECHE" .lake/build/bin/con-leche
      chmod 755 .lake/build/bin/con-leche
      exit 0
    fi
    if [ "${{1:-}}" = "Mathlib" ]; then
      mkdir -p .lake/build/lib/lean/Mathlib/Data/Nat
      mkdir -p .lake/build/lib/lean/Mathlib/Analysis/Normed/Field
      printf 'built-olean\n' > .lake/build/lib/lean/Mathlib/Data/Nat/Basic.olean
      printf 'built-olean\n' > .lake/build/lib/lean/Mathlib/Analysis/Normed/Field/Basic.olean
      mkdir -p ../batteries/.lake/build/lib/lean/Batteries
      printf 'built-batteries\n' > ../batteries/.lake/build/lib/lean/Batteries/Util.olean
      exit 0
    fi
    for mod in "$@"; do
      rel="$(printf '%s' "$mod" | tr '.' '/')"
      target=".lake/build/lib/lean/${{rel}}.olean"
      mkdir -p "$(dirname "$target")"
      printf 'built-missing-olean %s\n' "$mod" > "$target"
    done
    exit 0
    ;;
  comparator)
    c_path=""
    s_path=""
    while [ "$#" -gt 0 ]; do
      case "$1" in
        --challenge-from-export) c_path="$2"; shift 2 ;;
        --solution-from-export) s_path="$2"; shift 2 ;;
        --config) shift 2 ;;
        *) shift ;;
      esac
    done

    if cmp -s "$c_path" "$s_path" && grep -q '"control":"positive"' "$c_path"; then
      printf "error: Illegal axiom detected: 'sorryAx'\n"
      exit 1
    fi
    if grep -q '"control":"statement-mismatch"' "$c_path"; then
      printf "error: Challenge and solution theorem statement do not match: 'addition_commutes'\n"
      exit 1
    fi
    if grep -q '"control":"definition-mismatch"' "$c_path"; then
      printf "error: Const does not match between challenge and target 'compareFixtureValue'\n"
      exit 1
    fi

    any_failed=0
    run_kernel() {{
      kname="$1"
      bname="$2"
      bpath="$LEAN_SYSROOT/bin/$bname"
      if [ -f "$CFG_DIR/bad_slot_omit_marker" ] && grep -q 'ZYGMUND-CHECKER-CONTROL' "$bpath"; then
        any_failed=1
        return
      fi
      rc=0
      "$bpath" --comparator-check || rc=$?
      if [ "$rc" -eq 0 ]; then
        printf '%s kernel accepts the solution\n' "$kname"
      else
        any_failed=1
        printf '%s exited with %s\n' "$kname" "$rc"
      fi
    }}

    run_kernel "Lean paranoid" "leanchecker-paranoid"
    run_kernel "lean4lean" "lean4lean"
    run_kernel "nanoda" "nanoda_bin"
    run_kernel "con-leche" "con-leche"
    run_kernel "con-ron" "con-ron"

    if [ "$any_failed" -ne 0 ] && [ -f "$CFG_DIR/bad_slot_fail_extra" ]; then
      exit 1
    fi
    run_kernel "Lean default" "leanchecker"

    if [ "$any_failed" -ne 0 ]; then
      exit 1
    fi
    printf 'Your solution is okay!\n'
    exit 0
    ;;
  *)
    printf 'unexpected fixture lake subcommand: %s\n' "$sub" >&2
    exit 1
    ;;
esac
"#,
        con_leche = standalone_con_leche.display()
    );
    write_exec(&toolchain_bin.join("lake"), &lake_script);

    // 7. leanexport fixture
    let leanexport_script = format!(
        r#"#!/bin/sh
set -eu
role="$1"
shift
if [ "${{1:-}}" = "--" ]; then shift; fi
printf '{{"meta":{{"lean":{{"version":"4.36.0","githash":"{LEAN_REV}"}}}}}}\n'
printf '{{"role":"%s","roots":"%s"}}\n' "$role" "$*"
"#
    );
    write_exec(&toolchain_bin.join("leanexport"), &leanexport_script);

    // 8. leanchecker fixture
    let leanchecker_script = format!(
        r#"#!/bin/sh
set -eu
CFG_DIR='{cfg}'

if [ "${{1:-}}" = "--comparator-check" ]; then
  exit 0
fi

root=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --verbose) shift ;;
    *) root="$1"; shift ;;
  esac
done

if [ "$root" = "Zygmund" ]; then
  if [ ! -f "${{BWRAP_OBJECTS:-}}/Zygmund.olean" ] || [ -L "${{BWRAP_OBJECTS:-}}/Zygmund.olean" ]; then
    printf 'expected regular copied Zygmund.olean in replay view\n' >&2
    exit 1
  fi
  if [ -z "${{BWRAP_ORIGINAL:-}}" ]; then
    printf 'expected /original mount for prefix-directory replay root\n' >&2
    exit 1
  fi
  if [ -f "$CFG_DIR/bad_replay_prefix" ]; then
    printf 'replaying Zygmund\n'
    printf 'replaying Zygmund.Spec\n'
    exit 0
  fi
fi

printf 'replaying %s\n' "$root"
exit 0
"#
    );
    write_exec(&toolchain_bin.join("leanchecker"), &leanchecker_script);

    // 9. Bundled kernel binaries (distinct content from standalone checkers)
    for name in [
        "leanchecker-paranoid",
        "lean4lean",
        "nanoda_bin",
        "con-leche",
        "con-ron",
    ] {
        write_exec(
            &toolchain_bin.join(name),
            &format!("#!/bin/sh\n# bundled fixture {name}\nexit 0\n"),
        );
    }
}

fn list_subdirs(dir: &Path) -> Vec<PathBuf> {
    if !dir.is_dir() {
        return Vec::new();
    }
    let mut out: Vec<PathBuf> = fs::read_dir(dir)
        .expect("read_dir")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.is_dir())
        .collect();
    out.sort();
    out
}

fn find_new_dir(before: &[PathBuf], after: &[PathBuf]) -> PathBuf {
    let added: Vec<&PathBuf> = after.iter().filter(|p| !before.contains(p)).collect();
    assert_eq!(
        added.len(),
        1,
        "expected exactly 1 newly created directory, got {added:?}"
    );
    added[0].clone()
}

fn has_any_pass_receipt(dir: &Path) -> bool {
    if !dir.is_dir() {
        return false;
    }
    for entry in fs::read_dir(dir).expect("read_dir") {
        let path = entry.expect("entry").path();
        let is_pass = if path.is_dir() {
            has_any_pass_receipt(&path)
        } else {
            path.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|name| matches!(name, "PASS.json" | "FIXTURE-PASS.json"))
        };
        if is_pass {
            return true;
        }
    }
    false
}

#[test]
fn fixture_offline_refusal_before_downloads_and_no_children() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-offline-refusal");
    let work = fx.root().join("work");
    let rt = fx.runtime();

    let (code, _stdout, stderr) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    assert_eq!(code, 1, "expected offline refusal exit 1, stderr: {stderr}");
    assert!(
        stderr.contains("--allow-downloads"),
        "expected rerun hint with --allow-downloads: {stderr}"
    );
    assert!(
        stderr.contains("zygmund-verify check"),
        "expected exact rerun command in hint: {stderr}"
    );
    assert!(!has_any_pass_receipt(&work));
    assert!(
        list_subdirs(&work.join("runs")).is_empty(),
        "no run directory should be allocated on offline refusal"
    );
    assert!(
        list_subdirs(&work.join("provision/setups")).is_empty(),
        "no provisioning setup or child logs should be created on offline refusal"
    );
}

#[test]
fn fixture_root_user_refused() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-root-refused");
    let work = fx.root().join("work");
    let mut rt = fx.runtime();
    rt.euid_override = Some(0);

    let (code, _stdout, stderr) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code, 1);
    let lower = stderr.to_ascii_lowercase();
    assert!(
        lower.contains("non-root") || lower.contains("ordinary"),
        "expected non-root/ordinary user error: {stderr}"
    );
    assert!(
        !work.exists(),
        "root refusal must happen before creating work dir"
    );
    assert!(!has_any_pass_receipt(&work));
}

#[test]
fn fixture_cold_setup_full_pass_then_offline_reuse_and_isolation() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-cold-and-reuse");
    let work = fx.root().join("work");
    let rt = fx.runtime();

    // Run 1: cold setup with --allow-downloads.
    let (code1, stdout1, stderr1) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(
        code1, 0,
        "cold run failed: stdout={stdout1}\nstderr={stderr1}"
    );
    for needle in [
        "FIXTURE CHECKS PASSED (simulated run)",
        "checked_targets: 2",
        "Comparator 6/6 kernels accepted",
        "con-leche 2/2",
        "con-ron 2/2",
        "Challenge.ndjson:",
        "Solution.ndjson:",
        "reference_status: pending",
        "FIXTURE-PASS.json",
    ] {
        assert!(
            stdout1.contains(needle),
            "stdout missing {needle:?}:\n{stdout1}"
        );
    }

    let setups = list_subdirs(&work.join("provision/setups"));
    assert_eq!(setups.len(), 1);
    assert!(setups[0].join("PROVISION.json").is_file());
    assert!(setups[0].join("COMMANDS.json").is_file());
    let prov_cmds: Value =
        read_receipt_for_test(&setups[0].join("COMMANDS.json")).expect("read COMMANDS.json");
    assert!(
        prov_cmds
            .as_array()
            .expect("commands array")
            .iter()
            .any(|row| row["label"] == "build-missing-mathlib-imports"),
        "expected example-only missing Mathlib import build step in COMMANDS.json"
    );

    let runs_after_1 = list_subdirs(&work.join("runs"));
    assert_eq!(runs_after_1.len(), 1);
    let run1 = &runs_after_1[0];

    for expected_file in [
        "FIXTURE-PASS.json",
        "TOOLS.json",
        "controls.json",
        "spec-build.json",
        "src-build.json",
        "examples-build.json",
        "spec-fingerprint-readback.json",
        "solution-axioms.json",
        "ordinary-replay.json",
        "export-pair.json",
        "commands.jsonl",
        "exports/Challenge.ndjson",
        "exports/Solution.ndjson",
    ] {
        assert!(
            run1.join(expected_file).is_file(),
            "missing expected evidence artifact {expected_file}"
        );
    }

    for export_name in ["exports/Challenge.ndjson", "exports/Solution.ndjson"] {
        let mode = fs::metadata(run1.join(export_name))
            .expect("stat export")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o444, "{export_name} should be read-only 0o444");
    }

    let controls1: Value =
        read_receipt_for_test(&run1.join("controls.json")).expect("read controls.json");
    assert_eq!(
        controls1.as_object().expect("controls object").len(),
        17,
        "expected exactly 17 qualification control entries"
    );

    let pass1: Value =
        read_receipt_for_test(&run1.join("FIXTURE-PASS.json")).expect("read PASS.json");
    assert_eq!(pass1["status"], "fixture_pass");
    assert_eq!(pass1["run_kind"], "fixture");
    assert!(!run1.join("PASS.json").exists());
    assert_eq!(pass1["provision"]["reused"], false);
    assert_eq!(pass1["reference_status"], "pending");
    assert_eq!(pass1["anchor_source"], "checkout");
    assert_eq!(pass1["source_modules"], 3);
    assert_eq!(pass1["specification_modules"], 2);
    assert_eq!(pass1["specification_declarations"], 2);
    assert_eq!(pass1["bundle_manifest_sha256"], fx.manifest_sha256);

    let pass1_bytes = fs::read(run1.join("FIXTURE-PASS.json")).expect("read raw PASS.json");

    // Run 2: strictly offline reuse (forbid any online tool call!).
    fx.set_knob("forbid_online", "1");
    let (code2, stdout2, stderr2) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    assert_eq!(
        code2, 0,
        "offline reuse run failed: stdout={stdout2}\nstderr={stderr2}"
    );
    assert!(stdout2.contains("FIXTURE CHECKS PASSED (simulated run)"));

    let runs_after_2 = list_subdirs(&work.join("runs"));
    assert_eq!(runs_after_2.len(), 2);
    let run2 = find_new_dir(&runs_after_1, &runs_after_2);
    let pass2: Value =
        read_receipt_for_test(&run2.join("FIXTURE-PASS.json")).expect("read run2 PASS");
    assert_eq!(pass2["status"], "fixture_pass");
    assert_eq!(pass2["provision"]["reused"], true);
    assert_eq!(pass2["reference_status"], "pending");
    assert_eq!(pass2["anchor_source"], "checkout");

    // Run 1's PASS.json must remain byte-for-byte untouched.
    assert_eq!(
        fs::read(run1.join("FIXTURE-PASS.json")).expect("re-read run1 PASS"),
        pass1_bytes
    );
}

#[test]
fn fixture_incomplete_setup_refused_offline_and_recovered_in_fresh_generation() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-incomplete-setup");
    let work = fx.root().join("work");
    let rt = fx.runtime();

    let (code1, _, stderr1) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code1, 0, "initial setup failed: {stderr1}");

    let setups_before = list_subdirs(&work.join("provision/setups"));
    assert_eq!(setups_before.len(), 1);
    let broken_setup = setups_before[0].clone();
    let runs_before = list_subdirs(&work.join("runs"));

    // Corrupt setup 1 by deleting its PROVISION.json.
    fs::remove_file(broken_setup.join("PROVISION.json")).expect("remove PROVISION.json");

    // Offline check must refuse with exit 1 and create no new run or PASS.
    let (code_off, _, stderr_off) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    assert_eq!(code_off, 1);
    assert!(
        stderr_off.contains("--allow-downloads"),
        "expected DownloadsRequired hint: {stderr_off}"
    );
    assert_eq!(list_subdirs(&work.join("runs")).len(), runs_before.len());

    // Rerunning with --allow-downloads recovers in a brand-new setup generation and preserves broken setup.
    let (code_rec, _, stderr_rec) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code_rec, 0, "recovery run failed: {stderr_rec}");

    let setups_after = list_subdirs(&work.join("provision/setups"));
    assert_eq!(setups_after.len(), 2);
    assert!(
        broken_setup.is_dir(),
        "broken setup directory must be preserved"
    );
    let fresh_setup = find_new_dir(&setups_before, &setups_after);
    assert!(fresh_setup.join("PROVISION.json").is_file());

    let runs_after = list_subdirs(&work.join("runs"));
    let fresh_run = find_new_dir(&runs_before, &runs_after);
    let pass: Value =
        read_receipt_for_test(&fresh_run.join("FIXTURE-PASS.json")).expect("read fresh PASS");
    assert_eq!(pass["status"], "fixture_pass");
    assert_eq!(pass["provision"]["reused"], false);
}

#[test]
fn fixture_warm_setup_rechecks_imports_journal_and_bundled_executables() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-damaged-setup");
    let work = fx.root().join("work");
    let rt = fx.runtime();
    let check = [
        "check",
        "--repo",
        fx.repo_dir.to_str().unwrap(),
        "--work",
        work.to_str().unwrap(),
    ];
    let mut with_downloads = check.to_vec();
    with_downloads.push("--allow-downloads");
    let (code, _, stderr) = fx.run_cli(&rt, &with_downloads);
    assert_eq!(code, 0, "initial setup failed: {stderr}");
    let setups = list_subdirs(&work.join("provision/setups"));
    let old = &setups[0];
    let runs = list_subdirs(&work.join("runs"));
    let receipt = old.join("PROVISION.json");
    let receipt_bytes = fs::read(&receipt).unwrap();
    let journal = old.join("commands.jsonl");
    let journal_bytes = fs::read(&journal).unwrap();

    fx.set_knob("forbid_online", "1");
    let mut explicit = check.to_vec();
    explicit.extend(["--provision", receipt.to_str().unwrap()]);
    fs::remove_file(&journal).unwrap();
    let (code, _, stderr) = fx.run_cli(&rt, &explicit);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("commands.jsonl") && stderr.contains("evidence"),
        "{stderr}"
    );
    fs::write(&journal, &journal_bytes).unwrap();

    let log = old.join("logs/check-upstream-imports.log");
    let log_bytes = fs::read(&log).unwrap();
    fs::write(&log, b"changed command log\n").unwrap();
    let (code, _, stderr) = fx.run_cli(&rt, &explicit);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("check-upstream-imports.log") && stderr.contains("SHA-256"),
        "{stderr}"
    );
    fs::write(&log, log_bytes).unwrap();

    let bundled = old.join("elan-home/toolchain/bin/lean4lean");
    let bundled_bytes = fs::read(&bundled).unwrap();
    fs::write(&bundled, b"#!/bin/sh\nexit 99\n").unwrap();
    let (code, _, stderr) = fx.run_cli(&rt, &explicit);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("lean4lean") && stderr.contains("SHA-256"),
        "{stderr}"
    );
    fs::write(&bundled, &bundled_bytes).unwrap();

    let mathlib = old.join("packages/mathlib/.lake/build/lib/lean/Mathlib");
    let required = mathlib.join("Analysis/Normed/Field/Basic.olean");
    let required_bytes = fs::read(&required).unwrap();
    fs::remove_file(&required).unwrap();
    assert!(mathlib.is_dir());
    let (code, _, stderr) = fx.run_cli(&rt, &check);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("Mathlib.Analysis.Normed.Field.Basic"),
        "{stderr}"
    );
    assert!(
        stderr.contains("--allow-downloads") && stderr.contains("check-upstream-imports.log"),
        "{stderr}"
    );
    fs::write(&required, required_bytes).unwrap();

    let transitive = old.join("packages/batteries/.lake/build/lib/lean/Batteries/Util.olean");
    fs::remove_file(&transitive).unwrap();
    let (code, _, stderr) = fx.run_cli(&rt, &explicit);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("Batteries.Util") && stderr.contains("Supply a repaired receipt"),
        "{stderr}"
    );
    assert_eq!(list_subdirs(&work.join("runs")), runs);
    assert_eq!(list_subdirs(&work.join("provision/setups")), setups);

    fx.clear_knob("forbid_online");
    let (code, _, stderr) = fx.run_cli(&rt, &with_downloads);
    assert_eq!(code, 0, "managed repair failed: {stderr}");
    let repaired = list_subdirs(&work.join("provision/setups"));
    assert_eq!(repaired.len(), 2);
    let fresh = find_new_dir(&setups, &repaired);
    assert!(
        fresh
            .join("packages/batteries/.lake/build/lib/lean/Batteries/Util.olean")
            .is_file()
    );
    assert!(fresh.join("elan-home/toolchain/bin/lean4lean").is_file());
    assert!(!transitive.exists());
    assert_eq!(fs::read(&receipt).unwrap(), receipt_bytes);
    assert_eq!(fs::read(&journal).unwrap(), journal_bytes);

    // With downloads allowed, a warm probe timeout still stops before acquisition.
    fx.set_knob("sleep_upstream_probe_secs", "4");
    fx.set_knob("forbid_online", "1");
    let before_timeout = list_subdirs(&work.join("provision"));
    with_downloads.push("--timeout=1");
    let (code, _, stderr) = fx.run_cli(&rt, &with_downloads);
    assert_eq!(code, 1);
    assert!(
        stderr.contains("check-upstream-imports timed out"),
        "{stderr}"
    );
    assert_eq!(list_subdirs(&work.join("provision/setups")), repaired);
    let reuse = find_new_dir(&before_timeout, &list_subdirs(&work.join("provision")));
    assert!(
        fs::read_to_string(reuse.join("commands.jsonl"))
            .unwrap()
            .contains("\"exit\":\"timeout\"")
    );
}

#[test]
fn fixture_archive_check_requires_anchor_and_accepts_external_provision() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-archive-ext-prov");
    let work1 = fx.root().join("work1");
    let work2 = fx.root().join("work2");
    let archive = fx.root().join("prepared-archive");
    let rt = fx.runtime();

    let (code_prov, _, stderr_prov) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work1.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code_prov, 0, "initial provision failed: {stderr_prov}");
    let setup_dir = list_subdirs(&work1.join("provision/setups"))
        .into_iter()
        .next()
        .expect("setup dir");
    let provision_json = setup_dir.join("PROVISION.json");
    assert!(provision_json.is_file());

    let (code_prep, _, stderr_prep) = fx.run_cli(
        &rt,
        &[
            "prepare",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--out",
            &archive.to_string_lossy(),
        ],
    );
    assert_eq!(code_prep, 0, "prepare failed: {stderr_prep}");

    // Ensure subsequent archive check runs strictly offline.
    fx.set_knob("forbid_online", "1");

    // Without --expect-manifest: MUST fail exit 1 (trust anchor required for bare archive).
    let (code_no_anchor, _, stderr_no_anchor) = fx.run_cli(
        &rt,
        &[
            "check",
            "--inputs",
            &archive.to_string_lossy(),
            "--work",
            &work2.to_string_lossy(),
            "--provision",
            &provision_json.to_string_lossy(),
        ],
    );
    assert_eq!(code_no_anchor, 1);
    assert!(
        stderr_no_anchor.contains("--expect-manifest"),
        "expected missing anchor diagnostic: {stderr_no_anchor}"
    );
    assert!(!has_any_pass_receipt(&work2));

    // A historical Python receipt has no schema, raw command journal or toolchain hash map.
    let mut legacy: Value = read_receipt_for_test(&provision_json).unwrap();
    for field in [
        "schema_version",
        "verifier",
        "toolchain_sha256",
        "commands_journal_sha256",
        "mathlib_source_build",
        "rust_toolchain",
    ] {
        legacy.as_object_mut().unwrap().remove(field);
    }
    let mut commands: Vec<Value> =
        serde_json::from_slice(&fs::read(setup_dir.join("COMMANDS.json")).unwrap()).unwrap();
    for row in &mut commands {
        for field in ["label", "seconds", "expected_exit"] {
            row.as_object_mut().unwrap().remove(field);
        }
    }
    let legacy_commands = serde_json::to_vec_pretty(&commands).unwrap();
    let legacy_dir = fx.root().join("python-setup");
    write_file(&legacy_dir.join("COMMANDS.json"), &legacy_commands);
    legacy["commands_sha256"] = json!(sha256_bytes(&legacy_commands));
    legacy["provisioning_script_sha256"] = json!(sha256_str("fixture python provisioning script"));
    let legacy_provision = legacy_dir.join("PROVISION.json");
    write_file(
        &legacy_provision,
        &serde_json::to_vec_pretty(&legacy).unwrap(),
    );

    // With the edition digest, the archive can use that host-local setup offline.
    let (code_ok, _, stderr_ok) = fx.run_cli(
        &rt,
        &[
            "check",
            "--inputs",
            &archive.to_string_lossy(),
            "--work",
            &work2.to_string_lossy(),
            "--provision",
            &legacy_provision.to_string_lossy(),
            "--expect-manifest",
            &fx.manifest_sha256,
        ],
    );
    assert_eq!(code_ok, 0, "archive check failed: {stderr_ok}");

    let runs = list_subdirs(&work2.join("runs"));
    assert_eq!(runs.len(), 1);
    let pass: Value =
        read_receipt_for_test(&runs[0].join("FIXTURE-PASS.json")).expect("read archive PASS");
    assert_eq!(pass["anchor_source"], "explicit");
    assert_eq!(pass["reference_status"], "unavailable");
    assert_eq!(pass["provision"]["reused"], true);
}

#[test]
fn fixture_reference_matched_and_mismatch() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-reference");
    let work = fx.root().join("work");
    let rt = fx.runtime();
    let check = |allow_downloads: bool| {
        let repo = fx.repo_dir.to_string_lossy();
        let work = work.to_string_lossy();
        let mut args = vec!["check", "--repo", &repo, "--work", &work];
        if allow_downloads {
            args.push("--allow-downloads");
        }
        fx.run_cli(&rt, &args)
    };
    let inspect = || fx.run_cli(&rt, &["inspect", "--repo", &fx.repo_dir.to_string_lossy()]);

    let (code, stdout, stderr) = check(true);
    assert_eq!(code, 0, "baseline run failed: {stderr}");
    assert!(stdout.contains("reference_status: pending"));
    fx.set_knob("forbid_online", "1");
    let runs_after_1 = list_subdirs(&work.join("runs"));
    let first_run = &runs_after_1[0];
    let fixture_pass = read_receipt_for_test(&first_run.join("FIXTURE-PASS.json"))
        .expect("read actual fixture receipt");
    assert_eq!(fixture_pass["run_kind"], "fixture");
    assert_eq!(fixture_pass["status"], "fixture_pass");
    assert!(!first_run.join("PASS.json").exists());

    let results_path = fx.repo_dir.join("verification/RESULTS.json");
    let results = json!({ "current_inputs": { "input_manifest_sha256": fx.manifest_sha256 } });
    write_file(&results_path, results.to_string().as_bytes());
    let (code, stdout, stderr) = check(false);
    assert_eq!(code, 0, "fresh check without prior result failed: {stderr}");
    assert!(stdout.contains("reference_status: unavailable"));

    let publication_dir = fx.repo_dir.join("verification/prior-linux");
    fs::create_dir(&publication_dir).expect("create publication evidence directory");
    let receipt_rel = "verification/prior-linux/PASS.json";
    let receipt_path = fx.repo_dir.join(receipt_rel);
    let receipt_provision_path = publication_dir.join("PROVISION.json");
    let write_reference = |receipt: &Value| {
        write_file(&receipt_path, receipt.to_string().as_bytes());
        let receipt_sha256 = sha256_file(&receipt_path).expect("hash published receipt");
        let publication = json!({
            "current_inputs": { "input_manifest_sha256": fx.manifest_sha256 },
            "independent_linux": {
                "input_manifest_sha256": fx.manifest_sha256,
                "status": "pass",
                "exports": receipt["export_pair"],
                "receipt_path": receipt_rel,
                "receipt_sha256": receipt_sha256
            }
        });
        write_file(&results_path, publication.to_string().as_bytes());
    };

    write_reference(&fixture_pass);
    let (code, _, stderr) = inspect();
    assert_eq!(code, 1, "a link to a fixture receipt was accepted");
    assert!(stderr.contains("successful receipt status"), "{stderr}");
    let bare_pass = json!({
        "status": "pass",
        "bundle_manifest_sha256": fx.manifest_sha256,
        "export_pair": fixture_pass["export_pair"],
    });
    write_reference(&bare_pass);
    let (code, _, stderr) = inspect();
    assert_eq!(code, 1, "a status-and-digests receipt was accepted");
    assert!(stderr.contains("Linux platform identity"), "{stderr}");

    let platform = json!({ "system": "Linux", "machine": "x86_64", "release": "6.18.0" });
    let local_provision = fixture_pass["provision"]["receipt_path"]
        .as_str()
        .expect("actual provision path");
    let mut provision =
        read_receipt_for_test(Path::new(local_provision)).expect("read actual PROVISION.json");
    provision["platform"] = platform.clone();
    let copy_evidence = |name: &str| {
        fs::copy(first_run.join(name), publication_dir.join(name)).expect("copy actual evidence");
    };
    for name in fixture_pass["evidence_sha256"]
        .as_object()
        .expect("evidence map")
        .keys()
    {
        copy_evidence(name);
    }

    // The orchestration fixture supplies the actual driver output used for the schema tests.
    // Normalize the host identity only on isolated parser samples; the real fixture receipt
    // above remains ineligible, and no Linux verification took place here.
    let mut rust_schema = fixture_pass.clone();
    rust_schema["run_kind"] = json!("native-linux");
    rust_schema["status"] = json!("pass");
    rust_schema["platform"] = platform;
    provision["lean_prefix"] = json!("/former-linux-host/lean");
    provision["checkers"]["con-ron"]["executable"] =
        json!("/former-linux-host/setup/standalone/con-ron");
    let identical_binary_sha = rust_schema["prepared_tools"]["toolchain"]["con-ron"].clone();
    provision["checkers"]["con-ron"]["sha256"] = identical_binary_sha.clone();
    rust_schema["prepared_tools"]["standalone"]["con-ron"]["sha256"] = identical_binary_sha;
    write_file(&receipt_provision_path, provision.to_string().as_bytes());
    let installation = sha256_file(&receipt_provision_path).expect("hash published provision");
    rust_schema["prepared_tools"]["installation"] = json!(installation);
    rust_schema["provision"]["receipt_sha256"] = json!(installation);
    rust_schema["provision"]["receipt_path"] = json!("/former-linux-host/setup/PROVISION.json");
    write_reference(&rust_schema);
    let (code, stdout, stderr) = inspect();
    assert_eq!(code, 0, "native Rust receipt schema was rejected: {stderr}");
    assert!(stdout.contains("available"), "{stdout}");

    let mut alias = provision.clone();
    alias["checkers"]["con-ron"]["executable"] =
        json!("/former-linux-host/lean/bin/../bin/./con-ron");
    write_file(&receipt_provision_path, alias.to_string().as_bytes());
    let alias_installation = sha256_file(&receipt_provision_path).expect("hash aliased provision");
    let mut invalid = rust_schema.clone();
    invalid["prepared_tools"]["installation"] = json!(alias_installation);
    invalid["provision"]["receipt_sha256"] = json!(alias_installation);
    write_reference(&invalid);
    let (code, _, stderr) = inspect();
    assert_eq!(code, 1, "aliased bundled checker was accepted");
    assert!(
        stderr.contains("con-ron source pin and standalone executable identity"),
        "{stderr}"
    );

    // The public verify_guest.py emits the common fields below, no Rust envelope, and
    // adds its two script identities alongside the provisioning script identity.
    let mut python_schema = rust_schema;
    for name in [
        "schema_version",
        "run_kind",
        "verification_policy",
        "verifier",
        "anchor_source",
        "reference_status",
        "reference_comparison",
        "provision",
    ] {
        python_schema
            .as_object_mut()
            .expect("receipt object")
            .remove(name);
    }
    let prepared_tools = python_schema["prepared_tools"]
        .as_object_mut()
        .expect("tools object");
    prepared_tools.remove("verifier");
    prepared_tools.insert(
        "verification_scripts".into(),
        json!({
            "verify_guest.py": "3d75c6b7ab722ea447194cf90b55f8bdc62a093a95f8f83a44ff0b31e3a8622c",
            "bundle.py": "1d6c1194db82c26a94ebf9b6eaea71fff64960e6132aec713e59d2f17d7d1154"
        }),
    );
    let provision_script_sha = "2c94df46af91d102ff1f869cbb00b3cc980d08ea016bf7fc2ce7d3cd96284e74";
    provision["provisioning_script_sha256"] = json!(provision_script_sha);
    write_file(&receipt_provision_path, provision.to_string().as_bytes());
    python_schema["prepared_tools"]["provisioning_script_sha256"] = json!(provision_script_sha);
    python_schema["prepared_tools"]["installation"] =
        json!(sha256_file(&receipt_provision_path).expect("hash published Python provision"));

    for (field, bad_value, expected_error) in [
        (
            "/proof_targets/0",
            json!("ZygmundChecked.Wrong"),
            "ordered proof_targets",
        ),
        (
            "/verdicts/comparator/kernels/con-ron",
            json!(false),
            "six paranoid Comparator",
        ),
        (
            "/verdicts/con-leche/justified",
            json!([]),
            "complete justified target list",
        ),
        ("/verdicts/con-ron/exit", json!(1), "con-ron success"),
        (
            "/prepared_tools/standalone/con-ron/revision",
            json!("bad"),
            "con-ron source pin",
        ),
        (
            "/prepared_tools/verification_scripts/bundle.py",
            json!("bad"),
            "Python verification script identities",
        ),
        (
            "/evidence_sha256/controls.json",
            json!("a".repeat(64)),
            "SHA-256 mismatch",
        ),
    ] {
        let mut invalid = python_schema.clone();
        *invalid.pointer_mut(field).expect("negative fixture field") = bad_value;
        write_reference(&invalid);
        let (code, _, stderr) = inspect();
        assert_eq!(code, 1, "accepted malformed {field}");
        assert!(stderr.contains(expected_error), "{field}: {stderr}");
    }
    // Even an internally hash-consistent journal cannot omit the actual boundary result.
    let journal_path = publication_dir.join("commands.jsonl");
    let journal = fs::read_to_string(&journal_path).expect("read fixture journal");
    let missing_boundary: String = journal
        .lines()
        .filter(|line| !line.contains("\"sandbox-boundary\""))
        .map(|line| format!("{line}\n"))
        .collect();
    write_file(&journal_path, missing_boundary.as_bytes());
    let mut invalid = python_schema.clone();
    invalid["evidence_sha256"]["commands.jsonl"] =
        json!(sha256_file(&journal_path).expect("hash incomplete journal"));
    write_reference(&invalid);
    let (code, _, stderr) = inspect();
    assert_eq!(code, 1, "missing sandbox boundary was accepted");
    assert!(stderr.contains("lacks sandbox-boundary"), "{stderr}");
    write_file(&journal_path, journal.as_bytes());

    let controls_path = publication_dir.join("controls.json");
    let controls_bytes = fs::read(&controls_path).expect("read recorded controls");
    let mut invalid_controls: Value =
        serde_json::from_slice(&controls_bytes).expect("parse recorded controls");
    invalid_controls["comparator-process-failure-nanoda_bin"]["kernels"]["nanoda"] = json!(true);
    write_file(&controls_path, invalid_controls.to_string().as_bytes());
    let mut invalid = python_schema.clone();
    invalid["evidence_sha256"]["controls.json"] =
        json!(sha256_file(&controls_path).expect("hash invalid controls"));
    write_reference(&invalid);
    let (code, _, stderr) = inspect();
    assert_eq!(code, 1, "a control unexpectedly passing was accepted");
    assert!(
        stderr.contains("expected isolated kernel failure"),
        "{stderr}"
    );
    write_file(&controls_path, &controls_bytes);

    write_reference(&python_schema);
    // A trusted record's receipt hash must bind the exact bytes read for comparison.
    let mut tampered_receipt = fs::read(&receipt_path).expect("read published receipt");
    tampered_receipt.push(b' ');
    write_file(&receipt_path, &tampered_receipt);
    let (code, _, stderr) = inspect();
    assert_eq!(code, 1, "a modified receipt was accepted");
    assert!(stderr.contains("SHA-256 mismatch"), "{stderr}");
    write_reference(&python_schema);
    let previous_runs = list_subdirs(&work.join("runs"));
    let (code, stdout, stderr) = check(false);
    assert_eq!(code, 0, "matched Python reference run failed: {stderr}");
    assert!(stdout.contains("reference_status: matched"), "{stdout}");
    let matched_runs = list_subdirs(&work.join("runs"));
    let matched_run = find_new_dir(&previous_runs, &matched_runs);
    let pass = read_receipt_for_test(&matched_run.join("FIXTURE-PASS.json"))
        .expect("read matched fixture receipt");
    assert_eq!(pass["reference_comparison"]["matched"], true);
    assert!(!matched_run.join("PASS.json").exists());

    // An applicable reference can genuinely contain an export digest different from a fresh run.
    let fresh_solution = python_schema["export_pair"]["Solution"]["sha256"].clone();
    let different_solution = json!("f".repeat(64));
    assert_ne!(fresh_solution, different_solution);
    python_schema["export_pair"]["Solution"]["sha256"] = different_solution.clone();
    for verdict in python_schema["verdicts"]
        .as_object_mut()
        .expect("verdict map")
        .values_mut()
    {
        verdict["solution_sha256"] = different_solution.clone();
    }
    let export_pair_path = publication_dir.join("export-pair.json");
    write_file(
        &export_pair_path,
        python_schema["export_pair"].to_string().as_bytes(),
    );
    python_schema["evidence_sha256"]["export-pair.json"] =
        json!(sha256_file(&export_pair_path).expect("hash different export pair"));
    write_reference(&python_schema);

    let (code, _, stderr) = check(false);
    assert_eq!(
        code, 1,
        "expected genuine reference mismatch, stderr: {stderr}"
    );
    let all_runs = list_subdirs(&work.join("runs"));
    let mismatch_run = find_new_dir(&matched_runs, &all_runs);
    assert!(!mismatch_run.join("PASS.json").exists());
    assert!(!mismatch_run.join("FIXTURE-PASS.json").exists());
    let failure =
        read_receipt_for_test(&mismatch_run.join("FAILURE.json")).expect("read mismatch failure");
    assert_eq!(failure["status"], "reference_mismatch");
    assert_eq!(failure["reference_status"], "mismatch");
    assert_eq!(failure["error_kind"], "reference_mismatch");
    assert_eq!(failure["phase"], "reference-comparison");
    for checker in ["comparator", "con-leche", "con-ron"] {
        assert!(failure["verdicts"][checker].is_object());
    }
    assert_eq!(failure["export_pair"]["Solution"]["sha256"], fresh_solution);
    assert_eq!(
        failure["reference_comparison"]["solution_sha256"]["expected"],
        different_solution
    );
}

#[test]
fn fixture_negative_control_wrong_failure_reason_fails() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-bad-ctrl-reason");
    let work = fx.root().join("work");
    let rt = fx.runtime();

    let (code_init, _, stderr_init) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code_init, 0, "setup failed: {stderr_init}");
    fx.set_knob("forbid_online", "1");

    // 1. statement-mismatch exits 1 with wrong error text (missing "has another type").
    let before1 = list_subdirs(&work.join("runs"));
    fx.set_knob("bad_stmt_reason", "1");
    let (code1, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    fx.clear_knob("bad_stmt_reason");
    assert_eq!(code1, 1);
    let run1 = find_new_dir(&before1, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run1));
    let fail1: Value = read_receipt_for_test(&run1.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail1["phase"], "controls");
    assert_eq!(fail1["error_kind"], "control_failed");

    // 2. admitted-proof exits 1 instead of 2.
    let before2 = list_subdirs(&work.join("runs"));
    fx.set_knob("bad_admitted_exit", "1");
    let (code2, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    fx.clear_knob("bad_admitted_exit");
    assert_eq!(code2, 1);
    let run2 = find_new_dir(&before2, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run2));
    let fail2: Value = read_receipt_for_test(&run2.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail2["phase"], "controls");
    assert_eq!(fail2["error_kind"], "control_failed");

    // 3. admitted-proof exits 2 but omits sorryAx message.
    let before3 = list_subdirs(&work.join("runs"));
    fx.set_knob("bad_admitted_reason", "1");
    let (code3, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    fx.clear_knob("bad_admitted_reason");
    assert_eq!(code3, 1);
    let run3 = find_new_dir(&before3, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run3));
    let fail3: Value = read_receipt_for_test(&run3.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail3["phase"], "controls");
    assert_eq!(fail3["error_kind"], "control_failed");
}

#[test]
fn fixture_slot_control_non_isolated_failure_rejected() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-slot-ctrl");
    let work = fx.root().join("work");
    let rt = fx.runtime();

    let (code_init, _, stderr_init) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code_init, 0, "setup failed: {stderr_init}");
    fx.set_knob("forbid_online", "1");

    // Case A: selected slot AND another kernel both fail (non-isolated).
    let before1 = list_subdirs(&work.join("runs"));
    fx.set_knob("bad_slot_fail_extra", "1");
    let (code1, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    fx.clear_knob("bad_slot_fail_extra");
    assert_eq!(code1, 1);
    let run1 = find_new_dir(&before1, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run1));
    let fail1: Value = read_receipt_for_test(&run1.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail1["phase"], "controls");
    assert_eq!(fail1["error_kind"], "control_failed");

    // Case B: ZYGMUND-CHECKER-CONTROL marker omitted.
    let before2 = list_subdirs(&work.join("runs"));
    fx.set_knob("bad_slot_omit_marker", "1");
    let (code2, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    fx.clear_knob("bad_slot_omit_marker");
    assert_eq!(code2, 1);
    let run2 = find_new_dir(&before2, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run2));
    let fail2: Value = read_receipt_for_test(&run2.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail2["phase"], "controls");
    assert_eq!(fail2["error_kind"], "control_failed");
}

#[test]
fn fixture_incomplete_standalone_justified_multiset_rejected() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-standalone-multiset");
    let work = fx.root().join("work");
    let rt = fx.runtime();

    let (code_init, _, stderr_init) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code_init, 0, "setup failed: {stderr_init}");
    fx.set_knob("forbid_online", "1");

    // Case A: con-ron omits one target on final comparison.
    let before1 = list_subdirs(&work.join("runs"));
    fx.set_knob("bad_con_ron_omit_target", "1");
    let (code1, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    fx.clear_knob("bad_con_ron_omit_target");
    assert_eq!(code1, 1);
    let run1 = find_new_dir(&before1, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run1));
    let fail1: Value = read_receipt_for_test(&run1.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail1["phase"], "comparison");

    // Case B: con-ron duplicates one target instead of justifying both distinct targets.
    let before2 = list_subdirs(&work.join("runs"));
    fx.set_knob("bad_con_ron_dup_target", "1");
    let (code2, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    fx.clear_knob("bad_con_ron_dup_target");
    assert_eq!(code2, 1);
    let run2 = find_new_dir(&before2, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run2));
    let fail2: Value = read_receipt_for_test(&run2.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail2["phase"], "comparison");
}

#[test]
fn fixture_replay_prefix_expansion_rejected() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-replay-prefix");
    let work = fx.root().join("work");
    let rt = fx.runtime();

    let (code_init, _, stderr_init) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code_init, 0, "setup failed: {stderr_init}");
    fx.set_knob("forbid_online", "1");

    let before = list_subdirs(&work.join("runs"));
    fx.set_knob("bad_replay_prefix", "1");
    let (code, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
        ],
    );
    fx.clear_knob("bad_replay_prefix");
    assert_eq!(code, 1);

    let run = find_new_dir(&before, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run));
    let fail: Value = read_receipt_for_test(&run.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail["phase"], "ordinary-replay");
    assert_eq!(fail["error_kind"], "verification_failed");
}

#[test]
fn fixture_sandbox_preflight_failure_diagnostic() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-preflight-fail");
    let work = fx.root().join("work");
    let rt = fx.runtime();
    fx.set_knob("fail_preflight", "1");

    let (code, _, stderr) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code, 1);
    let lower = stderr.to_ascii_lowercase();
    assert!(
        lower.contains("sandbox-preflight") || lower.contains("sandbox preflight"),
        "expected sandbox preflight error: {stderr}"
    );
    assert!(
        lower.contains("apparmor") && lower.contains("user namespaces"),
        "expected apparmor / user namespaces hint: {stderr}"
    );
    assert!(!has_any_pass_receipt(&work));

    let setups = list_subdirs(&work.join("provision/setups"));
    assert_eq!(setups.len(), 1);
    assert!(!setups[0].join("PROVISION.json").exists());
    let cmds: Value =
        read_receipt_for_test(&setups[0].join("COMMANDS.json")).expect("read COMMANDS.json");
    let labels: Vec<&str> = cmds
        .as_array()
        .expect("commands array")
        .iter()
        .filter_map(|r| r["label"].as_str())
        .collect();
    assert_eq!(labels, ["sandbox-preflight"]);
}

#[test]
fn fixture_timeout_and_interruption_never_emit_pass() {
    let _lock = TEST_LOCK.write().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-timeout-interrupt");
    let work = fx.root().join("work");
    let rt = fx.runtime();

    let (code_init, _, stderr_init) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code_init, 0, "setup failed: {stderr_init}");
    fx.set_knob("forbid_online", "1");

    // 1. Timeout test: fixture `lean` sleeps 3s with `--timeout 1`.
    let before_timeout = list_subdirs(&work.join("runs"));
    fx.set_knob("sleep_lean_secs", "3");
    let (code_to, _, _) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--jobs=1",
            "--timeout=1",
        ],
    );
    fx.clear_knob("sleep_lean_secs");
    assert_eq!(code_to, 1);

    let run_to = find_new_dir(&before_timeout, &list_subdirs(&work.join("runs")));
    assert!(!has_any_pass_receipt(&run_to));
    let fail_to: Value = read_receipt_for_test(&run_to.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail_to["error_kind"], "timeout");
    let journal = fs::read_to_string(run_to.join("commands.jsonl")).expect("read commands.jsonl");
    assert!(
        journal.contains("\"exit\":\"timeout\""),
        "expected timeout row in commands.jsonl:\n{journal}"
    );

    // 2. Interrupt a lightweight Git capture after its pipe-inheriting child starts.
    let before_int = list_subdirs(&work.join("runs"));
    let failed_checks = work.join("provision/failed-checks");
    let before_failure = list_subdirs(&failed_checks);
    fx.set_knob("block_git_inspection", "1");
    let marker = fx.root().join("fixture-cfg/git_inspection_started");
    let (code_int, _, stderr_int) = std::thread::scope(|scope| {
        let signal = scope.spawn(|| {
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(3);
            while !marker.is_file() && std::time::Instant::now() < deadline {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            assert!(marker.is_file(), "lightweight Git capture did not start");
            set_interrupt_flag_for_test();
            std::time::Instant::now()
        });
        let result = fx.run_cli(
            &rt,
            &[
                "check",
                "--repo",
                &fx.repo_dir.to_string_lossy(),
                "--work",
                &work.to_string_lossy(),
            ],
        );
        assert!(
            signal.join().expect("interrupt thread").elapsed() < std::time::Duration::from_secs(3)
        );
        result
    });
    reset_interrupt_flag_for_test();
    assert_eq!(code_int, 1, "interrupted check: {stderr_int}");

    assert_eq!(list_subdirs(&work.join("runs")), before_int);
    let failure = find_new_dir(&before_failure, &list_subdirs(&failed_checks));
    assert!(!has_any_pass_receipt(&failure));
    let fail_int: Value =
        read_receipt_for_test(&failure.join("FAILURE.json")).expect("read FAILURE");
    assert_eq!(fail_int["status"], "interrupted");
    assert_eq!(fail_int["error_kind"], "interrupted");
    assert_eq!(fail_int["run_kind"], "fixture");
    assert!(
        fx.root()
            .join("fixture-cfg/git_descendant_terminated")
            .is_file(),
        "process-group termination must reach the pipe-inheriting descendant"
    );
    assert!(
        fail_int["error"]
            .as_str()
            .is_some_and(|error| error.contains("rev-parse HEAD"))
    );

    // 3. The same lightweight command must honor a shorter user-selected deadline.
    let before_failure = list_subdirs(&failed_checks);
    let start = std::time::Instant::now();
    let (code_git_timeout, _, stderr_git_timeout) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &work.to_string_lossy(),
            "--timeout=1",
        ],
    );
    assert_eq!(code_git_timeout, 1, "timed-out check: {stderr_git_timeout}");
    assert!(start.elapsed() < std::time::Duration::from_secs(5));
    assert_eq!(list_subdirs(&work.join("runs")), before_int);
    let failure = find_new_dir(&before_failure, &list_subdirs(&failed_checks));
    let fail_timeout =
        read_receipt_for_test(&failure.join("FAILURE.json")).expect("read timeout record");
    assert_eq!(fail_timeout["error_kind"], "timeout");
    assert!(
        fail_timeout["error"]
            .as_str()
            .is_some_and(|error| error.contains("rev-parse HEAD"))
    );
    assert!(!has_any_pass_receipt(&failure));
}

#[test]
fn fixture_unsafe_nonempty_unrelated_work_dir_rejected() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let _reset = InterruptResetGuard;
    let fx = FixtureHarness::new("orch-unsafe-work");
    let unrelated = fx.root().join("unrelated-dir");
    let sentinel = unrelated.join("keep-me.txt");
    write_file(&sentinel, b"important user data\n");
    let rt = fx.runtime();

    let (code, _, stderr) = fx.run_cli(
        &rt,
        &[
            "check",
            "--repo",
            &fx.repo_dir.to_string_lossy(),
            "--work",
            &unrelated.to_string_lossy(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code, 1);
    assert!(
        stderr.contains("non-empty") || stderr.contains("unrelated"),
        "expected unsafe non-empty work dir error: {stderr}"
    );
    assert_eq!(
        fs::read(&sentinel).expect("read sentinel"),
        b"important user data\n"
    );
    assert!(!unrelated.join(".zygmund-verify-work.json").exists());
    assert!(!has_any_pass_receipt(&unrelated));
}

#[test]
fn challenge_duplicate_cannot_replace_another_targets_warning() {
    let _lock = TEST_LOCK.read().unwrap_or_else(|e| e.into_inner());
    let fx = FixtureHarness::new("orch-duplicate-hole");
    fx.set_knob("duplicate_challenge", "1");
    let work = fx.root().join("work");
    let (code, _, err) = fx.run_cli(
        &fx.runtime(),
        &[
            "check",
            "--repo",
            fx.repo_dir.to_str().unwrap(),
            "--work",
            work.to_str().unwrap(),
            "--allow-downloads",
        ],
    );
    assert_eq!(code, 1, "{err}");
    let run = find_new_dir(&[], &list_subdirs(&work.join("runs")));
    let failure = read_receipt_for_test(&run.join("FAILURE.json")).unwrap();
    assert_eq!(failure["error_kind"], "verification_failed");
    assert!(
        err.contains("Repeated Challenge admission for ZygmundChecked.First"),
        "{err}"
    );
    assert!(!run.join("PASS.json").exists() && !run.join("FIXTURE-PASS.json").exists());
}
