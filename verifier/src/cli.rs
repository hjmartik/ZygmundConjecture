use std::io::Write;
use std::path::{Path, PathBuf};

use serde_json::json;

use crate::bundle::{inspect_bundle, inspect_checkout, prepare_inputs};
use crate::error::{AppError, AppResult, ErrorKind, Phase};
use crate::provision::{ProvisionOptions, ReuseOptions, validate_reusable_provision};
use crate::reference::{
    AnchorSource, ReferenceStatus, resolve_archive_identity, resolve_checkout_identity,
};
use crate::runtime::{RuntimeContext, install_signal_handlers, progress};
use crate::util::{create_dir_private, is_hex64, normalize_abs_path, unique_run_id, utc_now};
use crate::verify::{
    VerifyOptions, VerifySuccessSummary, execute_verification, write_verification_failure,
};
use crate::work::WorkArea;

const VERSION_STR: &str = concat!(env!("CARGO_PKG_NAME"), " ", env!("CARGO_PKG_VERSION"));

const TOP_HELP: &str = "\
zygmund-verify - Reproduce the Linux verification of the ZygmundConjecture formalization

USAGE:
    zygmund-verify <COMMAND> [OPTIONS]

COMMANDS:
    check       Verify a checkout or prepared archive on an unprivileged Linux VM
    inspect     Validate inputs and report edition identity without running Lean or network tools
    prepare     Assemble a standalone input directory with SHA256SUMS from a checkout for VM transfer

OPTIONS:
    -h, --help      Print help information
    -V, --version   Print version information

TYPICAL LINUX WORKFLOW:
    From a checked-out ZygmundConjecture release on an unprivileged Linux VM:

        zygmund-verify check --allow-downloads

    Subsequent runs on the same VM reuse the validated setup offline:

        zygmund-verify check

EXIT CODES:
    0   Selected operation succeeded
    1   Operation, validation, control, or verification failed
    2   Invalid command-line invocation
";

const CHECK_HELP: &str = "\
Verify the independent specification, proof library, axioms, replays, and independent checkers on Linux.

USAGE:
    zygmund-verify check [OPTIONS]

INPUTS (choose at most one; defaults to --repo .):
    --repo DIR               Read-only ZygmundConjecture Git checkout (default: .)
    --inputs DIR             Read-only preassembled input archive directory (requires --expect-manifest)
    --expect-manifest HEX    Expected 64-hex SHA-256 of SHA256SUMS (required for --inputs)

STORAGE AND NETWORK:
    --work DIR               Writable storage for snapshots, setup, and run evidence
                             (default: ../zygmund-verification relative to the input root)
    --allow-downloads        Permit acquiring pinned Lean, Mathlib, and standalone checkers if no
                             valid setup exists yet (offline by default)

EXECUTION:
    --jobs N                 Bounded parallel build/checker jobs (default: 2)
    --timeout SECONDS        Per-command timeout in seconds (default: 14400)
    --verbose-commands       Print each individual command label to stderr as it starts

ADVANCED OPTIONS:
    --provision FILE         Use an existing host-local PROVISION.json outside --work (offline)
    --build-mathlib          Build pinned Mathlib from source instead of using its official cache
    --rust-toolchain NAME    Installed rustup toolchain for building con-ron (default: stable)

OTHER:
    -h, --help               Print this help

EXAMPLES:
    zygmund-verify check --allow-downloads
    zygmund-verify check --repo . --work ../zygmund-verification --allow-downloads \\
      --expect-manifest \"$MANIFEST\"
    zygmund-verify check --inputs /mnt/zygmund-linux/inputs --work /scratch/zygmund-verification \\
      --provision /scratch/setup/PROVISION.json \\
      --expect-manifest \"$MANIFEST\"

EXIT CODES:
    0   All controls, builds, axioms, replays, and checkers passed (and matched any applicable reference)
    1   Validation, setup, control, verification, timeout, interruption, or reference mismatch failure
    2   Invalid invocation
";

const INSPECT_HELP: &str = "\
Validate a checkout or prepared input archive and print its JSON inventory without side effects.

USAGE:
    zygmund-verify inspect [OPTIONS]

OPTIONS:
    --repo DIR               Read-only ZygmundConjecture checkout (default: .)
    --inputs DIR             Read-only prepared input archive (mutually exclusive with --repo)
    --expect-manifest HEX    Verify against an independently obtained 64-hex SHA256SUMS digest
    -h, --help               Print this help

NOTES:
    Works offline on Linux or macOS, writes no files, and executes no project Lean code.
    A successful inventory checks input integrity only; it never reports verified proofs.
";

const PREPARE_HELP: &str = "\
Assemble the sealed input bundle and SHA256SUMS from a checkout into a fresh directory.

USAGE:
    zygmund-verify prepare --out NEW_DIR [OPTIONS]

OPTIONS:
    --repo DIR               Read-only ZygmundConjecture checkout (default: .)
    --out NEW_DIR            New destination directory (must not exist; must be outside --repo)
    --expect-manifest HEX    Verify the checkout digest before writing files
    -h, --help               Print this help
";

#[derive(Debug, Clone)]
enum InputSelection {
    Repo(PathBuf),
    Inputs(PathBuf),
}

#[derive(Debug, Clone)]
struct CheckArgs {
    input: InputSelection,
    work: Option<PathBuf>,
    expect_manifest: Option<String>,
    allow_downloads: bool,
    provision_file: Option<PathBuf>,
    jobs: usize,
    timeout_secs: u64,
    build_mathlib: bool,
    build_mathlib_explicit: bool,
    rust_toolchain: String,
    rust_toolchain_explicit: bool,
    verbose_commands: bool,
}

#[derive(Debug, Clone)]
struct InspectArgs {
    input: InputSelection,
    expect_manifest: Option<String>,
}

#[derive(Debug, Clone)]
struct PrepareArgs {
    repo: PathBuf,
    out: PathBuf,
    expect_manifest: Option<String>,
}

#[derive(Debug, Clone)]
enum CommandAction {
    PrintText(String),
    Check(CheckArgs),
    Inspect(InspectArgs),
    Prepare(PrepareArgs),
}

/// Entry point for the shipped CLI binary (always uses `RuntimeContext::production()`).
pub fn run_production<I, S>(args: I) -> i32
where
    I: IntoIterator<Item = S>,
    S: Into<String>,
{
    install_signal_handlers();
    let argv: Vec<String> = args.into_iter().map(Into::into).collect();
    let runtime = RuntimeContext::production();
    let mut stdout = std::io::stdout();
    let mut stderr = std::io::stderr();
    run_with_runtime(&argv, &runtime, &mut stdout, &mut stderr)
}

/// Execute CLI command with an explicit `RuntimeContext` and output streams.
pub fn run_with_runtime(
    argv: &[String],
    runtime: &RuntimeContext,
    stdout: &mut dyn Write,
    stderr: &mut dyn Write,
) -> i32 {
    match dispatch(argv, runtime, stdout) {
        Ok(()) => 0,
        Err(err) => {
            let _ = writeln!(stderr, "Error: {err}");
            err.exit_code()
        }
    }
}

fn dispatch(argv: &[String], runtime: &RuntimeContext, stdout: &mut dyn Write) -> AppResult<()> {
    let action = parse_args(argv)?;
    match action {
        CommandAction::PrintText(text) => {
            write!(stdout, "{text}").map_err(|e| AppError::io(Phase::Cli, "write stdout", e))?;
            Ok(())
        }
        CommandAction::Inspect(args) => run_inspect(&args, stdout),
        CommandAction::Prepare(args) => run_prepare(&args, stdout),
        CommandAction::Check(args) => run_check(&args, runtime, stdout),
    }
}

fn parse_args(argv: &[String]) -> AppResult<CommandAction> {
    let args = if argv.is_empty() { &[] } else { &argv[1..] };
    if args.is_empty() {
        return Err(AppError::cli(
            "Missing subcommand. Run `zygmund-verify --help` for usage.",
        ));
    }
    match args[0].as_str() {
        "-h" | "--help" => Ok(CommandAction::PrintText(TOP_HELP.to_owned())),
        "-V" | "--version" => Ok(CommandAction::PrintText(format!("{VERSION_STR}\n"))),
        "check" => parse_check_args(&args[1..]),
        "inspect" => parse_inspect_args(&args[1..]),
        "prepare" => parse_prepare_args(&args[1..]),
        other => Err(AppError::cli(format!(
            "Unknown command {other:?}. Valid commands: check, inspect, prepare. Run `zygmund-verify --help`."
        ))),
    }
}

fn take_value<'a>(args: &'a [String], idx: &mut usize, flag: &str) -> AppResult<&'a str> {
    *idx += 1;
    args.get(*idx)
        .map(String::as_str)
        .ok_or_else(|| AppError::cli(format!("Option {flag} requires a value")))
}

fn parse_hex64_opt(val: &str, flag: &str) -> AppResult<String> {
    if !is_hex64(val) {
        return Err(AppError::cli(format!(
            "Option {flag} expects a 64-character lowercase SHA-256 hex digest, got {val:?}"
        )));
    }
    Ok(val.to_owned())
}

fn expand_eq_flags(args: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(args.len());
    for arg in args {
        if arg.starts_with("--")
            && let Some((flag, val)) = arg.split_once('=')
            && !matches!(
                flag,
                "--help"
                    | "--version"
                    | "--allow-downloads"
                    | "--build-mathlib"
                    | "--verbose-commands"
            )
        {
            out.push(flag.to_owned());
            out.push(val.to_owned());
            continue;
        }
        out.push(arg.clone());
    }
    out
}

fn parse_check_args(raw_args: &[String]) -> AppResult<CommandAction> {
    let expanded = expand_eq_flags(raw_args);
    let args = expanded.as_slice();
    let mut repo: Option<PathBuf> = None;
    let mut inputs: Option<PathBuf> = None;
    let mut work: Option<PathBuf> = None;
    let mut expect_manifest: Option<String> = None;
    let mut allow_downloads = false;
    let mut provision_file: Option<PathBuf> = None;
    let mut jobs: usize = 2;
    let mut timeout_secs: u64 = 4 * 3600;
    let mut build_mathlib = false;
    let mut build_mathlib_explicit = false;
    let mut rust_toolchain = "stable".to_owned();
    let mut rust_toolchain_explicit = false;
    let mut verbose_commands = false;

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => return Ok(CommandAction::PrintText(CHECK_HELP.to_owned())),
            "--repo" => {
                let v = take_value(args, &mut i, "--repo")?;
                repo = Some(PathBuf::from(v));
            }
            "--inputs" => {
                let v = take_value(args, &mut i, "--inputs")?;
                inputs = Some(PathBuf::from(v));
            }
            "--work" => {
                let v = take_value(args, &mut i, "--work")?;
                work = Some(PathBuf::from(v));
            }
            "--expect-manifest" => {
                let v = take_value(args, &mut i, "--expect-manifest")?;
                expect_manifest = Some(parse_hex64_opt(v, "--expect-manifest")?);
            }
            "--allow-downloads" => allow_downloads = true,
            "--provision" => {
                let v = take_value(args, &mut i, "--provision")?;
                provision_file = Some(PathBuf::from(v));
            }
            "--jobs" => {
                let v = take_value(args, &mut i, "--jobs")?;
                jobs = v.parse::<usize>().map_err(|_| {
                    AppError::cli(format!("--jobs must be a positive integer, got {v:?}"))
                })?;
                if jobs == 0 {
                    return Err(AppError::cli("--jobs must be at least 1"));
                }
            }
            "--timeout" => {
                let v = take_value(args, &mut i, "--timeout")?;
                timeout_secs = v.parse::<u64>().map_err(|_| {
                    AppError::cli(format!("--timeout must be a positive integer, got {v:?}"))
                })?;
                if timeout_secs == 0 {
                    return Err(AppError::cli("--timeout must be at least 1 second"));
                }
            }
            "--build-mathlib" => {
                build_mathlib = true;
                build_mathlib_explicit = true;
            }
            "--rust-toolchain" => {
                let v = take_value(args, &mut i, "--rust-toolchain")?;
                if v.is_empty()
                    || v.bytes()
                        .any(|b| b < 32 || b == 127 || b == b'/' || b == b'\\')
                {
                    return Err(AppError::cli(format!("Invalid --rust-toolchain {v:?}")));
                }
                rust_toolchain = v.to_owned();
                rust_toolchain_explicit = true;
            }
            "--verbose-commands" => verbose_commands = true,
            other => {
                return Err(AppError::cli(format!(
                    "Unknown option for `check`: {other:?}. Run `zygmund-verify check --help`."
                )));
            }
        }
        i += 1;
    }

    if repo.is_some() && inputs.is_some() {
        return Err(AppError::cli(
            "--repo and --inputs are mutually exclusive; specify only one",
        ));
    }
    let input = match (repo, inputs) {
        (Some(r), None) => InputSelection::Repo(r),
        (None, Some(d)) => InputSelection::Inputs(d),
        (None, None) => InputSelection::Repo(PathBuf::from(".")),
        (Some(_), Some(_)) => unreachable!(),
    };

    Ok(CommandAction::Check(CheckArgs {
        input,
        work,
        expect_manifest,
        allow_downloads,
        provision_file,
        jobs,
        timeout_secs,
        build_mathlib,
        build_mathlib_explicit,
        rust_toolchain,
        rust_toolchain_explicit,
        verbose_commands,
    }))
}

fn parse_inspect_args(raw_args: &[String]) -> AppResult<CommandAction> {
    let expanded = expand_eq_flags(raw_args);
    let args = expanded.as_slice();
    let mut repo: Option<PathBuf> = None;
    let mut inputs: Option<PathBuf> = None;
    let mut expect_manifest: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => return Ok(CommandAction::PrintText(INSPECT_HELP.to_owned())),
            "--repo" => {
                let v = take_value(args, &mut i, "--repo")?;
                repo = Some(PathBuf::from(v));
            }
            "--inputs" => {
                let v = take_value(args, &mut i, "--inputs")?;
                inputs = Some(PathBuf::from(v));
            }
            "--expect-manifest" => {
                let v = take_value(args, &mut i, "--expect-manifest")?;
                expect_manifest = Some(parse_hex64_opt(v, "--expect-manifest")?);
            }
            other => {
                return Err(AppError::cli(format!(
                    "Unknown option for `inspect`: {other:?}. Run `zygmund-verify inspect --help`."
                )));
            }
        }
        i += 1;
    }

    if repo.is_some() && inputs.is_some() {
        return Err(AppError::cli(
            "--repo and --inputs are mutually exclusive; specify only one",
        ));
    }
    let input = match (repo, inputs) {
        (Some(r), None) => InputSelection::Repo(r),
        (None, Some(d)) => InputSelection::Inputs(d),
        (None, None) => InputSelection::Repo(PathBuf::from(".")),
        (Some(_), Some(_)) => unreachable!(),
    };

    Ok(CommandAction::Inspect(InspectArgs {
        input,
        expect_manifest,
    }))
}

fn parse_prepare_args(raw_args: &[String]) -> AppResult<CommandAction> {
    let expanded = expand_eq_flags(raw_args);
    let args = expanded.as_slice();
    let mut repo: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut expect_manifest: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => return Ok(CommandAction::PrintText(PREPARE_HELP.to_owned())),
            "--repo" => {
                let v = take_value(args, &mut i, "--repo")?;
                repo = Some(PathBuf::from(v));
            }
            "--out" => {
                let v = take_value(args, &mut i, "--out")?;
                out = Some(PathBuf::from(v));
            }
            "--expect-manifest" => {
                let v = take_value(args, &mut i, "--expect-manifest")?;
                expect_manifest = Some(parse_hex64_opt(v, "--expect-manifest")?);
            }
            other => {
                return Err(AppError::cli(format!(
                    "Unknown option for `prepare`: {other:?}. Run `zygmund-verify prepare --help`."
                )));
            }
        }
        i += 1;
    }

    let out = out.ok_or_else(|| {
        AppError::cli("`prepare` requires --out NEW_DIR. Run `zygmund-verify prepare --help`.")
    })?;
    Ok(CommandAction::Prepare(PrepareArgs {
        repo: repo.unwrap_or_else(|| PathBuf::from(".")),
        out,
        expect_manifest,
    }))
}

fn run_inspect(args: &InspectArgs, stdout: &mut dyn Write) -> AppResult<()> {
    let (bundle, resolved, source_kind, source_path) = match &args.input {
        InputSelection::Repo(repo_dir) => {
            let bundle = inspect_checkout(repo_dir)?;
            let resolved = resolve_checkout_identity(
                repo_dir,
                &bundle,
                args.expect_manifest.as_deref(),
                false,
            )?;
            (bundle, resolved, "checkout", normalize_abs_path(repo_dir))
        }
        InputSelection::Inputs(inputs_dir) => {
            let bundle = inspect_bundle(inputs_dir)?;
            let resolved =
                resolve_archive_identity(&bundle, args.expect_manifest.as_deref(), false)?;
            (bundle, resolved, "archive", normalize_abs_path(inputs_dir))
        }
    };

    let output = json!({
        "input_manifest_sha256": resolved.manifest_sha256,
        "files": bundle.hashes.len(),
        "targets": bundle.targets.len(),
        "specification_declarations": bundle.identities.len(),
        "production_modules": bundle.snapshot.sources.len(),
        "specification_modules": bundle.snapshot.specification_sources.len(),
        "example_modules": bundle.snapshot.example_sources.len(),
        "replay_roots": bundle.snapshot.replay_roots.len(),
        "reference_status": resolved.initial_reference_status,
        "anchor_source": resolved.anchor_source,
        "verified_proofs": false,
        "source_kind": source_kind,
        "source_path": source_path.display().to_string(),
    });
    let text = crate::util::format_json_canonical(&output)?;
    write!(stdout, "{text}")
        .map_err(|e| AppError::io(Phase::InputValidation, "write stdout", e))?;
    Ok(())
}

fn run_prepare(args: &PrepareArgs, stdout: &mut dyn Write) -> AppResult<()> {
    let checkout_data = inspect_checkout(&args.repo)?;
    let resolved = resolve_checkout_identity(
        &args.repo,
        &checkout_data,
        args.expect_manifest.as_deref(),
        false,
    )?;
    let prepared = prepare_inputs(&args.repo, &args.out)?;
    if prepared.manifest_sha256 != resolved.manifest_sha256 {
        return Err(AppError::input(format!(
            "Prepared manifest {} differs from validated checkout {}",
            prepared.manifest_sha256, resolved.manifest_sha256
        )));
    }
    let abs_out = normalize_abs_path(&args.out);
    writeln!(
        stdout,
        "Prepared {} targets ({} files) in {}",
        prepared.targets.len(),
        prepared.hashes.len(),
        abs_out.display()
    )
    .map_err(|e| AppError::io(Phase::InputValidation, "write stdout", e))?;
    writeln!(stdout, "SHA256SUMS SHA-256 {}", prepared.manifest_sha256)
        .map_err(|e| AppError::io(Phase::InputValidation, "write stdout", e))?;
    Ok(())
}

fn run_check(args: &CheckArgs, runtime: &RuntimeContext, stdout: &mut dyn Write) -> AppResult<()> {
    // 0. Enforce unprivileged Linux before doing any side effects.
    runtime.check_unprivileged_linux(Phase::PlatformPreflight)?;

    // 1. Validate inputs and trust anchor strictly before touching --work or running any child.
    progress(
        1,
        7,
        "Input validation",
        "verifying manifest, hashes, and edition identity",
    );
    let (source_root, initial_bundle, resolved, repo_manifest_path) = match &args.input {
        InputSelection::Repo(repo_dir) => {
            let bundle = inspect_checkout(repo_dir)?;
            let resolved = resolve_checkout_identity(
                repo_dir,
                &bundle,
                args.expect_manifest.as_deref(),
                true,
            )?;
            let manifest_path = normalize_abs_path(repo_dir).join("verification/inputs/SHA256SUMS");
            (
                normalize_abs_path(repo_dir),
                bundle,
                resolved,
                Some(manifest_path),
            )
        }
        InputSelection::Inputs(inputs_dir) => {
            let bundle = inspect_bundle(inputs_dir)?;
            let resolved =
                resolve_archive_identity(&bundle, args.expect_manifest.as_deref(), true)?;
            (normalize_abs_path(inputs_dir), bundle, resolved, None)
        }
    };

    let work_path = match &args.work {
        Some(w) => w.clone(),
        None => default_work_dir(&source_root),
    };
    let work_area = WorkArea::open_or_create(&work_path, &source_root)?;

    eprintln!("Work directory: {}", work_area.root.display());
    eprintln!(
        "Edition manifest: {} (anchor: {}, prior reference: {})",
        resolved.manifest_sha256,
        format_anchor(resolved.anchor_source),
        format_ref_status(resolved.initial_reference_status),
    );

    // Prepare or reuse frozen input snapshot when starting from a checkout.
    let (bundle_dir, bundle_data) = match &args.input {
        InputSelection::Repo(_) => {
            work_area.ensure_checkout_snapshot(&source_root, &resolved.manifest_sha256)?
        }
        InputSelection::Inputs(_) => (source_root.clone(), initial_bundle),
    };

    // 2. Provisioning or validated offline reuse.
    progress(
        2,
        7,
        "Preparing or reusing dependencies",
        if args.provision_file.is_some() {
            "validating external PROVISION.json offline"
        } else if args.allow_downloads {
            "checking managed setup (downloads permitted if missing)"
        } else {
            "checking managed setup (offline)"
        },
    );

    let provision_result = if let Some(ref ext_receipt) = args.provision_file {
        validate_reusable_provision(
            ext_receipt,
            &bundle_dir,
            &bundle_data,
            &work_area.root.join("provision"),
            ReuseOptions {
                build_mathlib: args.build_mathlib_explicit.then_some(args.build_mathlib),
                rust_toolchain: args.rust_toolchain_explicit.then_some(args.rust_toolchain.as_str()),
                timeout_secs: args.timeout_secs,
            },
            runtime,
        ).map_err(|err| {
            if err.kind == ErrorKind::ProvisionFailed && err.hint.is_none() {
                err.with_hint("Supply a repaired receipt with --provision, or omit --provision and pass --allow-downloads to create a managed setup.")
            } else {
                err
            }
        })
    } else {
        let prov_opts = ProvisionOptions {
            rust_toolchain: args.rust_toolchain.clone(),
            build_mathlib: args.build_mathlib,
            timeout_secs: args.timeout_secs,
        };
        let rerun_hint = format_rerun_with_downloads(args, &work_area.root);
        work_area.resolve_managed_provision(
            &bundle_dir,
            &bundle_data,
            &prov_opts,
            args.allow_downloads,
            &rerun_hint,
            runtime,
        )
    };
    let provision = provision_result.map_err(|mut err| {
        let failures = work_area.root.join("provision/failed-checks");
        let failure_dir = failures.join(unique_run_id("check"));
        let recorded = std::fs::create_dir_all(&failures)
            .map_err(|e| AppError::io(err.phase, format!("create {}", failures.display()), e))
            .and_then(|()| create_dir_private(&failure_dir, err.phase))
            .and_then(|()| {
                write_verification_failure(
                    &failure_dir,
                    &bundle_data.manifest_sha256,
                    resolved.anchor_source,
                    runtime,
                    &err,
                )
            });
        match recorded {
            Ok(()) => eprintln!(
                "Dependency check failure: {}",
                failure_dir.join("FAILURE.json").display()
            ),
            Err(record_error) => err.message.push_str(&format!(
                ". Recording the failure also failed: {record_error}"
            )),
        }
        err
    })?;

    eprintln!(
        "Dependencies: {} ({})",
        if provision.reused {
            "reused validated offline setup"
        } else {
            "provisioned fresh pinned setup"
        },
        provision.receipt_path.display()
    );

    // Allocate an exclusive fresh run directory; every check does fresh builds, controls, replay, exports.
    let started_utc = utc_now();
    let (run_id, run_dir) = work_area.allocate_run(&bundle_data.manifest_sha256)?;
    eprintln!("Run directory: {}", run_dir.display());
    eprintln!(
        "Disposable objects: {} (retained evidence stays at run root, logs/, exports/)",
        run_dir.join("work").display()
    );

    let verify_opts = VerifyOptions {
        jobs: args.jobs,
        timeout_secs: args.timeout_secs,
        verbose_labels: args.verbose_commands,
    };

    let result = execute_verification(
        &bundle_dir,
        &bundle_data,
        &resolved,
        &provision,
        &run_dir,
        &verify_opts,
        runtime,
        repo_manifest_path.as_deref(),
    );

    match result {
        Ok(summary) => {
            WorkArea::update_run_status(
                &run_dir,
                &run_id,
                &bundle_data.manifest_sha256,
                &started_utc,
                if summary.fixture {
                    "fixture_pass"
                } else {
                    "pass"
                },
                Phase::Finalization,
            );
            print_success_summary(&summary, stdout)?;
            Ok(())
        }
        Err(mut err) => {
            let status = if err.kind == ErrorKind::Interrupted {
                "interrupted"
            } else {
                "failed"
            };
            WorkArea::update_run_status(
                &run_dir,
                &run_id,
                &bundle_data.manifest_sha256,
                &started_utc,
                status,
                err.phase,
            );
            if err.hint.is_none() {
                err.hint = Some(format!(
                    "Inspect {} and {} for failure details.",
                    run_dir.join("FAILURE.json").display(),
                    run_dir.join("commands.jsonl").display()
                ));
            }
            Err(err)
        }
    }
}

fn default_work_dir(source_root: &Path) -> PathBuf {
    match source_root.parent() {
        Some(parent) => parent.join("zygmund-verification"),
        None => PathBuf::from("../zygmund-verification"),
    }
}

fn format_rerun_with_downloads(args: &CheckArgs, resolved_work: &Path) -> String {
    let mut parts = vec!["zygmund-verify".to_owned(), "check".to_owned()];
    match &args.input {
        InputSelection::Repo(r) => {
            if r != Path::new(".") {
                parts.push("--repo".to_owned());
                parts.push(shell_quote(&r.display().to_string()));
            }
        }
        InputSelection::Inputs(d) => {
            parts.push("--inputs".to_owned());
            parts.push(shell_quote(&d.display().to_string()));
        }
    }
    if args.work.is_some() {
        parts.push("--work".to_owned());
        parts.push(shell_quote(&resolved_work.display().to_string()));
    }
    if let Some(ref hex) = args.expect_manifest {
        parts.push("--expect-manifest".to_owned());
        parts.push(hex.clone());
    }
    if args.build_mathlib {
        parts.push("--build-mathlib".to_owned());
    }
    if args.rust_toolchain_explicit {
        parts.push("--rust-toolchain".to_owned());
        parts.push(shell_quote(&args.rust_toolchain));
    }
    if args.jobs != 2 {
        parts.push("--jobs".to_owned());
        parts.push(args.jobs.to_string());
    }
    if args.timeout_secs != 4 * 3600 {
        parts.push("--timeout".to_owned());
        parts.push(args.timeout_secs.to_string());
    }
    if args.verbose_commands {
        parts.push("--verbose-commands".to_owned());
    }
    parts.push("--allow-downloads".to_owned());
    parts.join(" ")
}

fn shell_quote(s: &str) -> String {
    if !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'/' | b'.' | b'_' | b'-' | b':'))
    {
        s.to_owned()
    } else {
        format!("'{}'", s.replace('\'', "'\\''"))
    }
}

fn format_anchor(src: AnchorSource) -> &'static str {
    match src {
        AnchorSource::Explicit => "explicit",
        AnchorSource::Checkout => "checkout",
        AnchorSource::None => "none",
    }
}

fn format_ref_status(status: ReferenceStatus) -> &'static str {
    match status {
        ReferenceStatus::Pending => "pending",
        ReferenceStatus::Unavailable => "unavailable",
        ReferenceStatus::Available => "available",
        ReferenceStatus::Matched => "matched",
        ReferenceStatus::Mismatch => "mismatch",
    }
}

fn print_success_summary(s: &VerifySuccessSummary, stdout: &mut dyn Write) -> AppResult<()> {
    let accepted_kernels = s.comparator_kernels.values().filter(|&&v| v).count();
    let total_kernels = s.comparator_kernels.len();
    let mut standalone_parts = Vec::new();
    for (name, count) in &s.standalone_justified {
        standalone_parts.push(format!("{name} {count}/{}", s.targets));
    }

    let heading = if s.fixture {
        "FIXTURE CHECKS PASSED (simulated run)"
    } else {
        "VERIFICATION PASSED"
    };
    writeln!(stdout, "{heading}")
        .map_err(|e| AppError::io(Phase::Finalization, "write stdout", e))?;
    writeln!(
        stdout,
        "  input_manifest_sha256: {} (anchor: {})",
        s.input_manifest_sha256,
        format_anchor(s.anchor_source)
    )
    .map_err(|e| AppError::io(Phase::Finalization, "write stdout", e))?;
    writeln!(
        stdout,
        "  checked_targets: {} (compiled {} library modules, {} spec modules / {} declarations, {} example modules, {} ordinary replays)",
        s.targets,
        s.source_modules,
        s.specification_modules,
        s.specification_declarations,
        s.example_modules,
        s.ordinary_replay_roots
    )
    .map_err(|e| AppError::io(Phase::Finalization, "write stdout", e))?;
    writeln!(
        stdout,
        "  checkers: Comparator {accepted_kernels}/{total_kernels} kernels accepted; standalone: {}",
        standalone_parts.join(", ")
    )
    .map_err(|e| AppError::io(Phase::Finalization, "write stdout", e))?;
    writeln!(
        stdout,
        "  Challenge.ndjson: {} ({} bytes)",
        s.challenge_sha256, s.challenge_bytes
    )
    .map_err(|e| AppError::io(Phase::Finalization, "write stdout", e))?;
    writeln!(
        stdout,
        "  Solution.ndjson:  {} ({} bytes)",
        s.solution_sha256, s.solution_bytes
    )
    .map_err(|e| AppError::io(Phase::Finalization, "write stdout", e))?;
    let ref_note = if s.fixture {
        format_ref_status(s.reference_status)
    } else {
        match s.reference_status {
            ReferenceStatus::Pending => {
                "pending (fresh Linux verification succeeded; no recorded Linux reference exists for this edition yet)"
            }
            ReferenceStatus::Unavailable => {
                "unavailable (fresh Linux verification succeeded; no matching published reference document was supplied)"
            }
            ReferenceStatus::Matched => {
                "matched (fresh Linux exports and target scope match the published Linux reference)"
            }
            other => format_ref_status(other),
        }
    };
    writeln!(stdout, "  reference_status: {ref_note}")
        .map_err(|e| AppError::io(Phase::Finalization, "write stdout", e))?;
    writeln!(stdout, "  pass_receipt: {}", s.pass_receipt_path.display())
        .map_err(|e| AppError::io(Phase::Finalization, "write stdout", e))?;
    Ok(())
}
