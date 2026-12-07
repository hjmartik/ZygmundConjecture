use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::error::{AppError, AppResult, ErrorKind, Phase};
use crate::util::{sha256_file, utc_now, which_in_path_list};

static INTERRUPTED: AtomicBool = AtomicBool::new(false);

extern "C" fn handle_signal(_sig: libc::c_int) {
    INTERRUPTED.store(true, Ordering::SeqCst);
}

/// Install SIGINT and SIGTERM handlers so active child process groups can be terminated cleanly.
pub fn install_signal_handlers() {
    INTERRUPTED.store(false, Ordering::SeqCst);
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = handle_signal as *const () as usize;
        libc::sigemptyset(&mut action.sa_mask);
        action.sa_flags = 0;
        let _ = libc::sigaction(libc::SIGINT, &action, std::ptr::null_mut());
        let _ = libc::sigaction(libc::SIGTERM, &action, std::ptr::null_mut());
    }
}

pub fn is_interrupted() -> bool {
    INTERRUPTED.load(Ordering::SeqCst)
}

#[doc(hidden)]
pub fn reset_interrupt_flag_for_test() {
    INTERRUPTED.store(false, Ordering::SeqCst);
}

#[doc(hidden)]
pub fn set_interrupt_flag_for_test() {
    INTERRUPTED.store(true, Ordering::SeqCst);
}

/// Runtime platform environment.
///
/// The shipped CLI binary always uses `RuntimeContext::production()`, which enforces
/// unprivileged Linux, real `/proc/self/ns/net`, real Bubblewrap, and real PATH lookup.
/// Only Rust integration tests construct a fixture context to exercise full orchestration
/// on non-Linux hosts with deterministic child-process fixtures.
#[derive(Debug, Clone)]
pub struct RuntimeContext {
    pub is_production: bool,
    pub os_override: Option<String>,
    pub euid_override: Option<u32>,
    pub path_override: Option<String>,
    pub host_net_ns_override: Option<String>,
}

impl RuntimeContext {
    pub fn production() -> Self {
        Self {
            is_production: true,
            os_override: None,
            euid_override: None,
            path_override: None,
            host_net_ns_override: None,
        }
    }

    pub fn run_kind(&self) -> &'static str {
        if self.is_production {
            "native-linux"
        } else {
            "fixture"
        }
    }

    pub fn system_name(&self) -> String {
        if let Some(ref os) = self.os_override {
            return os.clone();
        }
        crate::util::platform_uname().system
    }

    pub fn euid(&self) -> u32 {
        self.euid_override.unwrap_or_else(crate::util::current_euid)
    }

    pub fn is_linux(&self) -> bool {
        if let Some(ref os) = self.os_override {
            os == "Linux"
        } else {
            cfg!(target_os = "linux") && crate::util::platform_uname().system == "Linux"
        }
    }

    pub fn check_unprivileged_linux(&self, phase: Phase) -> AppResult<()> {
        if self.is_production
            && (self.os_override.is_some()
                || self.euid_override.is_some()
                || self.path_override.is_some()
                || self.host_net_ns_override.is_some())
        {
            return Err(AppError::new(
                ErrorKind::UnsupportedPlatform,
                phase,
                "Native verification requires the actual host platform and runtime settings",
            ));
        }
        if !self.is_linux() {
            let current = self.system_name();
            return Err(AppError::new(
                ErrorKind::UnsupportedPlatform,
                phase,
                format!(
                    "Formal verification requires Linux with Bubblewrap user namespaces (current host: {current})."
                ),
            )
            .with_hint(
                "Run `zygmund-verify check --allow-downloads` inside an unprivileged Linux VM. On macOS, `zygmund-verify inspect` and `zygmund-verify prepare` are available for inspecting inputs and preparing a transfer bundle.",
            ));
        }
        if self.euid() == 0 {
            return Err(AppError::new(
                ErrorKind::UnsupportedPlatform,
                phase,
                "Formal verification requires an ordinary (non-root) Linux user account (euid 0 is not permitted).",
            )
            .with_hint("Switch to a non-root user account in the Linux VM and rerun."));
        }
        Ok(())
    }

    pub fn path_var(&self) -> String {
        if let Some(ref p) = self.path_override {
            p.clone()
        } else {
            std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_owned())
        }
    }

    pub fn which(&self, name: &str) -> Option<PathBuf> {
        let p = self.path_var();
        which_in_path_list(name, std::ffi::OsStr::new(&p))
    }

    pub fn host_net_namespace(&self) -> AppResult<String> {
        if let Some(ref ns) = self.host_net_ns_override {
            return Ok(ns.clone());
        }
        let target = fs::read_link("/proc/self/ns/net").map_err(|e| {
            AppError::io(
                Phase::SandboxPreflight,
                "read host network namespace /proc/self/ns/net",
                e,
            )
        })?;
        Ok(target.to_string_lossy().into_owned())
    }
}

#[derive(Debug, Clone, Serialize)]
#[serde(untagged)]
pub enum CommandExit {
    Code(i32),
    Status(String),
}

#[derive(Debug, Clone, Serialize)]
pub struct CommandJournalRow {
    pub label: String,
    pub argv: Vec<String>,
    pub cwd: String,
    pub started_utc: String,
    pub seconds: f64,
    pub exit: CommandExit,
    pub expected_exit: i32,
    pub log: String,
    pub log_sha256: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub output: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub output_sha256: Option<String>,
}

pub struct CommandOutcome {
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub interrupted: bool,
    pub log_path: PathBuf,
    pub log_text: String,
    pub row: CommandJournalRow,
}

/// Manages subprocess execution, timeouts, process-group cleanup, logs, and `commands.jsonl`.
pub struct CommandRunner {
    pub root_dir: PathBuf,
    pub logs_dir: PathBuf,
    pub journal_path: PathBuf,
    pub default_env: BTreeMap<String, String>,
    pub timeout: Duration,
    pub verbose_labels: bool,
    cancelled: AtomicBool,
    journal_lock: Mutex<()>,
}

impl CommandRunner {
    pub fn new(
        root_dir: PathBuf,
        logs_dir: PathBuf,
        journal_path: PathBuf,
        default_env: BTreeMap<String, String>,
        timeout_secs: u64,
        verbose_labels: bool,
    ) -> Self {
        Self {
            root_dir,
            logs_dir,
            journal_path,
            default_env,
            timeout: Duration::from_secs(timeout_secs),
            verbose_labels,
            cancelled: AtomicBool::new(false),
            journal_lock: Mutex::new(()),
        }
    }

    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Relaxed);
    }

    fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Relaxed)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn execute(
        &self,
        phase: Phase,
        label: &str,
        argv: &[String],
        cwd: Option<&Path>,
        env_override: Option<&BTreeMap<String, String>>,
        output_file: Option<&Path>,
        expected_exit: i32,
    ) -> AppResult<CommandOutcome> {
        if is_interrupted() {
            return Err(AppError::new(
                ErrorKind::Interrupted,
                phase,
                format!("Interrupted before running {label}"),
            ));
        }
        if self.is_cancelled() {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                phase,
                format!("Cancelled before running {label} after a build failure"),
            ));
        }
        if argv.is_empty() {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                phase,
                format!("Empty command argv for {label}"),
            ));
        }

        let diagnostics = self.logs_dir.join(format!("{label}.log"));
        let started_utc = utc_now();
        let start = Instant::now();
        let effective_cwd = cwd.unwrap_or(&self.root_dir);
        let env = env_override.unwrap_or(&self.default_env);

        if self.verbose_labels {
            eprintln!("  -> {label}");
        }

        let log_file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&diagnostics)
            .map_err(|e| AppError::io(phase, format!("create log {}", diagnostics.display()), e))?;

        let (stdout_cfg, stderr_cfg) = if let Some(out_path) = output_file {
            let out_file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(out_path)
                .map_err(|e| {
                    AppError::io(phase, format!("create output {}", out_path.display()), e)
                })?;
            (Stdio::from(out_file), Stdio::from(log_file))
        } else {
            let log_err = log_file.try_clone().map_err(|e| {
                AppError::io(phase, format!("clone log fd {}", diagnostics.display()), e)
            })?;
            (Stdio::from(log_file), Stdio::from(log_err))
        };

        let mut cmd = Command::new(&argv[0]);
        cmd.args(&argv[1..])
            .current_dir(effective_cwd)
            .env_clear()
            .envs(env)
            .stdin(Stdio::null())
            .stdout(stdout_cfg)
            .stderr(stderr_cfg)
            .process_group(0);

        let mut child = cmd.spawn().map_err(|e| {
            AppError::new(
                ErrorKind::MissingPrerequisite,
                phase,
                format!("Failed to execute {} for {label}: {e}", argv[0]),
            )
            .with_log(&diagnostics)
        })?;

        let mut poll_ms = 2u64;

        let (interrupted, cancelled, timed_out, exit_code) = loop {
            let interrupted = is_interrupted();
            let cancelled = self.is_cancelled();
            let timed_out = start.elapsed() >= self.timeout;
            if interrupted || cancelled || timed_out {
                stop_child(child);
                break (interrupted, cancelled, timed_out, None);
            }
            match child.try_wait() {
                Ok(Some(status)) => {
                    use std::os::unix::process::ExitStatusExt;
                    let code = status.code().or_else(|| status.signal().map(|s| -s));
                    break (false, false, false, code);
                }
                Ok(None) => {
                    std::thread::sleep(Duration::from_millis(poll_ms));
                    poll_ms = (poll_ms * 2).min(25);
                }
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {
                    continue;
                }
                Err(e) => {
                    stop_child(child);
                    return Err(
                        AppError::io(phase, format!("wait for {label}"), e).with_log(&diagnostics)
                    );
                }
            }
        };

        let elapsed = (start.elapsed().as_secs_f64() * 1000.0).round() / 1000.0;
        let exit_val = if interrupted {
            CommandExit::Status("interrupted".to_owned())
        } else if cancelled {
            CommandExit::Status("cancelled".to_owned())
        } else if timed_out {
            CommandExit::Status("timeout".to_owned())
        } else {
            CommandExit::Code(exit_code.unwrap_or(-1))
        };

        let log_rel = diagnostics
            .strip_prefix(&self.root_dir)
            .unwrap_or(&diagnostics)
            .to_string_lossy()
            .into_owned();
        let log_sha = sha256_file(&diagnostics)?;
        let (out_rel, out_sha) = if let Some(out_path) = output_file {
            let rel = out_path
                .strip_prefix(&self.root_dir)
                .unwrap_or(out_path)
                .to_string_lossy()
                .into_owned();
            (Some(rel), Some(sha256_file(out_path)?))
        } else {
            (None, None)
        };

        let row = CommandJournalRow {
            label: label.to_owned(),
            argv: argv.to_vec(),
            cwd: effective_cwd.display().to_string(),
            started_utc,
            seconds: elapsed,
            exit: exit_val,
            expected_exit,
            log: log_rel,
            log_sha256: log_sha,
            output: out_rel,
            output_sha256: out_sha,
        };

        {
            let _guard = self.journal_lock.lock().unwrap_or_else(|e| e.into_inner());
            let mut stream = OpenOptions::new()
                .create(true)
                .append(true)
                .open(&self.journal_path)
                .map_err(|e| {
                    AppError::io(phase, format!("append {}", self.journal_path.display()), e)
                })?;
            let line = serde_json::to_string(&row).map_err(|e| {
                AppError::new(ErrorKind::Io, phase, format!("serialize journal row: {e}"))
            })?;
            writeln!(stream, "{line}").map_err(|e| {
                AppError::io(phase, format!("write {}", self.journal_path.display()), e)
            })?;
            let _ = stream.flush();
        }

        if interrupted {
            return Err(AppError::new(
                ErrorKind::Interrupted,
                phase,
                format!("Command {label} was interrupted by signal"),
            )
            .with_log(&diagnostics));
        }

        if cancelled {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                phase,
                format!("Command {label} was cancelled after a build failure"),
            )
            .with_log(&diagnostics));
        }

        if timed_out {
            return Err(AppError::new(
                ErrorKind::Timeout,
                phase,
                format!(
                    "Command {label} timed out after {} seconds",
                    self.timeout.as_secs()
                ),
            )
            .with_log(&diagnostics)
            .with_hint("Increase --timeout if this machine needs more time for a slow step."));
        }

        if exit_code != Some(expected_exit) {
            return Err(AppError::new(
                ErrorKind::VerificationFailed,
                phase,
                format!(
                    "{label} returned {:?}, expected {expected_exit}",
                    exit_code.unwrap_or(-1)
                ),
            )
            .with_log(&diagnostics));
        }

        let raw_bytes = fs::read(&diagnostics)
            .map_err(|e| AppError::io(phase, format!("read log {}", diagnostics.display()), e))?;
        let log_text = String::from_utf8_lossy(&raw_bytes).into_owned();

        Ok(CommandOutcome {
            exit_code,
            timed_out,
            interrupted,
            log_path: diagnostics,
            log_text,
            row,
        })
    }
}

fn stop_child(mut child: Child) {
    let pgid = child.id() as libc::pid_t;
    unsafe {
        let _ = libc::kill(-pgid, libc::SIGTERM);
    }
    std::thread::sleep(Duration::from_millis(200));
    unsafe {
        let _ = libc::kill(-pgid, libc::SIGKILL);
    }
    // Keep the leader unreaped until after both signals so its group ID cannot be reused.
    let deadline = Instant::now() + Duration::from_millis(250);
    while Instant::now() < deadline {
        match child.try_wait() {
            Ok(Some(_)) => return,
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(_) => return,
        }
    }
    // An operating-system wait can outlast SIGKILL. Reap eventually without holding the run open.
    let _reaper = std::thread::Builder::new().spawn(move || {
        let _ = child.wait();
    });
}

/// Run a simple short-lived command (like `git -C ... rev-parse HEAD`) with scrubbed env.
pub fn run_scrubbed_capture(
    phase: Phase,
    exe: &Path,
    args: &[&str],
    cwd: Option<&Path>,
    env: &BTreeMap<String, String>,
    timeout_secs: u64,
) -> AppResult<(i32, String, String)> {
    run_bounded_capture(
        phase,
        exe,
        args,
        cwd,
        env,
        Duration::from_secs(timeout_secs.min(15)),
        is_interrupted,
    )
}

const CAPTURE_LIMIT: usize = 1024 * 1024;

fn run_bounded_capture(
    phase: Phase,
    exe: &Path,
    args: &[&str],
    cwd: Option<&Path>,
    env: &BTreeMap<String, String>,
    timeout: Duration,
    interrupted: impl Fn() -> bool,
) -> AppResult<(i32, String, String)> {
    let command = format!("{} {}", exe.display(), args.join(" "));
    let interrupt_error = || {
        AppError::new(
            ErrorKind::Interrupted,
            phase,
            format!("Interrupted while running {command}"),
        )
    };
    if interrupted() {
        return Err(interrupt_error());
    }
    let start = Instant::now();
    let mut cmd = Command::new(exe);
    cmd.args(args)
        .env_clear()
        .envs(env)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let mut child = cmd.spawn().map_err(|e| {
        AppError::new(
            ErrorKind::MissingPrerequisite,
            phase,
            format!("Failed to execute {command}: {e}"),
        )
    })?;
    let mut stdout = child.stdout.take();
    let mut stderr = child.stderr.take();
    let result = (|| {
        let io_error = |e| AppError::io(phase, format!("Capture {command}"), e);
        set_nonblocking(stdout.as_ref().expect("stdout pipe requested")).map_err(io_error)?;
        set_nonblocking(stderr.as_ref().expect("stderr pipe requested")).map_err(io_error)?;
        let mut out = Vec::new();
        let mut err = Vec::new();
        loop {
            if interrupted() {
                return Err(interrupt_error());
            }
            if start.elapsed() >= timeout {
                return Err(AppError::new(
                    ErrorKind::Timeout,
                    phase,
                    format!(
                        "Command {command} timed out after {} seconds",
                        timeout.as_secs_f64()
                    ),
                ));
            }
            let read_stdout = drain_pipe(&mut stdout, &mut out).map_err(io_error)?;
            let read_stderr = drain_pipe(&mut stderr, &mut err).map_err(io_error)?;
            // Wait for EOF before reaping the leader. Descendants may still own the pipes.
            if stdout.is_none() && stderr.is_none() {
                match child.try_wait() {
                    Ok(Some(status)) => {
                        return Ok((
                            status.code().unwrap_or(-1),
                            String::from_utf8_lossy(&out).into_owned(),
                            String::from_utf8_lossy(&err).into_owned(),
                        ));
                    }
                    Ok(None) => (),
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => (),
                    Err(e) => return Err(io_error(e)),
                }
            }
            if !read_stdout && !read_stderr {
                std::thread::sleep(
                    Duration::from_millis(5).min(timeout.saturating_sub(start.elapsed())),
                );
            }
        }
    })();
    if result.is_err() {
        stop_child(child);
    }
    result
}

fn set_nonblocking(pipe: &impl AsRawFd) -> io::Result<()> {
    let fd = pipe.as_raw_fd();
    let flags = unsafe { libc::fcntl(fd, libc::F_GETFL) };
    if flags < 0 || unsafe { libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) } < 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn drain_pipe(pipe: &mut Option<impl Read>, captured: &mut Vec<u8>) -> io::Result<bool> {
    let Some(open_pipe) = pipe.as_mut() else {
        return Ok(false);
    };
    let mut buf = [0; 16 * 1024];
    match open_pipe.read(&mut buf) {
        Ok(0) => {
            *pipe = None;
            Ok(false)
        }
        Ok(count) => {
            if captured.len() + count > CAPTURE_LIMIT {
                return Err(io::Error::other("command output exceeded 1 MiB per stream"));
            }
            captured.extend_from_slice(&buf[..count]);
            Ok(true)
        }
        Err(e)
            if matches!(
                e.kind(),
                io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
            ) =>
        {
            Ok(false)
        }
        Err(e) => Err(e),
    }
}

/// Verify a Git checkout is clean and at the exact expected commit revision.
pub fn assert_clean_git_checkout(
    phase: Phase,
    git_bin: &Path,
    source: &Path,
    expected_revision: &str,
    path_env: &str,
    timeout_secs: u64,
) -> AppResult<()> {
    let mut env = BTreeMap::new();
    env.insert("PATH".to_owned(), path_env.to_owned());
    env.insert("GIT_TERMINAL_PROMPT".to_owned(), "0".to_owned());
    env.insert("GIT_CONFIG_NOSYSTEM".to_owned(), "1".to_owned());
    env.insert("GIT_CONFIG_GLOBAL".to_owned(), "/dev/null".to_owned());

    let src_str = source.to_string_lossy();
    let (code, stdout, stderr) = run_scrubbed_capture(
        phase,
        git_bin,
        &["-C", &src_str, "rev-parse", "HEAD"],
        None,
        &env,
        timeout_secs,
    )?;
    if code != 0 {
        return Err(AppError::new(
            ErrorKind::ProvisionFailed,
            phase,
            format!(
                "Failed to inspect Git revision of {}: {}",
                source.display(),
                stderr.trim()
            ),
        ));
    }
    let commit = stdout.trim();
    if commit != expected_revision {
        return Err(AppError::new(
            ErrorKind::ProvisionFailed,
            phase,
            format!(
                "Pinned source {} is at commit {commit}, expected {expected_revision}",
                source.display()
            ),
        ));
    }
    let (clean_code, _, clean_err) = run_scrubbed_capture(
        phase,
        git_bin,
        &["-C", &src_str, "diff-index", "--quiet", "HEAD", "--"],
        None,
        &env,
        timeout_secs,
    )?;
    if clean_code != 0 {
        return Err(AppError::new(
            ErrorKind::ProvisionFailed,
            phase,
            format!(
                "Pinned source {} has uncommitted modifications ({})",
                source.display(),
                clean_err.trim()
            ),
        ));
    }
    Ok(())
}

/// Write a progress milestone line to stderr.
pub fn progress(phase_idx: usize, phase_total: usize, title: &str, detail: &str) {
    if detail.is_empty() {
        eprintln!("[{phase_idx}/{phase_total}] {title}");
    } else {
        eprintln!("[{phase_idx}/{phase_total}] {title}: {detail}");
    }
}

/// Exclusive advisory file lock using `libc::flock` (released on Drop).
pub struct FileLock {
    _file: File,
}

impl FileLock {
    pub fn acquire_exclusive(path: &Path, phase: Phase) -> AppResult<Self> {
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .mode(0o600)
            .open(path)
            .map_err(|e| AppError::io(phase, format!("open lock {}", path.display()), e))?;
        use std::os::unix::io::AsRawFd;
        let rc = unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_EX) };
        if rc != 0 {
            return Err(AppError::io(
                phase,
                format!("acquire exclusive lock {}", path.display()),
                std::io::Error::last_os_error(),
            ));
        }
        Ok(Self { _file: file })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lightweight_capture_drains_both_pipes_and_preserves_exit() {
        let (code, stdout, stderr) = run_bounded_capture(
            Phase::Provisioning,
            Path::new("/bin/sh"),
            &[
                "-c",
                "/usr/bin/head -c 262144 /dev/zero; /usr/bin/head -c 262144 /dev/zero >&2; exit 7",
            ],
            None,
            &BTreeMap::new(),
            Duration::from_secs(3),
            || false,
        )
        .expect("capture two large streams");
        assert_eq!((code, stdout.len(), stderr.len()), (7, 262_144, 262_144));
    }

    #[test]
    fn lightweight_capture_times_out_when_a_descendant_keeps_pipes_open() {
        let start = Instant::now();
        let err = run_bounded_capture(
            Phase::Provisioning,
            Path::new("/bin/sh"),
            &["-c", "/bin/sleep 30 & exit 0"],
            None,
            &BTreeMap::new(),
            Duration::from_millis(100),
            || false,
        )
        .expect_err("inherited pipes must not outlast the deadline");
        assert_eq!(err.kind, ErrorKind::Timeout);
        assert!(start.elapsed() < Duration::from_secs(3));
    }

    #[test]
    fn lightweight_capture_rejects_excess_output() {
        let err = run_bounded_capture(
            Phase::Provisioning,
            Path::new("/bin/sh"),
            &["-c", "/usr/bin/head -c 1048577 /dev/zero"],
            None,
            &BTreeMap::new(),
            Duration::from_secs(3),
            || false,
        )
        .expect_err("bound lightweight command memory");
        assert_eq!(err.kind, ErrorKind::Io);
        assert!(err.message.contains("exceeded 1 MiB"));
    }
}
