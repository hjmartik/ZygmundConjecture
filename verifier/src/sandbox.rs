use std::fs;
use std::path::{Path, PathBuf};

use crate::error::{AppError, AppResult, ErrorKind, Phase};
use crate::runtime::{CommandRunner, RuntimeContext};

const SYSTEM_RO_PATHS: &[&str] = &[
    "/usr",
    "/lib",
    "/lib64",
    "/lib32",
    "/bin",
    "/sbin",
    "/etc/ld.so.cache",
];

const BOUNDARY_PROBE_SCRIPT: &str = r#"test -f /src/inside && test ! -w /src/inside && test ! -e "$1" && test "$(readlink /proc/self/ns/net)" != "$2" && test "$HOME" = /tmp/home"#;

const SANDBOX_HINT: &str = "Check that Bubblewrap (`bwrap`) supports unprivileged user namespaces and that the Linux kernel permits them. On Ubuntu, inspect kernel logs (e.g. `dmesg` or `journalctl -k`) for `apparmor=\"DENIED\"` entries restricting user namespace creation.";

#[derive(Debug, Clone)]
pub struct SandboxMount {
    pub source: Option<PathBuf>,
    pub objects: Option<PathBuf>,
    pub objects_writable: bool,
    pub case: Option<PathBuf>,
    pub pairs: Option<PathBuf>,
    pub library: Option<PathBuf>,
    pub extra: Vec<(PathBuf, String, bool)>,
    pub cwd: String,
}

impl Default for SandboxMount {
    fn default() -> Self {
        Self {
            source: None,
            objects: None,
            objects_writable: false,
            case: None,
            pairs: None,
            library: None,
            extra: Vec::new(),
            cwd: "/tmp".to_owned(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct SandboxBuilder {
    pub bwrap: PathBuf,
    pub lean_prefix: PathBuf,
    pub package_root: PathBuf,
    pub package_lean_paths: Vec<String>,
}

impl SandboxBuilder {
    pub fn new(
        bwrap: PathBuf,
        lean_prefix: PathBuf,
        package_root: PathBuf,
        package_names: &[String],
    ) -> Self {
        let package_lean_paths = package_names
            .iter()
            .map(|n| format!("/packages/{n}/.lake/build/lib/lean"))
            .collect();
        Self {
            bwrap,
            lean_prefix,
            package_root,
            package_lean_paths,
        }
    }

    pub fn build_argv(&self, inner_argv: &[String], mount: &SandboxMount) -> Vec<String> {
        let existing_sys_paths: Vec<&str> = SYSTEM_RO_PATHS
            .iter()
            .copied()
            .filter(|p| Path::new(p).exists())
            .collect();
        self.build_argv_with_system_paths(inner_argv, mount, &existing_sys_paths)
    }

    fn build_argv_with_system_paths(
        &self,
        inner_argv: &[String],
        mount: &SandboxMount,
        system_ro_paths: &[&str],
    ) -> Vec<String> {
        let mut cmd = vec![
            self.bwrap.to_string_lossy().into_owned(),
            "--unshare-all".to_owned(),
            "--unshare-user".to_owned(),
            "--disable-userns".to_owned(),
            "--die-with-parent".to_owned(),
            "--new-session".to_owned(),
            "--cap-drop".to_owned(),
            "ALL".to_owned(),
            "--clearenv".to_owned(),
            "--proc".to_owned(),
            "/proc".to_owned(),
            "--dev".to_owned(),
            "/dev".to_owned(),
            "--tmpfs".to_owned(),
            "/tmp".to_owned(),
            "--dir".to_owned(),
            "/tmp/home".to_owned(),
        ];

        for &sys_path in system_ro_paths {
            cmd.push("--ro-bind".to_owned());
            cmd.push(sys_path.to_owned());
            cmd.push(sys_path.to_owned());
        }

        let mut push_mount = |src: &Path, dest: &str, writable: bool| {
            cmd.push(if writable { "--bind" } else { "--ro-bind" }.to_owned());
            cmd.push(src.to_string_lossy().into_owned());
            cmd.push(dest.to_owned());
        };

        push_mount(&self.lean_prefix, "/lean", false);
        push_mount(&self.package_root, "/packages", false);
        if let Some(ref src) = mount.source {
            push_mount(src, "/src", false);
        }
        if let Some(ref obj) = mount.objects {
            push_mount(obj, "/objects", mount.objects_writable);
        }
        if let Some(ref case_dir) = mount.case {
            push_mount(case_dir, "/case", false);
        }
        if let Some(ref pairs) = mount.pairs {
            push_mount(pairs, "/exports", false);
        }
        if let Some(ref library) = mount.library {
            push_mount(library, "/library", false);
        }
        for (src, dest, writable) in &mount.extra {
            push_mount(src, dest, *writable);
        }

        let mut lean_path_parts = Vec::with_capacity(2 + self.package_lean_paths.len());
        lean_path_parts.push("/objects");
        if mount.library.is_some() {
            lean_path_parts.push("/library");
        }
        for p in &self.package_lean_paths {
            lean_path_parts.push(p.as_str());
        }
        let lean_path = lean_path_parts.join(":");

        let env_pairs = [
            ("PATH", "/lean/bin:/usr/bin:/bin"),
            ("HOME", "/tmp/home"),
            ("TMPDIR", "/tmp"),
            ("LEAN_SYSROOT", "/lean"),
            ("LEAN_PATH", lean_path.as_str()),
            ("LEAN_ABORT_ON_PANIC", "1"),
            ("LANG", "C.UTF-8"),
            ("LC_ALL", "C.UTF-8"),
            ("LEAN_NUM_THREADS", "1"),
        ];
        for (name, value) in env_pairs {
            cmd.push("--setenv".to_owned());
            cmd.push(name.to_owned());
            cmd.push(value.to_owned());
        }

        cmd.push("--chdir".to_owned());
        cmd.push(mount.cwd.clone());
        cmd.push("--".to_owned());
        cmd.extend(inner_argv.iter().cloned());
        cmd
    }

    pub fn build_argv_for_runtime(
        &self,
        inner_argv: &[String],
        mount: &SandboxMount,
        _runtime: &RuntimeContext,
    ) -> Vec<String> {
        self.build_argv(inner_argv, mount)
    }

    pub fn run_preflight(bwrap: &Path, runner: &CommandRunner) -> AppResult<()> {
        let argv = vec![
            bwrap.to_string_lossy().into_owned(),
            "--unshare-all".to_owned(),
            "--unshare-user".to_owned(),
            "--disable-userns".to_owned(),
            "--die-with-parent".to_owned(),
            "--new-session".to_owned(),
            "--cap-drop".to_owned(),
            "ALL".to_owned(),
            "--ro-bind".to_owned(),
            "/".to_owned(),
            "/".to_owned(),
            "--".to_owned(),
            "/bin/true".to_owned(),
        ];
        match runner.execute(
            Phase::SandboxPreflight,
            "sandbox-preflight",
            &argv,
            None,
            None,
            None,
            0,
        ) {
            Ok(_) => Ok(()),
            Err(err) if matches!(err.kind, ErrorKind::Interrupted | ErrorKind::Timeout) => Err(err),
            Err(err) => {
                let mut wrapped = AppError::new(
                    ErrorKind::SandboxFailed,
                    Phase::SandboxPreflight,
                    format!("Bubblewrap sandbox preflight failed: {}", err.message),
                )
                .with_hint(SANDBOX_HINT);
                if let Some(log) = err.log_path {
                    wrapped = wrapped.with_log(log);
                }
                Err(wrapped)
            }
        }
    }

    pub fn run_isolation_boundary_probe(
        &self,
        work_dir: &Path,
        runner: &CommandRunner,
        runtime: &RuntimeContext,
    ) -> AppResult<()> {
        let probe_dir = work_dir.join("isolation-probe");
        let readonly_dir = probe_dir.join("readonly");
        fs::create_dir(&probe_dir).map_err(|e| {
            AppError::io(
                Phase::SandboxPreflight,
                format!("create {}", probe_dir.display()),
                e,
            )
        })?;
        fs::create_dir(&readonly_dir).map_err(|e| {
            AppError::io(
                Phase::SandboxPreflight,
                format!("create {}", readonly_dir.display()),
                e,
            )
        })?;

        let sentinel = probe_dir.join("outside");
        fs::write(&sentinel, "private probe\n").map_err(|e| {
            AppError::io(
                Phase::SandboxPreflight,
                format!("write {}", sentinel.display()),
                e,
            )
        })?;
        let inside = readonly_dir.join("inside");
        fs::write(&inside, "bound probe\n").map_err(|e| {
            AppError::io(
                Phase::SandboxPreflight,
                format!("write {}", inside.display()),
                e,
            )
        })?;

        let host_net = runtime.host_net_namespace()?;
        let inner_argv = vec![
            "/bin/sh".to_owned(),
            "-ec".to_owned(),
            BOUNDARY_PROBE_SCRIPT.to_owned(),
            "sandbox-probe".to_owned(),
            sentinel.to_string_lossy().into_owned(),
            host_net,
        ];
        let mount = SandboxMount {
            source: Some(readonly_dir),
            ..Default::default()
        };
        let argv = self.build_argv_for_runtime(&inner_argv, &mount, runtime);

        match runner.execute(
            Phase::SandboxPreflight,
            "sandbox-boundary",
            &argv,
            None,
            None,
            None,
            0,
        ) {
            Ok(_) => {}
            Err(err) if matches!(err.kind, ErrorKind::Interrupted | ErrorKind::Timeout) => {
                return Err(err);
            }
            Err(err) => {
                let mut wrapped = AppError::new(
                    ErrorKind::SandboxFailed,
                    Phase::SandboxPreflight,
                    format!(
                        "Bubblewrap isolation boundary probe failed: {}",
                        err.message
                    ),
                )
                .with_hint(SANDBOX_HINT);
                if let Some(log) = err.log_path {
                    wrapped = wrapped.with_log(log);
                }
                return Err(wrapped);
            }
        }

        let mathlib_objects = self
            .package_root
            .join("mathlib/.lake/build/lib/lean/Mathlib");
        if !mathlib_objects.is_dir() {
            return Err(AppError::new(
                ErrorKind::ProvisionFailed,
                Phase::SandboxPreflight,
                format!(
                    "Provision the pinned Linux Mathlib cache first (missing {})",
                    mathlib_objects.display()
                ),
            )
            .with_hint(
                "Run `zygmund-verify check --allow-downloads` to provision pinned dependencies or supply a complete `--provision` receipt.",
            ));
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::os::unix::fs::PermissionsExt;

    use crate::util::unique_run_id;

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

    fn write_executable_script(path: &Path, content: &str) {
        fs::write(path, content).expect("write script");
        let mut perms = fs::metadata(path).expect("stat script").permissions();
        perms.set_mode(0o755);
        fs::set_permissions(path, perms).expect("chmod script");
    }

    #[test]
    fn default_mount_has_expected_values() {
        let m = SandboxMount::default();
        assert!(m.source.is_none());
        assert!(m.objects.is_none());
        assert!(!m.objects_writable);
        assert!(m.case.is_none());
        assert!(m.pairs.is_none());
        assert!(m.library.is_none());
        assert!(m.extra.is_empty());
        assert_eq!(m.cwd, "/tmp");
    }

    #[test]
    fn builder_new_computes_package_lean_paths() {
        let names = vec![
            "batteries".to_owned(),
            "Qq".to_owned(),
            "mathlib".to_owned(),
        ];
        let builder = SandboxBuilder::new(
            PathBuf::from("/usr/bin/bwrap"),
            PathBuf::from("/opt/lean"),
            PathBuf::from("/opt/packages"),
            &names,
        );
        assert_eq!(
            builder.package_lean_paths,
            vec![
                "/packages/batteries/.lake/build/lib/lean",
                "/packages/Qq/.lake/build/lib/lean",
                "/packages/mathlib/.lake/build/lib/lean",
            ]
        );
    }

    #[test]
    fn build_argv_exact_layout_and_optional_mounts() {
        let names = vec!["batteries".to_owned(), "mathlib".to_owned()];
        let builder = SandboxBuilder::new(
            PathBuf::from("/usr/bin/bwrap"),
            PathBuf::from("/opt/lean"),
            PathBuf::from("/opt/packages"),
            &names,
        );
        let mount = SandboxMount {
            source: Some(PathBuf::from("/work/src")),
            objects: Some(PathBuf::from("/work/objs")),
            objects_writable: true,
            case: Some(PathBuf::from("/work/case")),
            pairs: Some(PathBuf::from("/work/exports")),
            library: Some(PathBuf::from("/work/lib")),
            extra: vec![
                (PathBuf::from("/work/tool-ro"), "/tool".to_owned(), false),
                (PathBuf::from("/work/out-rw"), "/out".to_owned(), true),
            ],
            cwd: "/src".to_owned(),
        };
        let inner = vec!["/lean/bin/lean".to_owned(), "--version".to_owned()];
        let argv = builder.build_argv_with_system_paths(&inner, &mount, &["/usr", "/lib", "/bin"]);

        let expected = vec![
            "/usr/bin/bwrap",
            "--unshare-all",
            "--unshare-user",
            "--disable-userns",
            "--die-with-parent",
            "--new-session",
            "--cap-drop",
            "ALL",
            "--clearenv",
            "--proc",
            "/proc",
            "--dev",
            "/dev",
            "--tmpfs",
            "/tmp",
            "--dir",
            "/tmp/home",
            "--ro-bind",
            "/usr",
            "/usr",
            "--ro-bind",
            "/lib",
            "/lib",
            "--ro-bind",
            "/bin",
            "/bin",
            "--ro-bind",
            "/opt/lean",
            "/lean",
            "--ro-bind",
            "/opt/packages",
            "/packages",
            "--ro-bind",
            "/work/src",
            "/src",
            "--bind",
            "/work/objs",
            "/objects",
            "--ro-bind",
            "/work/case",
            "/case",
            "--ro-bind",
            "/work/exports",
            "/exports",
            "--ro-bind",
            "/work/lib",
            "/library",
            "--ro-bind",
            "/work/tool-ro",
            "/tool",
            "--bind",
            "/work/out-rw",
            "/out",
            "--setenv",
            "PATH",
            "/lean/bin:/usr/bin:/bin",
            "--setenv",
            "HOME",
            "/tmp/home",
            "--setenv",
            "TMPDIR",
            "/tmp",
            "--setenv",
            "LEAN_SYSROOT",
            "/lean",
            "--setenv",
            "LEAN_PATH",
            "/objects:/library:/packages/batteries/.lake/build/lib/lean:/packages/mathlib/.lake/build/lib/lean",
            "--setenv",
            "LEAN_ABORT_ON_PANIC",
            "1",
            "--setenv",
            "LANG",
            "C.UTF-8",
            "--setenv",
            "LC_ALL",
            "C.UTF-8",
            "--setenv",
            "LEAN_NUM_THREADS",
            "1",
            "--chdir",
            "/src",
            "--",
            "/lean/bin/lean",
            "--version",
        ];
        let expected_strings: Vec<String> = expected.into_iter().map(str::to_owned).collect();
        assert_eq!(argv, expected_strings);
    }

    #[test]
    fn build_argv_lean_path_without_library_and_readonly_objects() {
        let names = vec!["pkgA".to_owned(), "pkgB".to_owned()];
        let builder = SandboxBuilder::new(
            PathBuf::from("/usr/bin/bwrap"),
            PathBuf::from("/lean-prefix"),
            PathBuf::from("/pkg-root"),
            &names,
        );
        let mount = SandboxMount {
            objects: Some(PathBuf::from("/objs")),
            objects_writable: false,
            ..Default::default()
        };
        let inner = vec!["/bin/true".to_owned()];
        let argv = builder.build_argv(&inner, &mount);

        // Verify objects is bound read-only.
        let obj_pos = argv
            .windows(3)
            .position(|w| w == ["--ro-bind", "/objs", "/objects"]);
        assert!(
            obj_pos.is_some(),
            "expected --ro-bind /objs /objects in {argv:?}"
        );

        // Verify LEAN_PATH omits /library.
        let lp_pos = argv.windows(3).position(|w| {
            w == [
                "--setenv",
                "LEAN_PATH",
                "/objects:/packages/pkgA/.lake/build/lib/lean:/packages/pkgB/.lake/build/lib/lean",
            ]
        });
        assert!(
            lp_pos.is_some(),
            "expected LEAN_PATH without /library in {argv:?}"
        );

        // Verify trailing --chdir /tmp -- /bin/true.
        assert_eq!(
            &argv[argv.len() - 4..],
            &["--chdir", "/tmp", "--", "/bin/true"]
        );

        // Verify build_argv_for_runtime matches build_argv verbatim even in non-production runtime.
        let mut rt = RuntimeContext::production();
        rt.is_production = false;
        assert_eq!(builder.build_argv_for_runtime(&inner, &mount, &rt), argv);
    }

    #[test]
    fn preflight_reports_sandbox_failed_with_apparmor_hint() {
        let td = TestDir::new("zygmund-sandbox-preflight");
        let logs = td.path().join("logs");
        fs::create_dir(&logs).unwrap();
        let fake_bwrap = td.path().join("bwrap");
        write_executable_script(
            &fake_bwrap,
            "#!/bin/sh\necho 'bwrap: setting up uid map: Permission denied' >&2\nexit 1\n",
        );

        let mut env = BTreeMap::new();
        env.insert("PATH".to_owned(), "/usr/bin:/bin".to_owned());
        let runner = CommandRunner::new(
            td.path().to_path_buf(),
            logs,
            td.path().join("commands.jsonl"),
            env,
            30,
            false,
        );

        let err = SandboxBuilder::run_preflight(&fake_bwrap, &runner).unwrap_err();
        assert_eq!(err.kind, ErrorKind::SandboxFailed);
        assert_eq!(err.phase, Phase::SandboxPreflight);
        assert!(err.log_path.is_some());
        let hint = err.hint.as_deref().unwrap_or("");
        assert!(hint.contains("apparmor=\"DENIED\""));
    }

    #[test]
    fn isolation_boundary_probe_checks_sandbox_and_mathlib_objects() {
        let td = TestDir::new("zygmund-sandbox-probe");
        let logs = td.path().join("logs");
        fs::create_dir(&logs).unwrap();
        let pkg_root = td.path().join("packages");
        fs::create_dir(&pkg_root).unwrap();
        let fake_bwrap = td.path().join("bwrap");
        write_executable_script(&fake_bwrap, "#!/bin/sh\nexit 0\n");

        let mut env = BTreeMap::new();
        env.insert("PATH".to_owned(), "/usr/bin:/bin".to_owned());
        let runner = CommandRunner::new(
            td.path().to_path_buf(),
            logs,
            td.path().join("commands.jsonl"),
            env.clone(),
            30,
            false,
        );
        let mut rt = RuntimeContext::production();
        rt.is_production = false;
        rt.host_net_ns_override = Some("net:[4026531992]".to_owned());

        let builder = SandboxBuilder::new(
            fake_bwrap,
            td.path().join("lean"),
            pkg_root.clone(),
            &["mathlib".to_owned()],
        );

        // Without Mathlib objects dir, probe passes bwrap step but fails with ProvisionFailed.
        let err = builder
            .run_isolation_boundary_probe(td.path(), &runner, &rt)
            .unwrap_err();
        assert_eq!(err.kind, ErrorKind::ProvisionFailed);
        assert_eq!(err.phase, Phase::SandboxPreflight);
        assert!(td.path().join("isolation-probe/outside").is_file());
        assert!(td.path().join("isolation-probe/readonly/inside").is_file());

        // With Mathlib objects dir present in a fresh work_dir, probe succeeds.
        let td2 = TestDir::new("zygmund-sandbox-probe-ok");
        let logs2 = td2.path().join("logs");
        fs::create_dir(&logs2).unwrap();
        fs::create_dir_all(pkg_root.join("mathlib/.lake/build/lib/lean/Mathlib")).unwrap();
        let runner2 = CommandRunner::new(
            td2.path().to_path_buf(),
            logs2,
            td2.path().join("commands.jsonl"),
            env,
            30,
            false,
        );
        builder
            .run_isolation_boundary_probe(td2.path(), &runner2, &rt)
            .expect("probe should succeed when bwrap succeeds and Mathlib dir exists");
    }
}
