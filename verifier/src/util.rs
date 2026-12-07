use std::collections::BTreeMap;
use std::ffi::CStr;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, Read, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::de::{self, Deserialize, DeserializeOwned, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};

use crate::error::{AppError, AppResult, ErrorKind, Phase};

static UNIQUE_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Format bytes as lowercase hex.
pub fn to_hex(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0f) as usize] as char);
    }
    out
}

pub fn sha256_bytes(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    to_hex(&hasher.finalize())
}

pub fn sha256_str(text: &str) -> String {
    sha256_bytes(text.as_bytes())
}

/// Stream a regular file and compute its lowercase hex SHA-256 digest.
pub fn sha256_file(path: &Path) -> AppResult<String> {
    let file = File::open(path).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("open {}", path.display()),
            e,
        )
    })?;
    let mut reader = BufReader::with_capacity(1024 * 1024, file);
    let mut hasher = Sha256::new();
    let mut buf = vec![0u8; 256 * 1024];
    loop {
        let n = reader.read(&mut buf).map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("read {}", path.display()),
                e,
            )
        })?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(to_hex(&hasher.finalize()))
}

pub fn is_hex40(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Validate a canonical POSIX relative path matching `tools/bundle.py:relative_path`.
pub fn validate_relative_path(text: &str) -> AppResult<PathBuf> {
    if text.is_empty()
        || text.starts_with('/')
        || text.ends_with('/')
        || text.contains('\\')
        || text.contains("//")
        || text.bytes().any(|b| b < 32 || b == 127)
    {
        return Err(AppError::input(format!("Unsafe relative path {text:?}")));
    }
    let mut parts = Vec::new();
    for segment in text.split('/') {
        if segment.is_empty() || segment == "." || segment == ".." {
            return Err(AppError::input(format!("Unsafe relative path {text:?}")));
        }
        parts.push(segment);
    }
    if parts.is_empty() {
        return Err(AppError::input(format!("Unsafe relative path {text:?}")));
    }
    let mut out = PathBuf::new();
    for part in parts {
        out.push(part);
    }
    Ok(out)
}

/// Convert a relative `Path` to a POSIX forward-slash string.
pub fn path_to_posix(path: &Path) -> AppResult<String> {
    let mut parts = Vec::new();
    for comp in path.components() {
        match comp {
            Component::Normal(seg) => {
                let s = seg.to_str().ok_or_else(|| {
                    AppError::input(format!("Non-UTF-8 path component in {}", path.display()))
                })?;
                parts.push(s);
            }
            _ => {
                return Err(AppError::input(format!(
                    "Non-relative path component in {}",
                    path.display()
                )));
            }
        }
    }
    Ok(parts.join("/"))
}

/// Check that `path` exists as a regular file and is NOT a symlink.
pub fn is_regular_file_nofollow(path: &Path) -> bool {
    match fs::symlink_metadata(path) {
        Ok(meta) => meta.file_type().is_file(),
        Err(_) => false,
    }
}

/// Check that `path` exists as a directory and is NOT a symlink.
pub fn is_dir_nofollow(path: &Path) -> bool {
    match fs::symlink_metadata(path) {
        Ok(meta) => meta.file_type().is_dir(),
        Err(_) => false,
    }
}

/// Strict JSON value wrapper that rejects duplicate object keys at every nesting depth.
struct StrictJsonValue(Value);

impl<'de> Deserialize<'de> for StrictJsonValue {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct StrictVisitor;

        impl<'de> Visitor<'de> for StrictVisitor {
            type Value = StrictJsonValue;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("any valid JSON value without duplicate object keys")
            }

            fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
                Ok(StrictJsonValue(Value::Bool(v)))
            }

            fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
                Ok(StrictJsonValue(Value::Number(v.into())))
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
                Ok(StrictJsonValue(Value::Number(v.into())))
            }

            fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E>
            where
                E: de::Error,
            {
                serde_json::Number::from_f64(v)
                    .map(|n| StrictJsonValue(Value::Number(n)))
                    .ok_or_else(|| de::Error::custom("invalid JSON float"))
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
                Ok(StrictJsonValue(Value::String(v.to_owned())))
            }

            fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
                Ok(StrictJsonValue(Value::String(v)))
            }

            fn visit_none<E>(self) -> Result<Self::Value, E> {
                Ok(StrictJsonValue(Value::Null))
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(StrictJsonValue(Value::Null))
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: SeqAccess<'de>,
            {
                let mut vec = Vec::new();
                while let Some(elem) = seq.next_element::<StrictJsonValue>()? {
                    vec.push(elem.0);
                }
                Ok(StrictJsonValue(Value::Array(vec)))
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: MapAccess<'de>,
            {
                let mut obj = Map::new();
                while let Some((k, v)) = map.next_entry::<String, StrictJsonValue>()? {
                    if obj.contains_key(&k) {
                        return Err(de::Error::custom(format!("Duplicate JSON key {k:?}")));
                    }
                    obj.insert(k, v.0);
                }
                Ok(StrictJsonValue(Value::Object(obj)))
            }
        }

        deserializer.deserialize_any(StrictVisitor)
    }
}

/// Parse strict JSON from a string, rejecting duplicate keys at any depth and trailing garbage.
pub fn parse_json_strict(text: &str, label: &str) -> AppResult<Value> {
    let mut de = serde_json::Deserializer::from_str(text);
    let strict = StrictJsonValue::deserialize(&mut de)
        .map_err(|e| AppError::input(format!("Invalid JSON in {label}: {e}")))?;
    de.end()
        .map_err(|e| AppError::input(format!("Trailing data in JSON {label}: {e}")))?;
    Ok(strict.0)
}

/// Deserialize a typed value from a JSON string with strict duplicate-key checking.
pub fn parse_json_typed<T: DeserializeOwned>(text: &str, label: &str) -> AppResult<T> {
    let value = parse_json_strict(text, label)?;
    serde_json::from_value(value)
        .map_err(|e| AppError::input(format!("Schema error in {label}: {e}")))
}

/// Decompress a `.gz` file using the trusted system `gzip -dc` over stdin.
pub fn read_gzip_to_string(path: &Path) -> AppResult<String> {
    let bytes = fs::read(path).map_err(|e| {
        AppError::io(
            Phase::InputValidation,
            format!("read {}", path.display()),
            e,
        )
    })?;
    let gzip_bin = which_in_path("gzip").ok_or_else(|| {
        AppError::new(
            ErrorKind::MissingPrerequisite,
            Phase::InputValidation,
            "Required system binary 'gzip' was not found in PATH",
        )
        .with_hint("Install gzip and ensure it is on PATH.")
    })?;
    let mut child = Command::new(&gzip_bin)
        .args(["-dc"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .env("LC_ALL", "C")
        .spawn()
        .map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("spawn {} -dc", gzip_bin.display()),
                e,
            )
        })?;

    let mut stdin = child
        .stdin
        .take()
        .ok_or_else(|| AppError::input("Failed to open stdin pipe for gzip"))?;
    let write_thread = std::thread::spawn(move || -> io::Result<()> {
        stdin.write_all(&bytes)?;
        drop(stdin);
        Ok(())
    });

    let output = child
        .wait_with_output()
        .map_err(|e| AppError::io(Phase::InputValidation, "wait for gzip -dc", e))?;
    let write_res = write_thread
        .join()
        .map_err(|_| AppError::input("gzip writer thread panicked"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(AppError::input(format!(
            "gzip decompression failed for {} (exit {:?}): {}",
            path.display(),
            output.status.code(),
            stderr.trim()
        )));
    }
    if let Err(e) = write_res {
        return Err(AppError::io(
            Phase::InputValidation,
            format!("write gzip stdin for {}", path.display()),
            e,
        ));
    }
    String::from_utf8(output.stdout).map_err(|e| {
        AppError::input(format!(
            "Decompressed content of {} is not valid UTF-8: {e}",
            path.display()
        ))
    })
}

/// Read a JSON or `.gz` JSON file strictly (rejecting duplicate keys at any depth).
pub fn read_json_file_strict(path: &Path) -> AppResult<Value> {
    let text = if path.extension().and_then(|e| e.to_str()) == Some("gz") {
        read_gzip_to_string(path)?
    } else {
        fs::read_to_string(path).map_err(|e| {
            AppError::io(
                Phase::InputValidation,
                format!("read {}", path.display()),
                e,
            )
        })?
    };
    parse_json_strict(&text, &path.display().to_string())
}

pub fn read_json_typed_file<T: DeserializeOwned>(path: &Path) -> AppResult<T> {
    let value = read_json_file_strict(path)?;
    serde_json::from_value(value)
        .map_err(|e| AppError::input(format!("Schema error in {}: {e}", path.display())))
}

/// Recursively sort JSON object keys for canonical deterministic formatting.
pub fn canonicalize_json(value: Value) -> Value {
    match value {
        Value::Object(map) => {
            let sorted: BTreeMap<String, Value> = map
                .into_iter()
                .map(|(k, v)| (k, canonicalize_json(v)))
                .collect();
            let mut out = Map::new();
            for (k, v) in sorted {
                out.insert(k, v);
            }
            Value::Object(out)
        }
        Value::Array(arr) => Value::Array(arr.into_iter().map(canonicalize_json).collect()),
        other => other,
    }
}

pub fn format_json_canonical<T: serde::Serialize>(data: &T) -> AppResult<String> {
    let value = serde_json::to_value(data).map_err(|e| {
        AppError::new(
            ErrorKind::Io,
            Phase::Finalization,
            format!("JSON serialize error: {e}"),
        )
    })?;
    let sorted = canonicalize_json(value);
    let mut text = serde_json::to_string_pretty(&sorted).map_err(|e| {
        AppError::new(
            ErrorKind::Io,
            Phase::Finalization,
            format!("JSON format error: {e}"),
        )
    })?;
    text.push('\n');
    Ok(text)
}

/// Atomically write text to `path` via a sibling temporary file + rename.
pub fn write_text_atomic(path: &Path, content: &str, phase: Phase) -> AppResult<()> {
    write_bytes_atomic(path, content.as_bytes(), phase)
}

pub fn write_bytes_atomic(path: &Path, bytes: &[u8], phase: Phase) -> AppResult<()> {
    let parent = path.parent().ok_or_else(|| {
        AppError::new(
            ErrorKind::Io,
            phase,
            format!("Path has no parent directory: {}", path.display()),
        )
    })?;
    let file_name = path.file_name().and_then(|n| n.to_str()).unwrap_or("file");
    let seq = UNIQUE_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(".{file_name}.tmp-{}-{seq}", std::process::id());
    let tmp_path = parent.join(tmp_name);

    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&tmp_path)
        .map_err(|e| AppError::io(phase, format!("create temp {}", tmp_path.display()), e))?;
    if let Err(e) = file.write_all(bytes).and_then(|_| file.sync_all()) {
        let _ = fs::remove_file(&tmp_path);
        return Err(AppError::io(
            phase,
            format!("write temp {}", tmp_path.display()),
            e,
        ));
    }
    drop(file);
    fs::rename(&tmp_path, path).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        AppError::io(phase, format!("commit {}", path.display()), e)
    })?;
    Ok(())
}

pub fn save_json_atomic<T: serde::Serialize>(path: &Path, data: &T, phase: Phase) -> AppResult<()> {
    let text = format_json_canonical(data)?;
    write_text_atomic(path, &text, phase)
}

/// Create a directory with mode 0o700, failing if it already exists.
pub fn create_dir_private(path: &Path, phase: Phase) -> AppResult<()> {
    fs::DirBuilder::new()
        .mode(0o700)
        .create(path)
        .map_err(|e| AppError::io(phase, format!("create directory {}", path.display()), e))
}

/// Generate an ISO-8601 / RFC-3339 UTC timestamp with microsecond precision.
pub fn utc_now() -> String {
    let dur = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    let total_secs = dur.as_secs() as i64;
    let micros = dur.subsec_micros();
    let days = total_secs.div_euclid(86_400);
    let sod = total_secs.rem_euclid(86_400);
    let hour = sod / 3600;
    let min = (sod % 3600) / 60;
    let sec = sod % 60;
    let (year, month, day) = civil_from_days(days);
    format!("{year:04}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}.{micros:06}+00:00")
}

/// Compact filesystem-safe UTC stamp + pid + monotonic counter for unique attempt/setup IDs.
pub fn unique_run_id(prefix: &str) -> String {
    let dur = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    let total_secs = dur.as_secs() as i64;
    let micros = dur.subsec_micros();
    let days = total_secs.div_euclid(86_400);
    let sod = total_secs.rem_euclid(86_400);
    let hour = sod / 3600;
    let min = (sod % 3600) / 60;
    let sec = sod % 60;
    let (year, month, day) = civil_from_days(days);
    let seq = UNIQUE_COUNTER.fetch_add(1, Ordering::Relaxed);
    format!(
        "{prefix}-{year:04}{month:02}{day:02}T{hour:02}{min:02}{sec:02}Z-{micros:06}-p{}-{seq}",
        std::process::id()
    )
}

/// Howard Hinnant's civil-from-days algorithm (days since 1970-01-01).
fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if m <= 2 { y + 1 } else { y };
    (year, m as u32, d as u32)
}

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize, PartialEq, Eq)]
pub struct PlatformUname {
    pub system: String,
    pub node: String,
    pub release: String,
    pub version: String,
    pub machine: String,
}

pub fn platform_uname() -> PlatformUname {
    unsafe {
        let mut info: libc::utsname = std::mem::zeroed();
        if libc::uname(&mut info) == 0 {
            let conv = |buf: &[libc::c_char]| -> String {
                CStr::from_ptr(buf.as_ptr()).to_string_lossy().into_owned()
            };
            PlatformUname {
                system: conv(&info.sysname),
                node: conv(&info.nodename),
                release: conv(&info.release),
                version: conv(&info.version),
                machine: conv(&info.machine),
            }
        } else {
            PlatformUname {
                system: std::env::consts::OS.to_owned(),
                node: String::new(),
                release: String::new(),
                version: String::new(),
                machine: std::env::consts::ARCH.to_owned(),
            }
        }
    }
}

pub fn current_euid() -> u32 {
    unsafe { libc::geteuid() }
}

/// Locate an executable binary on `PATH` (or in `custom_path`), returning a canonical path if possible.
pub fn which_in_path(name: &str) -> Option<PathBuf> {
    let path_var = std::env::var_os("PATH")?;
    which_in_path_list(name, &path_var)
}

pub fn which_in_path_list(name: &str, path_var: &std::ffi::OsStr) -> Option<PathBuf> {
    if name.contains('/') {
        let p = PathBuf::from(name);
        return is_executable_file(&p).then_some(p);
    }
    for dir in std::env::split_paths(path_var) {
        let candidate = dir.join(name);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

pub fn is_executable_file(path: &Path) -> bool {
    match fs::metadata(path) {
        Ok(meta) => meta.is_file() && (meta.permissions().mode() & 0o111 != 0),
        Err(_) => false,
    }
}

/// Check if `child` is inside or equal to `parent` after normalizing existing components.
pub fn is_same_or_within(child: &Path, parent: &Path) -> bool {
    let norm_child = normalize_abs_path(child);
    let norm_parent = normalize_abs_path(parent);
    norm_child == norm_parent || norm_child.starts_with(&norm_parent)
}

/// Best-effort absolute path normalization (resolving symlinks of existing ancestor prefix).
pub fn normalize_abs_path(path: &Path) -> PathBuf {
    if let Ok(canon) = fs::canonicalize(path) {
        return canon;
    }
    let abs = lexical_normalize(&if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    });
    let mut prefix = abs.clone();
    let mut tail = Vec::new();
    while !prefix.exists() {
        if let Some(name) = prefix.file_name() {
            tail.push(name.to_os_string());
        } else {
            break;
        }
        if !prefix.pop() {
            break;
        }
    }
    let mut base = fs::canonicalize(&prefix).unwrap_or(prefix);
    for seg in tail.into_iter().rev() {
        base.push(seg);
    }
    lexical_normalize(&base)
}

fn lexical_normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// Compute a relative path from `base` to `target` (both canonicalized or absolute).
pub fn relative_path_between(target: &Path, base: &Path) -> PathBuf {
    let target_comps: Vec<Component<'_>> = target.components().collect();
    let base_comps: Vec<Component<'_>> = base.components().collect();
    let mut common = 0;
    while common < target_comps.len()
        && common < base_comps.len()
        && target_comps[common] == base_comps[common]
    {
        common += 1;
    }
    let mut out = PathBuf::new();
    for _ in common..base_comps.len() {
        out.push("..");
    }
    for comp in &target_comps[common..] {
        out.push(comp.as_os_str());
    }
    out
}

/// Compute the current verifier executable's SHA-256 and path (best-effort).
pub fn current_verifier_info() -> serde_json::Value {
    let exe = std::env::current_exe().ok();
    let sha = exe.as_ref().and_then(|p| sha256_file(p).ok());
    serde_json::json!({
        "name": env!("CARGO_PKG_NAME"),
        "version": env!("CARGO_PKG_VERSION"),
        "executable": exe.map(|p| p.display().to_string()),
        "sha256": sha,
    })
}

/// Extract the numeric Lean version (e.g. `4.36.0`) from a toolchain string like `leanprover/lean4:v4.36.0`.
pub fn expected_lean_version_from_toolchain(toolchain: &str) -> AppResult<String> {
    let (_, tag) = toolchain.rsplit_once(':').ok_or_else(|| {
        AppError::input(format!("Unexpected Lean toolchain format: {toolchain:?}"))
    })?;
    let ver = tag.strip_prefix('v').unwrap_or(tag);
    if ver.is_empty()
        || !ver
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '.' || c == '-')
    {
        return Err(AppError::input(format!(
            "Invalid Lean toolchain version tag: {toolchain:?}"
        )));
    }
    Ok(ver.to_owned())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn duplicate_keys_rejected_at_nested_depth() {
        let ok = parse_json_strict(r#"{"a": {"b": 1, "c": 2}}"#, "ok");
        assert!(ok.is_ok());

        let dup_top = parse_json_strict(r#"{"a": 1, "a": 2}"#, "top");
        assert!(dup_top.is_err());

        let dup_nested = parse_json_strict(r#"{"outer": [{"k": 1, "k": 2}]}"#, "nested");
        assert!(dup_nested.is_err());
    }

    #[test]
    fn relative_path_validation() {
        assert!(validate_relative_path("src/Zygmund.lean").is_ok());
        assert!(validate_relative_path("PIN.json").is_ok());
        assert!(validate_relative_path("").is_err());
        assert!(validate_relative_path("/etc/passwd").is_err());
        assert!(validate_relative_path("../escape").is_err());
        assert!(validate_relative_path("a/../b").is_err());
        assert!(validate_relative_path("./a").is_err());
        assert!(validate_relative_path("a//b").is_err());
        assert!(validate_relative_path("a\\b").is_err());
        assert!(validate_relative_path("a/").is_err());
        assert!(validate_relative_path("a\nb").is_err());
    }

    #[test]
    fn civil_date_epoch() {
        assert_eq!(civil_from_days(0), (1970, 1, 1));
        assert_eq!(civil_from_days(20_000), (2024, 10, 4));
    }
}
