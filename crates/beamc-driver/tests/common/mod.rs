//! Shared RAII temporary-directory helpers for `beamc-driver` integration tests.
//!
//! Ensures every compiled `.o`, linked executable, NIF `.so`, and scratch fixture
//! is deleted when its owning test finishes (or panics) — or at process exit for
//! `OnceLock`-cached artifacts shared across tests in one binary.

#![allow(dead_code)]

use std::ffi::c_int;
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;

static NEXT_ID: AtomicU64 = AtomicU64::new(0);
static SHARED_ROOT: OnceLock<PathBuf> = OnceLock::new();

fn create_unique_dir(label: &str) -> PathBuf {
    let base = std::env::temp_dir();
    let _ = std::fs::create_dir_all(&base);
    let pid = std::process::id();
    let sanitized: String = label
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || matches!(c, '-' | '_') {
                c
            } else {
                '-'
            }
        })
        .collect();
    loop {
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let candidate = base.join(format!("beamc-{sanitized}-{pid}-{seq}"));
        match std::fs::create_dir(&candidate) {
            Ok(()) => return candidate,
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => panic!("create temp dir {}: {e}", candidate.display()),
        }
    }
}

/// An owned temporary directory removed automatically on [`Drop`] (normal return or panic).
///
/// Intentionally does not implement `AsRef<OsStr>` so callers must borrow `.path()` when
/// building `std::process::Command` arguments and cannot accidentally drop the directory
/// by moving `TempDir` by value before the command executes.
#[derive(Debug)]
pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new(label: &str) -> Self {
        Self(create_unique_dir(label))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Deref for TempDir {
    type Target = Path;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl AsRef<Path> for TempDir {
    fn as_ref(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A compiled executable together with the [`TempDir`] holding it and its intermediate `.o`.
#[derive(Debug)]
pub struct BuiltExe {
    _dir: TempDir,
    path: PathBuf,
}

impl BuiltExe {
    pub fn new(dir: TempDir, path: PathBuf) -> Self {
        Self { _dir: dir, path }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Deref for BuiltExe {
    type Target = Path;

    fn deref(&self) -> &Self::Target {
        &self.path
    }
}

impl AsRef<Path> for BuiltExe {
    fn as_ref(&self) -> &Path {
        &self.path
    }
}

extern "C" fn remove_shared_root() {
    if let Some(root) = SHARED_ROOT.get() {
        let _ = std::fs::remove_dir_all(root);
    }
}

/// Returns a subdirectory inside a process-scoped temporary root that is deleted via
/// `atexit` when the test binary exits (normal pass or test failure).
///
/// Use only for `OnceLock`-cached artifacts shared across multiple tests in one binary;
/// per-test artifacts should use [`TempDir`] so they are reclaimed as soon as each test ends.
pub fn shared_dir(subdir: &str) -> PathBuf {
    let root = SHARED_ROOT.get_or_init(|| {
        let dir = create_unique_dir("shared");
        extern "C" {
            fn atexit(cb: extern "C" fn()) -> c_int;
        }
        // SAFETY: `remove_shared_root` is an `extern "C"` function that only reads the
        // `'static` `OnceLock` and invokes `remove_dir_all`.
        let rc = unsafe { atexit(remove_shared_root) };
        debug_assert_eq!(rc, 0, "atexit registration failed");
        dir
    });
    let dir = root.join(subdir);
    std::fs::create_dir_all(&dir)
        .unwrap_or_else(|e| panic!("create shared temp dir {}: {e}", dir.display()));
    dir
}

/// The `libbeamrt.a` cargo built for this test run (`beamrt-static` is a dev-dependency, built
/// with its `staticlib` crate type next to the test binary), or `$BEAMRT_LIB`.
pub fn host_libbeamrt() -> &'static Path {
    static LIB: OnceLock<PathBuf> = OnceLock::new();
    LIB.get_or_init(|| {
        if let Some(p) = std::env::var_os("BEAMRT_LIB") {
            return PathBuf::from(p);
        }
        let exe = std::env::current_exe().unwrap();
        let mut cands: Vec<PathBuf> = Vec::new();
        let mut scan = |dir: &Path, prefix: &str| {
            if let Ok(rd) = std::fs::read_dir(dir) {
                for e in rd.flatten() {
                    let n = e.file_name().to_string_lossy().into_owned();
                    if n.starts_with(prefix) && n.ends_with(".a") {
                        cands.push(e.path());
                    }
                }
            }
        };
        for dir in exe.ancestors() {
            if matches!(dir.file_name().and_then(|n| n.to_str()), Some("debug" | "release")) {
                scan(dir, "libbeamrt");
                scan(&dir.join("deps"), "libbeamrt-");
                if let Ok(rd) = std::fs::read_dir(dir.join("build").join("beamrt-static")) {
                    for e in rd.flatten() {
                        scan(&e.path().join("out"), "libbeamrt-");
                    }
                }
                break;
            }
        }
        cands
            .into_iter()
            .max_by_key(|p| p.metadata().and_then(|m| m.modified()).ok())
            .expect("libbeamrt.a not found (beamrt-static is a dev-dependency; or set BEAMRT_LIB)")
    })
}

/// How a test runs a Linux AArch64 executable it built: natively on an AArch64 Linux host
/// (the CI `check-aarch64` job), linked against this run's `libbeamrt.a`; elsewhere under
/// `qemu-aarch64 -L $QEMU_LD_PREFIX` (default `/usr/aarch64-linux-gnu`), linked against
/// `$BEAMRT_LIB_AARCH64`. `None` when neither is available: the test then leaves its AArch64
/// run out, and the file's `aarch64_runs_need_an_aarch64_host` test, `ignored` on such a host,
/// shows that in the log (and fails when run with `--ignored`).
pub struct Aarch64Runner {
    pub runtime: PathBuf,
    pub prefix: Vec<String>,
}

impl Aarch64Runner {
    pub fn get() -> Option<Self> {
        if cfg!(all(target_arch = "aarch64", target_os = "linux")) {
            return Some(Self { runtime: host_libbeamrt().to_path_buf(), prefix: Vec::new() });
        }
        let runtime = std::env::var_os("BEAMRT_LIB_AARCH64")?;
        let sysroot =
            std::env::var("QEMU_LD_PREFIX").unwrap_or_else(|_| "/usr/aarch64-linux-gnu".into());
        Some(Self {
            runtime: PathBuf::from(runtime),
            prefix: vec!["qemu-aarch64".into(), "-L".into(), sysroot],
        })
    }

    /// A command that runs `exe`.
    pub fn command(&self, exe: &Path) -> std::process::Command {
        let mut cmd = std::process::Command::new(self.prefix.first().map_or(exe.as_os_str(), |p| p.as_ref()));
        if !self.prefix.is_empty() {
            cmd.args(&self.prefix[1..]).arg(exe);
        }
        cmd
    }
}

/// `BEAMC_OTP29_BIN`, the `bin` directory of a stock OTP 29 installation, or `None` with a
/// notice printed. In GitHub Actions a missing variable fails the test: there a skipped
/// differential test would show as passed.
pub fn otp29_bin() -> Option<PathBuf> {
    let bin = std::env::var_os("BEAMC_OTP29_BIN").filter(|v| !v.is_empty());
    if bin.is_none() {
        assert!(
            std::env::var_os("GITHUB_ACTIONS").is_none(),
            "BEAMC_OTP29_BIN is not set: this job must install OTP 29.1.2"
        );
        eprintln!("SKIP: set BEAMC_OTP29_BIN to run this OTP 29 differential test");
    }
    bin.map(PathBuf::from)
}
