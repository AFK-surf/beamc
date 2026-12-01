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
