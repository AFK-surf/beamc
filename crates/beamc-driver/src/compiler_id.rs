//! Content identity of the running compiler (Route B P3, `META-V3-ID`).
//!
//! A cache entry is only valid for the compiler code that produced it: the code is an input
//! of every cached computation. `compiler_digest` is the SHA-256 of the running executable's
//! *bytes* (not its path, size or modification time, which two different builds can share:
//! `cp -p`, archives that keep mtimes, reproducible builds with a fixed `SOURCE_DATE_EPOCH`).
//!
//! Which bytes: the running image, not whatever the path names by the time we read it.
//! * Linux: `/proc/self/exe`, which opens the inode the process was executed from even if the
//!   path was since renamed over or deleted.
//! * Other Unix with a reliable own path (macOS: `_NSGetExecutablePath` through
//!   `current_exe`): the file at that path, whose (device, inode, size, mtime) are recorded
//!   when the identity is first requested (`prefetch`, at the start of the build), and checked
//!   again on the open handle before and after hashing and on the path after hashing; any
//!   difference gives `None`. Residual (`META-V3-ID`): a replacement of the executable between
//!   `exec` and that first request is not detected.
//! * OpenBSD: the own path comes from `argv[0]`, which the caller chooses: `None`.
//!
//! It is computed once per process. `prefetch` starts the computation on a background thread
//! so it overlaps the front end; a later `compiler_digest` call blocks until it is done (it
//! never substitutes a weaker identity). `None` means no identity: callers must not use their
//! cache.

use std::sync::OnceLock;

use crate::cas::Sha256;

static DIGEST: OnceLock<Option<[u8; 32]>> = OnceLock::new();

fn hash_file(f: &mut std::fs::File) -> Option<[u8; 32]> {
    let mut h = Sha256::new();
    h.update(b"beamc-compiler-digest-v1");
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = std::io::Read::read(f, &mut buf).ok()?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Some(h.finish())
}

#[cfg(target_os = "linux")]
fn compute() -> Option<[u8; 32]> {
    let mut f = std::fs::File::open("/proc/self/exe").ok()?;
    hash_file(&mut f)
}

#[cfg(target_os = "openbsd")]
fn compute() -> Option<[u8; 32]> {
    None
}

#[cfg(all(unix, not(any(target_os = "linux", target_os = "openbsd"))))]
fn compute() -> Option<[u8; 32]> {
    use std::os::unix::fs::MetadataExt;
    let stamp = |m: &std::fs::Metadata| (m.dev(), m.ino(), m.size(), m.mtime(), m.mtime_nsec());
    let path = crate::target::current_executable()?;
    let before = stamp(&std::fs::metadata(&path).ok()?);
    let mut f = std::fs::File::open(&path).ok()?;
    if stamp(&f.metadata().ok()?) != before {
        return None;
    }
    let d = hash_file(&mut f)?;
    let same = stamp(&f.metadata().ok()?) == before
        && std::fs::metadata(&path).ok().map(|m| stamp(&m)) == Some(before);
    same.then_some(d)
}

#[cfg(not(unix))]
fn compute() -> Option<[u8; 32]> {
    None
}

/// SHA-256 of the running compiler executable's contents (`None`: no reliable identity, so no
/// cache may be used). Blocks until a computation started by `prefetch` finishes.
pub fn compiler_digest() -> Option<&'static [u8; 32]> {
    DIGEST.get_or_init(compute).as_ref()
}

/// Start computing `compiler_digest` on a background thread (no-op once started).
pub fn prefetch() {
    static STARTED: OnceLock<()> = OnceLock::new();
    STARTED.get_or_init(|| {
        std::thread::spawn(|| {
            let _ = compiler_digest();
        });
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn digest_is_the_hash_of_the_executable_bytes() {
        let path = crate::target::current_executable().expect("test binary path");
        let bytes = std::fs::read(path).unwrap();
        let mut h = Sha256::new();
        h.update(b"beamc-compiler-digest-v1");
        h.update(&bytes);
        prefetch();
        assert_eq!(compiler_digest(), Some(&h.finish()));
    }
}
