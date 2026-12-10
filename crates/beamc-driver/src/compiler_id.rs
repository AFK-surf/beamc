//! Content identity of the running compiler (Route B P3, `META-V3-ID`).
//!
//! A cache entry is only valid for the compiler code that produced it: the code is an input
//! of every cached computation. `compiler_digest` is the SHA-256 of the running executable's
//! *bytes* (not its path, size or modification time, which two different builds can share:
//! `cp -p`, archives that keep mtimes, reproducible builds with a fixed `SOURCE_DATE_EPOCH`).
//!
//! It is computed once per process. `prefetch` starts the computation on a background thread
//! so it overlaps the front end; a later `compiler_digest` call blocks until it is done (it
//! never substitutes a weaker identity). When the executable cannot be read the result is
//! `None`, and callers must not use their cache (there is no identity to key it with).

use std::sync::OnceLock;

use crate::cas::Sha256;

static DIGEST: OnceLock<Option<[u8; 32]>> = OnceLock::new();

fn compute() -> Option<[u8; 32]> {
    let path = crate::target::current_executable()?;
    let mut f = std::fs::File::open(path).ok()?;
    let mut h = Sha256::new();
    h.update(b"beamc-compiler-digest-v1");
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = std::io::Read::read(&mut f, &mut buf).ok()?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Some(h.finish())
}

/// SHA-256 of the running compiler executable's contents (`None`: unreadable, so no cache may
/// be used). Blocks until a computation started by `prefetch` finishes.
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
