//! Byte binding of the driver's content-addressed cache entries (Route B P3, `META-V3-BIND`).
//!
//! A stored entry is `body ‖ d` with `d = H(tag, key, body)` (32 bytes). The driver uses the
//! body of stored bytes only through `check_bound`, which returns its length exactly when the
//! trailing 32 bytes are `H(tag, key, body)`; `bind` builds such bytes. `H` is a parameter
//! (`EntryDigest`): the driver instantiates it with SHA-256 over length-prefixed parts, and
//! what this module proves (`proofs/BeamcProofs/Cache/Bind.lean`) holds for every `H`. That a
//! bound entry is the one stored under `key` then rests on `TCB-SHA256` (collision resistance)
//! and `TCB-CACHE-DIR` (only beamc writes the cache directory).
//!
//! Extracted as the `cachebind` slice: no IR types, only bytes.

use alloc::vec::Vec;

/// Length of an entry digest.
pub const DIGEST_LEN: usize = 32;

/// The digest an entry is bound with: `digest(tag, key, bytes, len)` is `H(tag, key,
/// bytes[..len])` (`len <= bytes.len()`).
pub trait EntryDigest {
    fn digest(&self, tag: &[u8], key: &[u8; 32], bytes: &[u8], len: usize) -> [u8; 32];
}

/// Whether `bytes[at..at + 32] == d`.
fn tail_matches(bytes: &[u8], at: usize, d: &[u8; 32]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < DIGEST_LEN {
        if bytes[at + i] != d[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// `Some(n)` exactly when `bytes` is `body ‖ H(tag, key, body)` with `body = bytes[..n]`;
/// otherwise `None` (too short, or the digest does not match: the caller treats the entry as a
/// miss).
pub fn check_bound<H: EntryDigest>(h: &H, tag: &[u8], key: &[u8; 32], bytes: &[u8]) -> Option<usize> {
    if bytes.len() < DIGEST_LEN {
        return None;
    }
    let n = bytes.len() - DIGEST_LEN;
    let d = h.digest(tag, key, bytes, n);
    if tail_matches(bytes, n, &d) {
        Some(n)
    } else {
        None
    }
}

/// Append `H(tag, key, out[..])` to `out` (the entry body): the stored bytes.
pub fn bind<H: EntryDigest>(h: &H, tag: &[u8], key: &[u8; 32], out: &mut Vec<u8>) {
    let n = out.len();
    let d = h.digest(tag, key, out, n);
    let mut i = 0;
    while i < DIGEST_LEN {
        out.push(d[i]);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A toy digest (not collision resistant): enough to test the framing.
    struct Sum;
    impl EntryDigest for Sum {
        fn digest(&self, tag: &[u8], key: &[u8; 32], bytes: &[u8], len: usize) -> [u8; 32] {
            let mut d = *key;
            for (i, b) in tag.iter().chain(bytes[..len].iter()).enumerate() {
                d[i % 32] = d[i % 32].wrapping_mul(31).wrapping_add(*b);
            }
            d
        }
    }

    #[test]
    fn bind_then_check_returns_the_body() {
        let key = [3u8; 32];
        let mut v = alloc::vec![1u8, 2, 3, 4, 5];
        bind(&Sum, b"t", &key, &mut v);
        assert_eq!(v.len(), 5 + DIGEST_LEN);
        assert_eq!(check_bound(&Sum, b"t", &key, &v), Some(5));
        assert_eq!(check_bound(&Sum, b"u", &key, &v), None);
        assert_eq!(check_bound(&Sum, b"t", &[4u8; 32], &v), None);
        for at in 0..v.len() {
            let mut bad = v.clone();
            bad[at] ^= 1;
            assert_eq!(check_bound(&Sum, b"t", &key, &bad), None, "flipped {at}");
        }
        assert_eq!(check_bound(&Sum, b"t", &key, &v[..31]), None);
    }
}
