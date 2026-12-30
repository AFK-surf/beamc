//! Module-level content-addressed build cache.
//!
//! Whole-program objects are one file each (below). Small per-function entries (IRC
//! witnesses) live in append-only *pack segments* (`Pack`, Track 8B): one file per build that
//! added entries, loaded with one read each, instead of one file (stat + open + write +
//! rename) per function.
//!
//! Keys are SHA-256 digests over a domain-separated, length-prefixed encoding of
//! `(cache schema, compiler version, target, module bytes digest, specialization signature)`;
//! values are object files stored under `<root>/<k[0..2]>/<k[2..]>.o`, written atomically
//! (temp file + rename) so concurrent builds of Cue-scale programs (~6,900 modules) can share
//! one cache directory. Program-level keys combine the sorted module keys.

use std::collections::HashMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

use beamc_core::Target;

/// Bump when the object layout, ABI or table formats change.
pub const CACHE_SCHEMA: &str = "beamc-cas-v2";

// ---------------------------------------------------------------------------------------------
// SHA-256 (FIPS 180-4), dependency-free.
// ---------------------------------------------------------------------------------------------

static K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// One SHA-256 compression (portable).
fn compress(state: &mut [u32; 8], blk: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([blk[4 * i], blk[4 * i + 1], blk[4 * i + 2], blk[4 * i + 3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ (!e & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(K[i])
            .wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    for (i, v) in [a, b, c, d, e, f, g, h].into_iter().enumerate() {
        state[i] = state[i].wrapping_add(v);
    }
}

/// Compress `data` (a multiple of 64 bytes): the x86-64 SHA extensions or the Armv8 SHA2
/// instructions when the CPU has them, the portable rounds otherwise (same result;
/// `sha_ni_matches_portable`, `arm_sha2_matches_portable`).
fn compress_blocks(state: &mut [u32; 8], data: &[u8]) {
    debug_assert!(data.len().is_multiple_of(64));
    #[cfg(target_arch = "x86_64")]
    {
        if sha_ni::available() {
            // SAFETY: the CPU supports the instructions `sha_ni::compress` is compiled for.
            unsafe { sha_ni::compress(state, data) };
            return;
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        if arm_sha2::available() {
            // SAFETY: the CPU supports the instructions `arm_sha2::compress` is compiled for.
            unsafe { arm_sha2::compress(state, data) };
            return;
        }
    }
    for blk in data.as_chunks::<64>().0 {
        compress(state, blk);
    }
}

#[cfg(target_arch = "x86_64")]
mod sha_ni {
    use std::arch::x86_64::*;
    use std::sync::OnceLock;

    pub fn available() -> bool {
        static ON: OnceLock<bool> = OnceLock::new();
        *ON.get_or_init(|| {
            std::env::var_os("BEAMC_NO_SHA_NI").is_none()
                && is_x86_feature_detected!("sha")
                && is_x86_feature_detected!("sse2")
                && is_x86_feature_detected!("ssse3")
                && is_x86_feature_detected!("sse4.1")
        })
    }

    #[inline(always)]
    unsafe fn schedule(v0: __m128i, v1: __m128i, v2: __m128i, v3: __m128i) -> __m128i {
        let t1 = _mm_sha256msg1_epu32(v0, v1);
        let t2 = _mm_alignr_epi8(v3, v2, 4);
        let t3 = _mm_add_epi32(t1, t2);
        _mm_sha256msg2_epu32(t3, v3)
    }

    /// SHA-256 compression of every 64-byte block of `data` with the SHA extensions
    /// (Intel's reference schedule: state as ABEF / CDGH, four rounds per `w` vector).
    ///
    /// # Safety
    /// The CPU must support SHA, SSE2, SSSE3 and SSE4.1 (`available()`); `data.len()` must
    /// be a multiple of 64.
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    pub unsafe fn compress(state: &mut [u32; 8], data: &[u8]) {
        let mask = _mm_set_epi64x(0x0C0D_0E0F_0809_0A0B, 0x0405_0607_0001_0203);
        let sp = state.as_ptr() as *const __m128i;
        let dcba = _mm_loadu_si128(sp);
        let efgh = _mm_loadu_si128(sp.add(1));
        let cdab = _mm_shuffle_epi32(dcba, 0xB1);
        let efgh = _mm_shuffle_epi32(efgh, 0x1B);
        let mut abef = _mm_alignr_epi8(cdab, efgh, 8);
        let mut cdgh = _mm_blend_epi16(efgh, cdab, 0xF0);
        let kp = super::K.as_ptr() as *const __m128i;
        for blk in data.as_chunks::<64>().0 {
            let abef_save = abef;
            let cdgh_save = cdgh;
            let dp = blk.as_ptr() as *const __m128i;
            let mut w = [
                _mm_shuffle_epi8(_mm_loadu_si128(dp), mask),
                _mm_shuffle_epi8(_mm_loadu_si128(dp.add(1)), mask),
                _mm_shuffle_epi8(_mm_loadu_si128(dp.add(2)), mask),
                _mm_shuffle_epi8(_mm_loadu_si128(dp.add(3)), mask),
            ];
            for i in 0..16 {
                let wi = if i < 4 {
                    w[i]
                } else {
                    let n = schedule(w[i % 4], w[(i + 1) % 4], w[(i + 2) % 4], w[(i + 3) % 4]);
                    w[i % 4] = n;
                    n
                };
                let t1 = _mm_add_epi32(wi, _mm_loadu_si128(kp.add(i)));
                cdgh = _mm_sha256rnds2_epu32(cdgh, abef, t1);
                let t2 = _mm_shuffle_epi32(t1, 0x0E);
                abef = _mm_sha256rnds2_epu32(abef, cdgh, t2);
            }
            abef = _mm_add_epi32(abef, abef_save);
            cdgh = _mm_add_epi32(cdgh, cdgh_save);
        }
        let feba = _mm_shuffle_epi32(abef, 0x1B);
        let dchg = _mm_shuffle_epi32(cdgh, 0xB1);
        let dcba = _mm_blend_epi16(feba, dchg, 0xF0);
        let hgef = _mm_alignr_epi8(dchg, feba, 8);
        let out = state.as_mut_ptr() as *mut __m128i;
        _mm_storeu_si128(out, dcba);
        _mm_storeu_si128(out.add(1), hgef);
    }
}

#[cfg(target_arch = "aarch64")]
mod arm_sha2 {
    use std::arch::aarch64::*;
    use std::sync::OnceLock;

    /// The Armv8 SHA2 instructions, unless `BEAMC_NO_SHA_NI` is set (the same switch as the
    /// x86-64 path, to compare against the portable rounds).
    pub fn available() -> bool {
        static ON: OnceLock<bool> = OnceLock::new();
        *ON.get_or_init(|| {
            std::env::var_os("BEAMC_NO_SHA_NI").is_none() && std::arch::is_aarch64_feature_detected!("sha2")
        })
    }

    /// SHA-256 compression of every 64-byte block of `data` with the Armv8 SHA2 instructions
    /// (state as ABCD / EFGH, four rounds per `w` vector: `sha256h` / `sha256h2` for the
    /// rounds, `sha256su0` / `sha256su1` for the message schedule).
    ///
    /// # Safety
    /// The CPU must support SHA2 (`available()`); `data.len()` must be a multiple of 64.
    #[target_feature(enable = "sha2")]
    pub unsafe fn compress(state: &mut [u32; 8], data: &[u8]) {
        let mut abcd = vld1q_u32(state.as_ptr());
        let mut efgh = vld1q_u32(state.as_ptr().add(4));
        let kp = super::K.as_ptr();
        for blk in data.as_chunks::<64>().0 {
            let abcd_save = abcd;
            let efgh_save = efgh;
            let dp = blk.as_ptr();
            // The message words are big-endian.
            let mut w = [
                vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(dp))),
                vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(dp.add(16)))),
                vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(dp.add(32)))),
                vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(dp.add(48)))),
            ];
            for i in 0..16 {
                let wi = if i < 4 {
                    w[i]
                } else {
                    // W[4i..4i+4] from W[4i-16..], W[4i-12..], W[4i-8..], W[4i-4..].
                    let s0 = vsha256su0q_u32(w[i % 4], w[(i + 1) % 4]);
                    let n = vsha256su1q_u32(s0, w[(i + 2) % 4], w[(i + 3) % 4]);
                    w[i % 4] = n;
                    n
                };
                let t = vaddq_u32(wi, vld1q_u32(kp.add(4 * i)));
                let abcd_prev = abcd;
                abcd = vsha256hq_u32(abcd, efgh, t);
                efgh = vsha256h2q_u32(efgh, abcd_prev, t);
            }
            abcd = vaddq_u32(abcd, abcd_save);
            efgh = vaddq_u32(efgh, efgh_save);
        }
        vst1q_u32(state.as_mut_ptr(), abcd);
        vst1q_u32(state.as_mut_ptr().add(4), efgh);
    }
}

#[derive(Clone)]
pub struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    len: usize,
    total: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub fn new() -> Self {
        Sha256 {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            buf: [0; 64],
            len: 0,
            total: 0,
        }
    }

    fn block(&mut self, blk: &[u8; 64]) {
        // Track 11B: buffered blocks (keys are streamed in many small parts) take the SHA
        // extensions too; v1 sent them through the portable rounds (~7% of a warm rebuild).
        compress_blocks(&mut self.h, blk);
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total += data.len() as u64;
        if self.len > 0 {
            let take = (64 - self.len).min(data.len());
            self.buf[self.len..self.len + take].copy_from_slice(&data[..take]);
            self.len += take;
            data = &data[take..];
            if self.len < 64 {
                return;
            }
            let blk = self.buf;
            self.block(&blk);
            self.len = 0;
        }
        // Whole blocks straight from the input (Track 9B: per-function cache keys hash
        // ~100 MB of canonical text per build).
        let whole = data.len() & !63;
        if whole > 0 {
            compress_blocks(&mut self.h, &data[..whole]);
            data = &data[whole..];
        }
        self.buf[..data.len()].copy_from_slice(data);
        self.len = data.len();
    }

    pub fn finish(mut self) -> [u8; 32] {
        let bits = self.total * 8;
        self.update(&[0x80]);
        while self.len != 56 {
            self.update(&[0]);
        }
        let mut blk = self.buf;
        blk[56..].copy_from_slice(&bits.to_be_bytes());
        self.block(&blk);
        let mut out = [0u8; 32];
        for i in 0..8 {
            out[4 * i..4 * i + 4].copy_from_slice(&self.h[i].to_be_bytes());
        }
        out
    }

    pub fn digest(data: &[u8]) -> [u8; 32] {
        let mut s = Sha256::new();
        s.update(data);
        s.finish()
    }
}

pub fn hex(d: &[u8]) -> String {
    d.iter().map(|b| format!("{b:02x}")).collect()
}

// ---------------------------------------------------------------------------------------------
// Keys.
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct CacheKey(pub [u8; 32]);

impl std::hash::Hash for CacheKey {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        // Write the raw 32-byte digest directly without a length prefix so
        // `CacheKeyHasher::write` always receives the first 8 digest bytes.
        state.write(&self.0);
    }
}

impl CacheKey {
    pub fn hex(&self) -> String {
        hex(&self.0)
    }
}

pub(crate) fn target_tag(t: Target) -> &'static str {
    match t {
        Target::LinuxX86_64 => "linux-x86_64",
        Target::LinuxAArch64 => "linux-aarch64",
        Target::MacOSAArch64 => "macos-aarch64",
    }
}

pub(crate) fn keyed(parts: &[&[u8]]) -> CacheKey {
    let mut h = Sha256::new();
    for p in parts {
        h.update(&(p.len() as u64).to_le_bytes());
        h.update(p);
    }
    CacheKey(h.finish())
}

/// Key of one module compiled under a given specialization signature (e.g. the serialized
/// oracle witness slice that affects this module: unboxed specializations, inline plan).
pub fn module_key(target: Target, module_bytes: &[u8], spec_signature: &[u8]) -> CacheKey {
    let digest = Sha256::digest(module_bytes);
    keyed(&[
        CACHE_SCHEMA.as_bytes(),
        env!("CARGO_PKG_VERSION").as_bytes(),
        target_tag(target).as_bytes(),
        &digest,
        spec_signature,
    ])
}

/// Key of a closed-world program: order-independent combination of its module keys.
pub fn program_key(target: Target, module_keys: &[CacheKey], witness_signature: &[u8]) -> CacheKey {
    let mut ks: Vec<CacheKey> = module_keys.to_vec();
    ks.sort();
    let mut flat = Vec::with_capacity(ks.len() * 32);
    for k in &ks {
        flat.extend_from_slice(&k.0);
    }
    keyed(&[
        CACHE_SCHEMA.as_bytes(),
        b"program",
        // Track 9B: whole-program objects are only valid for the compiler build that wrote
        // them (the crate version never changes between commits).
        crate::backend_cache::build_id(),
        target_tag(target).as_bytes(),
        &flat,
        witness_signature,
    ])
}

/// Key of an entry only valid for the compiler build that wrote it (a linked executable,
/// a standalone object), from its `kind` and the parts it depends on.
pub fn build_key(kind: &[u8], parts: &[&[u8]]) -> CacheKey {
    let mut all: Vec<&[u8]> = Vec::with_capacity(parts.len() + 3);
    all.push(CACHE_SCHEMA.as_bytes());
    all.push(kind);
    all.push(crate::backend_cache::build_id());
    all.extend_from_slice(parts);
    keyed(&all)
}

// ---------------------------------------------------------------------------------------------
// Store.
// ---------------------------------------------------------------------------------------------

/// Contents of `<root>/LAYOUT`: the on-disk layout of a cache directory (sharded loose
/// entries, `packs/`, `usage/`). A directory without the file has this layout (it predates
/// the file), and gets the file on open. A build ignores a directory of another layout, and
/// `beamc cache gc` refuses to touch it.
pub const LAYOUT: &[u8] = b"beamc-cache-layout 1\n";
pub const LAYOUT_FILE: &str = "LAYOUT";

/// Write `bytes` to `dir/name` through a temp file (`.tmp-<name>-<pid>`) and a rename.
pub(crate) fn write_atomic(dir: &Path, name: &str, bytes: &[u8]) -> std::io::Result<()> {
    write_atomic_with(dir, name, bytes, false)
}

/// `write_atomic`, with `sync`: the file's contents reach the disk before the rename.
pub(crate) fn write_atomic_with(
    dir: &Path,
    name: &str,
    bytes: &[u8],
    sync: bool,
) -> std::io::Result<()> {
    fs::create_dir_all(dir)?;
    let tmp = dir.join(format!(".tmp-{name}-{}", std::process::id()));
    let res = (|| {
        let mut f = fs::File::create(&tmp)?;
        f.write_all(bytes)?;
        if sync {
            f.sync_all()?;
        }
        fs::rename(&tmp, dir.join(name))
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    res
}

/// Check the `LAYOUT` file of the cache directory `root`; when it is absent, write it
/// (`write`) and accept the directory as the current layout. `Err(Unsupported)`: another
/// layout.
pub(crate) fn check_layout(root: &Path, write: bool) -> std::io::Result<()> {
    match fs::read(root.join(LAYOUT_FILE)) {
        Ok(b) if b == LAYOUT => Ok(()),
        Ok(b) => Err(std::io::Error::new(
            std::io::ErrorKind::Unsupported,
            format!(
                "{}: unknown cache layout {:?} (written by another beamc version)",
                root.display(),
                String::from_utf8_lossy(&b).trim_end()
            ),
        )),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            if write {
                // Best effort: a read-only directory is still usable.
                let _ = write_atomic(root, LAYOUT_FILE, LAYOUT);
            }
            Ok(())
        }
        Err(e) => Err(e),
    }
}

/// Nanoseconds since the Unix epoch.
pub(crate) fn now_nanos() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0)
}

#[derive(Debug, Clone)]
pub struct Cas {
    root: PathBuf,
    /// Loose entries this process read or wrote (`flush_usage` records them).
    used: Arc<Mutex<Vec<CacheKey>>>,
}

impl Cas {
    /// Open (creating it if needed) the cache directory `root`. `Err` of kind `Unsupported`:
    /// the directory has another layout (`LAYOUT`), so it must not be used.
    pub fn open(root: impl AsRef<Path>) -> std::io::Result<Self> {
        fs::create_dir_all(root.as_ref())?;
        check_layout(root.as_ref(), true)?;
        Ok(Cas {
            root: root.as_ref().to_path_buf(),
            used: Arc::default(),
        })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    fn mark_used(&self, key: &CacheKey) {
        self.used.lock().unwrap().push(*key);
    }

    /// Write a usage record of the loose entries this process read or wrote so far
    /// (`usage`), for `beamc cache gc`; nothing when there are none. Reads never write.
    ///
    /// Then, if the directory holds more than `usage::MAX_RECORDS` records (a cache `gc`
    /// never runs on), merges them into one (`usage::compact`), so they stay bounded.
    pub fn flush_usage(&self) -> std::io::Result<()> {
        let mut keys = std::mem::take(&mut *self.used.lock().unwrap());
        keys.sort();
        keys.dedup();
        let res = if keys.is_empty() {
            Ok(())
        } else {
            let time = now_nanos();
            let record = crate::usage::Record {
                time,
                sections: vec![crate::usage::Section::Loose(
                    keys.into_iter().map(|k| (k, time)).collect(),
                )],
            };
            crate::usage::write(&self.root, &record)
        };
        crate::usage::compact(&self.root);
        res
    }

    pub fn path_of(&self, key: &CacheKey) -> PathBuf {
        let h = key.hex();
        self.root.join(&h[..2]).join(format!("{}.o", &h[2..]))
    }

    pub fn get(&self, key: &CacheKey) -> Option<Vec<u8>> {
        let v = fs::read(self.path_of(key)).ok()?;
        self.mark_used(key);
        Some(v)
    }

    pub fn contains(&self, key: &CacheKey) -> bool {
        self.path_of(key).is_file()
    }

    /// Atomically store `bytes` under `key` (idempotent; concurrent writers are safe), and
    /// `fsync` it: for whole-program objects, which are returned verbatim.
    pub fn put(&self, key: &CacheKey, bytes: &[u8]) -> std::io::Result<PathBuf> {
        self.put_with(key, bytes, true)
    }

    /// `put` without `fsync`, for entries whose reader validates them (the IRC witness
    /// codec rejects truncated / foreign bytes and the core re-checks every witness), so a
    /// crash can at worst cost a recomputation. Thousands of per-function `fsync`s made a
    /// cold `--cache-dir` build several times slower than a build without cache (Track 7C).
    pub fn put_unsynced(&self, key: &CacheKey, bytes: &[u8]) -> std::io::Result<PathBuf> {
        self.put_with(key, bytes, false)
    }

    fn put_with(&self, key: &CacheKey, bytes: &[u8], sync: bool) -> std::io::Result<PathBuf> {
        self.mark_used(key);
        let dst = self.path_of(key);
        if dst.is_file() {
            return Ok(dst);
        }
        let dir = dst.parent().expect("sharded path has a parent");
        fs::create_dir_all(dir)?;
        let tmp = dir.join(format!(".tmp-{}-{}", std::process::id(), &key.hex()[..16]));
        {
            let mut f = fs::File::create(&tmp)?;
            f.write_all(bytes)?;
            if sync {
                f.sync_all()?;
            }
        }
        fs::rename(&tmp, &dst)?;
        Ok(dst)
    }

    /// Store `bytes` under `key` with a trailing corruption checksum (`pack_sum`) and no
    /// `fsync` (Track 11B: syncing a ~40 MB whole-program object cost ~0.05–0.1 s per
    /// rebuild). `get_checked` returns only an intact entry, so a torn or lost write after a
    /// crash is a miss, never a wrong object.
    pub fn put_checked(&self, key: &CacheKey, bytes: &[u8]) -> std::io::Result<PathBuf> {
        let mut v = Vec::with_capacity(bytes.len() + CHECKED_MAGIC.len() + PACK_SUM);
        v.extend_from_slice(bytes);
        v.extend_from_slice(CHECKED_MAGIC);
        let sum = pack_sum(&v);
        v.extend_from_slice(&sum);
        self.put_with(key, &v, false)
    }

    /// The entry `put_checked` stored under `key`, if present and intact.
    pub fn get_checked(&self, key: &CacheKey) -> Option<Vec<u8>> {
        // Only an intact entry counts as used (`flush_usage`): a damaged one is collected.
        let mut v = fs::read(self.path_of(key)).ok()?;
        let body = v.len().checked_sub(PACK_SUM)?;
        if pack_sum(&v[..body]) != v[body..] {
            return None;
        }
        let data = body.checked_sub(CHECKED_MAGIC.len())?;
        if &v[data..body] != CHECKED_MAGIC {
            return None;
        }
        v.truncate(data);
        self.mark_used(key);
        Some(v)
    }

    /// Return the cached object for `key`, or build, store and return it.
    pub fn get_or_build<E>(
        &self,
        key: &CacheKey,
        build: impl FnOnce() -> Result<Vec<u8>, E>,
    ) -> Result<(Vec<u8>, bool), E>
    where
        E: From<std::io::Error>,
    {
        if let Some(b) = self.get(key) {
            return Ok((b, true));
        }
        let b = build()?;
        self.put(key, &b)?;
        Ok((b, false))
    }
}

// ---------------------------------------------------------------------------------------------
// Pack segments: per-function entries in a handful of files.
// ---------------------------------------------------------------------------------------------

/// v2 (Track 9B): the segment trailer is a fast 128-bit checksum instead of SHA-256 (packs
/// now hold encoded machine code, ~100 MB at OTP scale; the SHA-256 check alone cost
/// ~0.4 s per build). It only detects torn / corrupted files (segments are written to a
/// temp file and renamed); entries stay addressed by their SHA-256 keys. v1 segments are
/// skipped (cache misses).
const PACK_MAGIC: &[u8] = b"beamc-pack-v2\0";
/// Trailer magic of `Cas::put_checked` entries (before the checksum).
const CHECKED_MAGIC: &[u8] = b"beamc-checked-v1";
pub(crate) const PACK_SUM: usize = 16;

/// Corruption checksum of a pack segment: two multiply-rotate lanes over 8-byte words.
pub(crate) fn pack_sum(data: &[u8]) -> [u8; PACK_SUM] {
    const K1: u64 = 0x9E37_79B9_7F4A_7C15;
    const K2: u64 = 0xC2B2_AE3D_27D4_EB4F;
    let mut a: u64 = 0x243F_6A88_85A3_08D3 ^ data.len() as u64;
    let mut b: u64 = 0x1319_8A2E_0370_7344;
    let (words, rest) = data.as_chunks::<16>();
    for w in words {
        let x = u64::from_le_bytes(w[..8].try_into().unwrap());
        let y = u64::from_le_bytes(w[8..].try_into().unwrap());
        a = (a ^ x).wrapping_mul(K1).rotate_left(29);
        b = (b ^ y).wrapping_mul(K2).rotate_left(31);
    }
    let mut tail = [0u8; 16];
    tail[..rest.len()].copy_from_slice(rest);
    a = (a ^ u64::from_le_bytes(tail[..8].try_into().unwrap())).wrapping_mul(K1);
    b = (b ^ u64::from_le_bytes(tail[8..].try_into().unwrap())).wrapping_mul(K2);
    // Final avalanche, mixing the lanes.
    let mut x = a ^ b.rotate_left(17);
    let mut y = b ^ a.rotate_left(41);
    for _ in 0..2 {
        x = (x ^ (x >> 33)).wrapping_mul(K1);
        y = (y ^ (y >> 29)).wrapping_mul(K2);
        x ^= y;
        y ^= x.rotate_left(23);
    }
    let mut out = [0u8; PACK_SUM];
    out[..8].copy_from_slice(&x.to_le_bytes());
    out[8..].copy_from_slice(&y.to_le_bytes());
    out
}
/// Compact a namespace into one segment once it has this many.
pub const PACK_MAX_SEGMENTS: usize = 8;

/// One namespace (`irc`, …) of small content-addressed entries, loaded whole at the start of a
/// build and extended by one new segment at its end.
///
/// Segment file `<root>/packs/<ns>-<pid>-<nanos>.pack`: `PACK_MAGIC`, `u32 count`, `count ×
/// {key[32], u32 len, bytes}`, then `pack_sum` of everything before it. Segments are written
/// to a temp file and renamed (never modified), so concurrent builds sharing a cache directory
/// only ever see complete segments; a segment that is truncated, corrupt or deleted (by a
/// concurrent compaction) is skipped, which only costs cache misses.
/// Identity hasher for [`CacheKey`]: keys are already 256-bit SHA-256 digests, so reading the
/// first 8 bytes directly avoids per-lookup SipHash overhead across hundreds of thousands of
/// pack entries.
#[derive(Default)]
struct CacheKeyHasher(u64);

impl std::hash::Hasher for CacheKeyHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        if bytes.len() >= 8 {
            self.0 = u64::from_ne_bytes(bytes[..8].try_into().unwrap());
        } else {
            let mut buf = [0u8; 8];
            buf[..bytes.len()].copy_from_slice(bytes);
            self.0 = u64::from_ne_bytes(buf);
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

#[derive(Default, Clone, Copy)]
struct CacheKeyBuildHasher;

impl std::hash::BuildHasher for CacheKeyBuildHasher {
    type Hasher = CacheKeyHasher;
    #[inline]
    fn build_hasher(&self) -> CacheKeyHasher {
        CacheKeyHasher(0)
    }
}

pub struct Pack {
    root: PathBuf,
    dir: PathBuf,
    ns: String,
    data: Vec<Vec<u8>>,
    /// Key -> (segment, offset, length, ordinal of the entry in its segment).
    index: HashMap<CacheKey, (u32, u32, u32, u32), CacheKeyBuildHasher>,
    loaded: Vec<PathBuf>,
    /// Per loaded segment: its entry count and which entries this build read (`get`).
    counts: Vec<u32>,
    used: Vec<Box<[AtomicU64]>>,
    damaged: Vec<PathBuf>,
    added: Mutex<Vec<(CacheKey, Vec<u8>)>>,
}

/// What `Pack::flush` did.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct PackFlush {
    pub new_entries: usize,
    pub segments_written: usize,
    pub compacted: bool,
}

pub(crate) fn parse_segment(bytes: &[u8]) -> Option<Vec<(CacheKey, u32, u32)>> {
    if bytes.len() < PACK_MAGIC.len() + 4 + PACK_SUM || &bytes[..PACK_MAGIC.len()] != PACK_MAGIC {
        return None;
    }
    let body = bytes.len() - PACK_SUM;
    if pack_sum(&bytes[..body]) != bytes[body..] {
        return None;
    }
    let mut at = PACK_MAGIC.len();
    let count = u32::from_le_bytes(bytes[at..at + 4].try_into().ok()?) as usize;
    at += 4;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        if at + 36 > body {
            return None;
        }
        let key = CacheKey(bytes[at..at + 32].try_into().ok()?);
        let len = u32::from_le_bytes(bytes[at + 32..at + 36].try_into().ok()?);
        at += 36;
        if at + len as usize > body {
            return None;
        }
        out.push((key, at as u32, len));
        at += len as usize;
    }
    (at == body).then_some(out)
}

pub(crate) fn segment_bytes<'a>(entries: impl Iterator<Item = (&'a CacheKey, &'a [u8])>, count: usize) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(PACK_MAGIC);
    out.extend_from_slice(&(count as u32).to_le_bytes());
    for (k, v) in entries {
        out.extend_from_slice(&k.0);
        out.extend_from_slice(&(v.len() as u32).to_le_bytes());
        out.extend_from_slice(v);
    }
    let d = pack_sum(&out);
    out.extend_from_slice(&d);
    out
}

impl Pack {
    /// Load every readable segment of namespace `ns` (first occurrence of a key wins).
    pub fn load(cas: &Cas, ns: &str) -> Pack {
        let dir = cas.root.join("packs");
        let prefix = format!("{ns}-");
        let mut names: Vec<PathBuf> = fs::read_dir(&dir)
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.extension().is_some_and(|x| x == "pack")
                    && p.file_name()
                        .is_some_and(|n| n.to_string_lossy().starts_with(&prefix))
            })
            .collect();
        names.sort();
        let mut pack = Pack {
            root: cas.root.clone(),
            dir,
            ns: ns.to_string(),
            data: Vec::new(),
            index: HashMap::with_hasher(CacheKeyBuildHasher),
            loaded: Vec::new(),
            counts: Vec::new(),
            used: Vec::new(),
            damaged: Vec::new(),
            added: Mutex::new(Vec::new()),
        };
        for p in names {
            let Ok(bytes) = fs::read(&p) else { continue };
            let Some(entries) = parse_segment(&bytes) else {
                // Segments are renamed into place complete, so this one is damaged: the next
                // compaction removes it.
                pack.damaged.push(p);
                continue;
            };
            let seg = pack.data.len() as u32;
            pack.index.reserve(entries.len());
            let count = entries.len();
            for (ord, (k, off, len)) in entries.into_iter().enumerate() {
                pack.index.entry(k).or_insert((seg, off, len, ord as u32));
            }
            pack.counts.push(count as u32);
            pack.used.push((0..count.div_ceil(64)).map(|_| AtomicU64::new(0)).collect());
            pack.data.push(bytes);
            pack.loaded.push(p);
        }
        pack
    }

    pub fn len(&self) -> usize {
        self.index.len()
    }

    pub fn is_empty(&self) -> bool {
        self.index.is_empty()
    }

    pub fn segments(&self) -> usize {
        self.loaded.len()
    }

    pub fn get(&self, key: &CacheKey) -> Option<&[u8]> {
        self.index.get(key).map(|&(s, off, len, ord)| {
            let word = &self.used[s as usize][ord as usize / 64];
            let bit = 1u64 << (ord % 64);
            if word.load(Ordering::Relaxed) & bit == 0 {
                word.fetch_or(bit, Ordering::Relaxed);
            }
            &self.data[s as usize][off as usize..off as usize + len as usize]
        })
    }

    fn is_used(&self, seg: u32, ord: u32) -> bool {
        self.used[seg as usize][ord as usize / 64].load(Ordering::Relaxed) & (1u64 << (ord % 64)) != 0
    }

    /// Usage section of loaded segment `seg` (`None`: no entry of it was read).
    fn used_section(&self, seg: usize) -> Option<crate::usage::Section> {
        let words = &self.used[seg];
        if words.iter().all(|w| w.load(Ordering::Relaxed) == 0) {
            return None;
        }
        let n = self.counts[seg];
        let mut bits = vec![0u8; (n as usize).div_ceil(8)];
        for (i, b) in bits.iter_mut().enumerate() {
            *b = (words[i / 8].load(Ordering::Relaxed) >> (8 * (i % 8))) as u8;
        }
        Some(crate::usage::Section::Bits {
            segment: file_name(&self.loaded[seg]),
            count: n,
            bits,
        })
    }

    /// Record a new entry (written by `flush`); thread-safe.
    pub fn put(&self, key: CacheKey, bytes: Vec<u8>) {
        if !self.index.contains_key(&key) {
            self.added.lock().unwrap().push((key, bytes));
        }
    }

    /// Write this build's new entries as one segment (atomically), compacting the namespace
    /// into a single segment when it reaches `PACK_MAX_SEGMENTS`.
    pub fn flush(mut self) -> std::io::Result<PackFlush> {
        let mut added = std::mem::take(self.added.get_mut().unwrap());
        // Several workers may add the same key (equal functions): keep the first.
        let mut seen = std::collections::HashSet::new();
        added.retain(|(k, _)| seen.insert(*k));
        let mut r = PackFlush {
            new_entries: added.len(),
            ..Default::default()
        };
        // The usage record of this build (`beamc cache gc`): the entries it read, and those
        // it added.
        let mut sections = Vec::new();
        if added.is_empty() {
            sections.extend((0..self.loaded.len()).filter_map(|s| self.used_section(s)));
            if !sections.is_empty() {
                let _ = crate::usage::write(&self.root, &crate::usage::Record { time: now_nanos(), sections });
            }
            self.release();
            return Ok(r);
        }
        fs::create_dir_all(&self.dir)?;
        let compact = self.loaded.len() + 1 >= PACK_MAX_SEGMENTS;
        // Track 11B: tiered compaction. When the largest segment outweighs all the others
        // plus this build's entries, only the others are merged (with the new entries) and
        // the large one stays as is, so a warm rebuild never rewrites the whole namespace
        // (~60 MB of machine code at OTP scale) just to append a few entries.
        let added_bytes: usize = added.iter().map(|(_, v)| v.len() + 36).sum();
        let total: usize = self.data.iter().map(|d| d.len()).sum();
        let keep: Option<u32> = if compact {
            let (big, big_len) = self
                .data
                .iter()
                .enumerate()
                .map(|(i, d)| (i as u32, d.len()))
                .max_by_key(|&(i, l)| (l, std::cmp::Reverse(i)))
                .unwrap_or((0, 0));
            (big_len > total - big_len + added_bytes).then_some(big)
        } else {
            None
        };
        // Which entries of the new segment this build used: the added ones, and the carried
        // ones it read.
        let mut new_used: Vec<bool> = Vec::new();
        let bytes = if compact {
            let mut old: Vec<(&CacheKey, &[u8], bool)> = self
                .index
                .iter()
                .filter(|(_, &(s, _, _, _))| Some(s) != keep)
                .map(|(k, &(s, off, len, ord))| {
                    (
                        k,
                        &self.data[s as usize][off as usize..off as usize + len as usize],
                        self.is_used(s, ord),
                    )
                })
                .collect();
            old.sort_by_key(|(k, _, _)| **k);
            let n = old.len() + added.len();
            new_used.extend(old.iter().map(|e| e.2));
            segment_bytes(
                old.into_iter()
                    .map(|(k, v, _)| (k, v))
                    .chain(added.iter().map(|(k, v)| (k, v.as_slice()))),
                n,
            )
        } else {
            segment_bytes(added.iter().map(|(k, v)| (k, v.as_slice())), added.len())
        };
        new_used.resize(new_used.len() + added.len(), true);
        let nanos = now_nanos();
        let name = format!("{}-{nanos:032}-{}.pack", self.ns, std::process::id());
        let tmp = self.dir.join(format!(".tmp-{name}"));
        {
            let mut f = fs::File::create(&tmp)?;
            f.write_all(&bytes)?;
        }
        fs::rename(&tmp, self.dir.join(&name))?;
        r.segments_written = 1;
        if compact {
            // The new segment holds everything loaded except the kept segment; a concurrent
            // build may already have removed some of these (or still be reading them:
            // unlinked files stay readable).
            for (i, p) in self.loaded.iter().enumerate() {
                if Some(i as u32) != keep {
                    let _ = fs::remove_file(p);
                }
            }
            for p in &self.damaged {
                let _ = fs::remove_file(p);
            }
            r.compacted = true;
        }
        for s in 0..self.loaded.len() {
            if !compact || Some(s as u32) == keep {
                sections.extend(self.used_section(s));
            }
        }
        let mut bits = vec![0u8; new_used.len().div_ceil(8)];
        for (i, _) in new_used.iter().enumerate().filter(|(_, u)| **u) {
            bits[i / 8] |= 1 << (i % 8);
        }
        sections.push(crate::usage::Section::Bits {
            segment: name,
            count: new_used.len() as u32,
            bits,
        });
        // A lost record only lets `gc` drop entries this build used (later misses).
        let _ = crate::usage::write(&self.root, &crate::usage::Record { time: now_nanos(), sections });
        self.release();
        Ok(r)
    }

    /// Free the loaded segments off this thread (hundreds of MB at OTP scale).
    fn release(&mut self) {
        crate::drop_in_background((
            std::mem::take(&mut self.data),
            std::mem::take(&mut self.index),
            std::mem::take(&mut self.used),
        ));
    }
}

fn file_name(p: &Path) -> String {
    p.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::ops::Deref;
    use std::sync::atomic::{AtomicU64, Ordering};

    struct TempDir(PathBuf);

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
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn key(i: u32) -> CacheKey {
        keyed(&[b"pack-test", &i.to_le_bytes()])
    }

    fn tmp(name: &str) -> TempDir {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let base = std::env::temp_dir();
        let pid = std::process::id();
        loop {
            let seq = NEXT.fetch_add(1, Ordering::Relaxed);
            let d = base.join(format!("beamc-pack-{name}-{pid}-{seq}"));
            match fs::create_dir(&d) {
                Ok(()) => return TempDir(d),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create temp dir {}: {e}", d.display()),
            }
        }
    }

    #[test]
    fn sha256_known_vectors_and_streaming() {
        assert_eq!(
            hex(&Sha256::digest(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            hex(&Sha256::digest(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            hex(&Sha256::digest(
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
            )),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        // Streaming in odd pieces = one shot; the accelerated and portable rounds agree.
        let data: Vec<u8> = (0..10_000u32).map(|i| (i.wrapping_mul(2654435761) >> 13) as u8).collect();
        let one = Sha256::digest(&data);
        let mut s = Sha256::new();
        for c in data.chunks(37) {
            s.update(c);
        }
        assert_eq!(s.finish(), one);
        let mut a = Sha256::new().h;
        let mut b = a;
        compress_blocks(&mut a, &data[..64 * 150]);
        for blk in data[..64 * 150].as_chunks::<64>().0 {
            compress(&mut b, blk);
        }
        assert_eq!(a, b, "sha_ni_matches_portable");
    }

    /// The Armv8 SHA2 rounds against the portable ones: no block, one block, many blocks, an
    /// unaligned input and a large pseudo-random buffer (state carried across calls).
    #[cfg(target_arch = "aarch64")]
    #[test]
    fn arm_sha2_matches_portable() {
        if !std::arch::is_aarch64_feature_detected!("sha2") {
            eprintln!("arm_sha2_matches_portable: no SHA2 instructions on this CPU, skipped");
            return;
        }
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let data: Vec<u8> = (0..(1 << 20) + 65)
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                (x >> 24) as u8
            })
            .collect();
        let mut hw = Sha256::new().h;
        let mut sw = hw;
        for (from, blocks) in [(0, 0), (0, 1), (0, 2), (1, 1), (3, 7), (64, 150), (65, (1 << 20) / 64)] {
            let part = &data[from..from + 64 * blocks];
            // SAFETY: the CPU has SHA2 (checked above); `part` is whole blocks.
            unsafe { arm_sha2::compress(&mut hw, part) };
            for blk in part.as_chunks::<64>().0 {
                compress(&mut sw, blk);
            }
            assert_eq!(hw, sw, "arm_sha2_matches_portable: {blocks} blocks at offset {from}");
        }
        assert_eq!(
            hex(&Sha256::digest(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }

    #[test]
    fn pack_round_trips_and_compacts() {
        let dir = tmp("rt");
        let cas = Cas::open(&dir).unwrap();
        let p = Pack::load(&cas, "t");
        assert!(p.is_empty());
        for i in 0..100 {
            p.put(key(i), vec![i as u8; i as usize]);
        }
        p.put(key(7), vec![0xFF]); // duplicate key in one build: first wins
        let f = p.flush().unwrap();
        assert_eq!((f.new_entries, f.segments_written, f.compacted), (100, 1, false));
        // Every later build adds one segment until the namespace is compacted.
        for round in 1..PACK_MAX_SEGMENTS as u32 {
            let p = Pack::load(&cas, "t");
            assert_eq!(p.segments(), round as usize);
            assert_eq!(p.get(&key(7)).unwrap(), &[7u8; 7][..]);
            assert_eq!(p.get(&key(0)).unwrap(), &[] as &[u8]);
            p.put(key(1000 + round), round.to_le_bytes().to_vec());
            p.put(key(3), vec![9]); // already present: not rewritten
            let f = p.flush().unwrap();
            assert_eq!(f.new_entries, 1);
            assert_eq!(f.compacted, round as usize + 1 >= PACK_MAX_SEGMENTS);
        }
        let p = Pack::load(&cas, "t");
        assert_eq!(
            p.segments(),
            2,
            "tiered compaction: the large first segment stays, the small ones are merged"
        );
        assert_eq!(p.len(), 100 + PACK_MAX_SEGMENTS - 1);
        for i in 0..100 {
            assert_eq!(p.get(&key(i)).unwrap(), &vec![i as u8; i as usize][..]);
        }
        assert_eq!(p.get(&key(1003)).unwrap(), &3u32.to_le_bytes()[..]);
        // Other namespaces are separate.
        assert!(Pack::load(&cas, "other").is_empty());
    }

    #[test]
    fn pack_compacts_fully_when_no_segment_dominates() {
        let dir = tmp("full");
        let cas = Cas::open(&dir).unwrap();
        // Equal-size segments: the next flush at the limit merges everything into one.
        for round in 0..PACK_MAX_SEGMENTS as u32 {
            let p = Pack::load(&cas, "t");
            p.put(key(round), vec![round as u8; 64]);
            let f = p.flush().unwrap();
            assert_eq!(f.compacted, round as usize + 1 >= PACK_MAX_SEGMENTS);
        }
        let p = Pack::load(&cas, "t");
        assert_eq!(p.segments(), 1);
        for round in 0..PACK_MAX_SEGMENTS as u32 {
            assert_eq!(p.get(&key(round)).unwrap(), &vec![round as u8; 64][..]);
        }
        // A dominant segment is kept as is across later compactions, and every entry stays.
        let p = Pack::load(&cas, "t");
        for i in 100..2100 {
            p.put(key(i), vec![1; 100]);
        }
        p.flush().unwrap();
        for round in 0..2 * PACK_MAX_SEGMENTS as u32 {
            let p = Pack::load(&cas, "t");
            assert!(p.segments() < PACK_MAX_SEGMENTS);
            p.put(key(10_000 + round), vec![2; 8]);
            p.flush().unwrap();
        }
        let p = Pack::load(&cas, "t");
        assert_eq!(p.len(), PACK_MAX_SEGMENTS + 2000 + 2 * PACK_MAX_SEGMENTS);
        assert_eq!(p.get(&key(1999)).unwrap(), &[1u8; 100][..]);
        assert_eq!(p.get(&key(10_003)).unwrap(), &[2u8; 8][..]);
    }

    #[test]
    fn checked_entries_round_trip_and_reject_damage() {
        let dir = tmp("checked");
        let cas = Cas::open(&dir).unwrap();
        let k = key(1);
        assert!(cas.get_checked(&k).is_none());
        let obj: Vec<u8> = (0..5000u32).map(|i| i as u8).collect();
        cas.put_checked(&k, &obj).unwrap();
        assert_eq!(cas.get_checked(&k).unwrap(), obj);
        // Torn write (truncated) and flipped bytes are misses, never a wrong object.
        let path = cas.path_of(&k);
        let full = fs::read(&path).unwrap();
        fs::write(&path, &full[..full.len() - 7]).unwrap();
        assert!(cas.get_checked(&k).is_none());
        let mut bad = full.clone();
        bad[100] ^= 1;
        fs::write(&path, &bad).unwrap();
        assert!(cas.get_checked(&k).is_none());
        fs::write(&path, &obj).unwrap();
        assert!(cas.get_checked(&k).is_none(), "an unchecked file is not an entry");
    }

    #[test]
    fn corrupt_or_truncated_segments_are_skipped() {
        let dir = tmp("bad");
        let cas = Cas::open(&dir).unwrap();
        let p = Pack::load(&cas, "t");
        p.put(key(1), vec![1, 2, 3]);
        p.flush().unwrap();
        let p = Pack::load(&cas, "t");
        p.put(key(2), vec![4, 5, 6]);
        p.flush().unwrap();
        let mut segs: Vec<PathBuf> = fs::read_dir(dir.join("packs"))
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        segs.sort();
        assert_eq!(segs.len(), 2);
        // Flip one payload byte of the first segment, truncate the second.
        let mut b = fs::read(&segs[0]).unwrap();
        let n = PACK_MAGIC.len() + 4 + 36;
        b[n] ^= 1;
        fs::write(&segs[0], &b).unwrap();
        let b = fs::read(&segs[1]).unwrap();
        fs::write(&segs[1], &b[..b.len() - 5]).unwrap();
        let p = Pack::load(&cas, "t");
        assert_eq!(p.segments(), 0);
        assert!(p.get(&key(1)).is_none() && p.get(&key(2)).is_none());
    }

    #[test]
    fn cache_key_hasher_distinct_keys() {
        use std::hash::BuildHasher;

        let bh = CacheKeyBuildHasher;
        let k1 = key(1);
        let k2 = key(2);
        let k3 = CacheKey([0x42; 32]);
        assert_eq!(bh.hash_one(k1), bh.hash_one(key(1)));
        assert_ne!(bh.hash_one(k1), bh.hash_one(k2));
        assert_ne!(bh.hash_one(k1), bh.hash_one(k3));
        assert_eq!(bh.hash_one(k3), u64::from_ne_bytes([0x42; 8]));
    }
}
