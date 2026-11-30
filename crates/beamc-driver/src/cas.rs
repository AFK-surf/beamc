//! Module-level content-addressed build cache.
//!
//! Keys are SHA-256 digests over a domain-separated, length-prefixed encoding of
//! `(cache schema, compiler version, target, module bytes digest, specialization signature)`;
//! values are object files stored under `<root>/<k[0..2]>/<k[2..]>.o`, written atomically
//! (temp file + rename) so concurrent builds of Cue-scale programs (~6,900 modules) can share
//! one cache directory. Program-level keys combine the sorted module keys.

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use beamc_core::Target;

/// Bump when the object layout, ABI or table formats change.
pub const CACHE_SCHEMA: &str = "beamc-cas-v1";

// ---------------------------------------------------------------------------------------------
// SHA-256 (FIPS 180-4), dependency-free.
// ---------------------------------------------------------------------------------------------

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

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
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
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
            self.h[i] = self.h[i].wrapping_add(v);
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total += data.len() as u64;
        while !data.is_empty() {
            let take = (64 - self.len).min(data.len());
            self.buf[self.len..self.len + take].copy_from_slice(&data[..take]);
            self.len += take;
            data = &data[take..];
            if self.len == 64 {
                let blk = self.buf;
                self.block(&blk);
                self.len = 0;
            }
        }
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CacheKey(pub [u8; 32]);

impl CacheKey {
    pub fn hex(&self) -> String {
        hex(&self.0)
    }
}

fn target_tag(t: Target) -> &'static str {
    match t {
        Target::LinuxX86_64 => "linux-x86_64",
        Target::LinuxAArch64 => "linux-aarch64",
        Target::MacOSAArch64 => "macos-aarch64",
    }
}

fn keyed(parts: &[&[u8]]) -> CacheKey {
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
        target_tag(target).as_bytes(),
        &flat,
        witness_signature,
    ])
}

// ---------------------------------------------------------------------------------------------
// Store.
// ---------------------------------------------------------------------------------------------

pub struct Cas {
    root: PathBuf,
}

impl Cas {
    pub fn open(root: impl AsRef<Path>) -> std::io::Result<Self> {
        fs::create_dir_all(root.as_ref())?;
        Ok(Cas {
            root: root.as_ref().to_path_buf(),
        })
    }

    pub fn path_of(&self, key: &CacheKey) -> PathBuf {
        let h = key.hex();
        self.root.join(&h[..2]).join(format!("{}.o", &h[2..]))
    }

    pub fn get(&self, key: &CacheKey) -> Option<Vec<u8>> {
        fs::read(self.path_of(key)).ok()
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
