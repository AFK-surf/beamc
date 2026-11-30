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
use std::sync::Mutex;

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

// ---------------------------------------------------------------------------------------------
// Pack segments: per-function entries in a handful of files.
// ---------------------------------------------------------------------------------------------

const PACK_MAGIC: &[u8] = b"beamc-pack-v1\0";
/// Compact a namespace into one segment once it has this many.
pub const PACK_MAX_SEGMENTS: usize = 8;

/// One namespace (`irc`, …) of small content-addressed entries, loaded whole at the start of a
/// build and extended by one new segment at its end.
///
/// Segment file `<root>/packs/<ns>-<pid>-<nanos>.pack`: `PACK_MAGIC`, `u32 count`, `count ×
/// {key[32], u32 len, bytes}`, then the SHA-256 of everything before it. Segments are written
/// to a temp file and renamed (never modified), so concurrent builds sharing a cache directory
/// only ever see complete segments; a segment that is truncated, corrupt or deleted (by a
/// concurrent compaction) is skipped, which only costs cache misses.
pub struct Pack {
    dir: PathBuf,
    ns: String,
    data: Vec<Vec<u8>>,
    index: HashMap<CacheKey, (u32, u32, u32)>,
    loaded: Vec<PathBuf>,
    added: Mutex<Vec<(CacheKey, Vec<u8>)>>,
}

/// What `Pack::flush` did.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct PackFlush {
    pub new_entries: usize,
    pub segments_written: usize,
    pub compacted: bool,
}

fn parse_segment(bytes: &[u8]) -> Option<Vec<(CacheKey, u32, u32)>> {
    if bytes.len() < PACK_MAGIC.len() + 4 + 32 || &bytes[..PACK_MAGIC.len()] != PACK_MAGIC {
        return None;
    }
    let body = bytes.len() - 32;
    if Sha256::digest(&bytes[..body]) != bytes[body..] {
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

fn segment_bytes<'a>(entries: impl Iterator<Item = (&'a CacheKey, &'a [u8])>, count: usize) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(PACK_MAGIC);
    out.extend_from_slice(&(count as u32).to_le_bytes());
    for (k, v) in entries {
        out.extend_from_slice(&k.0);
        out.extend_from_slice(&(v.len() as u32).to_le_bytes());
        out.extend_from_slice(v);
    }
    let d = Sha256::digest(&out);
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
            dir,
            ns: ns.to_string(),
            data: Vec::new(),
            index: HashMap::new(),
            loaded: Vec::new(),
            added: Mutex::new(Vec::new()),
        };
        for p in names {
            let Ok(bytes) = fs::read(&p) else { continue };
            let Some(entries) = parse_segment(&bytes) else { continue };
            let seg = pack.data.len() as u32;
            for (k, off, len) in entries {
                pack.index.entry(k).or_insert((seg, off, len));
            }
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
        self.index.get(key).map(|&(s, off, len)| {
            &self.data[s as usize][off as usize..off as usize + len as usize]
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
    pub fn flush(self) -> std::io::Result<PackFlush> {
        let mut added = self.added.into_inner().unwrap();
        // Several workers may add the same key (equal functions): keep the first.
        let mut seen = std::collections::HashSet::new();
        added.retain(|(k, _)| seen.insert(*k));
        let mut r = PackFlush {
            new_entries: added.len(),
            ..Default::default()
        };
        if added.is_empty() {
            return Ok(r);
        }
        fs::create_dir_all(&self.dir)?;
        let compact = self.loaded.len() + 1 >= PACK_MAX_SEGMENTS;
        let bytes = if compact {
            let mut old: Vec<(&CacheKey, &[u8])> = self
                .index
                .iter()
                .map(|(k, &(s, off, len))| {
                    (k, &self.data[s as usize][off as usize..off as usize + len as usize])
                })
                .collect();
            old.sort_by_key(|(k, _)| **k);
            let n = old.len() + added.len();
            segment_bytes(
                old.into_iter()
                    .chain(added.iter().map(|(k, v)| (k, v.as_slice()))),
                n,
            )
        } else {
            segment_bytes(added.iter().map(|(k, v)| (k, v.as_slice())), added.len())
        };
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let name = format!("{}-{nanos:032}-{}.pack", self.ns, std::process::id());
        let tmp = self.dir.join(format!(".tmp-{name}"));
        {
            let mut f = fs::File::create(&tmp)?;
            f.write_all(&bytes)?;
        }
        fs::rename(&tmp, self.dir.join(&name))?;
        r.segments_written = 1;
        if compact {
            // The new segment holds everything loaded; a concurrent build may already have
            // removed some of these (or still be reading them: unlinked files stay readable).
            for p in &self.loaded {
                let _ = fs::remove_file(p);
            }
            r.compacted = true;
        }
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(i: u32) -> CacheKey {
        keyed(&[b"pack-test", &i.to_le_bytes()])
    }

    fn tmp(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("beamc-pack-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        d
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
        assert_eq!(p.segments(), 1, "compacted into one segment");
        assert_eq!(p.len(), 100 + PACK_MAX_SEGMENTS - 1);
        for i in 0..100 {
            assert_eq!(p.get(&key(i)).unwrap(), &vec![i as u8; i as usize][..]);
        }
        assert_eq!(p.get(&key(1003)).unwrap(), &3u32.to_le_bytes()[..]);
        // Other namespaces are separate.
        assert!(Pack::load(&cas, "other").is_empty());
        let _ = fs::remove_dir_all(&dir);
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
        let _ = fs::remove_dir_all(&dir);
    }
}
