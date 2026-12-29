//! The `crypto` subset that Wasm programs get as runtime BIFs instead of OTP's OpenSSL NIF:
//! `hash/2`, `hash_init/1`, `hash_update/2`, `hash_final/1`, `mac/4` (HMAC), `hash_equals/2`,
//! `exor/2` and `strong_rand_bytes/1` over `sha`, `sha224`, `sha256`, `sha384`, `sha512` and `md5`.
//!
//! Results and exceptions match OTP 29's `crypto` (`hash.c`, `mac.c`). A hash state is an
//! immutable binary, so `hash_update/2` returns a new state and the garbage collector frees
//! abandoned ones. Iodata goes through the preemptible [`IodataWalk`], so a large input is
//! hashed across slices. Only [`crate::bif`]'s Wasm table registers these BIFs: native
//! programs keep OTP's NIF.

use crate::bif::{charge, set_trap, take_trap, BifResult, Exc};
use crate::bif_apps::{IodataWalk, IODATA_BYTES_PER_RED};
use crate::heap;
use crate::process::{holds_nothing, vec_bytes, Process, Suspended};
use crate::term::Eterm;
use beamc_core::md5::Context as Md5;
use sha2::digest::consts::{U128, U64};
use sha2::digest::generic_array::GenericArray;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
enum Alg {
    Sha = 1,
    Sha224 = 2,
    Sha256 = 3,
    Sha384 = 4,
    Sha512 = 5,
    Md5 = 6,
}

const ALGS: [(&str, Alg); 6] = [
    ("sha", Alg::Sha),
    ("sha224", Alg::Sha224),
    ("sha256", Alg::Sha256),
    ("sha384", Alg::Sha384),
    ("sha512", Alg::Sha512),
    ("md5", Alg::Md5),
];

/// The other digests OTP 29 knows (`digest.c`): they raise `notsup`, not `badarg`.
const OTHER_DIGESTS: [&str; 13] = [
    "md4",
    "ripemd160",
    "sha512_224",
    "sha512_256",
    "sha3_224",
    "sha3_256",
    "sha3_384",
    "sha3_512",
    "shake128",
    "shake256",
    "sm3",
    "blake2b",
    "blake2s",
];

/// OTP's `crypto` hashes up to this many bytes in one NIF call (`?MAX_BYTES_TO_NIF`):
/// larger `hash/2` inputs go through `hash_init/1`, which reports a bad type differently.
const MAX_BYTES_TO_NIF: u64 = 20_000;

pub(crate) fn atom_is(t: Eterm, name: &str) -> bool {
    t.is_atom() && crate::atom::lookup(name) == Some(t.atom_id())
}

/// Why a digest type is not hashed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BadType {
    /// Not a digest OTP knows (`badarg`).
    Unknown,
    /// A digest outside this subset (`notsup`).
    Unsupported,
}

fn alg(t: Eterm) -> Result<Alg, BadType> {
    if let Some(&(_, alg)) = ALGS.iter().find(|(name, _)| atom_is(t, name)) {
        Ok(alg)
    } else if OTHER_DIGESTS.iter().any(|name| atom_is(t, name)) {
        Err(BadType::Unsupported)
    } else {
        Err(BadType::Unknown)
    }
}

impl Alg {
    fn from_code(code: u8) -> Option<Alg> {
        ALGS.iter()
            .map(|&(_, alg)| alg)
            .find(|&alg| alg as u8 == code)
    }

    fn block_len(self) -> usize {
        match self {
            Alg::Sha384 | Alg::Sha512 => 128,
            _ => 64,
        }
    }

    fn digest_len(self) -> usize {
        match self {
            Alg::Md5 => 16,
            Alg::Sha => 20,
            Alg::Sha224 => 28,
            Alg::Sha256 => 32,
            Alg::Sha384 => 48,
            Alg::Sha512 => 64,
        }
    }
}

// ------------------------------------------------------------------------------------------
// Digests
// ------------------------------------------------------------------------------------------

const SHA1_INIT: [u32; 5] = [
    0x6745_2301,
    0xefcd_ab89,
    0x98ba_dcfe,
    0x1032_5476,
    0xc3d2_e1f0,
];
const SHA224_INIT: [u32; 8] = [
    0xc105_9ed8,
    0x367c_d507,
    0x3070_dd17,
    0xf70e_5939,
    0xffc0_0b31,
    0x6858_1511,
    0x64f9_8fa7,
    0xbefa_4fa4,
];
const SHA256_INIT: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];
const SHA384_INIT: [u64; 8] = [
    0xcbbb_9d5d_c105_9ed8,
    0x629a_292a_367c_d507,
    0x9159_015a_3070_dd17,
    0x152f_ecd8_f70e_5939,
    0x6733_2667_ffc0_0b31,
    0x8eb4_4a87_6858_1511,
    0xdb0c_2e0d_64f9_8fa7,
    0x47b5_481d_befa_4fa4,
];
const SHA512_INIT: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];

/// RFC 3174 SHA-1 compression of one 64-byte block.
fn sha1_compress(state: &mut [u32; 5], block: &[u8; 64]) {
    let mut w = [0u32; 80];
    for (word, bytes) in w.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_be_bytes(*bytes);
    }
    for t in 16..80 {
        w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
    }
    let [mut a, mut b, mut c, mut d, mut e] = *state;
    for (t, &word) in w.iter().enumerate() {
        let (f, k) = match t {
            0..=19 => ((b & c) | (!b & d), 0x5a82_7999),
            20..=39 => (b ^ c ^ d, 0x6ed9_eba1),
            40..=59 => ((b & c) | (b & d) | (c & d), 0x8f1b_bcdc),
            _ => (b ^ c ^ d, 0xca62_c1d6),
        };
        let temp = a
            .rotate_left(5)
            .wrapping_add(f)
            .wrapping_add(e)
            .wrapping_add(k)
            .wrapping_add(word);
        e = d;
        d = c;
        c = b.rotate_left(30);
        b = a;
        a = temp;
    }
    for (word, v) in state.iter_mut().zip([a, b, c, d, e]) {
        *word = word.wrapping_add(v);
    }
}

#[derive(Clone, Copy)]
enum Words {
    Sha1([u32; 5]),
    Sha256([u32; 8]),
    Sha512([u64; 8]),
}

/// SHA-1 or SHA-2 state: chaining words, the byte count and the partial block.
#[derive(Clone, Copy)]
struct Sha {
    alg: Alg,
    words: Words,
    len: u64,
    buf: [u8; 128],
}

impl Sha {
    fn new(alg: Alg) -> Sha {
        let words = match alg {
            Alg::Sha => Words::Sha1(SHA1_INIT),
            Alg::Sha224 => Words::Sha256(SHA224_INIT),
            Alg::Sha256 => Words::Sha256(SHA256_INIT),
            Alg::Sha384 => Words::Sha512(SHA384_INIT),
            Alg::Sha512 => Words::Sha512(SHA512_INIT),
            Alg::Md5 => unreachable!("MD5 is not a SHA state"),
        };
        Sha {
            alg,
            words,
            len: 0,
            buf: [0; 128],
        }
    }

    fn buffered(&self) -> usize {
        (self.len % self.alg.block_len() as u64) as usize
    }

    fn compress(&mut self, block: &[u8]) {
        match &mut self.words {
            Words::Sha1(state) => sha1_compress(state, block.try_into().unwrap()),
            Words::Sha256(state) => sha2::compress256(
                state,
                core::slice::from_ref(GenericArray::<u8, U64>::from_slice(block)),
            ),
            Words::Sha512(state) => sha2::compress512(
                state,
                core::slice::from_ref(GenericArray::<u8, U128>::from_slice(block)),
            ),
        }
    }

    fn update(&mut self, mut data: &[u8]) {
        let block = self.alg.block_len();
        let mut buffered = self.buffered();
        self.len = self.len.wrapping_add(data.len() as u64);
        if buffered != 0 {
            let copied = (block - buffered).min(data.len());
            self.buf[buffered..buffered + copied].copy_from_slice(&data[..copied]);
            buffered += copied;
            data = &data[copied..];
            if buffered < block {
                return;
            }
            let full = self.buf;
            self.compress(&full[..block]);
        }
        let mut blocks = data.chunks_exact(block);
        for chunk in &mut blocks {
            self.compress(chunk);
        }
        let tail = blocks.remainder();
        self.buf[..tail.len()].copy_from_slice(tail);
    }

    fn finish(mut self, out: &mut [u8; 64]) {
        let block = self.alg.block_len();
        let buffered = self.buffered();
        let bits = u128::from(self.len) * 8;
        // 0x80, zeros, then the bit length: 8 bytes (SHA-1, SHA-256) or 16 (SHA-512).
        let length_len = block / 8;
        let mut pad = [0u8; 256];
        pad[..buffered].copy_from_slice(&self.buf[..buffered]);
        pad[buffered] = 0x80;
        let end = if buffered + 1 + length_len <= block {
            block
        } else {
            2 * block
        };
        pad[end - length_len..end].copy_from_slice(&bits.to_be_bytes()[16 - length_len..]);
        for chunk in pad[..end].chunks_exact(block) {
            self.compress(chunk);
        }
        match self.words {
            Words::Sha1(words) => write_be32(out, &words),
            Words::Sha256(words) => write_be32(out, &words),
            Words::Sha512(words) => {
                for (bytes, word) in out.as_chunks_mut::<8>().0.iter_mut().zip(words) {
                    *bytes = word.to_be_bytes();
                }
            }
        }
    }
}

fn write_be32(out: &mut [u8; 64], words: &[u32]) {
    for (bytes, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        *bytes = word.to_be_bytes();
    }
}

/// An incremental digest of one of the six algorithms.
enum Hasher {
    Md5(Md5),
    Sha(Box<Sha>),
}

/// First byte of an encoded hash state.
const STATE_TAG: u8 = 0xc7;

/// The longest encoded state: SHA-384/512's 8 words and 127 buffered bytes.
const MAX_STATE_BYTES: usize = 2 + 8 + 64 + 1 + 127;

impl Hasher {
    fn new(alg: Alg) -> Hasher {
        match alg {
            Alg::Md5 => Hasher::Md5(Md5::new()),
            _ => Hasher::Sha(Box::new(Sha::new(alg))),
        }
    }

    fn alg(&self) -> Alg {
        match self {
            Hasher::Md5(_) => Alg::Md5,
            Hasher::Sha(sha) => sha.alg,
        }
    }

    fn update(&mut self, data: &[u8]) {
        match self {
            Hasher::Md5(ctx) => ctx.update(data),
            Hasher::Sha(sha) => sha.update(data),
        }
    }

    /// The digest, `alg.digest_len()` bytes.
    fn finish(self) -> Vec<u8> {
        let len = self.alg().digest_len();
        match self {
            Hasher::Md5(ctx) => ctx.finish().to_vec(),
            Hasher::Sha(sha) => {
                let mut out = [0; 64];
                sha.finish(&mut out);
                out[..len].to_vec()
            }
        }
    }

    /// `<<Tag:8, Alg:8, Md5Context:96/binary>>` for MD5 (`dist::md5`'s own encoding), else
    /// `<<Tag:8, Alg:8, Len:64, Words/binary, BufLen:8, Buffered:BufLen/binary>>`, the words
    /// big-endian.
    fn encode(&self) -> Vec<u8> {
        let mut out = vec![STATE_TAG, self.alg() as u8];
        match self {
            Hasher::Md5(ctx) => out.extend_from_slice(&ctx.encode()),
            Hasher::Sha(sha) => {
                out.extend_from_slice(&sha.len.to_be_bytes());
                match &sha.words {
                    Words::Sha1(words) => words
                        .iter()
                        .for_each(|w| out.extend_from_slice(&w.to_be_bytes())),
                    Words::Sha256(words) => words
                        .iter()
                        .for_each(|w| out.extend_from_slice(&w.to_be_bytes())),
                    Words::Sha512(words) => words
                        .iter()
                        .for_each(|w| out.extend_from_slice(&w.to_be_bytes())),
                }
                let buffered = sha.buffered();
                out.push(buffered as u8);
                out.extend_from_slice(&sha.buf[..buffered]);
            }
        }
        out
    }

    /// The state [`Hasher::encode`] wrote, or `None` for any other bytes.
    fn decode(bytes: &[u8]) -> Option<Hasher> {
        let [STATE_TAG, code, rest @ ..] = bytes else {
            return None;
        };
        let alg = Alg::from_code(*code)?;
        if alg == Alg::Md5 {
            let ctx = Md5::decode(rest)?;
            // `dist::md5` compresses whole blocks only, and may keep a full one buffered
            // (`decode` bounds that at 64 bytes).
            let processed = u64::from_le_bytes(ctx.encode()[16..24].try_into().ok()?);
            if !processed.is_multiple_of(64) {
                return None;
            }
            return Some(Hasher::Md5(ctx));
        }
        let mut sha = Sha::new(alg);
        let (len, rest) = rest.split_first_chunk::<8>()?;
        sha.len = u64::from_be_bytes(*len);
        let rest = match &mut sha.words {
            Words::Sha1(words) => read_words(words, rest)?,
            Words::Sha256(words) => read_words(words, rest)?,
            Words::Sha512(words) => read_words(words, rest)?,
        };
        let (&buffered, rest) = rest.split_first()?;
        if usize::from(buffered) != sha.buffered() || rest.len() != usize::from(buffered) {
            return None;
        }
        sha.buf[..rest.len()].copy_from_slice(rest);
        Some(Hasher::Sha(Box::new(sha)))
    }
}

trait Word: Sized + Copy {
    const BYTES: usize;
    fn from_be(bytes: &[u8]) -> Self;
}

impl Word for u32 {
    const BYTES: usize = 4;
    fn from_be(bytes: &[u8]) -> Self {
        u32::from_be_bytes(bytes.try_into().unwrap())
    }
}

impl Word for u64 {
    const BYTES: usize = 8;
    fn from_be(bytes: &[u8]) -> Self {
        u64::from_be_bytes(bytes.try_into().unwrap())
    }
}

fn read_words<'a, W: Word>(words: &mut [W], bytes: &'a [u8]) -> Option<&'a [u8]> {
    let size = words.len() * W::BYTES;
    if bytes.len() < size {
        return None;
    }
    for (word, chunk) in words.iter_mut().zip(bytes[..size].chunks_exact(W::BYTES)) {
        *word = W::from_be(chunk);
    }
    Some(&bytes[size..])
}

// ------------------------------------------------------------------------------------------
// Exceptions
// ------------------------------------------------------------------------------------------

/// OTP's `{Id, {CFile, CLine}, Message}` error from a crypto NIF (`EXCP_BADARG_N`,
/// `EXCP_NOTSUP_N`), with OTP 29.1.2's file and line.
pub(crate) fn nif_error(p: &mut Process, id: &str, file: &str, line: i64, message: &str) -> Exc {
    let id = Eterm::from_atom(crate::atom::intern(id));
    let file = heap::make_charlist(p, file);
    let location = heap::make_tuple(p, &[file, Eterm::small(line)]);
    let message = heap::make_charlist(p, message);
    Exc::error(heap::make_tuple(p, &[id, location, message]))
}

/// A bad `hash/2` or `hash_init/1` type: `hash_nif` for `hash/2` within one NIF call,
/// `hash_init_nif` otherwise.
fn bad_hash_type(p: &mut Process, bad: BadType, init: bool) -> Exc {
    match (bad, init) {
        (BadType::Unknown, false) => nif_error(p, "badarg", "hash.c", 111, "Bad digest type"),
        (BadType::Unsupported, false) => nif_error(
            p,
            "notsup",
            "hash.c",
            115,
            "Digest type not supported in this cryptolib",
        ),
        (BadType::Unknown, true) => nif_error(p, "badarg", "hash.c", 175, "Bad digest type"),
        (BadType::Unsupported, true) => {
            nif_error(p, "notsup", "hash.c", 180, "Unsupported digest type")
        }
    }
}

fn hash_state(t: Eterm) -> Option<Hasher> {
    // Anything longer than a state is rejected before it is copied.
    if !t.is_binary() || crate::binary::byte_size(t) > MAX_STATE_BYTES as u64 {
        return None;
    }
    let bytes = crate::binary::to_bytes(t);
    Hasher::decode(&bytes)
}

// ------------------------------------------------------------------------------------------
// hash/2, hash_init/1, hash_update/2, hash_final/1
// ------------------------------------------------------------------------------------------

/// Trapped `hash/2` / `hash_update/2`. OTP converts the data to a binary before it looks
/// at the type or state, so bad data wins over both: a job with no hasher still walks
/// its data before it raises.
struct DigestJob {
    walk: IodataWalk,
    hasher: Result<Hasher, BadType>,
    size: u64,
}

impl Suspended for DigestJob {
    fn held(&self) -> usize {
        self.walk.held() + size_of::<Sha>()
    }
}

impl DigestJob {
    /// `Ok(true)` once the data is consumed.
    fn run(&mut self, p: &mut Process) -> Result<bool, Exc> {
        let DigestJob { walk, hasher, size } = self;
        walk.run(p, &mut |bytes| {
            *size += bytes.len() as u64;
            if let Ok(hasher) = hasher {
                hasher.update(bytes);
            }
        })
    }
}

fn digest_job(p: &mut Process, start: impl FnOnce() -> DigestJob) -> Result<DigestJob, Exc> {
    use crate::bif::BIF_CRYPTO_DIGEST;
    let mut job = take_trap::<DigestJob>(p, BIF_CRYPTO_DIGEST).map_or_else(start, |job| *job);
    if job.run(p)? {
        Ok(job)
    } else {
        Err(set_trap(p, BIF_CRYPTO_DIGEST, job))
    }
}

/// `crypto:hash/2`.
pub fn hash(p: &mut Process, x: &[Eterm]) -> BifResult {
    let job = digest_job(p, || DigestJob {
        walk: IodataWalk::new(x[1]),
        hasher: alg(x[0]).map(Hasher::new),
        size: 0,
    })?;
    match job.hasher {
        Ok(hasher) => Ok(heap::make_binary(p, &hasher.finish())),
        Err(bad) => Err(bad_hash_type(p, bad, job.size > MAX_BYTES_TO_NIF)),
    }
}

/// `crypto:hash_init/1`.
pub fn hash_init(p: &mut Process, x: &[Eterm]) -> BifResult {
    match alg(x[0]) {
        Ok(alg) => Ok(heap::make_binary(p, &Hasher::new(alg).encode())),
        Err(bad) => Err(bad_hash_type(p, bad, true)),
    }
}

/// `crypto:hash_update/2`: a new state binary; `State` itself is unchanged.
pub fn hash_update(p: &mut Process, x: &[Eterm]) -> BifResult {
    let job = digest_job(p, || DigestJob {
        walk: IodataWalk::new(x[1]),
        hasher: hash_state(x[0]).ok_or(BadType::Unknown),
        size: 0,
    })?;
    match job.hasher {
        Ok(hasher) => Ok(heap::make_binary(p, &hasher.encode())),
        Err(_) => Err(nif_error(p, "badarg", "hash.c", 219, "Bad state")),
    }
}

/// `crypto:hash_final/1`.
pub fn hash_final(p: &mut Process, x: &[Eterm]) -> BifResult {
    match hash_state(x[0]) {
        Some(hasher) => Ok(heap::make_binary(p, &hasher.finish())),
        None => Err(nif_error(p, "badarg", "hash.c", 253, "Bad state")),
    }
}

// ------------------------------------------------------------------------------------------
// mac/4
// ------------------------------------------------------------------------------------------

/// Why `mac/4` computes nothing, in the order OTP's `mac_one_time` checks.
#[derive(Clone, Copy)]
enum BadMac {
    UnknownType,
    BadKeyLength,
    UnsupportedType,
    UnknownDigest,
    UnsupportedDigest,
}

fn mac_alg(kind: Eterm, sub: Eterm, key_len: Option<usize>) -> Result<Alg, BadMac> {
    if atom_is(kind, "hmac") {
        return alg(sub).map_err(|bad| match bad {
            BadType::Unknown => BadMac::UnknownDigest,
            BadType::Unsupported => BadMac::UnsupportedDigest,
        });
    }
    if atom_is(kind, "poly1305") {
        // OTP's table pins poly1305's key length; only `cmac` and `hmac` take any key.
        return Err(match key_len {
            Some(32) => BadMac::UnsupportedType,
            _ => BadMac::BadKeyLength,
        });
    }
    if atom_is(kind, "cmac") {
        return Err(BadMac::UnsupportedType);
    }
    Err(BadMac::UnknownType)
}

fn bad_mac(p: &mut Process, bad: BadMac) -> Exc {
    match bad {
        BadMac::UnknownType => nif_error(p, "badarg", "mac.c", 251, "Unknown mac algorithm"),
        BadMac::BadKeyLength => nif_error(p, "badarg", "mac.c", 253, "Bad key length"),
        BadMac::UnsupportedType => {
            nif_error(p, "notsup", "mac.c", 391, "Unsupported mac algorithm")
        }
        BadMac::UnknownDigest => {
            nif_error(p, "badarg", "mac.c", 281, "Bad digest algorithm for HMAC")
        }
        BadMac::UnsupportedDigest => {
            nif_error(p, "notsup", "mac.c", 297, "Unsupported digest algorithm")
        }
    }
}

/// An HMAC key as it streams in: kept while it fits a block, hashed once it does not
/// (RFC 2104).
enum Key {
    Short(Vec<u8>),
    Long(Hasher),
}

enum MacPhase {
    /// `iolist_to_binary(Key)`: what to hash it with, if the type allows hashing.
    Key {
        alg: Option<Alg>,
        key: Key,
        len: usize,
    },
    /// The text, fed to the inner hash; `K0` is the padded key, kept for the outer hash.
    Text {
        inner: Result<(Hasher, Vec<u8>), BadMac>,
    },
}

struct MacJob {
    walk: IodataWalk,
    phase: MacPhase,
}

impl Suspended for MacJob {
    fn held(&self) -> usize {
        // What is kept of the key is at most a block.
        self.walk.held() + 2 * size_of::<Sha>()
    }
}

impl MacJob {
    fn run(&mut self, p: &mut Process, x: &[Eterm]) -> Result<bool, Exc> {
        loop {
            match &mut self.phase {
                MacPhase::Key { alg, key, len } => {
                    let done = self.walk.run(p, &mut |bytes| {
                        *len += bytes.len();
                        let Some(alg) = *alg else { return };
                        match key {
                            Key::Short(short) => {
                                short.extend_from_slice(bytes);
                                if short.len() > alg.block_len() {
                                    let mut hasher = Hasher::new(alg);
                                    hasher.update(short);
                                    *key = Key::Long(hasher);
                                }
                            }
                            Key::Long(hasher) => hasher.update(bytes),
                        }
                    })?;
                    if !done {
                        return Ok(false);
                    }
                    let inner = mac_alg(x[0], x[1], Some(*len)).map(|alg| {
                        let mut k0 = match core::mem::replace(key, Key::Short(Vec::new())) {
                            Key::Short(short) => short,
                            Key::Long(hasher) => hasher.finish(),
                        };
                        k0.resize(alg.block_len(), 0);
                        let mut inner = Hasher::new(alg);
                        let ipad: Vec<u8> = k0.iter().map(|b| b ^ 0x36).collect();
                        inner.update(&ipad);
                        (inner, k0)
                    });
                    self.walk = IodataWalk::new(x[3]);
                    self.phase = MacPhase::Text { inner };
                }
                MacPhase::Text { inner } => {
                    return self
                        .walk
                        .run(p, &mut |bytes| {
                            if let Ok((hasher, _)) = inner {
                                hasher.update(bytes);
                            }
                        })
                        .map_err(|_| nif_error(p, "badarg", "mac.c", 193, "Bad text"));
                }
            }
        }
    }
}

/// `crypto:mac/4`: `hmac` over the six digests. OTP converts the key with
/// `iolist_to_binary/1` (a plain `badarg`), then checks the text (`Bad text`), then the
/// type and subtype.
pub fn mac(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::BIF_CRYPTO_MAC;
    let mut job = take_trap::<MacJob>(p, BIF_CRYPTO_MAC).map_or_else(
        || MacJob {
            walk: IodataWalk::new(x[2]),
            phase: MacPhase::Key {
                alg: mac_alg(x[0], x[1], None).ok(),
                key: Key::Short(Vec::new()),
                len: 0,
            },
        },
        |job| *job,
    );
    if !job.run(p, x)? {
        return Err(set_trap(p, BIF_CRYPTO_MAC, job));
    }
    let MacPhase::Text { inner } = job.phase else {
        unreachable!("a finished mac job hashed its text")
    };
    let (inner, k0) = inner.map_err(|bad| bad_mac(p, bad))?;
    let alg = inner.alg();
    let inner = inner.finish();
    let mut outer = Hasher::new(alg);
    let opad: Vec<u8> = k0.iter().map(|b| b ^ 0x5c).collect();
    outer.update(&opad);
    outer.update(&inner);
    Ok(heap::make_binary(p, &outer.finish()))
}

// ------------------------------------------------------------------------------------------
// hash_equals/2
// ------------------------------------------------------------------------------------------

struct EqualsJob {
    offset: usize,
    diff: u8,
}

holds_nothing!(EqualsJob);

/// `crypto:hash_equals/2`: two binaries of the same size (else `badarg`), compared in
/// time that depends only on their size.
pub fn hash_equals(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::BIF_CRYPTO_EQUALS;
    use crate::binary;
    let [a, b] = [x[0], x[1]];
    if !a.is_binary() || !b.is_binary() || binary::byte_size(a) != binary::byte_size(b) {
        return Err(Exc::badarg());
    }
    let size = binary::byte_size(a) as usize;
    let mut job = take_trap::<EqualsJob>(p, BIF_CRYPTO_EQUALS)
        .map_or(EqualsJob { offset: 0, diff: 0 }, |job| *job);
    let (mut left, mut right) = ([0; IODATA_BYTES_PER_RED], [0; IODATA_BYTES_PER_RED]);
    while job.offset < size {
        let end = (job.offset + IODATA_BYTES_PER_RED).min(size);
        let chunk = |t: Eterm, buf: &mut [u8; IODATA_BYTES_PER_RED]| {
            let (start, len) = (job.offset, end - job.offset);
            if let Some(bytes) = binary::as_bytes(t) {
                buf[..len].copy_from_slice(&bytes[start..end]);
            } else {
                binary::read_bytes_range_into(t, start, &mut buf[..len]);
            }
        };
        chunk(a, &mut left);
        chunk(b, &mut right);
        job.diff |= left[..end - job.offset]
            .iter()
            .zip(&right[..end - job.offset])
            .fold(0, |diff, (l, r)| diff | (l ^ r));
        job.offset = end;
        charge(p, 1);
        if p.ctx.reds_left <= 0 && job.offset < size {
            return Err(set_trap(p, BIF_CRYPTO_EQUALS, job));
        }
    }
    Ok(if job.diff == 0 {
        Eterm::TRUE
    } else {
        Eterm::FALSE
    })
}

// ------------------------------------------------------------------------------------------
// exor/2
// ------------------------------------------------------------------------------------------

/// `exor/2` while it reads its operands, one after the other.
struct ExorJob {
    walk: IodataWalk,
    bytes: Vec<u8>,
    /// How many bytes of the second operand were read, once the first was.
    second: Option<usize>,
}

impl Suspended for ExorJob {
    fn held(&self) -> usize {
        self.walk.held() + vec_bytes(&self.bytes)
    }
}

/// `crypto:exor/2`: `badarg` for operands of different sizes, as OTP's NIF.
pub fn exor(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::BIF_CRYPTO_EXOR;
    let mut job = match take_trap::<ExorJob>(p, BIF_CRYPTO_EXOR) {
        Some(job) => *job,
        None => ExorJob { walk: IodataWalk::new(x[0]), bytes: Vec::new(), second: None },
    };
    loop {
        let ExorJob { walk, bytes, second } = &mut job;
        let done = walk.run(p, &mut |chunk| match second {
            None => bytes.extend_from_slice(chunk),
            Some(at) => {
                let rest = bytes.get_mut(*at..).unwrap_or_default();
                rest.iter_mut().zip(chunk).for_each(|(a, b)| *a ^= b);
                *at += chunk.len();
            }
        })?;
        if !done {
            return Err(set_trap(p, BIF_CRYPTO_EXOR, job));
        }
        match job.second {
            None => {
                job.walk = IodataWalk::new(x[1]);
                job.second = Some(0);
            }
            Some(size) if size == job.bytes.len() => {
                return Ok(heap::make_binary_from_vec(p, job.bytes));
            }
            Some(_) => return Err(Exc::badarg()),
        }
    }
}

// ------------------------------------------------------------------------------------------
// strong_rand_bytes/1
// ------------------------------------------------------------------------------------------

#[cfg(target_arch = "wasm32")]
struct RandJob {
    bytes: Vec<u8>,
    len: usize,
}

#[cfg(target_arch = "wasm32")]
impl Suspended for RandJob {
    fn held(&self) -> usize {
        self.bytes.capacity()
    }
}

/// `crypto:strong_rand_bytes/1` from the host's CSPRNG (`random_bytes` on the reactor,
/// `random_get` on WASI), one 64 KiB host call at a time, trapping when the slice's
/// reductions run out. `N` must fit OTP's `unsigned int` (else `badarg`); a host failure
/// raises `error:low_entropy`, as OTP does when its source fails.
#[cfg(target_arch = "wasm32")]
pub fn strong_rand_bytes(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::BIF_CRYPTO_RAND;
    use crate::sys::random::{fill, CHUNK};
    let mut job = match take_trap::<RandJob>(p, BIF_CRYPTO_RAND) {
        Some(job) => *job,
        None => {
            let len = x[0]
                .as_small()
                .and_then(|n| u32::try_from(n).ok())
                .ok_or_else(Exc::badarg)? as usize;
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(len)
                .map_err(|_| Exc::system_limit())?;
            RandJob { bytes, len }
        }
    };
    while job.bytes.len() < job.len {
        let start = job.bytes.len();
        let end = (start + CHUNK).min(job.len);
        job.bytes.resize(end, 0);
        fill(&mut job.bytes[start..end])
            .map_err(|_| Exc::error(Eterm::from_atom(crate::atom::intern("low_entropy"))))?;
        charge(p, (CHUNK / IODATA_BYTES_PER_RED) as i64);
        if p.ctx.reds_left <= 0 && end < job.len {
            return Err(set_trap(p, BIF_CRYPTO_RAND, job));
        }
    }
    if job.len <= crate::term::HEAP_BIN_LIMIT {
        return Ok(heap::make_binary(p, &job.bytes));
    }
    let len = job.len;
    Ok(heap::make_refc_binary(
        p,
        crate::binary::RcBinary::from_vec(job.bytes),
        len,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::Digest;

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn digest(alg: Alg, data: &[u8]) -> Vec<u8> {
        let mut hasher = Hasher::new(alg);
        hasher.update(data);
        hasher.finish()
    }

    fn reference(alg: Alg, data: &[u8]) -> Vec<u8> {
        match alg {
            Alg::Sha224 => sha2::Sha224::digest(data).to_vec(),
            Alg::Sha256 => sha2::Sha256::digest(data).to_vec(),
            Alg::Sha384 => sha2::Sha384::digest(data).to_vec(),
            Alg::Sha512 => sha2::Sha512::digest(data).to_vec(),
            Alg::Md5 => beamc_core::md5::md5(data).to_vec(),
            Alg::Sha => unreachable!(),
        }
    }

    #[test]
    fn sha1_rfc3174_vectors() {
        let million = vec![b'a'; 1_000_000];
        let cases: [(&[u8], &str); 4] = [
            (b"", "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
            (b"abc", "a9993e364706816aba3e25717850c26c9cd0d89d"),
            (
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
            ),
            (&million, "34aa973cd4c4daa4f61eeb2bdbad27316534016f"),
        ];
        for (data, expected) in cases {
            assert_eq!(hex(&digest(Alg::Sha, data)), expected);
        }
    }

    #[test]
    fn sha2_and_md5_match_reference_at_every_split() {
        let data: Vec<u8> = (0..600u32).map(|i| (i * 31 + 7) as u8).collect();
        for alg in [Alg::Sha224, Alg::Sha256, Alg::Sha384, Alg::Sha512, Alg::Md5] {
            for len in [
                0, 1, 55, 56, 63, 64, 65, 111, 112, 119, 120, 127, 128, 129, 255, 256, 600,
            ] {
                let expected = reference(alg, &data[..len]);
                assert_eq!(digest(alg, &data[..len]), expected, "{alg:?} {len}");
                for split in [0, 1, 32, 63, 64, 65, 127, 128, len / 2, len] {
                    let split = split.min(len);
                    let mut hasher = Hasher::new(alg);
                    // Two updates, so a block can fill across calls before the encoding.
                    hasher.update(&data[..split / 2]);
                    hasher.update(&data[split / 2..split]);
                    // Through the binary encoding, as hash_update/2 stores it.
                    let mut hasher = Hasher::decode(&hasher.encode()).unwrap();
                    hasher.update(&data[split..len]);
                    assert_eq!(hasher.finish(), expected, "{alg:?} {len} {split}");
                }
            }
        }
    }

    #[test]
    fn decode_rejects_corrupt_states() {
        for alg in [Alg::Sha, Alg::Sha256, Alg::Sha512, Alg::Md5] {
            let mut hasher = Hasher::new(alg);
            hasher.update(b"hello");
            let good = hasher.encode();
            assert!(Hasher::decode(&good).is_some());
            assert!(Hasher::decode(&good[..good.len() - 1]).is_none());
            let mut longer = good.clone();
            longer.push(0);
            assert!(Hasher::decode(&longer).is_none());
            let mut tag = good.clone();
            tag[0] ^= 1;
            assert!(Hasher::decode(&tag).is_none());
            let mut code = good.clone();
            code[1] = 0;
            assert!(Hasher::decode(&code).is_none());
        }
        let mut longest = Hasher::new(Alg::Sha512);
        longest.update(&[0; 127]);
        assert_eq!(longest.encode().len(), MAX_STATE_BYTES);
        assert!(Hasher::decode(&[]).is_none());
        assert!(Hasher::decode(&[STATE_TAG]).is_none());
        // A byte count that disagrees with the buffered length.
        let mut sha = Hasher::new(Alg::Sha256).encode();
        sha[9] = 3;
        assert!(Hasher::decode(&sha).is_none());
    }
}
