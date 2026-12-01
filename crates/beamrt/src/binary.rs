//! Binaries and bitstrings: off-heap refc binaries, bit-level access, ordering,
//! `bs_create` segment construction and `bs_match` match-state extraction.

use crate::heap::{self, TermAlloc};
use crate::term::{Eterm, OffHeapHeader};
use beamc_core::abi;
use beamc_core::abi_names::term_layout::{
    HEAP_BIN_DATA, MATCH_CTX_FLAG, RC_BINARY_DATA_OFFSET, REFC_BIN_BLOB, SUB_BIN_OFFSET,
    SUB_BIN_ORIG, SUB_BIN_SIZE,
};
use core::cmp::Ordering;
use core::mem::{offset_of, size_of};
use std::sync::atomic::{AtomicUsize, Ordering as AO};

/// Invalid argument to a binary operation (mapped to `badarg` by callers).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BadArg;

/// Who owns an [`RcBinary`]'s backing bytes.
#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlobOwner {
    /// Owned by a Rust `Vec<u8>` (`from_vec`).
    Vec,
    /// `malloc`'d by the runtime / NIF API (`enif_alloc_binary`).
    Malloc,
    /// Bytes belong to a NIF resource object (`enif_make_resource_binary`); keeps it alive.
    Resource(*mut crate::nif::resource::ResourceHdr),
    /// Static/externally owned bytes (never freed).
    Static,
}

/// Off-heap reference-counted binary payload (> 64 bytes, or NIF-allocated / resource binary).
/// Single source of truth shared by compiled BEAM code, GC MSO list, ETS, and `erl_nif` (`BinBlob`).
#[repr(C)]
pub struct RcBinary {
    pub hdr: OffHeapHeader,
    pub len: usize,
    pub cap: usize,
    pub data: *mut u8,
    /// Bytes `0..used` are written; `used..cap` is room for in-place appends (Track 9C,
    /// [`bs_create`]): a binary term of exactly `used` bytes may claim the room after it
    /// with a compare-and-swap, every shorter term over the same buffer keeps seeing only
    /// its own prefix. Only used when `owner == BlobOwner::Vec`.
    pub used: AtomicUsize,
    pub owner: BlobOwner,
}

const _: () = {
    assert!(size_of::<OffHeapHeader>() == 16);
    assert!(offset_of!(OffHeapHeader, refc) == 0);
    assert!(offset_of!(OffHeapHeader, destroy) == 8);

    assert!(size_of::<RcBinary>() == 64);
    assert!(offset_of!(RcBinary, hdr) == 0);
    assert!(offset_of!(RcBinary, len) == 16);
    assert!(offset_of!(RcBinary, cap) == 24);
    assert!(offset_of!(RcBinary, data) == RC_BINARY_DATA_OFFSET as usize);
    assert!(offset_of!(RcBinary, used) == 40);
    assert!(offset_of!(RcBinary, owner) == 48);
};

impl RcBinary {
    /// Takes ownership of `v`; returns a binary with refcount 1.
    pub fn from_vec(v: Vec<u8>) -> *mut RcBinary {
        LIVE_RC_BINARIES.add(1);
        let mut v = std::mem::ManuallyDrop::new(v);
        let rc = Box::new(RcBinary {
            hdr: OffHeapHeader {
                refc: AtomicUsize::new(1),
                destroy: Self::destroy,
            },
            len: v.len(),
            cap: v.capacity(),
            data: v.as_mut_ptr(),
            used: AtomicUsize::new(v.len()),
            owner: BlobOwner::Vec,
        });
        Box::into_raw(rc)
    }

    /// Allocates a `malloc`-backed binary with refcount 1 and `size` uninitialized bytes
    /// (`None` on OOM; safe for `enif_*` FFI entry points).
    pub fn alloc(size: usize) -> Option<*mut RcBinary> {
        let cap = size.max(1);
        // SAFETY: plain malloc; size 0 is bumped to 1 to get a unique non-null pointer.
        let data = unsafe { crate::nif::sys::malloc(cap) } as *mut u8;
        if data.is_null() {
            return None;
        }
        LIVE_RC_BINARIES.add(1);
        Some(Box::into_raw(Box::new(RcBinary {
            hdr: OffHeapHeader {
                refc: AtomicUsize::new(1),
                destroy: Self::destroy,
            },
            len: size,
            cap,
            data,
            used: AtomicUsize::new(size),
            owner: BlobOwner::Malloc,
        })))
    }

    /// Copies `bytes` into a new `malloc`-backed binary (`None` on OOM).
    pub fn try_from_slice(bytes: &[u8]) -> Option<*mut RcBinary> {
        let b = Self::alloc(bytes.len())?;
        // SAFETY: freshly allocated with `bytes.len()` capacity.
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), (*b).data, bytes.len()) };
        Some(b)
    }

    /// Copies `bytes` into a new binary (aborts on OOM; not for FFI entry points).
    pub fn from_slice(bytes: &[u8]) -> *mut RcBinary {
        Self::try_from_slice(bytes).expect("out of memory")
    }

    /// A refc binary over bytes owned by a NIF resource object (keeps the resource alive).
    ///
    /// # Safety
    /// `res` must be a live resource and `data..data+size` must stay valid while it lives.
    pub unsafe fn for_resource(
        res: *mut crate::nif::resource::ResourceHdr,
        data: *const u8,
        size: usize,
    ) -> *mut RcBinary {
        crate::nif::resource::keep(res);
        LIVE_RC_BINARIES.add(1);
        Box::into_raw(Box::new(RcBinary {
            hdr: OffHeapHeader {
                refc: AtomicUsize::new(1),
                destroy: Self::destroy,
            },
            len: size,
            cap: size,
            data: data as *mut u8,
            used: AtomicUsize::new(size),
            owner: BlobOwner::Resource(res),
        }))
    }

    /// Grows/shrinks an unshared `malloc`'d binary in place (`enif_realloc_binary`).
    ///
    /// # Safety
    /// `b` must be a live binary with refcount 1 and `BlobOwner::Malloc` ownership.
    pub unsafe fn realloc(b: *mut RcBinary, size: usize) -> bool {
        let blob = &mut *b;
        if blob.owner != BlobOwner::Malloc {
            return false;
        }
        if size > blob.cap {
            let p = crate::nif::sys::realloc(blob.data.cast(), size) as *mut u8;
            if p.is_null() {
                return false;
            }
            blob.data = p;
            blob.cap = size;
        }
        blob.len = size;
        blob.used.store(size, AO::Relaxed);
        true
    }

    /// Increments the reference count.
    ///
    /// # Safety
    /// `b` must be a live binary.
    pub unsafe fn inc(b: *mut RcBinary) {
        heap::offheap_incref(&mut (*b).hdr);
    }

    /// Decrements the reference count, freeing the binary at zero.
    ///
    /// # Safety
    /// `b` must be a live binary and the caller must own one reference.
    pub unsafe fn dec(b: *mut RcBinary) {
        heap::offheap_decref(&mut (*b).hdr);
    }

    /// Current reference count.
    ///
    /// # Safety
    /// `b` must be a live binary.
    pub unsafe fn refcount(b: *const RcBinary) -> usize {
        (*b).hdr.refc.load(AO::Acquire)
    }

    unsafe fn destroy(oh: *mut OffHeapHeader) {
        let rc = Box::from_raw(oh as *mut RcBinary);
        match rc.owner {
            BlobOwner::Vec => drop(Vec::from_raw_parts(rc.data, rc.len, rc.cap)),
            BlobOwner::Malloc => crate::nif::sys::free(rc.data.cast()),
            BlobOwner::Resource(r) => crate::nif::resource::release(r),
            BlobOwner::Static => {}
        }
        LIVE_RC_BINARIES.add(-1);
    }
}

/// Number of live refc binaries (leak detection in tests and `erlang:memory(binary)`-like stats).
/// Striped (Track 12B): every refc binary created or freed on any scheduler updates it.
pub static LIVE_RC_BINARIES: crate::pad::StripedCounter = crate::pad::StripedCounter::new();

/// Allocates a refc binary payload and tracks it in [`LIVE_RC_BINARIES`].
pub fn new_rc(v: Vec<u8>) -> *mut RcBinary {
    RcBinary::from_vec(v)
}

/// `(data base, bit offset, bit size)` of any bitstring term (iterative over `HDR_SUB_BIN` chains).
pub fn parts(mut t: Eterm) -> (*const u8, u64, u64) {
    let mut extra_off = 0u64;
    let mut sub_size: Option<u64> = None;
    while t.is_boxed() && t.subtag() == abi::HDR_SUB_BIN {
        if sub_size.is_none() {
            sub_size = Some(t.word(SUB_BIN_SIZE - 1));
        }
        extra_off = extra_off.saturating_add(t.word(SUB_BIN_OFFSET - 1) & !MATCH_CTX_FLAG);
        t = t.word_term(SUB_BIN_ORIG - 1);
    }
    if !t.is_boxed() {
        return (core::ptr::null(), 0, 0);
    }
    match t.subtag() {
        abi::HDR_HEAP_BIN => (
            unsafe { t.boxed_ptr().add(HEAP_BIN_DATA) } as *const u8,
            extra_off,
            sub_size.unwrap_or_else(|| t.word(0)),
        ),
        abi::HDR_REFC_BIN => {
            let rc = t.word(REFC_BIN_BLOB - 1) as *const RcBinary;
            (
                unsafe { (*rc).data },
                extra_off,
                sub_size.unwrap_or_else(|| t.word(0).saturating_mul(8)),
            )
        }
        _ => (core::ptr::null(), 0, 0),
    }
}

/// Returns the underlying `*mut RcBinary` if `t` is a `HDR_REFC_BIN` or a `HDR_SUB_BIN`
/// rooted in a `HDR_REFC_BIN`.
pub fn root_rc_binary(mut t: Eterm) -> Option<*mut RcBinary> {
    while t.is_boxed() && t.subtag() == abi::HDR_SUB_BIN {
        t = t.word_term(SUB_BIN_ORIG - 1);
    }
    if t.is_boxed() && t.subtag() == abi::HDR_REFC_BIN {
        Some(t.word(1) as *mut RcBinary)
    } else {
        None
    }
}

/// Allocates an uninitialized canonical `HDR_HEAP_BIN` of `byte_size` bytes (`<= HEAP_BIN_LIMIT`),
/// returning `(term, data_ptr)` with `bit_size = byte_size * 8` in payload word 0.
pub fn alloc_heap_binary<A: TermAlloc + ?Sized>(a: &mut A, byte_size: usize) -> (Eterm, *mut u8) {
    let words = byte_size.div_ceil(8);
    let p = a.alloc_words(2 + words);
    unsafe {
        *p = crate::term::header(abi::HDR_HEAP_BIN, 1 + words);
        *p.add(1) = (byte_size as u64) * 8;
        if words > 0 {
            *p.add(1 + words) = 0;
        }
        (Eterm::make_boxed(p), p.add(2) as *mut u8)
    }
}

/// Returns the root heap/refc binary term and accumulated bit offset of `t`.
pub fn unwrap_root(mut t: Eterm) -> (Eterm, u64) {
    let mut off = 0u64;
    while t.is_boxed() && t.subtag() == abi::HDR_SUB_BIN {
        off = off.saturating_add(t.word(SUB_BIN_OFFSET - 1) & !MATCH_CTX_FLAG);
        t = t.word_term(SUB_BIN_ORIG - 1);
    }
    (t, off)
}

pub fn bit_size(t: Eterm) -> u64 {
    parts(t).2
}

pub fn byte_size(t: Eterm) -> u64 {
    bit_size(t).div_ceil(8)
}

/// Zero-copy byte view when the bitstring is byte-aligned and a whole number of bytes.
pub fn as_bytes(t: Eterm) -> Option<&'static [u8]> {
    let (b, off, size) = parts(t);
    if off % 8 != 0 || size % 8 != 0 {
        return None;
    }
    if size == 0 {
        return Some(&[]);
    }
    Some(unsafe { core::slice::from_raw_parts(b.add((off / 8) as usize), (size / 8) as usize) })
}

#[inline]
fn get_bit(base: *const u8, bit: u64) -> u8 {
    unsafe { (*base.add((bit / 8) as usize) >> (7 - (bit % 8))) & 1 }
}

/// Reads `n <= 64` bits MSB-first starting at absolute bit `off`.
///
/// `base` must cover the bits read (binary data pointers come from live binary terms).
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub fn read_bits(base: *const u8, off: u64, n: u32) -> u64 {
    let mut v = 0u64;
    let mut i = 0u32;
    // Byte-at-a-time fast path when aligned.
    if off.is_multiple_of(8) {
        while i + 8 <= n {
            v = (v << 8) | unsafe { *base.add(((off + i as u64) / 8) as usize) } as u64;
            i += 8;
        }
    }
    while i < n {
        v = (v << 1) | get_bit(base, off + i as u64) as u64;
        i += 1;
    }
    v
}

/// Bytes of the bitstring; trailing partial bits are left-aligned in the last byte.
pub fn to_bytes(t: Eterm) -> Vec<u8> {
    if let Some(s) = as_bytes(t) {
        return s.to_vec();
    }
    let (b, off, size) = parts(t);
    let mut out = Vec::with_capacity(size.div_ceil(8) as usize);
    let mut i = 0;
    while i + 8 <= size {
        out.push(read_bits(b, off + i, 8) as u8);
        i += 8;
    }
    if i < size {
        let r = (size - i) as u32;
        out.push((read_bits(b, off + i, r) << (8 - r)) as u8);
    }
    out
}

pub fn cmp_bitstrings(a: Eterm, b: Eterm) -> Ordering {
    let (ba, oa, sa) = parts(a);
    let (bb, ob, sb) = parts(b);
    let mut i = 0;
    if oa % 8 == 0 && ob % 8 == 0 {
        let na = (sa / 8) as usize;
        let nb = (sb / 8) as usize;
        let n = na.min(nb);
        if n > 0 {
            let xa = unsafe { core::slice::from_raw_parts(ba.add((oa / 8) as usize), n) };
            let xb = unsafe { core::slice::from_raw_parts(bb.add((ob / 8) as usize), n) };
            let o = xa.cmp(xb);
            if o != Ordering::Equal {
                return o;
            }
            i = n as u64 * 8;
        }
    }
    let n = sa.min(sb);
    while i < n {
        let k = (n - i).min(64) as u32;
        let x = read_bits(ba, oa + i, k);
        let y = read_bits(bb, ob + i, k);
        if x != y {
            return x.cmp(&y);
        }
        i += k as u64;
    }
    sa.cmp(&sb)
}

pub(crate) fn eq_bitstrings(a: Eterm, b: Eterm) -> bool {
    match (as_bytes(a), as_bytes(b)) {
        (Some(a), Some(b)) => a == b,
        _ => cmp_bitstrings(a, b) == Ordering::Equal,
    }
}

/// If `t` is a non-empty proper list of printable Latin-1/Unicode characters, returns it.
pub fn printable_charlist(t: Eterm) -> Option<String> {
    let mut s = String::new();
    let mut cur = t;
    while cur.is_cons() {
        let c = cur.head().as_small()?;
        let ch = char::from_u32(u32::try_from(c).ok()?)?;
        if !(ch == '\n'
            || ch == '\t'
            || (' '..='~').contains(&ch)
            || (ch as u32 >= 0xA0 && ch != '\u{FFFD}'))
        {
            return None;
        }
        s.push(ch);
        cur = cur.tail();
    }
    if cur.is_nil() && !s.is_empty() {
        Some(s)
    } else {
        None
    }
}

// ------------------------------------------------------------------------------------------
// iolists
// ------------------------------------------------------------------------------------------

/// Flattens an iolist (bytes 0..255, binaries, nested lists) into `out`. Bitstrings with
/// non-byte sizes are rejected (`iolist_to_binary`); `allow_bits` admits them for
/// `list_to_bitstring` (returns the trailing bit count via `out_bits`).
pub fn flatten_iolist(t: Eterm, out: &mut Vec<u8>) -> Result<(), BadArg> {
    let mut stack = vec![t];
    while let Some(cur) = stack.pop() {
        if cur.is_nil() {
            continue;
        }
        if cur.is_binary() {
            out.extend_from_slice(&to_bytes(cur));
            continue;
        }
        if cur.is_cons() {
            let h = cur.head();
            let tl = cur.tail();
            stack.push(tl);
            if let Some(b) = h.as_small() {
                if !(0..=255).contains(&b) {
                    return Err(BadArg);
                }
                out.push(b as u8);
            } else if h.is_cons() || h.is_nil() || h.is_binary() {
                stack.push(h);
            } else {
                return Err(BadArg);
            }
            continue;
        }
        return Err(BadArg);
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------
// Construction (`bs_create_bin`)
// ------------------------------------------------------------------------------------------

/// Bit-level writer used by `bs_create`.
#[derive(Default)]
pub struct BitWriter {
    pub bytes: Vec<u8>,
    pub bits: u64,
}

impl BitWriter {
    pub fn put_bits(&mut self, v: u64, n: u32) {
        if n == 0 {
            return;
        }
        if self.bits.is_multiple_of(8) && n.is_multiple_of(8) {
            for i in (0..n / 8).rev() {
                self.bytes.push((v >> (i * 8)) as u8);
            }
            self.bits += n as u64;
            return;
        }
        for i in (0..n).rev() {
            let bit = ((v >> i) & 1) as u8;
            let pos = self.bits;
            if pos.is_multiple_of(8) {
                self.bytes.push(0);
            }
            if bit != 0 {
                let last = self.bytes.len() - 1;
                self.bytes[last] |= 1 << (7 - (pos % 8));
            }
            self.bits += 1;
        }
    }

    #[allow(clippy::not_unsafe_ptr_arg_deref)]
    pub fn put_bitstring(&mut self, base: *const u8, off: u64, n: u64) {
        if self.bits.is_multiple_of(8) && off.is_multiple_of(8) && n.is_multiple_of(8) {
            let s = unsafe {
                core::slice::from_raw_parts(base.add((off / 8) as usize), (n / 8) as usize)
            };
            self.bytes.extend_from_slice(s);
            self.bits += n;
            return;
        }
        let mut i = 0;
        while i < n {
            let k = (n - i).min(64) as u32;
            self.put_bits(read_bits(base, off + i, k), k);
            i += k as u64;
        }
    }

    /// Writes integer `t` (small or bignum) as `size` bits (two's complement), big or little endian.
    pub fn put_integer(&mut self, t: Eterm, size: u64, little: bool) {
        // Little-endian: least significant byte first; a trailing partial byte holds the top bits.
        let bytes_le = crate::bignum::to_twos_complement_le(t, size.div_ceil(8) as usize + 1);
        if size <= 64 && !little {
            let v = u64::from_le_bytes(bytes_le[..8].try_into().unwrap_or([0; 8]));
            let v = if size < 64 {
                v & ((1u64 << size) - 1)
            } else {
                v
            };
            self.put_bits(v, size as u32);
            return;
        }
        if !little {
            // Big-endian: most significant bits first.
            let r = (size % 8) as u32;
            let full = (size / 8) as usize;
            if r != 0 {
                self.put_bits((bytes_le[full] & ((1u16 << r) - 1) as u8) as u64, r);
            }
            for i in (0..full).rev() {
                self.put_bits(bytes_le[i] as u64, 8);
            }
        } else {
            let full = (size / 8) as usize;
            for &b in &bytes_le[..full] {
                self.put_bits(b as u64, 8);
            }
            let r = (size % 8) as u32;
            if r != 0 {
                self.put_bits((bytes_le[full] & ((1u16 << r) - 1) as u8) as u64, r);
            }
        }
    }

    pub fn put_utf8(&mut self, cp: u32) -> bool {
        let Some(c) = char::from_u32(cp) else {
            return false;
        };
        let mut buf = [0u8; 4];
        for &b in c.encode_utf8(&mut buf).as_bytes() {
            self.put_bits(b as u64, 8);
        }
        true
    }

    pub fn put_utf16(&mut self, cp: u32, little: bool) -> bool {
        let Some(c) = char::from_u32(cp) else {
            return false;
        };
        let mut buf = [0u16; 2];
        for &u in c.encode_utf16(&mut buf).iter() {
            let u = if little { u.swap_bytes() } else { u };
            self.put_bits(u as u64, 16);
        }
        true
    }

    /// Finishes into a binary/bitstring term.
    pub fn finish<A: TermAlloc + ?Sized>(self, a: &mut A) -> Eterm {
        let bits = self.bits;
        if bits.is_multiple_of(8) {
            return heap::make_binary_from_vec(a, self.bytes);
        }
        let orig = heap::make_binary_from_vec(a, self.bytes);
        heap::make_sub_binary(a, orig, 0, bits)
    }
}

/// Segment kinds for [`BsSegment`].
pub const BS_INTEGER: u32 = 0;
pub const BS_FLOAT: u32 = 1;
pub const BS_BINARY: u32 = 2;
pub const BS_UTF8: u32 = 3;
pub const BS_UTF16: u32 = 4;
pub const BS_UTF32: u32 = 5;
/// Segment flags.
pub const BS_FLAG_LITTLE: u32 = 1;
pub const BS_FLAG_SIGNED: u32 = 2;
pub const BS_FLAG_NATIVE: u32 = 4;

/// One `bs_create_bin` segment as laid out by compiled code.
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct BsSegment {
    pub kind: u32,
    pub flags: u32,
    /// Segment value term.
    pub value: u64,
    /// Size term: small integer, or atom `all` (binary: whole value) / `undefined` (default).
    pub size: u64,
    pub unit: u32,
    pub _pad: u32,
}

const _: () = {
    assert!(size_of::<BsSegment>() == 32);
    assert!(offset_of!(BsSegment, kind) == 0);
    assert!(offset_of!(BsSegment, flags) == 4);
    assert!(offset_of!(BsSegment, value) == 8);
    assert!(offset_of!(BsSegment, size) == 16);
    assert!(offset_of!(BsSegment, unit) == 24);
    assert!(offset_of!(BsSegment, _pad) == 28);
};

impl BsSegment {
    /// Placeholder for stack-allocated segment arrays (an empty binary segment).
    pub const EMPTY: BsSegment = BsSegment {
        kind: BS_BINARY,
        flags: 0,
        value: abi::TERM_NIL,
        size: abi::TERM_NIL,
        unit: 0,
        _pad: 0,
    };
}

/// Bytes of a short byte-aligned append tail, built without touching the allocator.
const SMALL_TAIL: usize = 64;

/// Writes `segs` into `buf` when every segment is a byte-sized big-endian integer (`C`,
/// `C:16`, ...) or a byte-aligned binary and the total fits in `buf`: the shapes of
/// `<<Acc/binary, C>>` and `<<Acc/binary, Chunk/binary>>` with a short chunk. Returns the
/// byte count, or `None` (the caller takes the general [`BitWriter`] path, which also
/// reports `badarg`).
fn small_tail(segs: &[BsSegment], buf: &mut [u8; SMALL_TAIL]) -> Option<usize> {
    let mut n = 0usize;
    for s in segs {
        let v = Eterm(s.value);
        let size = Eterm(s.size);
        match s.kind {
            BS_INTEGER => {
                let bits = if is_default_size(size) {
                    8
                } else {
                    u64::try_from(size.as_small()?)
                        .ok()?
                        .checked_mul(s.unit.max(1) as u64)?
                };
                let x = v.as_small()?;
                if s.flags & !BS_FLAG_SIGNED != 0
                    || bits == 0
                    || !bits.is_multiple_of(8)
                    || bits > 64
                {
                    return None;
                }
                let k = (bits / 8) as usize;
                if n + k > SMALL_TAIL {
                    return None;
                }
                let be = (x as u64).to_be_bytes();
                buf[n..n + k].copy_from_slice(&be[8 - k..]);
                n += k;
            }
            BS_BINARY if is_default_size(size) && v.is_bitstring() => {
                let src = as_bytes(v)?;
                let src_bits = (src.len() as u64).checked_mul(8)?;
                if n.checked_add(src.len())? > SMALL_TAIL
                    || !src_bits.is_multiple_of(s.unit.max(1) as u64)
                {
                    return None;
                }
                buf[n..n + src.len()].copy_from_slice(src);
                n += src.len();
            }
            _ => return None,
        }
    }
    Some(n)
}

/// Builds a bitstring from segments. `Err(BadArg)` means `badarg` (OTP raises
/// `{badarg, ...}`-style errors; the caller maps it).
pub fn bs_create<A: TermAlloc + ?Sized>(a: &mut A, segs: &[BsSegment]) -> Result<Eterm, BadArg> {
    if let Some(t) = bs_append(a, segs)? {
        return Ok(t);
    }
    let mut w = BitWriter::default();
    write_segments(&mut w, segs)?;
    Ok(w.finish(a))
}

/// `<<Bin/binary, Tail...>>` with `Bin` a refc binary and a byte-aligned tail (the
/// accumulate-a-binary loop: `loop(<<Buf/binary, Line/binary>>)`): the tail is written
/// right after `Bin`'s bytes in `Bin`'s own buffer when `Bin` is the longest binary over it
/// and the buffer has room; otherwise `Bin ++ Tail` is copied into a new buffer with as
/// much room again, so a loop of appends costs amortized O(appended bytes) instead of
/// O(accumulated size) per append. `Ok(None)` = not this shape (generic path).
fn bs_append<A: TermAlloc + ?Sized>(
    a: &mut A,
    segs: &[BsSegment],
) -> Result<Option<Eterm>, BadArg> {
    let [first, rest @ ..] = segs else {
        return Ok(None);
    };
    let bin = Eterm(first.value);
    if rest.is_empty()
        || first.kind != BS_BINARY
        || !bin.is_bitstring()
        || bin.subtag() != abi::HDR_REFC_BIN
        || !is_default_size(Eterm(first.size))
        || !matches!(first.unit, 0 | 1 | 8)
    {
        return Ok(None);
    }
    // Short tails (one byte per call in a byte-at-a-time loop) are built on the stack.
    let mut small = [0u8; SMALL_TAIL];
    let spill: BitWriter;
    let tail: &[u8] = match small_tail(rest, &mut small) {
        Some(n) => &small[..n],
        None => {
            let mut w = BitWriter::default();
            write_segments(&mut w, rest)?;
            if !w.bits.is_multiple_of(8) {
                return Ok(None);
            }
            spill = w;
            &spill.bytes
        }
    };
    let rc = bin.word(1) as *mut RcBinary;
    let size = bin.word(0) as usize;
    let Some(total) = size.checked_add(tail.len()) else {
        return Err(BadArg);
    };
    // SAFETY: a live refc binary term keeps `rc` alive; bytes `size..total` are claimed by
    // the successful CAS (no other term can see them yet) and lie within `cap`.
    unsafe {
        if (*rc).owner == BlobOwner::Vec
            && total <= (*rc).cap
            && (*rc)
                .used
                .compare_exchange(size, total, AO::AcqRel, AO::Relaxed)
                .is_ok()
        {
            core::ptr::copy_nonoverlapping(tail.as_ptr(), (*rc).data.add(size), tail.len());
            (*rc).hdr.refc.fetch_add(1, AO::Relaxed);
            return Ok(Some(heap::make_refc_binary(a, rc, total)));
        }
        let mut buf = Vec::with_capacity(total.saturating_mul(2).max(256));
        buf.extend_from_slice(core::slice::from_raw_parts((*rc).data, size));
        buf.extend_from_slice(tail);
        Ok(Some(heap::make_binary_from_vec(a, buf)))
    }
}

/// `<<Bin/binary, Byte>>` written in place (the byte-at-a-time accumulate loop, P2-1):
/// `Some` when `bin` is a refc binary that is the longest term over its buffer and the
/// buffer has room (see [`bs_append`]); `None` sends the caller down the general path.
#[inline]
pub fn append_byte_in_place<A: TermAlloc + ?Sized>(
    a: &mut A,
    bin: Eterm,
    byte: u8,
) -> Option<Eterm> {
    if !bin.is_boxed() || bin.subtag() != abi::HDR_REFC_BIN {
        return None;
    }
    let rc = bin.word(1) as *mut RcBinary;
    let size = bin.word(0) as usize;
    let next = size.checked_add(1)?;
    // SAFETY: as in `bs_append`: the live term keeps `rc` alive and the CAS claims byte
    // `size < cap` for this term alone.
    unsafe {
        if (*rc).owner != BlobOwner::Vec
            || size >= (*rc).cap
            || (*rc)
                .used
                .compare_exchange(size, next, AO::AcqRel, AO::Relaxed)
                .is_err()
        {
            return None;
        }
        *(*rc).data.add(size) = byte;
        (*rc).hdr.refc.fetch_add(1, AO::Relaxed);
    }
    Some(heap::make_refc_binary(a, rc, next))
}

/// A segment size meaning "the default / the whole value": `all` or `undefined`.
fn is_default_size(t: Eterm) -> bool {
    t == crate::atom!("all") || t == crate::atom!("undefined")
}

/// Maximum single integer segment size in bytes (1 GiB) to prevent OOM aborts on huge sizes.
const MAX_INT_SEG_BYTES: usize = 1 << 30;

fn write_segments(w: &mut BitWriter, segs: &[BsSegment]) -> Result<(), BadArg> {
    for s in segs {
        let v = Eterm(s.value);
        let little = s.flags & (BS_FLAG_LITTLE | BS_FLAG_NATIVE) != 0;
        let size_t = Eterm(s.size);
        let unit = s.unit.max(1) as u64;
        // A size is a non-negative small or the default: `<<B:foo/binary>>`, a negative size,
        // a bignum size, or a size * unit overflow is `badarg` (sizes of UTF segments are unused).
        let explicit = if matches!(s.kind, BS_INTEGER | BS_FLOAT | BS_BINARY) {
            if let Some(x) = size_t.as_small() {
                let ux = u64::try_from(x).map_err(|_| BadArg)?;
                Some(ux.checked_mul(unit).ok_or(BadArg)?)
            } else if is_default_size(size_t) {
                None
            } else {
                return Err(BadArg);
            }
        } else {
            None
        };
        match s.kind {
            BS_INTEGER => {
                if !v.is_integer() {
                    return Err(BadArg);
                }
                let bits = explicit.unwrap_or(8);
                let nbytes = usize::try_from(bits.div_ceil(8)).map_err(|_| BadArg)?;
                if nbytes > MAX_INT_SEG_BYTES {
                    return Err(BadArg);
                }
                w.put_integer(v, bits, little);
            }
            BS_FLOAT => {
                let f = if v.is_float() {
                    v.float_value()
                } else if v.is_integer() {
                    crate::bignum::to_f64(v).ok_or(BadArg)?
                } else {
                    return Err(BadArg);
                };
                match explicit.unwrap_or(64) {
                    64 => {
                        let b = f.to_bits();
                        w.put_bits(if little { b.swap_bytes() } else { b }, 64)
                    }
                    32 => {
                        let b = (f as f32).to_bits();
                        if (f as f32).is_infinite() && f.is_finite() {
                            return Err(BadArg);
                        }
                        w.put_bits(if little { b.swap_bytes() } else { b } as u64, 32)
                    }
                    16 => {
                        let h = f32_to_f16(f as f32);
                        w.put_bits(if little { h.swap_bytes() } else { h } as u64, 16)
                    }
                    _ => return Err(BadArg),
                }
            }
            BS_BINARY => {
                if !v.is_bitstring() {
                    return Err(BadArg);
                }
                let (b, off, n) = parts(v);
                let take = match explicit {
                    Some(k) if k > n => return Err(BadArg),
                    Some(k) => k,
                    None => n,
                };
                if explicit.is_none() && unit > 1 && n % unit != 0 {
                    return Err(BadArg);
                }
                w.put_bitstring(b, off, take);
            }
            BS_UTF8 => {
                let cp = v.as_small().ok_or(BadArg)?;
                if !(0..=0x10FFFF).contains(&cp) || !w.put_utf8(cp as u32) {
                    return Err(BadArg);
                }
            }
            BS_UTF16 => {
                let cp = v.as_small().ok_or(BadArg)?;
                if !(0..=0x10FFFF).contains(&cp) || !w.put_utf16(cp as u32, little) {
                    return Err(BadArg);
                }
            }
            BS_UTF32 => {
                let cp = v.as_small().ok_or(BadArg)?;
                if char::from_u32(u32::try_from(cp).map_err(|_| BadArg)?).is_none() {
                    return Err(BadArg);
                }
                let x = cp as u32;
                w.put_bits(if little { x.swap_bytes() } else { x } as u64, 32);
            }
            _ => return Err(BadArg),
        }
    }
    Ok(())
}

fn f32_to_f16(f: f32) -> u16 {
    let b = f.to_bits();
    let sign = ((b >> 16) & 0x8000) as u16;
    let exp = ((b >> 23) & 0xFF) as i32;
    let man = b & 0x7F_FFFF;
    if exp == 0xFF {
        return sign | 0x7C00 | if man != 0 { 0x200 } else { 0 };
    }
    let e = exp - 127 + 15;
    if e >= 0x1F {
        sign | 0x7C00
    } else if e <= 0 {
        if e < -10 {
            sign
        } else {
            let m = (man | 0x80_0000) >> (1 - e + 13);
            sign | m as u16
        }
    } else {
        sign | ((e as u16) << 10) | (man >> 13) as u16
    }
}

fn f16_to_f64(h: u16) -> f64 {
    let sign = if h & 0x8000 != 0 { -1.0 } else { 1.0 };
    let exp = ((h >> 10) & 0x1F) as i32;
    let man = (h & 0x3FF) as f64;
    if exp == 0 {
        sign * man * 2f64.powi(-24)
    } else if exp == 0x1F {
        f64::NAN
    } else {
        sign * (1.0 + man / 1024.0) * 2f64.powi(exp - 15)
    }
}

// ------------------------------------------------------------------------------------------
// Matching (`bs_start_match` / `bs_match`)
// ------------------------------------------------------------------------------------------

/// Match state kept by compiled code in a stack slot (GC root kind `BinaryMatchBase`:
/// the GC relocates `bin` and recomputes `base`).
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct BsMatchState {
    pub bin: u64,
    pub base: *const u8,
    /// Absolute bit offset into `base` of the next unread bit.
    pub offset: u64,
    /// Absolute bit offset one past the last bit.
    pub end: u64,
}

const _: () = {
    assert!(size_of::<BsMatchState>() == 32);
    assert!(offset_of!(BsMatchState, bin) == 0);
    assert!(offset_of!(BsMatchState, base) == 8);
    assert!(offset_of!(BsMatchState, offset) == 16);
    assert!(offset_of!(BsMatchState, end) == 24);
};

impl BsMatchState {
    pub fn start(t: Eterm) -> Option<Self> {
        if !t.is_bitstring() {
            return None;
        }
        let (base, off, size) = parts(t);
        Some(BsMatchState {
            bin: t.0,
            base,
            offset: off,
            end: off.checked_add(size)?,
        })
    }
    pub fn remaining(&self) -> u64 {
        self.end.saturating_sub(self.offset)
    }
    /// Re-derives `base` after the GC moved `bin` (keeps the relative position).
    pub fn rebase(&mut self, new_bin: Eterm) {
        let (_, old_off, old_size) = parts(Eterm(self.bin));
        let rel = self.offset.saturating_sub(old_off);
        let rel_end = self.end.saturating_sub(old_off);
        let _ = old_size;
        let (base, off, _) = parts(new_bin);
        self.bin = new_bin.0;
        self.base = base;
        self.offset = off.saturating_add(rel);
        self.end = off.saturating_add(rel_end);
    }
}

pub const BSM_GET_INTEGER: u32 = 0;
pub const BSM_GET_FLOAT: u32 = 1;
pub const BSM_GET_BINARY: u32 = 2;
pub const BSM_GET_UTF8: u32 = 3;
pub const BSM_GET_UTF16: u32 = 4;
pub const BSM_GET_UTF32: u32 = 5;
pub const BSM_SKIP: u32 = 6;
pub const BSM_TEST_TAIL: u32 = 7;
pub const BSM_GET_TAIL: u32 = 8;
pub const BSM_ENSURE_AT_LEAST: u32 = 9;
/// `size_bits` value meaning "all remaining bits".
pub const BSM_SIZE_ALL: u64 = u64::MAX;

/// Executes one match step. Returns `None` on match failure (state unchanged).
pub fn bs_match<A: TermAlloc + ?Sized>(
    a: &mut A,
    ms: &mut BsMatchState,
    op: u32,
    size_bits: u64,
    flags: u32,
) -> Option<Eterm> {
    let little = flags & (BS_FLAG_LITTLE | BS_FLAG_NATIVE) != 0;
    let signed = flags & BS_FLAG_SIGNED != 0;
    let rem = ms.remaining();
    match op {
        BSM_GET_INTEGER => {
            if size_bits > rem {
                return None;
            }
            let v = read_integer(a, ms.base, ms.offset, size_bits, little, signed);
            ms.offset += size_bits;
            Some(v)
        }
        BSM_GET_FLOAT => {
            if size_bits > rem {
                return None;
            }
            let f = match size_bits {
                64 => {
                    let b = read_bits(ms.base, ms.offset, 64);
                    f64::from_bits(if little { b.swap_bytes() } else { b })
                }
                32 => {
                    let b = read_bits(ms.base, ms.offset, 32) as u32;
                    f32::from_bits(if little { b.swap_bytes() } else { b }) as f64
                }
                16 => {
                    let b = read_bits(ms.base, ms.offset, 16) as u16;
                    f16_to_f64(if little { b.swap_bytes() } else { b })
                }
                _ => return None,
            };
            if !f.is_finite() {
                return None;
            }
            ms.offset += size_bits;
            Some(heap::make_float(a, f))
        }
        BSM_GET_BINARY | BSM_GET_TAIL => {
            let n = if op == BSM_GET_TAIL || size_bits == BSM_SIZE_ALL {
                rem
            } else {
                size_bits
            };
            if n > rem {
                return None;
            }
            let v = sub_of(a, Eterm(ms.bin), ms.offset, n);
            ms.offset += n;
            Some(v)
        }
        BSM_GET_UTF8 => {
            let avail = (rem / 8).min(4) as usize;
            if avail == 0 {
                return None;
            }
            let mut buf = [0u8; 4];
            for (i, b) in buf.iter_mut().enumerate().take(avail) {
                *b = read_bits(ms.base, ms.offset + 8 * i as u64, 8) as u8;
            }
            let len = match buf[0] {
                0x00..=0x7F => 1,
                0xC2..=0xDF => 2,
                0xE0..=0xEF => 3,
                0xF0..=0xF4 => 4,
                _ => return None,
            };
            if len > avail {
                return None;
            }
            let s = core::str::from_utf8(&buf[..len]).ok()?;
            let c = s.chars().next()?;
            ms.offset += 8 * len as u64;
            Some(Eterm::small(c as i64))
        }
        BSM_GET_UTF16 => {
            if rem < 16 {
                return None;
            }
            let rd = |o: u64| {
                let u = read_bits(ms.base, o, 16) as u16;
                if little {
                    u.swap_bytes()
                } else {
                    u
                }
            };
            let u1 = rd(ms.offset);
            if (0xD800..0xDC00).contains(&u1) {
                if rem < 32 {
                    return None;
                }
                let u2 = rd(ms.offset + 16);
                if !(0xDC00..0xE000).contains(&u2) {
                    return None;
                }
                let cp = 0x10000 + (((u1 as u32) - 0xD800) << 10) + ((u2 as u32) - 0xDC00);
                ms.offset += 32;
                Some(Eterm::small(cp as i64))
            } else if (0xDC00..0xE000).contains(&u1) {
                None
            } else {
                ms.offset += 16;
                Some(Eterm::small(u1 as i64))
            }
        }
        BSM_GET_UTF32 => {
            if rem < 32 {
                return None;
            }
            let u = read_bits(ms.base, ms.offset, 32) as u32;
            let u = if little { u.swap_bytes() } else { u };
            char::from_u32(u)?;
            ms.offset += 32;
            Some(Eterm::small(u as i64))
        }
        BSM_SKIP => {
            let n = if size_bits == BSM_SIZE_ALL {
                rem
            } else {
                size_bits
            };
            if n > rem {
                return None;
            }
            ms.offset += n;
            Some(Eterm::TRUE)
        }
        BSM_TEST_TAIL => (rem == size_bits).then_some(Eterm::TRUE),
        BSM_ENSURE_AT_LEAST => (rem >= size_bits
            && (flags == 0 || rem.is_multiple_of(flags as u64)))
        .then_some(Eterm::TRUE),
        _ => None,
    }
}

/// Sub-binary of `bin` at absolute bit offset `abs_off` (relative to `parts(bin).0`).
fn sub_of<A: TermAlloc + ?Sized>(a: &mut A, bin: Eterm, abs_off: u64, n: u64) -> Eterm {
    let (orig, _) = unwrap_root(bin);
    let (b, o_off, _) = parts(orig);
    let rel = abs_off.saturating_sub(o_off);
    if rel.is_multiple_of(8) && n.is_multiple_of(8) && n / 8 <= 64 {
        // Small results become heap binaries (no reference to a large parent).
        let s =
            unsafe { core::slice::from_raw_parts(b.add((abs_off / 8) as usize), (n / 8) as usize) };
        return heap::make_binary(a, s);
    }
    heap::make_sub_binary(a, orig, rel, n)
}

fn read_integer<A: TermAlloc + ?Sized>(
    a: &mut A,
    base: *const u8,
    off: u64,
    n: u64,
    little: bool,
    signed: bool,
) -> Eterm {
    if n == 0 {
        return Eterm::small(0);
    }
    if n <= 64 && !little {
        let v = read_bits(base, off, n as u32);
        if signed && n < 64 && (v >> (n - 1)) & 1 == 1 {
            let sv = (v | (!0u64 << n)) as i64;
            return heap::make_int(a, sv);
        }
        if signed && n == 64 {
            return heap::make_int(a, v as i64);
        }
        return heap::make_uint(a, v);
    }
    // General path: gather little-endian bytes of the value.
    let full = (n / 8) as usize;
    let r = (n % 8) as u32;
    let mut le = vec![0u8; full + 1];
    if little {
        for (i, b) in le.iter_mut().enumerate().take(full) {
            *b = read_bits(base, off + 8 * i as u64, 8) as u8;
        }
        if r != 0 {
            le[full] = read_bits(base, off + 8 * full as u64, r) as u8;
        }
    } else {
        let mut pos = off;
        if r != 0 {
            le[full] = read_bits(base, pos, r) as u8;
            pos += r as u64;
        }
        for i in (0..full).rev() {
            le[i] = read_bits(base, pos, 8) as u8;
            pos += 8;
        }
    }
    let neg = signed && {
        let top_bit = n - 1;
        (le[(top_bit / 8) as usize] >> (top_bit % 8)) & 1 == 1
    };
    crate::bignum::from_twos_complement_le(a, &le, n, neg)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn whole(t: Eterm) -> BsSegment {
        BsSegment {
            kind: BS_BINARY,
            flags: 0,
            value: t.0,
            size: crate::atom!("all").0,
            unit: 8,
            _pad: 0,
        }
    }

    fn byte(v: i64) -> BsSegment {
        BsSegment {
            kind: BS_INTEGER,
            flags: 0,
            value: Eterm::small(v).0,
            size: Eterm::small(8).0,
            unit: 1,
            _pad: 0,
        }
    }

    /// `<<Acc/binary, Tail/binary>>` appends in place only from the longest binary over a
    /// buffer: older (shorter) binaries never see later bytes, and a second append to the
    /// same older binary gets its own copy.
    #[test]
    fn bs_append_in_place_keeps_every_binary_immutable() {
        let mut f = crate::heap::HeapFrag::new();
        let base_bytes: Vec<u8> = (0..100u8).collect();
        let base = crate::heap::make_binary(&mut f, &base_bytes);
        // First append: `base` has no room (exact-size buffer) -> copied with room.
        let b1 = bs_create(&mut f, &[whole(base), byte(1)]).unwrap();
        let rc1 = b1.word(1);
        // Second append from the longest binary: in place, same buffer.
        let b2 = bs_create(&mut f, &[whole(b1), byte(2), byte(3)]).unwrap();
        assert_eq!(b2.word(1), rc1, "appended in place");
        // Appending to `b1` again (no longer the longest): a new buffer.
        let b3 = bs_create(&mut f, &[whole(b1), byte(9)]).unwrap();
        assert_ne!(b3.word(1), rc1);
        let mut want = base_bytes.clone();
        assert_eq!(as_bytes(base).unwrap(), &want[..]);
        want.push(1);
        assert_eq!(as_bytes(b1).unwrap(), &want[..]);
        let mut w3 = want.clone();
        w3.push(9);
        assert_eq!(as_bytes(b3).unwrap(), &w3[..]);
        want.extend([2, 3]);
        assert_eq!(as_bytes(b2).unwrap(), &want[..]);
        // A long chain of appends stays correct (and amortized: few distinct buffers).
        let mut acc = b2;
        let mut bufs = std::collections::HashSet::new();
        for i in 0..2000 {
            acc = bs_create(&mut f, &[whole(acc), byte(i % 251)]).unwrap();
            want.push((i % 251) as u8);
            bufs.insert(acc.word(1));
        }
        assert_eq!(as_bytes(acc).unwrap(), &want[..]);
        assert!(bufs.len() < 12, "{} buffers", bufs.len());
        // Non-byte-aligned tails take the generic path.
        let odd = BsSegment {
            size: Eterm::small(3).0,
            ..byte(5)
        };
        let t = bs_create(&mut f, &[whole(acc), odd]).unwrap();
        assert_eq!(bit_size(t), 8 * want.len() as u64 + 3);
        // A size that is neither a small nor the default is `badarg`, on the append path
        // (refc first segment) and the generic one (heap binary) alike.
        let small_bin = crate::heap::make_binary(&mut f, b"abc");
        let big = crate::heap::make_bignum(&mut f, false, &[0, 2]); // 1 bsl 65
        for bad in [crate::atom!("foo"), big, Eterm::NIL] {
            for bin in [acc, small_bin] {
                let seg = BsSegment {
                    size: bad.0,
                    ..whole(bin)
                };
                assert_eq!(bs_create(&mut f, &[seg, byte(1)]), Err(BadArg));
                assert_eq!(bs_create(&mut f, &[seg]), Err(BadArg));
            }
            let int = BsSegment {
                size: bad.0,
                ..byte(1)
            };
            assert_eq!(bs_create(&mut f, &[int]), Err(BadArg));
        }
    }

    use crate::heap::HeapFrag;

    fn seg(kind: u32, v: Eterm, size: i64, flags: u32) -> BsSegment {
        BsSegment {
            kind,
            flags,
            value: v.0,
            size: Eterm::small(size).0,
            unit: 1,
            _pad: 0,
        }
    }

    #[test]
    fn create_and_match_roundtrip() {
        let mut f = HeapFrag::new();
        let segs = [
            seg(BS_INTEGER, Eterm::small(0x01020304), 32, BS_FLAG_LITTLE),
            seg(BS_INTEGER, Eterm::small(-2), 12, BS_FLAG_SIGNED),
            seg(BS_INTEGER, Eterm::small(5), 4, 0),
            seg(BS_UTF8, Eterm::small(0x20AC), 0, 0),
        ];
        let b = bs_create(&mut f, &segs).unwrap();
        assert_eq!(bit_size(b), 32 + 16 + 24);
        let mut ms = BsMatchState::start(b).unwrap();
        assert_eq!(
            bs_match(&mut f, &mut ms, BSM_GET_INTEGER, 32, BS_FLAG_LITTLE),
            Some(Eterm::small(0x01020304))
        );
        assert_eq!(
            bs_match(&mut f, &mut ms, BSM_GET_INTEGER, 12, BS_FLAG_SIGNED),
            Some(Eterm::small(-2))
        );
        assert_eq!(
            bs_match(&mut f, &mut ms, BSM_GET_INTEGER, 4, 0),
            Some(Eterm::small(5))
        );
        assert_eq!(
            bs_match(&mut f, &mut ms, BSM_GET_UTF8, 0, 0),
            Some(Eterm::small(0x20AC))
        );
        assert_eq!(
            bs_match(&mut f, &mut ms, BSM_TEST_TAIL, 0, 0),
            Some(Eterm::TRUE)
        );
    }

    #[test]
    fn unaligned_bitstrings_compare_and_print() {
        let mut f = HeapFrag::new();
        let a = bs_create(&mut f, &[seg(BS_INTEGER, Eterm::small(5), 3, 0)]).unwrap();
        let b = bs_create(&mut f, &[seg(BS_INTEGER, Eterm::small(5), 4, 0)]).unwrap();
        assert_eq!(format!("{a}"), "<<5:3>>");
        assert_eq!(cmp_bitstrings(a, b), Ordering::Greater); // 101 vs 0101
        let big = bs_create(
            &mut f,
            &[seg(BS_INTEGER, Eterm::small(-1), 100, BS_FLAG_SIGNED)],
        )
        .unwrap();
        let mut ms = BsMatchState::start(big).unwrap();
        assert_eq!(
            bs_match(&mut f, &mut ms, BSM_GET_INTEGER, 100, BS_FLAG_SIGNED),
            Some(Eterm::small(-1))
        );
    }
}
