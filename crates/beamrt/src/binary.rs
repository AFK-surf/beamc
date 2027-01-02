//! Binaries and bitstrings: off-heap refc binaries, bit-level access, ordering,
//! `bs_create` segment construction and `bs_match` match-state extraction.

use crate::abi_slot::{self, AbiPtr, AbiSlot, AbiUsize};
use crate::heap::{self, TermAlloc};
use crate::scope::{self, Free, Meter, Walk};
use crate::term::{Eterm, OffHeapHeader};
use beamc_core::abi;
use beamc_core::abi_names::term_layout::{
    HEAP_BIN_DATA, MATCH_CTX_FLAG, RC_BINARY_DATA_OFFSET, REFC_BIN_BLOB, SUB_BIN_OFFSET,
    SUB_BIN_ORIG, SUB_BIN_SIZE,
};
use core::cmp::Ordering;
use core::mem::{offset_of, size_of, MaybeUninit};
use std::cell::RefCell;
use std::sync::atomic::{AtomicUsize, Ordering as AO};
use std::sync::Mutex;

/// Payload capacities for pooled small inline [`RcBinary`] slabs:
/// class 0: `64 + 192 = 256 B` (covers 65..=192 B payloads),
/// class 1: `64 + 448 = 512 B` (covers 193..=448 B payloads).
const INLINE_SLAB_CAPS: [usize; 2] = [192, 448];
const INLINE_POOL_TLS_MAX: usize = 64;
const INLINE_POOL_REFILL: usize = 16;
const INLINE_POOL_DEPOT_MAX: usize = 256;

#[inline]
const fn inline_slab_class(len: usize) -> Option<usize> {
    if len <= INLINE_SLAB_CAPS[0] {
        Some(0)
    } else if len <= INLINE_SLAB_CAPS[1] {
        Some(1)
    } else {
        None
    }
}

#[inline]
const fn inline_slab_layout(class: usize) -> std::alloc::Layout {
    // SAFETY: `size_of::<RcBinary>() == 64`, `align_of::<RcBinary>() == 8`, and
    // `64 + 192 = 256` / `64 + 448 = 512` are non-zero multiples of 8.
    unsafe {
        std::alloc::Layout::from_size_align_unchecked(
            size_of::<RcBinary>() + INLINE_SLAB_CAPS[class],
            align_of::<RcBinary>(),
        )
    }
}

/// Sendable raw slab pointer wrapper preserving pointer provenance across threads.
struct SlabPtr(*mut u8);

// SAFETY: Pooled slabs are exclusively owned by the depot while stored here and are
// handed out to at most one thread at a time via `INLINE_DEPOT` mutex synchronization.
unsafe impl Send for SlabPtr {}

static INLINE_DEPOT: [Mutex<Vec<SlabPtr>>; 2] = [Mutex::new(Vec::new()), Mutex::new(Vec::new())];

struct InlineSlabPool([Vec<*mut u8>; 2]);

impl InlineSlabPool {
    const fn new() -> Self {
        Self([Vec::new(), Vec::new()])
    }
}

impl Drop for InlineSlabPool {
    fn drop(&mut self) {
        for (class, list) in self.0.iter_mut().enumerate() {
            if list.is_empty() {
                continue;
            }
            let layout = inline_slab_layout(class);
            let mut depot = INLINE_DEPOT[class].lock().unwrap_or_else(|e| e.into_inner());
            for ptr in list.drain(..) {
                if depot.len() < INLINE_POOL_DEPOT_MAX {
                    crate::account::allocations::cache_push(&mut depot, SlabPtr(ptr));
                } else {
                    unsafe { std::alloc::dealloc(ptr, layout) };
                }
            }
        }
    }
}

thread_local! {
    static INLINE_SLAB_TLS: RefCell<InlineSlabPool> = const { RefCell::new(InlineSlabPool::new()) };
}

#[inline]
fn alloc_inline_slab(class: usize) -> *mut u8 {
    let cached = INLINE_SLAB_TLS
        .try_with(|cell| {
            let mut pool = cell.borrow_mut();
            let list = &mut pool.0[class];
            if let Some(ptr) = list.pop() {
                return Some(ptr);
            }
            let mut depot = INLINE_DEPOT[class].lock().unwrap_or_else(|e| e.into_inner());
            let take = depot.len().min(INLINE_POOL_REFILL);
            if take == 0 {
                return None;
            }
            let split = depot.len() - take;
            for raw in depot.drain(split..) {
                crate::account::allocations::cache_push(list, raw.0);
            }
            list.pop()
        })
        .ok()
        .flatten();
    if let Some(ptr) = cached {
        return ptr;
    }
    unsafe { std::alloc::alloc(inline_slab_layout(class)) }
}

#[inline]
fn free_inline_slab(class: usize, ptr: *mut u8) {
    let pushed = INLINE_SLAB_TLS
        .try_with(|cell| {
            let mut pool = cell.borrow_mut();
            let list = &mut pool.0[class];
            if list.len() < INLINE_POOL_TLS_MAX {
                crate::account::allocations::cache_push(list, ptr);
                return;
            }
            let layout = inline_slab_layout(class);
            let mut depot = INLINE_DEPOT[class].lock().unwrap_or_else(|e| e.into_inner());
            let flush = list.len() / 2;
            let split = list.len() - flush;
            for p in list.drain(split..) {
                if depot.len() < INLINE_POOL_DEPOT_MAX {
                    crate::account::allocations::cache_push(&mut depot, SlabPtr(p));
                } else {
                    unsafe { std::alloc::dealloc(p, layout) };
                }
            }
            crate::account::allocations::cache_push(list, ptr);
        })
        .is_ok();
    if !pushed {
        let layout = inline_slab_layout(class);
        let mut depot = INLINE_DEPOT[class].lock().unwrap_or_else(|e| e.into_inner());
        if depot.len() < INLINE_POOL_DEPOT_MAX {
            crate::account::allocations::cache_push(&mut depot, SlabPtr(ptr));
        } else {
            unsafe { std::alloc::dealloc(ptr, layout) };
        }
    }
}

/// Invalid argument to a binary operation (mapped to `badarg` by callers).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BadArg;

impl From<crate::term::Refused> for BadArg {
    fn from(_: crate::term::Refused) -> Self {
        Self
    }
}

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
    /// Payload bytes are allocated contiguously immediately after `RcBinary` in a single allocation.
    Inline,
    /// A run of pages in the runtime's binary carriers (`crate::carrier`): every payload of at
    /// least one page, whoever builds it. `cap` is the run's size; `shard` and `slot` say which
    /// carrier holds it (`crate::carrier::Run`).
    Carrier { shard: u32, slot: u32 },
}

/// Published byte length of a refc binary, with an exclusive append bit.
#[repr(transparent)]
pub struct BinaryUsage(AtomicUsize);

impl BinaryUsage {
    // Rust-owned allocations have a capacity of at most isize::MAX bytes.
    const APPENDING: usize = 1 << (usize::BITS - 1);

    const fn new(size: usize) -> Self {
        Self(AtomicUsize::new(size))
    }

    #[inline]
    pub fn load(&self, order: AO) -> usize {
        self.0.load(order) & !Self::APPENDING
    }

    #[inline(always)]
    fn begin_append(&self, size: usize) -> Option<AppendReservation<'_>> {
        self.0
            .compare_exchange(size, size | Self::APPENDING, AO::AcqRel, AO::Relaxed)
            .ok()?;
        Some(AppendReservation {
            usage: self,
            end: size,
        })
    }
}

struct AppendReservation<'a> {
    usage: &'a BinaryUsage,
    end: usize,
}

impl Drop for AppendReservation<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        self.usage.0.store(self.end, AO::Release);
    }
}

/// Off-heap reference-counted binary payload (> 64 bytes, or NIF-allocated / resource binary).
/// Single source of truth shared by compiled BEAM code, GC MSO list, ETS, and `erl_nif` (`BinBlob`).
#[repr(C)]
pub struct RcBinary {
    pub hdr: OffHeapHeader,
    pub len: AbiUsize,
    pub cap: AbiUsize,
    pub data: AbiPtr<u8>,
    /// A term covering the published prefix of a Vec-owned payload may claim spare
    /// capacity with a compare-and-swap. Existing terms keep their own lengths.
    pub used: BinaryUsage,
    pub owner: BlobOwner,
}

const _: () = {
    assert!(size_of::<OffHeapHeader>() == 16);
    assert!(offset_of!(OffHeapHeader, refc) == 0);
    assert!(offset_of!(OffHeapHeader, destroy) == 8);

    #[cfg(target_pointer_width = "64")]
    assert!(size_of::<RcBinary>() == 64);
    assert!(offset_of!(RcBinary, hdr) == 0);
    assert!(offset_of!(RcBinary, len) == 16);
    assert!(offset_of!(RcBinary, cap) == 24);
    assert!(offset_of!(RcBinary, data) == RC_BINARY_DATA_OFFSET as usize);
    assert!(offset_of!(RcBinary, used) == 40);
    #[cfg(target_pointer_width = "64")]
    assert!(offset_of!(RcBinary, owner) == 48);
};

impl RcBinary {
    #[inline(always)]
    pub(crate) fn len(&self) -> usize {
        abi_slot::unpack(&self.len)
    }

    #[inline(always)]
    pub(crate) fn data(&self) -> *mut u8 {
        abi_slot::unpack(&self.data)
    }

    /// The bytes terms may name: the published length, which in-place appends grow past
    /// [`RcBinary::len`] (every constructor and `realloc` publish `len`; an append only grows it).
    #[inline]
    pub(crate) fn published(&self) -> usize {
        self.used.load(AO::Acquire)
    }

    /// Byte offset of `data..data + len` inside this binary. Inside the runtime a binary's bytes
    /// are named as (blob, offset, length), never by an address kept from elsewhere (a constructor
    /// such as [`RcBinary::from_vec`] may move the bytes); an address from outside (a NIF's
    /// `ErlNifBinary` or `SysIOVec`) becomes an offset here, once. A range outside the published
    /// bytes is a defect: fail-stop.
    pub(crate) fn offset_of(&self, data: *const u8, len: usize) -> usize {
        let (base, addr) = (self.data() as usize, data as usize);
        let off = addr.wrapping_sub(base);
        assert!(
            addr >= base && off.checked_add(len).is_some_and(|end| end <= self.published()),
            "binary range outside its blob"
        );
        off
    }

    #[inline(always)]
    pub(crate) fn cap(&self) -> usize {
        abi_slot::unpack(&self.cap)
    }

    /// Takes ownership of `v`; returns a binary with refcount 1. A buffer of at least a page
    /// and below OTP's single-block threshold is copied into a carrier run of its capacity
    /// (room for later appends included) and freed: payloads of that size never stay in the
    /// C allocator's arenas.
    pub fn from_vec(v: Vec<u8>) -> *mut RcBinary {
        // From OTP's single-block threshold on, the runtime's allocator already gave the
        // buffer a mapping of its own (`fatal::FailStop`): it is kept as it is.
        #[cfg(not(target_arch = "wasm32"))]
        if v.capacity() >= crate::sys::memory::binary_carriers().page()
            && v.capacity() < crate::carrier::SINGLE_BLOCK_THRESHOLD
        {
            let rc = Self::carrier(v.capacity(), v.len())
                .unwrap_or_else(|| crate::fatal::out_of_memory(v.capacity()));
            // SAFETY: the run holds at least `v.capacity()` bytes.
            unsafe { core::ptr::copy_nonoverlapping(v.as_ptr(), (*rc).data(), v.len()) };
            return rc;
        }
        LIVE_RC_BINARIES.add(1);
        let mut v = std::mem::ManuallyDrop::new(v);
        let rc = Box::new(RcBinary {
            hdr: OffHeapHeader::new(Self::destroy),
            len: abi_slot::pack(v.len()),
            cap: abi_slot::pack(v.capacity()),
            data: abi_slot::pack(v.as_mut_ptr()),
            used: BinaryUsage::new(v.len()),
            owner: BlobOwner::Vec,
        });
        let rc = Box::into_raw(rc);
        crate::account::binary_new(size_of::<RcBinary>() + v.capacity(), 0, [rc.cast(), v.as_mut_ptr()]);
        rc
    }

    /// An empty carrier-backed binary with refcount 1 and room for `capacity` bytes (at least
    /// a page): a read buffer that is filled in place and can become the binary of what was
    /// read as it is (its length published with [`RcBinary::realloc`]), with no copy. `None`
    /// when the memory is not there.
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn carrier_buffer(capacity: usize) -> Option<*mut RcBinary> {
        Self::carrier(capacity, 0)
    }

    /// The same without carriers: a `malloc`-backed binary.
    #[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
    pub(crate) fn carrier_buffer(capacity: usize) -> Option<*mut RcBinary> {
        let rc = Self::alloc(capacity)?;
        // SAFETY: just allocated, with one reference.
        unsafe { Self::realloc(rc, 0) };
        Some(rc)
    }

    /// A carrier-backed binary with refcount 1: a run of at least `capacity` bytes (at least a
    /// page), `len` of them published (uninitialized; the caller writes them). `None` when
    /// the memory is not there.
    #[cfg(not(target_arch = "wasm32"))]
    fn carrier(capacity: usize, len: usize) -> Option<*mut RcBinary> {
        if capacity > scope::WIDE_BYTES {
            // Whoever makes it goes on to fill it.
            scope::pass_bytes(capacity);
        }
        if crate::heap::storage::apart() && capacity < crate::carrier::SINGLE_BLOCK_THRESHOLD {
            return Self::malloced(capacity, len);
        }
        let run = crate::heap::storage::alloc_run(capacity)?;
        LIVE_RC_BINARIES.add(1);
        let rc = Box::into_raw(Box::new(RcBinary {
            hdr: OffHeapHeader::new(Self::destroy),
            len: abi_slot::pack(len),
            cap: abi_slot::pack(run.bytes),
            data: abi_slot::pack(run.ptr),
            used: BinaryUsage::new(len),
            owner: BlobOwner::Carrier {
                shard: run.shard,
                slot: run.slot,
            },
        }));
        let contained = crate::heap::storage::contained(run);
        crate::account::binary_new(size_of::<RcBinary>() + run.bytes, contained, [rc.cast()]);
        Some(rc)
    }

    /// A binary with refcount 1 over bytes that live as long as the program (a file in the
    /// executable's `.rodata`): they are never copied and never freed, only this header is.
    /// Nothing writes through `data`: in-place growth is for `Vec` and `Malloc` owners.
    pub fn from_static(bytes: &'static [u8]) -> *mut RcBinary {
        LIVE_RC_BINARIES.add(1);
        let rc = Box::into_raw(Box::new(RcBinary {
            hdr: OffHeapHeader::new(Self::destroy),
            len: abi_slot::pack(bytes.len()),
            cap: abi_slot::pack(bytes.len()),
            data: abi_slot::pack(bytes.as_ptr().cast_mut()),
            used: BinaryUsage::new(bytes.len()),
            owner: BlobOwner::Static,
        }));
        crate::account::binary_new(size_of::<RcBinary>(), 0, [rc.cast()]);
        rc
    }

    /// Allocates a `malloc`-backed binary with refcount 1 and `size` uninitialized bytes
    /// (`None` on OOM; safe for `enif_*` FFI entry points).
    pub fn alloc(size: usize) -> Option<*mut RcBinary> {
        #[cfg(not(target_arch = "wasm32"))]
        if size >= crate::sys::memory::binary_carriers().page() {
            return Self::carrier(size, size);
        }
        // Size 0 is bumped to 1 to get a unique non-null pointer.
        Self::malloced(size.max(1), size)
    }

    /// A `malloc`-backed binary with refcount 1 of `cap` bytes, `len` of them published.
    fn malloced(cap: usize, len: usize) -> Option<*mut RcBinary> {
        // SAFETY: plain malloc of at least one byte.
        let data = unsafe { crate::nif::sys::malloc(cap) } as *mut u8;
        if data.is_null() {
            return None;
        }
        LIVE_RC_BINARIES.add(1);
        let rc = Box::into_raw(Box::new(RcBinary {
            hdr: OffHeapHeader::new(Self::destroy),
            len: abi_slot::pack(len),
            cap: abi_slot::pack(cap),
            data: abi_slot::pack(data),
            used: BinaryUsage::new(len),
            owner: BlobOwner::Malloc,
        }));
        crate::account::binary_new(size_of::<RcBinary>() + cap, 0, [rc.cast()]);
        Some(rc)
    }

    /// Allocates a single-allocation inline binary (`[RcBinary | payload]`) with `len`
    /// uninitialized payload bytes. Payloads `<= 448 B` use the bounded thread-local slab pool
    /// (avoiding cross-thread allocator contention); larger payloads allocate directly.
    /// Payloads of at least a page are carrier runs. `None` only when `len` is beyond what can
    /// be allocated at all (the size overflows): memory that is not there ends the instance
    /// (`fatal::out_of_memory`, or the global allocator `fatal::FailStop`).
    pub fn try_alloc_inline_uninit(len: usize) -> Option<*mut RcBinary> {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let page = crate::sys::memory::binary_carriers().page();
            if len >= page {
                if len > isize::MAX as usize - page {
                    return None;
                }
                return Some(Self::carrier(len, len).unwrap_or_else(|| crate::fatal::out_of_memory(len)));
            }
        }
        let header_size = size_of::<RcBinary>();
        let (raw, cap, destroy): (*mut u8, usize, unsafe fn(*mut OffHeapHeader)) =
            if let Some(class) = inline_slab_class(len) {
                let raw = alloc_inline_slab(class);
                if raw.is_null() {
                    return None;
                }
                (raw, INLINE_SLAB_CAPS[class], Self::destroy_pooled)
            } else {
                let total = header_size.checked_add(len)?;
                let layout =
                    std::alloc::Layout::from_size_align(total, align_of::<RcBinary>()).ok()?;
                // SAFETY: `header_size == 64 > 0`, so `layout.size() > 0`.
                let raw = unsafe { std::alloc::alloc(layout) };
                if raw.is_null() {
                    return None;
                }
                (raw, len, Self::destroy_inline)
            };
        LIVE_RC_BINARIES.add(1);
        crate::account::binary_new(header_size + cap, 0, [raw]);
        let rc = raw.cast::<RcBinary>();
        // SAFETY: `raw` is aligned to `align_of::<RcBinary>()` and valid for `header_size + cap` bytes.
        unsafe {
            let data = raw.add(header_size);
            rc.write(RcBinary {
                hdr: OffHeapHeader::new(destroy),
                len: abi_slot::pack(len),
                cap: abi_slot::pack(cap),
                data: abi_slot::pack(data),
                used: BinaryUsage::new(len),
                owner: BlobOwner::Inline,
            });
        }
        Some(rc)
    }

    /// Copies `bytes` into a new single-allocation inline binary (`[RcBinary | payload]`),
    /// returning `None` on OOM or layout overflow. Halves allocator traffic vs `Box<RcBinary> + Vec`
    /// and keeps header + payload contiguous in cache.
    pub fn try_from_slice_inline(bytes: &[u8]) -> Option<*mut RcBinary> {
        let rc = Self::try_alloc_inline_uninit(bytes.len())?;
        crate::work::count(bytes.len(), crate::work::BYTES);
        if !bytes.is_empty() {
            // SAFETY: `(*rc).data()` is valid for `bytes.len()` writable bytes.
            unsafe {
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), (*rc).data(), bytes.len());
            }
        }
        Some(rc)
    }

    /// Copies `bytes` into a new single-allocation inline binary (panics on layout overflow or allocation failure).
    pub fn from_slice_inline(bytes: &[u8]) -> *mut RcBinary {
        Self::try_from_slice_inline(bytes).expect("binary size beyond the allocator's layout limit")
    }

    /// Copies `bytes` into a new `malloc`-backed binary (`None` on OOM).
    pub fn try_from_slice(bytes: &[u8]) -> Option<*mut RcBinary> {
        let b = Self::alloc(bytes.len())?;
        crate::work::count(bytes.len(), crate::work::BYTES);
        // SAFETY: freshly allocated with `bytes.len()` capacity.
        unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), (*b).data(), bytes.len()) };
        Some(b)
    }

    /// Copies `bytes` into a new binary for the runtime's own use: memory that is not there
    /// ends the instance ([`crate::fatal::out_of_memory`]). `enif_*` entry points use
    /// [`RcBinary::try_from_slice`], which returns `None` as OTP's do.
    pub fn from_slice(bytes: &[u8]) -> *mut RcBinary {
        Self::try_from_slice(bytes).unwrap_or_else(|| crate::fatal::out_of_memory(bytes.len()))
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
        let rc = Box::into_raw(Box::new(RcBinary {
            hdr: OffHeapHeader::new(Self::destroy),
            len: abi_slot::pack(size),
            cap: abi_slot::pack(size),
            data: abi_slot::pack(data as *mut u8),
            used: BinaryUsage::new(size),
            owner: BlobOwner::Resource(res),
        }));
        crate::account::binary_new(size_of::<RcBinary>(), 0, [rc.cast()]);
        rc
    }

    /// Grows/shrinks an unshared `malloc`'d binary in place (`enif_realloc_binary`). It can move or
    /// cut bytes a term names, so a second reference is a defect: fail-stop.
    ///
    /// # Safety
    /// `b` must be a live binary with refcount 1 (`BlobOwner::Malloc` or `Carrier` ownership).
    pub unsafe fn realloc(b: *mut RcBinary, size: usize) -> bool {
        assert_eq!(Self::refcount(b), 1, "realloc of a shared binary");
        let blob = &mut *b;
        #[cfg(not(target_arch = "wasm32"))]
        if let BlobOwner::Carrier { shard, slot } = blob.owner {
            if size > blob.cap() {
                let Some(run) = crate::heap::storage::alloc_run(size) else {
                    return false;
                };
                let keep = blob.len().min(size);
                core::ptr::copy_nonoverlapping(blob.data(), run.ptr, keep);
                let old = crate::carrier::Run { ptr: blob.data(), bytes: blob.cap(), shard, slot };
                let loose = |run: crate::carrier::Run| run.bytes - crate::heap::storage::contained(run);
                crate::account::binary_resized(run.bytes as i64 - old.bytes as i64, loose(run) as i64 - loose(old) as i64);
                crate::heap::storage::free_run(old);
                blob.data = abi_slot::pack(run.ptr);
                blob.cap = abi_slot::pack(run.bytes);
                blob.owner = BlobOwner::Carrier {
                    shard: run.shard,
                    slot: run.slot,
                };
            }
            blob.len = abi_slot::pack(size);
            blob.used.0.store(size, AO::Relaxed);
            return true;
        }
        if blob.owner != BlobOwner::Malloc {
            return false;
        }
        if size > blob.cap() {
            let p = crate::nif::sys::realloc(blob.data().cast(), size) as *mut u8;
            if p.is_null() {
                return false;
            }
            blob.data = abi_slot::pack(p);
            let grown = size as i64 - blob.cap() as i64;
            crate::account::binary_resized(grown, grown);
            blob.cap = abi_slot::pack(size);
        }
        blob.len = abi_slot::pack(size);
        blob.used.0.store(size, AO::Relaxed);
        true
    }

    /// Increments the reference count.
    ///
    /// # Safety
    /// `b` must be a live binary.
    pub unsafe fn inc(b: *mut RcBinary) {
        // Use `.cast()` rather than `&mut (*b).hdr` so pointer provenance stays valid
        // for the full `[RcBinary | payload]` allocation and no `&mut` aliases shared header.
        heap::offheap_incref(b.cast::<OffHeapHeader>());
    }

    /// Decrements the reference count, freeing the binary at zero.
    ///
    /// # Safety
    /// `b` must be a live binary and the caller must own one reference.
    pub unsafe fn dec(b: *mut RcBinary) {
        // Use `.cast()` rather than `&mut (*b).hdr` so `destroy_inline` retains full
        // allocation provenance when reading `cap` and deallocating `[RcBinary | payload]`.
        heap::offheap_decref(b.cast::<OffHeapHeader>());
    }

    /// Current reference count.
    ///
    /// # Safety
    /// `b` must be a live binary.
    pub unsafe fn refcount(b: *const RcBinary) -> usize {
        (*b).hdr.refc().load(AO::Acquire)
    }

    unsafe fn destroy(oh: *mut OffHeapHeader) {
        let rc = Box::from_raw(oh as *mut RcBinary);
        let payload = match rc.owner {
            BlobOwner::Vec | BlobOwner::Malloc | BlobOwner::Carrier { .. } => rc.cap(),
            _ => 0,
        };
        let contained = match rc.owner {
            #[cfg(not(target_arch = "wasm32"))]
            BlobOwner::Carrier { shard, slot } => {
                crate::heap::storage::contained(crate::carrier::Run { ptr: rc.data(), bytes: payload, shard, slot })
            }
            _ => 0,
        };
        crate::account::binary_drop(size_of::<RcBinary>() + payload, contained);
        match rc.owner {
            BlobOwner::Vec => drop(Vec::from_raw_parts(rc.data(), rc.len(), rc.cap())),
            BlobOwner::Malloc => crate::nif::sys::free(rc.data().cast()),
            BlobOwner::Resource(r) => crate::nif::resource::release(r),
            BlobOwner::Static => {}
            BlobOwner::Inline => unreachable!("inline RcBinary uses destroy_inline"),
            // Each run is freed exactly once: here, when the binary's last reference goes.
            #[cfg(not(target_arch = "wasm32"))]
            BlobOwner::Carrier { shard, slot } => {
                let run = crate::carrier::Run { ptr: rc.data(), bytes: rc.cap(), shard, slot };
                crate::heap::storage::free_run(run)
            }
            #[cfg(target_arch = "wasm32")]
            BlobOwner::Carrier { .. } => unreachable!("no carriers on Wasm"),
        }
        LIVE_RC_BINARIES.add(-1);
    }

    unsafe fn destroy_inline(oh: *mut OffHeapHeader) {
        let rc = oh.cast::<RcBinary>();
        let cap = (*rc).cap();
        let total = size_of::<RcBinary>() + cap;
        crate::account::binary_drop(total, 0);
        let layout = std::alloc::Layout::from_size_align_unchecked(total, align_of::<RcBinary>());
        std::alloc::dealloc(rc.cast(), layout);
        LIVE_RC_BINARIES.add(-1);
    }

    unsafe fn destroy_pooled(oh: *mut OffHeapHeader) {
        let rc = oh.cast::<RcBinary>();
        let cap = (*rc).cap();
        let class = if cap == INLINE_SLAB_CAPS[0] {
            0
        } else {
            debug_assert_eq!(cap, INLINE_SLAB_CAPS[1]);
            1
        };
        crate::account::binary_drop(size_of::<RcBinary>() + cap, 0);
        LIVE_RC_BINARIES.add(-1);
        free_inline_slab(class, rc.cast());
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
                unsafe { (*rc).data() },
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

/// Writes the canonical `HDR_HEAP_BIN` header word and `bit_size = byte_size * 8` into
/// `base[0..2]` and returns `(term, payload_words)`.
///
/// # Safety
/// - `byte_size <= crate::term::HEAP_BIN_LIMIT`.
/// - `base` must be 8-byte aligned and point to at least `2 + byte_size.div_ceil(8)` writable
///   words owned by the caller.
#[inline(always)]
unsafe fn write_heap_binary_header(base: *mut u64, byte_size: usize) -> (Eterm, usize) {
    debug_assert!(byte_size <= crate::term::HEAP_BIN_LIMIT);
    debug_assert!(base.is_aligned());
    let words = byte_size.div_ceil(8);
    *base = crate::term::header(abi::HDR_HEAP_BIN, 1 + words);
    *base.add(1) = (byte_size as u64) * 8;
    (Eterm::make_boxed(base), words)
}

/// Allocates an uninitialized canonical `HDR_HEAP_BIN` of `byte_size` bytes (`<= HEAP_BIN_LIMIT`),
/// returning `(term, data_ptr)` with `bit_size = byte_size * 8` in payload word 0 and the last
/// payload word zero-initialized so trailing padding bytes are deterministic.
#[inline(always)]
pub fn alloc_heap_binary<A: TermAlloc + ?Sized>(a: &mut A, byte_size: usize) -> (Eterm, *mut u8) {
    let words = byte_size.div_ceil(8);
    let p = a.alloc_words(2 + words);
    unsafe {
        let (term, _) = write_heap_binary_header(p, byte_size);
        if words > 0 {
            *p.add(1 + words) = 0;
        }
        (term, p.add(HEAP_BIN_DATA) as *mut u8)
    }
}

/// Finalizes a canonical `HDR_HEAP_BIN` whose `byte_size` bytes (`<= HEAP_BIN_LIMIT`) have
/// already been written into `base.add(2)`, zeroing any trailing padding bytes in the last word
/// and returning `(term, total_words)`.
///
/// # Safety
/// - `byte_size <= crate::term::HEAP_BIN_LIMIT`.
/// - `base` must be 8-byte aligned, with `base..base.add(2 + byte_size.div_ceil(8))` writable
///   nursery memory owned by the caller and `byte_size` initialized bytes at `base.add(2)`.
#[inline(always)]
pub(crate) unsafe fn commit_heap_binary(base: *mut u64, byte_size: usize) -> (Eterm, usize) {
    let (term, words) = write_heap_binary_header(base, byte_size);
    let rem = byte_size & 7;
    if rem != 0 {
        let dst = base.add(HEAP_BIN_DATA) as *mut u8;
        core::ptr::write_bytes(dst.add(byte_size), 0, 8 - rem);
    }
    (term, 2 + words)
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

#[inline]
pub fn bit_size(t: Eterm) -> u64 {
    if !t.is_boxed() {
        return 0;
    }
    match t.subtag() {
        abi::HDR_HEAP_BIN => t.word(0),
        abi::HDR_REFC_BIN => t.word(0).saturating_mul(8),
        abi::HDR_SUB_BIN => t.word(SUB_BIN_SIZE - 1),
        _ => 0,
    }
}

#[inline]
pub fn byte_size(t: Eterm) -> u64 {
    if !t.is_boxed() {
        return 0;
    }
    match t.subtag() {
        abi::HDR_HEAP_BIN => t.word(0).div_ceil(8),
        abi::HDR_REFC_BIN => t.word(0),
        abi::HDR_SUB_BIN => t.word(SUB_BIN_SIZE - 1).div_ceil(8),
        _ => 0,
    }
}

/// Zero-copy byte view when the bitstring is byte-aligned and a whole number of bytes.
/// Handles `HDR_HEAP_BIN`, 1-level `HDR_SUB_BIN -> HEAP/REFC`, and `HDR_REFC_BIN` directly
/// without entering `parts()`; deeper sub-binary chains fall back to `as_bytes_chain`.
#[inline]
pub fn as_bytes(t: Eterm) -> Option<&'static [u8]> {
    if !t.is_boxed() {
        return None;
    }
    match t.subtag() {
        abi::HDR_HEAP_BIN => {
            let bits = t.word(0);
            if bits & 7 != 0 {
                return None;
            }
            let len = (bits >> 3) as usize;
            Some(if len == 0 {
                &[]
            } else {
                unsafe {
                    core::slice::from_raw_parts(t.boxed_ptr().add(HEAP_BIN_DATA) as *const u8, len)
                }
            })
        }
        abi::HDR_SUB_BIN => {
            let size = t.word(SUB_BIN_SIZE - 1);
            let off = t.word(SUB_BIN_OFFSET - 1) & !MATCH_CTX_FLAG;
            if (size | off) & 7 == 0 {
                let orig = t.word_term(SUB_BIN_ORIG - 1);
                if orig.is_boxed() {
                    let base = match orig.subtag() {
                        abi::HDR_HEAP_BIN => unsafe {
                            orig.boxed_ptr().add(HEAP_BIN_DATA) as *const u8
                        },
                        abi::HDR_REFC_BIN => unsafe {
                            (*(orig.word(REFC_BIN_BLOB - 1) as *const RcBinary)).data()
                        },
                        _ => return as_bytes_chain(t),
                    };
                    let len = (size >> 3) as usize;
                    return Some(if len == 0 {
                        &[]
                    } else {
                        unsafe { core::slice::from_raw_parts(base.add((off >> 3) as usize), len) }
                    });
                }
            }
            as_bytes_chain(t)
        }
        abi::HDR_REFC_BIN => {
            let len = t.word(0) as usize;
            let rc = t.word(REFC_BIN_BLOB - 1) as *const RcBinary;
            Some(if len == 0 {
                &[]
            } else {
                unsafe { core::slice::from_raw_parts((*rc).data(), len) }
            })
        }
        _ => None,
    }
}

#[cold]
#[inline(never)]
fn as_bytes_chain(t: Eterm) -> Option<&'static [u8]> {
    let (b, off, size) = parts(t);
    if off % 8 != 0 || size % 8 != 0 {
        return None;
    }
    if size == 0 {
        return Some(&[]);
    }
    Some(unsafe { core::slice::from_raw_parts(b.add((off / 8) as usize), (size / 8) as usize) })
}

/// Whole bytes of a bitstring, with the bit offset of the first byte.
pub(crate) fn iolist_bytes(term: Eterm) -> Option<(&'static [u8], u32)> {
    if !term.is_bitstring() {
        return None;
    }
    let (base, offset, bit_len) = parts(term);
    if !bit_len.is_multiple_of(8) {
        return None;
    }
    if bit_len == 0 {
        return Some((&[], 0));
    }
    let shift = (offset % 8) as u32;
    let len = (bit_len / 8) as usize + usize::from(shift != 0);
    // For an unaligned whole-byte view, both edge bytes intersect the term.
    // Its validated range therefore covers this entire backing-byte span.
    let bytes = unsafe { core::slice::from_raw_parts(base.add((offset / 8) as usize), len) };
    Some((bytes, shift))
}

/// Use an aligned binary's existing storage and pack only when bytes cross bit boundaries.
/// A borrowed view is valid while the caller keeps the term live and its storage stationary.
#[inline]
pub(crate) fn borrow_or_pack(t: Eterm) -> std::borrow::Cow<'static, [u8]> {
    match as_bytes(t) {
        Some(bytes) => {
            // Whoever asks for them reads them.
            let refused = bytes.len() > scope::LONG_BYTES && !scope::pass_bytes(bytes.len());
            std::borrow::Cow::Borrowed(if refused { &[] } else { bytes })
        }
        None => std::borrow::Cow::Owned(to_bytes(t)),
    }
}

/// Borrow a whole-byte binary (`is_binary`) without copying when byte-aligned, or pack
/// shifted bits into an owned buffer when `bit_offset % 8 != 0`. Returns `None` if `t`
/// is not a whole-byte binary (`!t.is_binary()`).
///
/// Zero overhead on the aligned hot path: `as_bytes(t).is_some()` already guarantees
/// `t.is_binary()`, and unaligned/non-binary cases are isolated in a cold helper.
#[inline]
pub(crate) fn borrow_binary(t: Eterm) -> Option<std::borrow::Cow<'static, [u8]>> {
    if let Some(bytes) = as_bytes(t) {
        return Some(std::borrow::Cow::Borrowed(bytes));
    }
    borrow_unaligned_binary_cold(t)
}

#[cold]
#[inline(never)]
fn borrow_unaligned_binary_cold(t: Eterm) -> Option<std::borrow::Cow<'static, [u8]>> {
    if !t.is_binary() {
        return None;
    }
    Some(std::borrow::Cow::Owned(to_bytes(t)))
}

/// Exact byte length of a whole-byte binary (`is_binary`), or `None` if `t` is not a binary.
#[inline]
pub(crate) fn exact_byte_len(t: Eterm) -> Option<usize> {
    if !t.is_binary() {
        return None;
    }
    Some((bit_size(t) >> 3) as usize)
}

/// Read byte `idx` of a whole-byte binary in `O(1)` time with respect to payload length
/// (linear in sub-binary nesting depth), supporting both aligned and non-byte-aligned
/// sub-binaries without copying the full binary.
#[inline]
pub(crate) fn read_byte_at(t: Eterm, idx: usize) -> Option<u8> {
    if let Some(bytes) = as_bytes(t) {
        return bytes.get(idx).copied();
    }
    read_byte_at_unaligned_cold(t, idx)
}

#[cold]
#[inline(never)]
fn read_byte_at_unaligned_cold(t: Eterm, idx: usize) -> Option<u8> {
    if !t.is_binary() {
        return None;
    }
    let (base, off, size) = parts(t);
    if idx >= (size >> 3) as usize {
        return None;
    }
    Some(read_bits(base, off + (idx as u64) * 8, 8) as u8)
}

/// Copy `out.len()` bytes starting at byte offset `start` from a validated whole-byte binary
/// (`is_binary`) in `O(out.len())` time without copying bytes outside `[start, start + out.len())`.
#[cold]
#[inline(never)]
pub(crate) fn read_bytes_range_into(t: Eterm, start: usize, out: &mut [u8]) {
    let (base, off, size) = parts(t);
    assert!(size.is_multiple_of(8));
    assert!(start.saturating_add(out.len()) <= (size >> 3) as usize);
    let base_bit = off + (start as u64) * 8;
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = read_bits(base, base_bit + (i as u64) * 8, 8) as u8;
    }
}

/// Reads `n <= 64` bits MSB-first starting at absolute bit `off`.
///
/// `base` must cover the bits read (binary data pointers come from live binary terms).
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub fn read_bits(base: *const u8, off: u64, n: u32) -> u64 {
    if n == 0 {
        return 0;
    }
    let unused = 64 - n;
    // SAFETY: as above, for every byte that has one of the bits.
    let base = unsafe { base.add((off / 8) as usize) };
    let byte = |i: u32| u64::from(unsafe { *base.add(i as usize) });
    // The bits of the first byte that come before them go out at the top.
    let before = (off % 8) as u32;
    let end = before + n;
    if end <= 8 {
        return byte(0) << (56 + before) >> unused;
    }
    let (mut v, whole) = match end {
        64.. => (u64::from_be_bytes(unsafe { *base.cast() }), 8),
        32.. => (u64::from(u32::from_be_bytes(unsafe { *base.cast() })), 4),
        _ => (0, 0),
    };
    for i in whole..end / 8 {
        v = v << 8 | byte(i);
    }
    let rest = end % 8;
    if rest > 0 {
        v = v << rest | byte(end / 8) >> (8 - rest);
    }
    v << unused >> unused
}

/// Bytes of the bitstring; trailing partial bits are left-aligned in the last byte. None at all if
/// the scope has no room for them, which ends it.
pub fn to_bytes(t: Eterm) -> Vec<u8> {
    if let Some(s) = as_bytes(t) {
        if s.len() > scope::WIDE_BYTES && !scope::has_room(s.len()) {
            return Vec::new();
        }
        crate::work::count(s.len(), crate::work::BYTES);
        return s.to_vec();
    }
    let (b, off, size) = parts(t);
    let bytes = size.div_ceil(8) as usize;
    if bytes > scope::WIDE_BYTES && !(scope::has_room(bytes) && scope::pass(bytes / 8)) {
        return Vec::new();
    }
    crate::work::after_pass(bytes, crate::work::BYTES, bytes > scope::WIDE_BYTES);
    let mut out = Vec::with_capacity(bytes);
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

/// The order of the bytes of two binaries. As in all that follow, they differ if the scope ends (`term::cmp_walk`).
#[inline]
pub(crate) fn cmp_bytes(a: &[u8], b: &[u8]) -> Ordering {
    let n = a.len().min(b.len());
    if n > scope::LONG_BYTES && !scope::pass_bytes(n) {
        return Ordering::Less;
    }
    a.cmp(b)
}

#[inline]
pub(crate) fn eq_bytes(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && (a.len() <= scope::LONG_BYTES || scope::pass_bytes(a.len())) && a == b
}

pub fn cmp_bitstrings(a: Eterm, b: Eterm) -> Ordering {
    cmp_bits::<false>(a, b)
}

pub(crate) fn cmp_bits<const COUNT: bool>(a: Eterm, b: Eterm) -> Ordering {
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
            if COUNT && n >= crate::work::SCAN_BYTES {
                for (a, b) in xa.chunks(4096).zip(xb.chunks(4096)) {
                    crate::work::count(a.len(), crate::work::SCAN_BYTES);
                    let o = a.cmp(b);
                    if o != Ordering::Equal {
                        return o;
                    }
                }
            } else {
                let o = cmp_bytes(xa, xb);
                if o != Ordering::Equal {
                    return o;
                }
            }
            i = n as u64 * 8;
        }
    }
    if i < sa.min(sb) {
        let o = cmp_shifted::<COUNT>((ba, oa + i), (bb, ob + i), sa.min(sb) - i);
        if o != Ordering::Equal {
            return o;
        }
    }
    sa.cmp(&sb)
}

/// The order of `n` bits that are not all on whole bytes.
#[inline(never)]
fn cmp_shifted<const COUNT: bool>((ba, oa): (*const u8, u64), (bb, ob): (*const u8, u64), n: u64) -> Ordering {
    // They take much longer than what is compared as it is, so whole words of them always count.
    let words = (n / 64) as usize;
    if !COUNT && words > 0 && !scope::pass(words) {
        return Ordering::Less;
    }
    for i in (0..n).step_by(64) {
        if COUNT && i.is_multiple_of(8 * crate::work::SCAN_BYTES as u64) && n - i >= 8 * crate::work::SCAN_BYTES as u64 {
            crate::account::charge_running(None, 1);
        }
        let k = (n - i).min(64) as u32;
        let (x, y) = (read_bits(ba, oa + i, k), read_bits(bb, ob + i, k));
        if x != y {
            return x.cmp(&y);
        }
    }
    Ordering::Equal
}

#[inline]
pub(crate) fn eq_bitstrings(a: Eterm, b: Eterm) -> bool {
    match (as_bytes(a), as_bytes(b)) {
        (Some(a), Some(b)) => eq_bytes(a, b),
        _ => cmp_bitstrings(a, b) == Ordering::Equal,
    }
}

/// The characters of `t` if it is a non-empty proper list of printable ones up to `last`.
pub fn printable_charlist(t: Eterm, last: char) -> Option<impl Iterator<Item = char>> {
    let char_of = |c: Eterm| char::from_u32(u32::try_from(c.as_small()?).ok()?);
    let is_printable = |ch: char| matches!(ch, '\n' | '\t' | ' '..='~') || ch >= '\u{A0}' && ch <= last && ch != '\u{FFFD}';
    let (mut cur, mut count) = (t, 0);
    while cur.is_cons() && char_of(cur.head()).is_some_and(is_printable) {
        cur = cur.tail();
        count += 1;
    }
    (crate::scope::pass_wide(count) && count > 0 && cur.is_nil()).then(|| t.list_iter().filter_map(char_of))
}

// ------------------------------------------------------------------------------------------
// iolists
// ------------------------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum IolistSizeError {
    BadArg,
    Overflow,
    /// More than the allowed list cells: measure preemptibly instead.
    Long,
}

impl From<crate::term::Refused> for IolistSizeError {
    fn from(_: crate::term::Refused) -> Self {
        Self::BadArg
    }
}

/// Validate iodata of at most `max_cells` list cells and measure its byte length without
/// reading binary contents: the quick first look of `iolist_size/1` (`bulk::iolist_size`).
pub(crate) fn iolist_size(t: Eterm, max_cells: usize) -> Result<(u128, usize), IolistSizeError> {
    use IolistSizeError::{BadArg, Long, Overflow};

    #[inline(always)]
    fn binary_bytes_checked(bin: Eterm) -> Result<u64, IolistSizeError> {
        if !bin.is_boxed() {
            return Err(BadArg);
        }
        match bin.subtag() {
            abi::HDR_HEAP_BIN => {
                let bits = bin.word(0);
                if (bits & 7) != 0 {
                    return Err(BadArg);
                }
                Ok(bits >> 3)
            }
            abi::HDR_REFC_BIN => Ok(bin.word(0)),
            abi::HDR_SUB_BIN => {
                let bits = bin.word(SUB_BIN_SIZE - 1);
                if (bits & 7) != 0 {
                    return Err(BadArg);
                }
                Ok(bits >> 3)
            }
            _ => Err(BadArg),
        }
    }

    #[inline(always)]
    fn add_bytes(lo: &mut u64, hi: &mut u64, delta: u64) -> Result<(), IolistSizeError> {
        let (next, carry) = lo.overflowing_add(delta);
        *lo = next;
        if carry {
            *hi = hi.checked_add(1).ok_or(Overflow)?;
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn iolist_size_nested(
        mut cur: Eterm,
        first_tail: Eterm,
        mut size: u64,
        mut overflow_hi: u64,
        mut cells: usize,
        max_cells: usize,
    ) -> Result<(u128, usize), IolistSizeError> {
        let mut tails = crate::term::InlineStack::new();
        if !first_tail.is_nil() {
            tails.push(first_tail)?;
        }
        loop {
            while cur.is_cons() {
                if cells == max_cells {
                    return Err(Long);
                }
                cells += 1;
                let head = cur.head();
                cur = cur.tail();
                if head.is_boxed() {
                    add_bytes(&mut size, &mut overflow_hi, binary_bytes_checked(head)?)?;
                } else if let Some(byte) = head.as_small() {
                    u8::try_from(byte).map_err(|_| BadArg)?;
                    add_bytes(&mut size, &mut overflow_hi, 1)?;
                } else if head.is_cons() {
                    if !cur.is_nil() {
                        tails.push(cur)?;
                    }
                    cur = head;
                } else if !head.is_nil() {
                    return Err(BadArg);
                }
            }
            if !cur.is_nil() {
                add_bytes(&mut size, &mut overflow_hi, binary_bytes_checked(cur)?)?;
            }
            let Some(next) = tails.pop() else {
                return Ok((u128::from(size) | (u128::from(overflow_hi) << 64), cells));
            };
            cur = next;
        }
    }

    if t.is_nil() {
        return Ok((0, 0));
    }
    if t.is_boxed() {
        return Ok((u128::from(binary_bytes_checked(t)?), 0));
    }
    if !t.is_cons() {
        return Err(BadArg);
    }

    // Zero-setup flat fast path: avoids initializing `InlineStack` for flat lists of
    // binaries/bytes (the common case for framed I/O).
    let mut size: u64 = 0;
    // The cell bound is counted once per two cells, keeping this loop as tight as it was
    // without one.
    let mut pairs = max_cells / 2;
    let mut overflow_hi: u64 = 0;
    let mut cur = t;
    macro_rules! cell {
        () => {{
            let head = cur.head();
            cur = cur.tail();
            if head.is_boxed() {
                add_bytes(&mut size, &mut overflow_hi, binary_bytes_checked(head)?)?;
            } else if let Some(byte) = head.as_small() {
                u8::try_from(byte).map_err(|_| BadArg)?;
                add_bytes(&mut size, &mut overflow_hi, 1)?;
            } else if head.is_cons() {
                let cells = 2 * (max_cells / 2 - pairs);
                return iolist_size_nested(head, cur, size, overflow_hi, cells, max_cells);
            } else if !head.is_nil() {
                return Err(BadArg);
            }
        }};
    }
    while cur.is_cons() {
        if pairs == 0 {
            return Err(Long);
        }
        pairs -= 1;
        cell!();
        if !cur.is_cons() {
            break;
        }
        cell!();
    }
    if !cur.is_nil() {
        add_bytes(&mut size, &mut overflow_hi, binary_bytes_checked(cur)?)?;
    }
    Ok((u128::from(size) | (u128::from(overflow_hi) << 64), 2 * (max_cells / 2 - pairs)))
}

/// Flattens iodata into `out`, rejecting non-byte-aligned bit lengths.
pub fn flatten_iolist(t: Eterm, out: &mut Vec<u8>) -> Result<(), BadArg> {
    match scope::confined() {
        None => flatten_walk(t, out, Free),
        Some(confined) => (confined.flatten)(t, out),
    }
}

/// [`flatten_iolist`] in a scope with a limit.
pub(crate) fn flatten_metered(t: Eterm, out: &mut Vec<u8>) -> Result<(), BadArg> {
    flatten_walk(t, out, Meter::new())
}

/// By how many bytes the buffer of `out` grows when `more` are appended.
#[inline]
pub(crate) fn growth<T>(out: &Vec<T>, more: usize) -> usize {
    match out.len().saturating_add(more) {
        len if len <= out.capacity() => 0,
        len => (len.max(out.capacity().saturating_mul(2)) - out.capacity()).saturating_mul(size_of::<T>()),
    }
}

fn flatten_walk<W: Walk>(t: Eterm, out: &mut Vec<u8>, mut walk: W) -> Result<(), BadArg> {
    let mut cur = t;
    let mut tails = crate::term::InlineStack::new();
    loop {
        while cur.is_cons() {
            if !walk.words(2) {
                return Err(BadArg);
            }
            let h = cur.head();
            cur = cur.tail();
            if let Some(b) = h.as_small() {
                let byte = u8::try_from(b).map_err(|_| BadArg)?;
                if !walk.room(growth(out, 1)) {
                    return Err(BadArg);
                }
                out.push(byte);
            } else if !h.is_nil() {
                if !cur.is_nil() {
                    tails.push(cur)?;
                }
                cur = h;
            }
        }
        if !cur.is_nil() {
            if !cur.is_binary() {
                return Err(BadArg);
            }
            let size = byte_size(cur) as usize;
            if !walk.words(size / 8) || !walk.room(growth(out, size)) {
                return Err(BadArg);
            }
            if let Some(bytes) = as_bytes(cur) {
                out.extend_from_slice(bytes);
            } else {
                let (base, offset, size) = parts(cur);
                out.extend((0..size / 8).map(|i| read_bits(base, offset + i * 8, 8) as u8));
            }
        }
        let Some(next) = tails.pop() else {
            return Ok(());
        };
        cur = next;
    }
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
        if n == 0 {
            return;
        }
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

    /// Writes integer `t` (small or bignum) as `size` bits (two's complement).
    pub fn put_integer(&mut self, t: Eterm, size: u64, little: bool) {
        integer_chunks(t, size, little, |v, n| self.put_bits(v, n));
    }

    pub fn put_utf8(&mut self, cp: u32) -> bool {
        let Some(c) = char::from_u32(cp) else {
            return false;
        };
        let (value, bits) = utf8_bits(c);
        self.put_bits(value, bits);
        true
    }

    pub fn put_utf16(&mut self, cp: u32, little: bool) -> bool {
        let Some(c) = char::from_u32(cp) else {
            return false;
        };
        let (value, bits) = utf16_bits(c, little);
        self.put_bits(value, bits);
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

/// Emits integer chunks in the same order for aligned and bit-level writers.
fn integer_chunks(t: Eterm, size: u64, little: bool, mut emit: impl FnMut(u64, u32)) {
    use crate::term::{boxed_view, BoxedView};

    let small = t.as_small().unwrap_or(0);
    let (limbs, negative_word) = if t.is_bignum() {
        match boxed_view(t) {
            BoxedView::Bignum { neg, limbs } => {
                let first_nonzero = if neg {
                    limbs.iter().position(|&w| w != 0)
                } else {
                    None
                };
                (Some(limbs), first_nonzero)
            }
            _ => (None, None),
        }
    } else {
        (None, None)
    };
    let word = |i: usize| {
        if let Some(limbs) = limbs {
            let w = limbs.get(i).copied().unwrap_or(0);
            match negative_word {
                Some(first) if i == first => w.wrapping_neg(),
                Some(first) if i > first => !w,
                _ => w,
            }
        } else if i == 0 {
            small as u64
        } else {
            (small >> 63) as u64
        }
    };
    if !little && size <= 64 {
        emit(word(0), size as u32);
        return;
    }
    // `size` is an integer segment's, whose byte count `parse` checked fits `usize`.
    let full_words = (size / 64) as usize;
    let tail_bytes = (size % 64 / 8) as u32;
    let partial = (size % 8) as u32;
    let tail = word(full_words);
    let partial_word = tail >> (tail_bytes * 8);
    if little {
        for i in 0..full_words {
            emit(word(i).swap_bytes(), 64);
        }
        if tail_bytes != 0 {
            emit(tail.swap_bytes() >> ((8 - tail_bytes) * 8), tail_bytes * 8);
        }
        if partial != 0 {
            emit(partial_word, partial);
        }
    } else {
        if partial != 0 {
            emit(partial_word, partial);
        }
        if tail_bytes != 0 {
            emit(tail, tail_bytes * 8);
        }
        for i in (0..full_words).rev() {
            emit(word(i), 64);
        }
    }
}

fn utf8_bits(c: char) -> (u64, u32) {
    let mut buf = [0u8; 4];
    let bytes = c.encode_utf8(&mut buf).as_bytes();
    let value = bytes
        .iter()
        .fold(0, |value, &b| (value << 8) | u64::from(b));
    (value, (bytes.len() as u32) * 8)
}

fn utf16_bits(c: char, little: bool) -> (u64, u32) {
    let mut buf = [0u16; 2];
    let words = c.encode_utf16(&mut buf);
    let value = words.iter().fold(0, |value, &w| {
        (value << 16) | u64::from(if little { w.swap_bytes() } else { w })
    });
    (value, (words.len() as u32) * 16)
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
/// The size is the literal default (`all` for a whole binary, `undefined` for UTF segments),
/// marked by the compiler from the instruction operand (`beamc_core::ssa::BS_FLAG_DEFAULT_SIZE`);
/// a size *value* is never read as the default.
pub const BS_FLAG_DEFAULT_SIZE: u32 = 8;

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

pub(crate) struct OwnedRcBinary(*mut RcBinary);

impl OwnedRcBinary {
    /// Retains a ProcBin independently of the sender's boxed term.
    pub(crate) fn retain_term(term: Eterm) -> Option<(Self, usize)> {
        if !term.is_boxed() || term.subtag() != abi::HDR_REFC_BIN {
            return None;
        }
        let rc = term.word(REFC_BIN_BLOB - 1) as *mut RcBinary;
        // SAFETY: the ProcBin still owns a live reference while the sender copies it.
        unsafe { RcBinary::inc(rc) };
        Some((Self(rc), term.word(0) as usize))
    }

    #[inline(always)]
    pub(crate) fn into_raw(self) -> *mut RcBinary {
        let p = self.0;
        core::mem::forget(self);
        p
    }
}

impl Drop for OwnedRcBinary {
    fn drop(&mut self) {
        // SAFETY: `self.0` owns one refcount on a live `RcBinary`.
        unsafe { RcBinary::dec(self.0) };
    }
}

pub(crate) enum BsOutput {
    Inline {
        buf: [MaybeUninit<u8>; crate::term::HEAP_BIN_LIMIT],
        len: usize,
    },
    Refc(OwnedRcBinary),
    Owned(BitWriter),
    /// `original`, `from` bytes long, extended in place to `len` bytes.
    Appended {
        original: Eterm,
        from: usize,
        len: usize,
    },
}

impl BsOutput {
    #[inline(always)]
    pub(crate) fn finish(self, a: &mut (impl TermAlloc + ?Sized)) -> Eterm {
        match self {
            Self::Inline { buf, len } => {
                // SAFETY: `buf[..len]` was initialized by `bs_prepare`.
                let bytes = unsafe { core::slice::from_raw_parts(buf.as_ptr().cast::<u8>(), len) };
                heap::make_binary(a, bytes)
            }
            Self::Refc(owned) => {
                let rc = owned.into_raw();
                let len = unsafe { (*rc).len() };
                heap::make_refc_binary(a, rc, len)
            }
            Self::Owned(w) => w.finish(a),
            Self::Appended { original, from, len } => {
                let rc = original.word(REFC_BIN_BLOB - 1) as *mut RcBinary;
                unsafe { RcBinary::inc(rc) };
                // Charge the process only for the words the append added, as OTP's
                // `update_wb_overhead` (erl_bits.c) does: the buffer's first `from` bytes
                // were charged when the binary this one extends was made. Charging every
                // append its whole length added up to the square of the final size.
                heap::make_refc_binary_charged(a, rc, len, (len / 8 - from / 8) * 8)
            }
        }
    }
}

/// Why a bitstring construction failed: invalid segments (`badarg`) or a result larger than
/// any size the runtime can represent (`system_limit`). Memory that is not there for a
/// result of a representable size ends the instance (`fatal::out_of_memory`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BsError {
    BadArg,
    SystemLimit,
}

impl From<BadArg> for BsError {
    fn from(_: BadArg) -> Self {
        Self::BadArg
    }
}

/// Builds a bitstring from segments.
pub fn bs_create<A: TermAlloc + ?Sized>(a: &mut A, segs: &[BsSegment]) -> Result<Eterm, BsError> {
    Ok(bs_prepare(segs.iter().copied().map(|s| Ok(RawSegment::Term(s))))?.finish(a))
}

/// A construction segment as the caller hands it over, before any of it is read: a term
/// segment, or a string literal of compiled code (with its unit).
#[derive(Clone, Copy)]
pub(crate) enum RawSegment {
    Term(BsSegment),
    Literal(&'static [u8], u32),
    /// The binary an `append` / `private_append` construction extends, taken whole.
    Append(BsSegment),
}

/// OTP's size pass of a construction (`emit_i_bs_create_bin`, `jit/x86/instr_bs.cpp`): the size
/// of every segment is computed, in order, before any segment is written. An error found there
/// is the construction's error even when an earlier segment's value is wrong too:
/// - a size operand that is not a non-negative small (`system_limit` for a positive bignum and
///   for a bit count past a signed 64-bit number, `badarg` otherwise);
/// - a whole binary (`all`) that is not a bitstring (whether it is a multiple of its unit is
///   checked as it is written, `beam_jit_bs_put_binary_all`);
/// - a UTF-8 or UTF-32 value that is not a code point (UTF-16 values are checked as they are
///   written, as in OTP);
/// - a total size past `u64` (`system_limit`; OTP adds the sizes unchecked, see
///   `docs/OTP29_CONFORMANCE.md`).
///
/// The binary an append extends is not sized there: OTP checks it when it appends. Value errors
/// (a float size other than 16 / 32 / 64, an integer or float value of the wrong type, a binary
/// shorter than its size or not a multiple of its unit) come after, from
/// [`EncodedSegment::parse`].
fn bs_size_pass(segs: impl Iterator<Item = Result<RawSegment, BsError>>) -> Result<(), BsError> {
    let mut total: u64 = 0;
    for s in segs {
        let s = match s? {
            RawSegment::Term(s) => s,
            RawSegment::Append(_) => continue,
            RawSegment::Literal(bytes, _) => {
                let bits = (bytes.len() as u64).checked_mul(8).ok_or(BsError::BadArg)?;
                total = total.checked_add(bits).ok_or(BsError::SystemLimit)?;
                continue;
            }
        };
        let explicit = EncodedSegment::explicit_bits(&s)?;
        let bits = match s.kind {
            BS_BINARY if explicit.is_none() => {
                let v = Eterm(s.value);
                if !v.is_bitstring() {
                    return Err(BsError::BadArg);
                }
                bit_size(v)
            }
            BS_UTF8 | BS_UTF32 => {
                code_point(Eterm(s.value))?;
                0
            }
            _ => explicit.unwrap_or(0),
        };
        total = total.checked_add(bits).ok_or(BsError::SystemLimit)?;
    }
    Ok(())
}

fn code_point(v: Eterm) -> Result<char, BadArg> {
    v.as_small()
        .and_then(|n| u32::try_from(n).ok())
        .and_then(char::from_u32)
        .ok_or(BadArg)
}

fn parse_segment(s: Result<RawSegment, BsError>) -> Result<EncodedSegment, BsError> {
    match s? {
        RawSegment::Term(s) | RawSegment::Append(s) => EncodedSegment::parse(s),
        RawSegment::Literal(bytes, unit) => Ok(EncodedSegment::literal(bytes, unit)?),
    }
}

/// Reads and validates immutable inputs before allocating the result on the process heap:
/// first OTP's size pass over every segment ([`bs_size_pass`]), then each segment's value.
#[inline(always)]
pub(crate) fn bs_prepare(
    segs: impl Iterator<Item = Result<RawSegment, BsError>> + Clone,
) -> Result<BsOutput, BsError> {
    bs_size_pass(segs.clone())?;
    let mut inputs = segs.map(parse_segment);
    let first = match inputs.next() {
        Some(first) => first?,
        None => {
            return Ok(BsOutput::Inline {
                buf: [MaybeUninit::uninit(); crate::term::HEAP_BIN_LIMIT],
                len: 0,
            });
        }
    };
    if let EncodedSegment::WholeRefc(bin, size) = first {
        if let Some(out) = bs_append(bin, size, inputs.clone())? {
            return Ok(out);
        }
    }
    // Fast path for byte-aligned binary construction (e.g. `<<"MSG ", rest/binary>>`,
    // `<<"PUBOK ", id/binary, "\n">>`): validate all segments and compute exact total size,
    // then write directly into a stack buffer (<= 64 B) or single inline/pooled `RcBinary`
    // (> 64 B) with zero intermediate `Vec` / `Box` allocations.
    if first.bits().is_multiple_of(8) {
        let first_len = first.len_bytes();
        let mut total_bits = first.bits();
        let mut all_aligned = true;
        for input in inputs.clone() {
            let seg = input?;
            let bits = seg.bits();
            if !bits.is_multiple_of(8) {
                all_aligned = false;
                break;
            }
            total_bits = total_bits.checked_add(bits).ok_or(BsError::SystemLimit)?;
        }
        if all_aligned {
            let total_bytes = byte_len(total_bits)?;
            if total_bytes <= crate::term::HEAP_BIN_LIMIT {
                let mut buf = [MaybeUninit::uninit(); crate::term::HEAP_BIN_LIMIT];
                first.write_bytes(&mut buf[..first_len]);
                let mut off = first_len;
                for input in inputs {
                    let seg = input?;
                    let n = seg.len_bytes();
                    seg.write_bytes(&mut buf[off..off + n]);
                    off += n;
                }
                debug_assert_eq!(off, total_bytes);
                return Ok(BsOutput::Inline {
                    buf,
                    len: total_bytes,
                });
            }
            if total_bytes > scope::WIDE_BYTES && !scope::has_room(total_bytes) {
                return Err(BsError::SystemLimit);
            }
            if let Some(rc) = RcBinary::try_alloc_inline_uninit(total_bytes) {
                crate::work::count(total_bytes, crate::work::BYTES);
                let owned = OwnedRcBinary(rc);
                // SAFETY: `(*rc).data()` has `total_bytes` writable uninitialized bytes, and
                // `owned` releases the allocation on any early `?` or panic path.
                let dst = unsafe {
                    core::slice::from_raw_parts_mut((*owned.0).data().cast::<MaybeUninit<u8>>(), total_bytes)
                };
                first.write_bytes(&mut dst[..first_len]);
                let mut off = first_len;
                for input in inputs {
                    let seg = input?;
                    let n = seg.len_bytes();
                    seg.write_bytes(&mut dst[off..off + n]);
                    off += n;
                }
                debug_assert_eq!(off, total_bytes);
                return Ok(BsOutput::Refc(owned));
            }
            return Err(BsError::SystemLimit);
        }
    }
    // Not byte-aligned: size the whole result first and allocate it once, as OTP does, so a
    // huge construction fails (or ends the instance) before writing anything.
    let mut total_bits = first.bits();
    for input in inputs.clone() {
        total_bits = total_bits.checked_add(input?.bits()).ok_or(BsError::SystemLimit)?;
    }
    let mut w = BitWriter::default();
    if !scope::has_room(byte_len(total_bits)?) {
        return Err(BsError::SystemLimit);
    }
    w.bytes
        .try_reserve_exact(byte_len(total_bits)?)
        .map_err(|_| BsError::SystemLimit)?;
    crate::work::count(byte_len(total_bits)?, crate::work::SCAN_BYTES);
    first.write_bits(&mut w);
    for input in inputs {
        input?.write_bits(&mut w);
    }
    Ok(BsOutput::Owned(w))
}

/// Appends into the exclusively reserved suffix when aligned data fits there.
#[inline(always)]
fn bs_append(
    bin: Eterm,
    size: usize,
    tail: impl Iterator<Item = Result<EncodedSegment, BsError>> + Clone,
) -> Result<Option<BsOutput>, BsError> {
    let rc = bin.word(REFC_BIN_BLOB - 1) as *mut RcBinary;
    // The source term keeps rc live. The reservation grants sole access to its
    // unpublished suffix. It publishes the resulting length only after success
    // and restores the old length on error or fallback.
    unsafe {
        // A carrier run's spare bytes take appends as a Vec's spare capacity does; past the
        // run, `copy_append` makes a new binary.
        if matches!((*rc).owner, BlobOwner::Vec | BlobOwner::Carrier { .. }) && size < (*rc).cap() {
            if let Some(mut reservation) = (*rc).used.begin_append(size) {
                let dst =
                    core::slice::from_raw_parts_mut((*rc).data().add(size).cast(), (*rc).cap() - size);
                if let Some(written) = write_aligned_tail(tail.clone(), dst)? {
                    crate::work::count(written, crate::work::BYTES);
                    let len = size + written;
                    reservation.end = len;
                    return Ok(Some(BsOutput::Appended { original: bin, from: size, len }));
                }
            }
        }
    }
    copy_append(bin, size, tail)
}

/// Grow once into the final buffer. Bit segments that together make whole bytes
/// retain amortized append growth through the bit writer.
#[cold]
fn copy_append(
    bin: Eterm,
    size: usize,
    tail: impl Iterator<Item = Result<EncodedSegment, BsError>> + Clone,
) -> Result<Option<BsOutput>, BsError> {
    let mut tail_bits = 0u64;
    let mut all_aligned = true;
    for input in tail.clone() {
        let bits = input?.bits();
        all_aligned &= bits.is_multiple_of(8);
        tail_bits = tail_bits.checked_add(bits).ok_or(BsError::SystemLimit)?;
    }
    if !tail_bits.is_multiple_of(8) {
        return Ok(None);
    }
    let extra = byte_len(tail_bits)?;
    let bits = (size as u64)
        .checked_mul(8)
        .and_then(|b| b.checked_add(tail_bits))
        .ok_or(BsError::SystemLimit)?;
    let total = byte_len(bits)?;
    if !scope::has_room(total) {
        return Err(BsError::SystemLimit);
    }
    let packed = if all_aligned {
        None
    } else {
        // An unaligned intermediate segment may still end the tail on a byte boundary.
        let mut packed = BitWriter::default();
        packed
            .bytes
            .try_reserve_exact(extra)
            .map_err(|_| BsError::SystemLimit)?;
        for input in tail.clone() {
            input?.write_bits(&mut packed);
        }
        if let Some(len) = append_packed_tail(bin, size, &packed.bytes) {
            return Ok(Some(BsOutput::Appended { original: bin, from: size, len }));
        }
        Some(packed.bytes)
    };
    let rc = bin.word(REFC_BIN_BLOB - 1) as *mut RcBinary;
    let mut bytes = Vec::new();
    // Room for later appends to grow in place: twice the result, on every target (amortized
    // doubling, as native targets always had; Wasm's former 4 MiB cap copied the whole binary
    // every 4 MiB, and reached no larger a binary in 128 MiB of linear memory). OTP grows by
    // 1.2x past 16 MiB (`GROW_PROC_BIN_SIZE`, `erl_bits.c:72-73`), which measured about 2.2x
    // slower natively; the factor is not observable.
    let roomy = total.saturating_mul(2).clamp(256, isize::MAX as usize).min(scope::room().max(total));
    let roomy_reserved = {
        let _trying = crate::fatal::TryAlloc::begin();
        bytes.try_reserve_exact(roomy)
    };
    if roomy_reserved.is_err() {
        // Without the room for later appends. Only a size beyond what a `Vec` can hold fails
        // here (`system_limit`): memory that is not there ends the instance.
        bytes
            .try_reserve_exact(total)
            .map_err(|_| BsError::SystemLimit)?;
    }
    if size != 0 {
        // Only an initialized prefix is read, even if another process is appending.
        bytes.extend_from_slice(unsafe { core::slice::from_raw_parts((*rc).data(), size) });
    }
    let dst = &mut bytes.spare_capacity_mut()[..extra];
    if let Some(packed) = packed {
        copy_bytes(&packed, dst);
    } else if write_aligned_tail(tail, dst)? != Some(extra) {
        return Err(BsError::BadArg);
    }
    // The prefix and every appended byte have now been initialized.
    crate::work::count(total, crate::work::BYTES);
    unsafe { bytes.set_len(total) };
    Ok(Some(BsOutput::Owned(BitWriter { bytes, bits })))
}

#[cold]
fn append_packed_tail(bin: Eterm, size: usize, packed: &[u8]) -> Option<usize> {
    let rc = bin.word(REFC_BIN_BLOB - 1) as *mut RcBinary;
    let len = size.checked_add(packed.len())?;
    // A successful reservation exclusively owns this suffix.
    unsafe {
        if matches!((*rc).owner, BlobOwner::Vec | BlobOwner::Carrier { .. }) && len <= (*rc).cap() {
            let mut reservation = (*rc).used.begin_append(size)?;
            core::ptr::copy_nonoverlapping(packed.as_ptr(), (*rc).data().add(size), packed.len());
            crate::work::count(packed.len(), crate::work::BYTES);
            reservation.end = len;
            return Some(len);
        }
    }
    None
}

#[inline(always)]
fn copy_bytes(src: &[u8], dst: &mut [MaybeUninit<u8>]) {
    dst.write_copy_of_slice(src);
}

#[inline(always)]
fn write_aligned_tail(
    tail: impl Iterator<Item = Result<EncodedSegment, BsError>>,
    dst: &mut [MaybeUninit<u8>],
) -> Result<Option<usize>, BsError> {
    let mut offset = 0usize;
    for input in tail {
        let segment = input?;
        let bits = segment.bits();
        if !bits.is_multiple_of(8) {
            return Ok(None);
        }
        let len = segment.len_bytes();
        let end = offset.checked_add(len).ok_or(BadArg)?;
        let Some(out) = dst.get_mut(offset..end) else {
            return Ok(None);
        };
        segment.write_bytes(out);
        offset = end;
    }
    Ok(Some(offset))
}

/// Bytes that hold `bits`, when this target can address that many: `system_limit` otherwise
/// (a binary that large cannot exist here, whatever the memory). The one check behind every
/// length a construction derives from bit counts, before anything is allocated; on 64-bit
/// targets a size past a signed 64-bit bit count is already `system_limit` (`parse`).
#[inline]
fn byte_len(bits: u64) -> Result<usize, BsError> {
    byte_len_within(bits, isize::MAX as u64)
}

/// [`byte_len`] against an explicit limit, so that tests can check a 32-bit target's.
#[inline]
fn byte_len_within(bits: u64, max_bytes: u64) -> Result<usize, BsError> {
    let bytes = bits.div_ceil(8);
    if bytes > max_bytes {
        return Err(BsError::SystemLimit);
    }
    usize::try_from(bytes).map_err(|_| BsError::SystemLimit)
}

#[inline(always)]
fn whole_binary_size(bits: u64, unit: u64) -> Result<u64, BadArg> {
    if bits.is_multiple_of(unit) {
        Ok(bits)
    } else {
        Err(BadArg)
    }
}

#[derive(Clone, Copy)]
pub(crate) enum EncodedSegment {
    Bits(u64, u32),
    Integer(Eterm, u64, bool),
    Binary(*const u8, u64, u64),
    WholeRefc(Eterm, usize),
}

impl EncodedSegment {
    pub(crate) fn literal(bytes: &'static [u8], unit: u32) -> Result<Self, BadArg> {
        let bits = (bytes.len() as u64).checked_mul(8).ok_or(BadArg)?;
        Self::binary(bytes.as_ptr(), 0, bits, None, unit.max(1) as u64)
    }

    /// The size in bits an integer, float or binary segment gives explicitly (`None`: the
    /// segment's default, and for every other kind).
    #[inline(always)]
    fn explicit_bits(s: &BsSegment) -> Result<Option<u64>, BsError> {
        let size_t = Eterm(s.size);
        let unit = s.unit.max(1) as u64;
        Ok(if s.flags & BS_FLAG_DEFAULT_SIZE != 0 {
            None
        } else if matches!(s.kind, BS_INTEGER | BS_FLOAT | BS_BINARY) {
            if let Some(x) = size_t.as_small() {
                let ux = u64::try_from(x).map_err(|_| BsError::BadArg)?;
                // A size in bits that is not a non-negative signed 64-bit number is
                // `system_limit`, checked before anything is allocated; any smaller size is
                // allocated. OTP's own boundary depends on its JIT: x86-64 checks only that
                // the bit count fits a signed 64-bit number (`x86/instr_bs.cpp`), as here,
                // while arm64 also raises it for a size of 2^52 and up when the unit is not 1
                // (`arm/instr_bs.cpp`), where beamc allocates (docs/OTP29_CONFORMANCE.md).
                Some(
                    ux.checked_mul(unit)
                        .filter(|&bits| bits <= i64::MAX as u64)
                        .ok_or(BsError::SystemLimit)?,
                )
            } else if size_t.is_bignum() {
                // Past the largest small integer: `system_limit` when positive (OTP's bit
                // syntax does the same), `badarg` when negative.
                return Err(if size_t.subtag() == abi::HDR_BIGNUM_NEG {
                    BsError::BadArg
                } else {
                    BsError::SystemLimit
                });
            } else {
                return Err(BsError::BadArg);
            }
        } else {
            None
        })
    }

    #[inline(always)]
    pub(crate) fn parse(s: BsSegment) -> Result<Self, BsError> {
        let v = Eterm(s.value);
        let little = s.flags & (BS_FLAG_LITTLE | BS_FLAG_NATIVE) != 0;
        let unit = s.unit.max(1) as u64;
        let explicit = Self::explicit_bits(&s)?;

        Ok(match s.kind {
            BS_INTEGER => {
                let bits = explicit.unwrap_or(8);
                if let Some(small) = v.as_small() {
                    if bits <= 64 && (!little || bits.is_multiple_of(8)) {
                        let word = small as u64;
                        let encoded = if little && bits != 0 {
                            word.swap_bytes() >> (64 - bits)
                        } else {
                            word
                        };
                        return Ok(Self::Bits(encoded, bits as u32));
                    }
                } else if !v.is_bignum() {
                    return Err(BsError::BadArg);
                }
                byte_len(bits)?;
                Self::Integer(v, bits, little)
            }
            BS_FLOAT => {
                // As OTP's `erts_bs_put_float` (`erl_bits.c:1341-1452`): a small integer
                // rounds once to binary32 (`(float) signed_val`), and to binary64 first
                // otherwise (`(double) signed_val`; for binary16 that changes nothing, as no
                // small integer that rounds there is a finite binary16); a bignum rounds
                // to binary64 first (`big_to_double`, which fails past the largest double)
                // and then to the width; a float rounds once. A result past the width's
                // largest finite value is infinity, not an error.
                use crate::float_round::{round, round_f64, Width};
                let width = match explicit.unwrap_or(64) {
                    64 => Width::F64,
                    32 => Width::F32,
                    16 => Width::F16,
                    _ => return Err(BsError::BadArg),
                };
                let b = if let (Some(n), Width::F32) = (v.as_small(), width) {
                    round(n < 0, &[n.unsigned_abs()], 0, width)
                } else if v.is_float() {
                    round_f64(v.float_value(), width)
                } else {
                    round_f64(crate::bignum::to_f64(v).ok_or(BadArg)?, width)
                };
                let bits = width.bits();
                let encoded = if little { b.swap_bytes() >> (64 - bits) } else { b };
                Self::Bits(encoded, bits)
            }
            BS_BINARY => {
                if explicit.is_none() && v.is_boxed() && v.subtag() == abi::HDR_REFC_BIN {
                    let size = v.word(0) as usize;
                    whole_binary_size((size as u64).checked_mul(8).ok_or(BadArg)?, unit)?;
                    return Ok(Self::WholeRefc(v, size));
                }
                if !v.is_bitstring() {
                    return Err(BsError::BadArg);
                }
                let (base, off, bits) = parts(v);
                return Ok(Self::binary(base, off, bits, explicit, unit)?);
            }
            BS_UTF8 | BS_UTF16 | BS_UTF32 => {
                let c = code_point(v)?;
                let codepoint = c as u32;
                let (value, bits) = match s.kind {
                    BS_UTF8 => utf8_bits(c),
                    BS_UTF16 => utf16_bits(c, little),
                    _ => (
                        if little {
                            codepoint.swap_bytes()
                        } else {
                            codepoint
                        } as u64,
                        32,
                    ),
                };
                Self::Bits(value, bits)
            }
            _ => return Err(BsError::BadArg),
        })
    }

    /// Whole binary segments must satisfy their declared unit. Explicit sizes
    /// have already multiplied by unit and must fit in the source.
    fn binary(
        base: *const u8,
        off: u64,
        bits: u64,
        explicit: Option<u64>,
        unit: u64,
    ) -> Result<Self, BadArg> {
        let take = match explicit {
            Some(take) if take <= bits => take,
            None => whole_binary_size(bits, unit)?,
            _ => return Err(BadArg),
        };
        Ok(Self::Binary(base, off, take))
    }

    /// Whole bytes of this segment. `parse` checked that every segment's byte count fits
    /// this target's `usize` (`byte_len`), so the conversion cannot truncate.
    #[inline(always)]
    fn len_bytes(&self) -> usize {
        let bytes = self.bits() / 8;
        debug_assert!(usize::try_from(bytes).is_ok());
        bytes as usize
    }

    #[inline(always)]
    fn bits(&self) -> u64 {
        match *self {
            Self::Bits(_, n) => u64::from(n),
            Self::Integer(_, n, _) | Self::Binary(_, _, n) => n,
            Self::WholeRefc(_, size) => size as u64 * 8,
        }
    }

    fn write_bits(self, writer: &mut BitWriter) {
        match self {
            Self::Bits(v, n) => writer.put_bits(v, n),
            Self::Integer(v, n, little) => writer.put_integer(v, n, little),
            Self::Binary(base, off, n) => writer.put_bitstring(base, off, n),
            Self::WholeRefc(bin, n) => writer.put_bitstring(refc_data(bin), 0, n as u64 * 8),
        }
    }

    #[inline(always)]
    fn write_bytes(self, mut out: &mut [MaybeUninit<u8>]) {
        let emit = |v: u64, bits: u32| {
            let len = (bits / 8) as usize;
            let (dst, rest) = core::mem::take(&mut out).split_at_mut(len);
            copy_bytes(&v.to_be_bytes()[8 - len..], dst);
            out = rest;
        };
        match self {
            Self::Bits(v, n) => copy_bytes(&v.to_be_bytes()[8 - (n / 8) as usize..], out),
            Self::Integer(v, n, little) => integer_chunks(v, n, little, emit),
            Self::WholeRefc(bin, _) => {
                if !out.is_empty() {
                    // Live refc terms can only access bytes in their own published prefix.
                    unsafe {
                        core::ptr::copy_nonoverlapping(
                            refc_data(bin),
                            out.as_mut_ptr().cast(),
                            out.len(),
                        );
                    }
                }
            }
            Self::Binary(base, off, _) => {
                if !out.is_empty() && off.is_multiple_of(8) {
                    // The live source is fully before any claimed destination suffix.
                    unsafe {
                        core::ptr::copy_nonoverlapping(
                            base.add((off / 8) as usize),
                            out.as_mut_ptr().cast(),
                            out.len(),
                        );
                    }
                } else {
                    for (i, byte) in out.iter_mut().enumerate() {
                        byte.write(read_bits(base, off + i as u64 * 8, 8) as u8);
                    }
                }
            }
        }
    }
}

#[inline(always)]
fn refc_data(bin: Eterm) -> *const u8 {
    let rc = bin.word(REFC_BIN_BLOB - 1) as *const RcBinary;
    unsafe { (*rc).data() }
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
///
/// Invariant: `bin` is always a root binary (`HDR_HEAP_BIN` or `HDR_REFC_BIN`, never
/// `HDR_SUB_BIN`), so `offset` and `end` are absolute bit offsets into `bin`'s backing
/// buffer and never need sub-binary offset adjustment during GC rebasing.
#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct BsMatchState {
    pub bin: u64,
    pub base: AbiSlot<*const u8>,
    /// Absolute bit offset into `base` of the next unread bit.
    pub offset: u64,
    /// Absolute bit offset one past the last bit.
    pub end: u64,
}

const _: () = {
    assert!(size_of::<BsMatchState>() == 32);
    assert!(offset_of!(BsMatchState, bin) == 0);
    assert!(offset_of!(BsMatchState, base) == 8);
    assert!(size_of::<AbiSlot<*const u8>>() == 8);
    assert!(offset_of!(BsMatchState, offset) == 16);
    assert!(offset_of!(BsMatchState, end) == 24);
    #[cfg(target_arch = "wasm32")]
    {
        use beamc_wasm_abi::{MATCH_STATE_BASE, MATCH_STATE_BYTES, MATCH_STATE_END, MATCH_STATE_POSITION};
        assert!(size_of::<BsMatchState>() == MATCH_STATE_BYTES as usize);
        assert!(offset_of!(BsMatchState, base) == MATCH_STATE_BASE as usize);
        assert!(offset_of!(BsMatchState, offset) == MATCH_STATE_POSITION as usize);
        assert!(offset_of!(BsMatchState, end) == MATCH_STATE_END as usize);
    }
};

impl BsMatchState {
    abi_slot::accessors! {
        base, set_base: *const u8;
    }

    pub fn start(t: Eterm) -> Option<Self> {
        if t.is_match_ctx() {
            let orig = t.word_term(beamc_core::abi_names::term_layout::SUB_BIN_ORIG - 1);
            let pos = t.word(beamc_core::abi_names::term_layout::SUB_BIN_OFFSET - 1)
                & !beamc_core::abi_names::term_layout::MATCH_CTX_FLAG;
            let rem = t.word(beamc_core::abi_names::term_layout::SUB_BIN_SIZE - 1);
            let (root, off0) = unwrap_root(orig);
            let (base, root_off, _) = parts(root);
            debug_assert_eq!(root_off, 0);
            debug_assert_ne!(root.subtag(), abi::HDR_SUB_BIN);
            let offset = off0.checked_add(pos)?;
            let end = offset.checked_add(rem)?;
            return Some(BsMatchState {
                bin: root.0,
                base: abi_slot::pack(base),
                offset,
                end,
            });
        }
        if !t.is_bitstring() {
            return None;
        }
        let (root, off) = unwrap_root(t);
        let (base, root_off, _) = parts(root);
        debug_assert_eq!(root_off, 0);
        debug_assert_ne!(root.subtag(), abi::HDR_SUB_BIN);
        let size = bit_size(t);
        Some(BsMatchState {
            bin: root.0,
            base: abi_slot::pack(base),
            offset: off,
            end: off.checked_add(size)?,
        })
    }
    pub fn remaining(&self) -> u64 {
        self.end.saturating_sub(self.offset)
    }
    /// Re-derives `base` after the GC moved `bin` (keeps the relative position).
    pub fn rebase(&mut self, new_bin: Eterm) {
        debug_assert_ne!(
            new_bin.subtag(),
            abi::HDR_SUB_BIN,
            "BsMatchState::rebase expects a root binary, not HDR_SUB_BIN"
        );
        let (_, old_off, old_size) = parts(Eterm(self.bin));
        let rel = self.offset.saturating_sub(old_off);
        let rel_end = self.end.saturating_sub(old_off);
        let _ = old_size;
        let (base, off, _) = parts(new_bin);
        self.bin = new_bin.0;
        self.set_base(base);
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
            // An integer past `BIG_ARITY_MAX` limbs fails the match, as OTP's
            // `erts_bs_get_integer_2` means to (`erl_bits.c`).
            let v = read_integer(a, ms.base(), ms.offset, size_bits, little, signed)?;
            ms.offset += size_bits;
            Some(v)
        }
        BSM_GET_FLOAT => {
            if size_bits > rem {
                return None;
            }
            let f = match size_bits {
                // A float of no bits matches as 0.0, consuming nothing, as OTP's
                // `erts_bs_get_float_2` does (`erl_bits.c:550-565`).
                0 => 0.0,
                64 => {
                    let b = read_bits(ms.base(), ms.offset, 64);
                    f64::from_bits(if little { b.swap_bytes() } else { b })
                }
                32 => {
                    let b = read_bits(ms.base(), ms.offset, 32) as u32;
                    f32::from_bits(if little { b.swap_bytes() } else { b }) as f64
                }
                16 => {
                    let b = read_bits(ms.base(), ms.offset, 16) as u16;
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
                *b = read_bits(ms.base(), ms.offset + 8 * i as u64, 8) as u8;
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
                let u = read_bits(ms.base(), o, 16) as u16;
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
            let u = read_bits(ms.base(), ms.offset, 32) as u32;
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
) -> Option<Eterm> {
    if n == 0 {
        return Some(Eterm::small(0));
    }
    if n <= 64 && !little {
        let v = read_bits(base, off, n as u32);
        if signed && n < 64 && (v >> (n - 1)) & 1 == 1 {
            let sv = (v | (!0u64 << n)) as i64;
            return Some(heap::make_int(a, sv));
        }
        if signed && n == 64 {
            return Some(heap::make_int(a, v as i64));
        }
        return Some(heap::make_uint(a, v));
    }
    // General path: gather little-endian bytes of the value.
    let full = (n / 8) as usize;
    if full > scope::WIDE_BYTES && !(scope::pass_bytes(full) && scope::has_room(full)) {
        return None;
    }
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

    #[test]
    fn static_binary_shares_its_bytes_and_frees_only_its_header() {
        static BYTES: [u8; 200] = [7; 200];
        let rc = RcBinary::from_static(&BYTES);
        // SAFETY: `rc` is live until the last `dec`.
        unsafe {
            assert_eq!((*rc).data().cast_const(), BYTES.as_ptr());
            assert_eq!(((*rc).len(), (*rc).cap()), (200, 200));
            assert_eq!((*rc).owner, BlobOwner::Static);
            assert_eq!(RcBinary::refcount(rc), 1);
            RcBinary::dec(rc);
        }
        assert_eq!(BYTES[199], 7);
    }

    fn whole(t: Eterm) -> BsSegment {
        BsSegment {
            kind: BS_BINARY,
            flags: BS_FLAG_DEFAULT_SIZE,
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

    #[test]
    fn flatten_iodata_keeps_order_across_nested_tails_and_unaligned_binaries() {
        let mut heap = heap::HeapFrag::new();
        let backing = heap::make_binary(&mut heap, &[0x95, 0x5e]);
        let shifted = heap::make_sub_binary(&mut heap, backing, 4, 8);
        let bitstring = heap::make_sub_binary(&mut heap, backing, 4, 7);
        let mut data = heap::make_cons(&mut heap, Eterm::small(33), shifted);
        for _ in 0..80 {
            data = heap::make_list(&mut heap, &[data, Eterm::small(46)]);
        }
        let mut bytes = vec![0];
        flatten_iolist(data, &mut bytes).expect("valid iodata");
        assert_eq!(&bytes[..3], &[0, b'!', 0x55]);
        assert_eq!(&bytes[3..], &[b'.'; 80]);
        assert_eq!(flatten_iolist(bitstring, &mut bytes), Err(BadArg));
    }

    /// A binary appended in place names bytes past its blob's `len`: slicing it and queueing
    /// it (NIF sub-binaries, `enif_ioq_enqv`) address them by the published length.
    #[test]
    fn a_binary_appended_in_place_can_be_sliced_and_queued() {
        use crate::nif::env::{EnvKind, ErlNifEnv};
        use crate::nif::ioq::ErlNifIOQueue;

        let mut f = crate::heap::HeapFrag::new();
        let base = crate::heap::make_binary(&mut f, &[7u8; 100]);
        let b1 = bs_create(&mut f, &[whole(base), byte(1)]).unwrap();
        let b2 = bs_create(&mut f, &[whole(b1), byte(2), byte(3)]).unwrap();
        assert_eq!(b2.word(1), b1.word(1), "appended in place");
        let mut want = vec![7u8; 100];
        want.extend([1, 2, 3]);

        let mut env = ErlNifEnv::new(EnvKind::Independent);
        let whole_slice = env.heap.slice_binary(b2.0, 0, 103).expect("slice");
        assert_eq!(crate::nif::heap::binary_bytes(whole_slice), Some(&want[..]));
        let tail = env.heap.slice_binary(b2.0, 100, 3).expect("tail slice");
        assert_eq!(crate::nif::heap::binary_bytes(tail), Some(&want[100..]));

        let mut queue = ErlNifIOQueue::default();
        let list = env.heap.list(&[b2.0]);
        assert!(queue.enqueue_iovec(list, usize::MAX).is_some());
        assert_eq!(queue.chunks().flatten().copied().collect::<Vec<u8>>(), want);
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
        // A size that is not an integer is `badarg`, and one past the largest small integer
        // `system_limit` (as in OTP), on the append path (refc first segment) and the generic
        // one (heap binary) alike.
        let small_bin = crate::heap::make_binary(&mut f, b"abc");
        let big = crate::heap::make_bignum(&mut f, false, &[0, 2]); // 1 bsl 65
        for (bad, err) in [
            (crate::atom!("foo"), BsError::BadArg),
            (Eterm::NIL, BsError::BadArg),
            (big, BsError::SystemLimit),
        ] {
            for bin in [acc, small_bin] {
                let seg = BsSegment {
                    flags: 0,
                    size: bad.0,
                    ..whole(bin)
                };
                assert_eq!(bs_create(&mut f, &[seg, byte(1)]), Err(err));
                assert_eq!(bs_create(&mut f, &[seg]), Err(err));
            }
            let int = BsSegment {
                size: bad.0,
                ..byte(1)
            };
            assert_eq!(bs_create(&mut f, &[int]), Err(err));
        }
    }

    /// Every segment is sized before any is written, as in OTP's size pass: a size error of a
    /// later segment is the construction's error even when an earlier segment's value is wrong
    /// too. OTP 29.1.2: `<<6044272727842071529:128/float, B:(1 bsl 64)/binary, ...>>` is
    /// `system_limit` (the float size 128 is a value error, found later), and so is
    /// `<<F:8/float, X:(1 bsl 59)/integer-unit:16, ...>>` (a bignum size).
    #[test]
    fn size_errors_of_any_segment_come_before_value_errors() {
        let mut f = crate::heap::HeapFrag::new();
        let float = |value: Eterm, size: i64| BsSegment {
            kind: BS_FLOAT,
            flags: 0,
            value: value.0,
            size: Eterm::small(size).0,
            unit: 1,
            _pad: 0,
        };
        let bin = crate::heap::make_binary(&mut f, b"/");
        let pos_big = crate::heap::make_bignum(&mut f, false, &[0, 1]); // 1 bsl 64
        let neg_big = crate::heap::make_bignum(&mut f, true, &[0, 1]);
        let sized = |size: Eterm| BsSegment {
            flags: 0,
            size: size.0,
            ..whole(bin)
        };
        let bad_float = float(Eterm::small(6044), 128);
        assert_eq!(bs_create(&mut f, &[bad_float, byte(1)]), Err(BsError::BadArg));
        assert_eq!(bs_create(&mut f, &[bad_float, sized(pos_big)]), Err(BsError::SystemLimit));
        assert_eq!(bs_create(&mut f, &[bad_float, sized(neg_big)]), Err(BsError::BadArg));
        // 1 bsl 59 is past the largest small integer, as in OTP.
        let wide = BsSegment {
            size: crate::heap::make_bignum(&mut f, false, &[1 << 59]).0,
            unit: 16,
            ..byte(1)
        };
        let short_float = float(Eterm::small(1), 8);
        assert_eq!(bs_create(&mut f, &[short_float, wide]), Err(BsError::SystemLimit));
        // A UTF-8 value that is not a code point is a size-pass error too; a UTF-16 one is not.
        let utf = |kind: u32| BsSegment {
            kind,
            flags: 0,
            value: Eterm::small(0xD800).0,
            size: crate::atom!("undefined").0,
            unit: 1,
            _pad: 0,
        };
        assert_eq!(bs_create(&mut f, &[utf(BS_UTF8), sized(pos_big)]), Err(BsError::BadArg));
        assert_eq!(
            bs_create(&mut f, &[utf(BS_UTF16), sized(pos_big)]),
            Err(BsError::SystemLimit)
        );
        // OTP 29.1.2, `c(B, X, S) -> <<1, B/binary, X:S/binary>>` with `S = 1 bsl 64`: a whole
        // binary that is not a bitstring is a size-pass error (`c(foo, ..)` is `badarg`), one
        // that misses its unit is not (`c(<<1:3>>, ..)` is `system_limit`).
        let three_bits = BsSegment {
            size: Eterm::small(3).0,
            ..byte(1)
        };
        let odd = bs_create(&mut f, &[three_bits]).unwrap();
        let foo = crate::atom!("foo");
        assert_eq!(
            bs_create(&mut f, &[byte(1), whole(odd), sized(pos_big)]),
            Err(BsError::SystemLimit)
        );
        assert_eq!(bs_create(&mut f, &[byte(1), whole(foo), sized(pos_big)]), Err(BsError::BadArg));
        assert_eq!(bs_create(&mut f, &[byte(1), whole(odd)]), Err(BsError::BadArg));
        // The binary an append extends is not sized at all: `<<B/binary, X:S/binary>>` (an
        // append) is `system_limit` for `B = <<1:3>>` and for `B = foo` alike.
        for acc in [odd, foo] {
            let segs = [RawSegment::Append(whole(acc)), RawSegment::Term(sized(pos_big))];
            let err = bs_prepare(segs.iter().copied().map(Ok)).err();
            assert_eq!(err, Some(BsError::SystemLimit));
            let alone = [RawSegment::Append(whole(acc))];
            assert_eq!(bs_prepare(alone.iter().copied().map(Ok)).err(), Some(BsError::BadArg));
        }
    }

    /// Appending in place charges the process for the appended bytes only, so 5,000
    /// appends of 26 bytes add up to about the final size, not to the sum of every
    /// intermediate size (`max_heap_size` with `include_shared_binaries` counts it).
    #[test]
    fn bs_append_in_place_charges_the_appended_bytes() {
        let mut p = crate::process::Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let line = crate::heap::make_binary(&mut p, &[b'x'; 26]);
        let mut acc = crate::heap::make_binary(&mut p, &[b'y'; 100]);
        for _ in 0..5_000 {
            acc = bs_create(&mut p, &[whole(acc), whole(line)]).unwrap();
        }
        let size = as_bytes(acc).unwrap().len();
        assert_eq!(size, 100 + 5_000 * 26);
        let charged = p.heap.binary_words();
        assert!(charged <= 3 * size / 8, "{charged} words charged for {size} bytes");
    }

    /// When the room for later appends cannot be allocated, `bs_append`'s copy takes the
    /// exact size and the result is still right.
    #[test]
    fn bs_append_copies_into_an_exact_buffer_when_the_roomy_one_fails() {
        let mut p = crate::process::Process::new(
            1,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let line = crate::heap::make_binary(&mut p, &[b'x'; 26]);
        let acc = crate::heap::make_binary(&mut p, &[b'y'; 100]);
        // 126 bytes; the room for later appends would make it 256.
        crate::fatal::fail_next::arm(256);
        let out = bs_create(&mut p, &[whole(acc), whole(line)]).unwrap();
        let mut want = vec![b'y'; 100];
        want.extend_from_slice(&[b'x'; 26]);
        assert_eq!(as_bytes(out).unwrap(), &want[..]);
        let rc = out.word(REFC_BIN_BLOB - 1) as *const RcBinary;
        assert_eq!(unsafe { (*rc).cap() }, 126);
    }

    /// A construction's byte count must fit the target: on a 32-bit target (Wasm) a size like
    /// `(1 bsl 38) + 64` bits is `system_limit`, not a length truncated to its low bits.
    #[test]
    fn byte_lengths_past_the_target_are_system_limit() {
        let wasm = i32::MAX as u64;
        let native = i64::MAX as u64;
        assert_eq!(byte_len_within((1 << 38) + 64, wasm), Err(BsError::SystemLimit));
        assert_eq!(byte_len_within(wasm * 8, wasm), Ok(wasm as usize));
        assert_eq!(byte_len_within(wasm * 8 + 1, wasm), Err(BsError::SystemLimit));
        assert_eq!(byte_len_within((1 << 38) + 64, native), Ok((1 << 35) + 8));
        assert_eq!(byte_len_within(u64::MAX, native), Ok(1 << 61));
        assert_eq!(byte_len_within(13, native), Ok(2));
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

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn realloc_refuses_a_shared_binary() {
        // A `malloc` buffer and a carrier run.
        for len in [100, 100_000] {
            let rc = RcBinary::alloc(len).unwrap();
            unsafe {
                assert!(RcBinary::realloc(rc, len - 1));
                RcBinary::inc(rc);
                assert!(std::panic::catch_unwind(|| RcBinary::realloc(rc, len)).is_err());
                assert_eq!((*rc).published(), len - 1);
                RcBinary::dec(rc);
                RcBinary::dec(rc);
            }
        }
    }

    /// Threads that append to one shared binary at once: one of them grows it in place, and no
    /// binary anyone holds changes a byte.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn concurrent_appends_to_one_binary_leave_every_holders_bytes() {
        const THREADS: u8 = 8;
        let mut in_place = 0;
        for round in 0..2000usize {
            let mut f = crate::heap::HeapFrag::new();
            let mut v = Vec::with_capacity(if round % 2 == 0 { 512 } else { 40_000 });
            v.resize(100, 7u8);
            let base = crate::heap::make_binary_from_vec(&mut f, v);
            let start = std::sync::Barrier::new(usize::from(THREADS));
            let blob = base.word(1);
            let base = base.0;
            in_place += std::thread::scope(|s| {
                let hs: Vec<_> = (0..THREADS)
                    .map(|t| {
                        let start = &start;
                        s.spawn(move || {
                            let base = Eterm(base);
                            let mut f = crate::heap::HeapFrag::new();
                            let tail = crate::heap::make_binary(&mut f, &[t; 200]);
                            start.wait();
                            let mine = bs_create(&mut f, &[whole(base), whole(tail)]).unwrap();
                            let ok = |b: Eterm| {
                                let b = as_bytes(b).unwrap();
                                b.len() == 300 && b[..100].iter().all(|&x| x == 7) && b[100..].iter().all(|&x| x == t)
                            };
                            let first = ok(mine);
                            start.wait();
                            assert!(first && ok(mine), "another append changed this one's bytes");
                            assert!(as_bytes(base).unwrap().iter().all(|&x| x == 7));
                            u32::from(mine.word(1) == blob)
                        })
                    })
                    .collect();
                hs.into_iter().map(|h| h.join().unwrap()).sum::<u32>()
            });
        }
        assert_eq!(in_place, 2000, "exactly one append in place per binary");
    }

    #[test]
    fn append_reservation_keeps_the_published_size_until_commit() {
        let usage = BinaryUsage::new(96);
        let reservation = usage.begin_append(96).expect("first writer");
        assert_eq!(usage.load(AO::Acquire), 96);
        assert!(usage.begin_append(96).is_none());
        drop(reservation);
        let mut reservation = usage.begin_append(96).expect("aborted writer released");
        reservation.end = 100;
        assert_eq!(usage.load(AO::Acquire), 96);
        drop(reservation);
        assert_eq!(usage.load(AO::Acquire), 100);
        assert!(usage.begin_append(96).is_none());
    }

    #[test]
    fn mixed_aligned_append_streams_into_the_reserved_suffix() {
        let mut f = HeapFrag::new();
        let mut bytes = Vec::with_capacity(512);
        bytes.resize(96, b'a');
        let acc = heap::make_binary_from_vec(&mut f, bytes);
        let backing = heap::make_binary(&mut f, &[0x9a, 0x19, 0]);
        let shifted = heap::make_sub_binary(&mut f, backing, 1, 16);
        let big = heap::make_bignum(&mut f, true, &[0, 1]);
        let large = heap::make_binary(&mut f, &[7; 128]);

        let invalid = seg(BS_UTF8, Eterm::small(0xd800), 0, 0);
        assert_eq!(
            bs_create(&mut f, &[whole(acc), whole(large), invalid]),
            Err(BsError::BadArg)
        );

        let mut segments = vec![
            whole(acc),
            seg(BS_INTEGER, Eterm::small(0x1234), 16, BS_FLAG_LITTLE),
            seg(BS_INTEGER, Eterm::small(0x12345678), 32, 0),
            seg(BS_INTEGER, Eterm::small(-2), 64, BS_FLAG_LITTLE),
            seg(BS_INTEGER, big, 80, 0),
            seg(BS_INTEGER, big, 80, BS_FLAG_LITTLE),
            seg(BS_BINARY, shifted, 16, 0),
            seg(BS_UTF8, Eterm::small(0x1f680), 0, 0),
            whole(large),
            whole(acc),
        ];
        segments.extend([byte(0x5a); 20]);
        let out = bs_create(&mut f, &segments).expect("valid aligned segments");
        assert_eq!(out.word(1), acc.word(1));
        assert_eq!(as_bytes(acc), Some(&[b'a'; 96][..]));

        let mut expected = vec![b'a'; 96];
        expected.extend([0x34, 0x12, 0x12, 0x34, 0x56, 0x78]);
        expected.extend((-2i64).to_le_bytes());
        expected.extend([0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0]);
        expected.extend([0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff]);
        expected.extend(b"42");
        expected.extend("🚀".as_bytes());
        expected.extend([7; 128]);
        expected.extend([b'a'; 96]);
        expected.extend([0x5a; 20]);
        assert_eq!(as_bytes(out), Some(expected.as_slice()));
        let low5 = seg(BS_INTEGER, Eterm::small(0x1a), 5, 0);
        let high3 = seg(BS_INTEGER, Eterm::small(2), 3, 0);
        let packed = bs_create(&mut f, &[whole(out), high3, low5]).expect("whole-byte tail");
        assert_eq!(packed.word(1), out.word(1));
        assert_eq!(as_bytes(packed).and_then(|b| b.last()), Some(&0x5a));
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

    #[test]
    fn sub_binary_as_bytes_and_flat_list_equality_fast_paths() {
        let mut f = HeapFrag::new();

        // 1-level sub-binary over heap binary and refc binary, plus 2-level sub-binary chain.
        let heap_parent = heap::make_binary(&mut f, b"0123456789abcdef");
        let sub_heap = heap::make_sub_binary(&mut f, heap_parent, 3 * 8, 5 * 8);
        let sub_heap2 = heap::make_sub_binary(&mut f, sub_heap, 8, 3 * 8);
        let sub_unaligned = heap::make_sub_binary(&mut f, heap_parent, 1, 16);
        assert_eq!(as_bytes(sub_heap), Some(&b"34567"[..]));
        assert_eq!(as_bytes(sub_heap2), Some(&b"456"[..]));
        assert_eq!(as_bytes(sub_unaligned), None);

        let refc_bytes = vec![b'x'; 128];
        let refc_parent = heap::make_binary(&mut f, &refc_bytes);
        let sub_refc = heap::make_sub_binary(&mut f, refc_parent, 10 * 8, 5 * 8);
        assert_eq!(as_bytes(refc_parent), Some(refc_bytes.as_slice()));
        assert_eq!(as_bytes(sub_refc), Some(&b"xxxxx"[..]));

        let lit_34567 = heap::make_binary(&mut f, b"34567");
        assert!(eq_bitstrings(sub_heap, lit_34567));
        assert!(eq_bitstrings(lit_34567, sub_heap));
        assert!(!eq_bitstrings(sub_heap, sub_refc));

        // Flat list equality fast path: immediate lists, == vs =:= on floats, improper tails.
        let l1 = heap::make_list(
            &mut f,
            &[Eterm::small(1), Eterm::small(2), Eterm::small(3)],
        );
        let l2 = heap::make_list(
            &mut f,
            &[Eterm::small(1), Eterm::small(2), Eterm::small(3)],
        );
        let f2 = heap::make_float(&mut f, 2.0);
        let l_flt = heap::make_list(&mut f, &[Eterm::small(1), f2, Eterm::small(3)]);
        let l_imp = heap::make_cons(&mut f, Eterm::small(1), Eterm::small(2));
        assert!(crate::term::eq_exact(l1, l2));
        assert!(crate::term::eq(l1, l_flt));
        assert!(!crate::term::eq_exact(l1, l_flt));
        assert!(!crate::term::eq_exact(l1, l_imp));
    }

    #[test]
    fn bs_match_state_start_unwraps_nested_sub_binaries_to_root() {
        let mut f = HeapFrag::new();
        let heap_root = heap::make_binary(&mut f, b"0123456789abcdef");
        let sub1 = heap::make_sub_binary(&mut f, heap_root, 2 * 8, 10 * 8); // "23456789ab"
        let sub2 = heap::make_sub_binary(&mut f, sub1, 3 * 8, 4 * 8); // "5678"
        let mut ms = BsMatchState::start(sub2).unwrap();
        assert_eq!(ms.bin, heap_root.0);
        assert_ne!(Eterm(ms.bin).subtag(), abi::HDR_SUB_BIN);
        assert_eq!(ms.offset, 5 * 8);
        assert_eq!(ms.end, 9 * 8);
        let tail = bs_match(&mut f, &mut ms, BSM_GET_TAIL, BSM_SIZE_ALL, 0).unwrap();
        assert_eq!(as_bytes(tail), Some(&b"5678"[..]));

        let refc_bytes: Vec<u8> = (0u8..160u8).collect();
        let refc_root = heap::make_binary(&mut f, &refc_bytes);
        assert_eq!(refc_root.subtag(), abi::HDR_REFC_BIN);
        let rsub1 = heap::make_sub_binary(&mut f, refc_root, 10 * 8, 80 * 8);
        let rsub2 = heap::make_sub_binary(&mut f, rsub1, 5 * 8, 12 * 8);
        let mut ms2 = BsMatchState::start(rsub2).unwrap();
        assert_eq!(ms2.bin, refc_root.0);
        assert_ne!(Eterm(ms2.bin).subtag(), abi::HDR_SUB_BIN);
        assert_eq!(ms2.offset, 15 * 8);
        assert_eq!(ms2.end, 27 * 8);
        let out = bs_match(&mut f, &mut ms2, BSM_GET_TAIL, BSM_SIZE_ALL, 0).unwrap();
        assert_eq!(as_bytes(out), Some(&refc_bytes[15..27]));
    }

    #[test]
    fn borrow_binary_zero_copy_aligned_and_packs_unaligned() {
        let mut f = HeapFrag::new();
        let aligned = heap::make_binary(&mut f, b"hello");
        assert!(matches!(
            borrow_binary(aligned),
            Some(std::borrow::Cow::Borrowed(b"hello"))
        ));

        // 3 prefix bits + 0xAB, 0xCD + 5 suffix bits -> 16-bit whole-byte unaligned sub-binary.
        let mut w = BitWriter::default();
        w.put_bits(0b101, 3);
        w.put_bits(0xAB, 8);
        w.put_bits(0xCD, 8);
        w.put_bits(0b01010, 5);
        let backing = w.finish(&mut f);
        let unaligned = heap::make_sub_binary(&mut f, backing, 3, 16);
        assert!(unaligned.is_binary());
        assert!(as_bytes(unaligned).is_none());
        match borrow_binary(unaligned) {
            Some(std::borrow::Cow::Owned(v)) => assert_eq!(v, vec![0xAB, 0xCD]),
            other => panic!("expected Cow::Owned([0xAB, 0xCD]), got {other:?}"),
        }

        // Non-whole-byte bitstring & non-bitstring must return None.
        let non_binary = heap::make_sub_binary(&mut f, backing, 3, 15);
        assert!(!non_binary.is_binary());
        assert_eq!(borrow_binary(non_binary), None);
        assert_eq!(borrow_binary(Eterm::small(7)), None);
    }

    #[test]
    fn inline_slab_pool_reuses_slabs_and_bs_create_fast_paths_preserve_bytes() {
        // 1. Pooled class 0 (<= 192 B), class 1 (<= 448 B), and unpooled (> 448 B).
        for &(len, expected_cap) in &[(65usize, 192usize), (192, 192), (193, 448), (448, 448), (500, 500)] {
            let payload: Vec<u8> = (0..len).map(|i| (i * 37 + 11) as u8).collect();
            let rc1 = RcBinary::from_slice_inline(&payload);
            unsafe {
                assert_eq!((*rc1).len(), len);
                assert_eq!((*rc1).cap(), expected_cap);
                assert_eq!((*rc1).owner, BlobOwner::Inline);
                assert_eq!(core::slice::from_raw_parts((*rc1).data(), len), &payload[..]);
                RcBinary::dec(rc1);
            }
            if len <= INLINE_SLAB_CAPS[1] {
                // Immediate reallocation in the same class reuses the thread-local slab.
                let rc2 = RcBinary::from_slice_inline(&payload);
                assert_eq!(rc1, rc2, "expected TLS slab reuse for len={len}");
                unsafe { RcBinary::dec(rc2) };
            }
        }

        // 2. `bs_create` fast paths: empty, <= 64 B stack inline, 65..=448 B pooled, > 448 B unpooled.
        let mut f = HeapFrag::new();
        assert_eq!(as_bytes(bs_create(&mut f, &[]).unwrap()), Some(&b""[..]));

        let pfx = heap::make_binary(&mut f, b"PUBOK ");
        let id = heap::make_binary(&mut f, b"12345");
        let nl = heap::make_binary(&mut f, b"\n");
        let small = bs_create(&mut f, &[whole(pfx), whole(id), whole(nl)]).unwrap();
        assert_eq!(as_bytes(small), Some(&b"PUBOK 12345\n"[..]));

        let msg_pfx = heap::make_binary(&mut f, b"MSG ");
        let body96 = heap::make_binary(&mut f, &[0x5A; 96]);
        let pooled = bs_create(&mut f, &[whole(msg_pfx), whole(body96)]).unwrap();
        let mut expected = b"MSG ".to_vec();
        expected.extend_from_slice(&[0x5A; 96]);
        assert_eq!(as_bytes(pooled), Some(&expected[..]));

        let body500 = heap::make_binary(&mut f, &[0xC3; 500]);
        let large = bs_create(&mut f, &[whole(msg_pfx), whole(body500)]).unwrap();
        let mut expected_large = b"MSG ".to_vec();
        expected_large.extend_from_slice(&[0xC3; 500]);
        assert_eq!(as_bytes(large), Some(&expected_large[..]));

        // 3. Invalid segment still returns BadArg cleanly.
        let bad = BsSegment {
            kind: BS_BINARY,
            flags: BS_FLAG_DEFAULT_SIZE,
            value: Eterm::small(1).0,
            size: crate::atom!("all").0,
            unit: 8,
            _pad: 0,
        };
        assert_eq!(bs_create(&mut f, &[whole(msg_pfx), bad]), Err(BsError::BadArg));
    }
}
