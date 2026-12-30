use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Mutex;

#[cfg(target_os = "linux")]
use libc::MADV_NOHUGEPAGE;
#[cfg(target_os = "linux")]
pub(crate) use libc::{madvise, MADV_DONTNEED};
use libc::{mmap, munmap, MAP_ANON, MAP_FAILED, MAP_PRIVATE, PROT_READ, PROT_WRITE};

pub(crate) fn page_size() -> Option<usize> {
    let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    usize::try_from(page).ok().filter(|&page| page != 0)
}

/// Allocates a heap block with the given layout. Mapped blocks may release
/// whole trailing pages without relocating the retained prefix.
pub(crate) fn alloc_block(layout: Layout, mapped: bool) -> *mut u64 {
    let ptr = try_alloc_block(layout, mapped);
    if ptr.is_null() {
        crate::fatal::out_of_memory(layout.size());
    }
    ptr
}

/// [`alloc_block`] that returns null when the memory is not there.
pub(crate) fn try_alloc_block(layout: Layout, mapped: bool) -> *mut u64 {
    // SAFETY: the caller supplies a nonzero layout for an anonymous mapping or Rust allocation.
    unsafe {
        if mapped {
            let ptr = mmap(
                core::ptr::null_mut(),
                layout.size(),
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANON,
                -1,
                0,
            );
            if ptr == MAP_FAILED {
                return core::ptr::null_mut();
            }
            #[cfg(target_os = "linux")]
            libc::madvise(ptr, layout.size(), MADV_NOHUGEPAGE);
            ptr.cast()
        } else {
            // The system allocator itself: a null here is for the caller to handle, while
            // the global allocator would end the instance.
            System.alloc(layout).cast()
        }
    }
}

pub(crate) unsafe fn free_block(ptr: *mut u64, layout: Layout, mapped: bool) {
    if mapped {
        let result = munmap(ptr.cast(), layout.size());
        debug_assert_eq!(result, 0);
    } else {
        System.dealloc(ptr.cast(), layout);
    }
}

/// SAFETY: the caller owns an anonymous mapping of at least `old_bytes` bytes
/// and has no live references to its tail beyond `new_bytes`.
pub(crate) unsafe fn shrink_block(ptr: *mut u64, old_bytes: usize, new_bytes: usize) -> bool {
    let Some(page) = page_size() else {
        return false;
    };
    let retained = new_bytes.div_ceil(page) * page;
    let size = old_bytes.div_ceil(page) * page;
    retained < size && munmap(ptr.cast::<u8>().add(retained).cast(), size - retained) == 0
}

const STACK_MAP_FLAGS: i32 = libc::MAP_PRIVATE | libc::MAP_ANON | STACK_MAP_EXTRA;
#[cfg(target_os = "linux")]
const STACK_MAP_EXTRA: i32 = libc::MAP_NORESERVE;
#[cfg(target_os = "macos")]
const STACK_MAP_EXTRA: i32 = 0;
#[cfg(target_os = "openbsd")]
const STACK_MAP_EXTRA: i32 = libc::MAP_STACK;

#[cfg(target_os = "linux")]
const MADV_RELEASE: i32 = libc::MADV_DONTNEED;
#[cfg(any(target_os = "macos", target_os = "openbsd"))]
const MADV_RELEASE: i32 = libc::MADV_FREE;

/// Pages of `[lo, hi)` currently resident (Linux `mincore`; diagnostics and tests).
#[cfg(target_os = "linux")]
pub fn resident_pages(lo: usize, hi: usize) -> usize {
    let n = (hi - lo).div_ceil(4096);
    let mut v = vec![0u8; n];
    if unsafe { libc::mincore(lo as *mut core::ffi::c_void, hi - lo, v.as_mut_ptr()) } != 0 {
        return 0;
    }
    v.iter().filter(|b| **b & 1 != 0).count()
}

/// The user virtual address space process stacks are reserved in: the target's user half
/// (x86-64: 47 bits; AArch64: 48 bits on Linux, Linux's default `ARM64_VA_BITS_48`; 47 bits on
/// macOS, `MACH_VM_MAX_ADDRESS`; 39 bits on OpenBSD, `USER_SPACE_BITS`), less the soft
/// `RLIMIT_AS` when one is set, and on OpenBSD the soft `RLIMIT_DATA`, which charges every
/// writable mapping (the stack slabs included). The bit counts are each system's default: a
/// kernel built with fewer (AArch64 Linux with 39-, 42- or 47-bit virtual addresses) has less,
/// so there this is above the real space.
pub(crate) fn stack_address_space() -> usize {
    let bits = if cfg!(any(target_arch = "x86_64", target_os = "macos")) {
        47
    } else if cfg!(target_os = "openbsd") {
        39
    } else {
        48
    };
    let mut space: usize = 1 << bits;
    #[cfg(not(target_os = "openbsd"))]
    let resource = libc::RLIMIT_AS;
    #[cfg(target_os = "openbsd")]
    let resource = libc::RLIMIT_DATA;
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    // SAFETY: `limit` is a valid `rlimit` for the call to fill.
    if unsafe { libc::getrlimit(resource, &mut limit) } == 0
        && limit.rlim_cur != libc::RLIM_INFINITY
    {
        space = space.min(usize::try_from(limit.rlim_cur).unwrap_or(usize::MAX));
    }
    space
}

/// Reserves a native stack slab and protects guard pages where required.
/// Returns its base address and the guard size for each stack in it, or `None` when the system
/// cannot map it (the address space, or on OpenBSD `RLIMIT_DATA`, is used up; under Linux
/// `vm.overcommit_memory=2` the mapping also counts against the commit limit).
pub(crate) fn reserve_stack_slab(
    reserve: usize,
    capacity: usize,
    hint: usize,
) -> Option<(usize, usize)> {
    let len = reserve * capacity;
    let base = unsafe {
        libc::mmap(
            hint as *mut core::ffi::c_void,
            len,
            libc::PROT_READ | libc::PROT_WRITE,
            STACK_MAP_FLAGS,
            -1,
            0,
        )
    };
    if base == libc::MAP_FAILED {
        return None;
    }
    let base = base as usize;
    #[cfg(target_os = "linux")]
    unsafe {
        libc::madvise(base as *mut core::ffi::c_void, len, libc::MADV_NOHUGEPAGE)
    };
    #[cfg(target_os = "openbsd")]
    let guard = {
        let page_size = page_size().expect("process stack page size");
        assert!(page_size < reserve);
        for i in 0..capacity {
            let addr = (base + i * reserve) as *mut core::ffi::c_void;
            if unsafe { libc::mprotect(addr, page_size, libc::PROT_NONE) } != 0 {
                let error = std::io::Error::last_os_error();
                unsafe { libc::munmap(base as *mut core::ffi::c_void, len) };
                panic!("beamrt: mprotect of process stack guard failed: {error}");
            }
        }
        page_size
    };
    #[cfg(not(target_os = "openbsd"))]
    let guard = 0;
    Some((base, guard))
}

/// Unmaps a slab `reserve_stack_slab` returned (`len = reserve * capacity`).
///
/// SAFETY: the entire range is mapped and no stack in it was handed out.
pub(crate) unsafe fn unmap_stack_slab(base: usize, len: usize) {
    libc::munmap(base as *mut core::ffi::c_void, len);
}

/// SAFETY: the entire range is mapped and no process owns a stack in it.
pub(crate) unsafe fn release_stack_slab(base: usize, len: usize) {
    libc::madvise(base as *mut core::ffi::c_void, len, MADV_RELEASE);
}

/// The carriers' page source: anonymous private mappings, aligned by mapping `align` more and
/// unmapping the head and tail. Not transparent huge pages (Linux), like the heap blocks above:
/// a carrier gives back single pages. An unmap the system refuses ends the instance
/// ([`crate::fatal::unmap_failed`]): the bytes would stay mapped for good.
pub(crate) struct MmapSource {
    page: usize,
}

impl MmapSource {
    /// Mappings of the system's page size.
    pub(crate) fn system() -> Self {
        MmapSource {
            page: page_size().expect("the system page size"),
        }
    }
}

/// Unmaps `bytes` at `ptr`, ending the instance when the system refuses.
///
/// SAFETY: `ptr..ptr + bytes` is mapped and not used afterwards.
unsafe fn unmap_or_end(ptr: *mut u8, bytes: usize) {
    if unsafe { munmap(ptr.cast(), bytes) } != 0 {
        crate::fatal::unmap_failed(bytes);
    }
}

use crate::carrier::PageSource;

impl PageSource for MmapSource {
    fn page(&self) -> usize {
        self.page
    }

    fn map(&self, bytes: usize, align: usize) -> *mut u8 {
        let Some(span) = bytes.checked_add(align - self.page) else {
            return core::ptr::null_mut();
        };
        // SAFETY: an anonymous private mapping; the parts outside the aligned range are
        // unmapped right away.
        unsafe {
            let p = mmap(
                core::ptr::null_mut(),
                span,
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANON,
                -1,
                0,
            );
            if p == MAP_FAILED {
                return core::ptr::null_mut();
            }
            let p = p.cast::<u8>();
            let head = (p as usize).next_multiple_of(align) - p as usize;
            if head > 0 {
                unmap_or_end(p, head);
            }
            let tail = span - head - bytes;
            if tail > 0 {
                unmap_or_end(p.add(head + bytes), tail);
            }
            let p = p.add(head);
            #[cfg(target_os = "linux")]
            libc::madvise(p.cast(), bytes, MADV_NOHUGEPAGE);
            p
        }
    }

    unsafe fn unmap(&self, ptr: *mut u8, bytes: usize, _align: usize) {
        // SAFETY: `ptr..ptr + bytes` is a mapping `map` made (caller contract).
        unsafe { unmap_or_end(ptr, bytes) };
    }
}

/// The runtime's binary payload carriers (anonymous mappings): one shard per normal
/// scheduler of the configured count (`BEAMRT_SCHEDULERS`, else the CPU count) and one more
/// that every other thread shares.
pub(crate) fn binary_carriers() -> &'static crate::carrier::Carriers<MmapSource> {
    static CARRIERS: std::sync::OnceLock<crate::carrier::Carriers<MmapSource>> =
        std::sync::OnceLock::new();
    CARRIERS.get_or_init(|| crate::account::allocations::shared(|| {
        let schedulers = crate::scheduler::Config::default().schedulers;
        let carriers = crate::carrier::Carriers::new(MmapSource::system(), schedulers + 1);
        carriers.make_locks();
        carriers
    }))
}

/// The carrier shard of the calling thread: its normal scheduler's index, or, on any other
/// thread (dirty schedulers, NIF and driver threads, threads outside the runtime), an index
/// past every scheduler's, which [`binary_carriers`] takes as its shared shard.
pub(crate) fn carrier_shard() -> usize {
    crate::scheduler::current_scheduler_index().unwrap_or(usize::MAX)
}

/// A mapping of its own for an allocation of at least [`SINGLE_BLOCK_THRESHOLD`](crate::carrier::SINGLE_BLOCK_THRESHOLD) bytes (the
/// runtime's global allocator, `fatal::FailStop`): the same placement as a single-block
/// payload, for every large allocation of the runtime, so that a transient buffer (a binary
/// being built, a read buffer) never stays in the C allocator's arenas either. Null when
/// the memory is not there. `bytes` is rounded up to whole pages.
pub(crate) fn map_single(bytes: usize) -> *mut u8 {
    let source = MmapSource::system();
    let page = source.page();
    match bytes.checked_add(page - 1) {
        Some(b) => source.map(b & !(page - 1), page),
        None => core::ptr::null_mut(),
    }
}

/// Resizes a [`map_single`] block of `old` bytes to `new` bytes (both at least
/// [`SINGLE_BLOCK_THRESHOLD`](crate::carrier::SINGLE_BLOCK_THRESHOLD)). Shrinking releases
/// whole pages in place. Growth can move the mapping (Linux) or copy the bytes (elsewhere).
/// Null on allocation failure, leaving the old block untouched.
///
/// # Safety
/// `ptr` owns a single mapping of `old` bytes. The caller relinquishes
/// any bytes past `new` on success.
pub(crate) unsafe fn remap_single(ptr: *mut u8, old: usize, new: usize) -> *mut u8 {
    let page = MmapSource::system().page();
    let (old_r, new_r) = (old.div_ceil(page) * page, new.div_ceil(page) * page);
    if new_r <= old_r {
        if new_r < old_r {
            // SAFETY: both ends are page aligned and the discarded suffix
            // belongs to this mapping. No byte of the prefix moves.
            unsafe { unmap_or_end(ptr.add(new_r), old_r - new_r) };
        }
        return ptr;
    }
    #[cfg(target_os = "linux")]
    {
        // SAFETY: `ptr..ptr + old_r` is a private anonymous mapping `map_single` made.
        let p = unsafe { libc::mremap(ptr.cast(), old_r, new_r, libc::MREMAP_MAYMOVE) };
        if p == libc::MAP_FAILED {
            core::ptr::null_mut()
        } else {
            p.cast()
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let p = map_single(new);
        if !p.is_null() {
            // SAFETY: both mappings hold at least the smaller size; the old one is not used
            // after this.
            unsafe {
                core::ptr::copy_nonoverlapping(ptr, p, old);
                unmap_single(ptr, old);
            }
        }
        p
    }
}

/// Unmaps what [`map_single`] returned for the same `bytes`.
///
/// # Safety
/// `ptr` came from `map_single(bytes)` and is not used afterwards.
pub(crate) unsafe fn unmap_single(ptr: *mut u8, bytes: usize) {
    let source = MmapSource::system();
    let page = source.page();
    // SAFETY: caller contract.
    unsafe { source.unmap(ptr, bytes.div_ceil(page) * page, page) };
}

pub(crate) const SMALL_SLAB_BYTES: usize = 64 * 1024;
const SLAB_CARRIER_SLOTS: usize = 32;
const SLAB_CARRIER_BYTES: usize = SLAB_CARRIER_SLOTS * SMALL_SLAB_BYTES; // 2 MiB
const SLAB_CARRIER_MASK: usize = SLAB_CARRIER_BYTES - 1;
/// Maximum warm (resident) empty 64 KiB slabs kept across all shards and classes (4 MiB
/// total). Freed slabs beyond this cap release their physical pages via `MADV_RELEASE`
/// (`MADV_DONTNEED` on Linux, `MADV_FREE` on macOS/OpenBSD) without splitting the 2 MiB
/// carrier VMA.
pub(crate) const SPARE_SLAB_CAP: usize = 64;
/// Maximum completely empty 2 MiB slab carriers retained before `munmap`ping excess empty
/// carriers back to the OS (4 MiB VA, at most 2 VMAs).
pub(crate) const SPARE_CARRIER_CAP: usize = 2;

struct SlabCarrier {
    base: usize,
    /// Bit `i` is 1 iff slot `i` (`base + i * SMALL_SLAB_BYTES`) is free.
    free_mask: u32,
    /// Bit `i` is 1 iff slot `i` is free and still warm in `warm_stack`.
    warm_mask: u32,
}

struct SlabCarrierPool {
    carriers: Vec<SlabCarrier>,
    warm_stack: Vec<usize>,
    /// Lower bound on the first carrier index with `free_mask != 0`, keeping cold-slab
    /// allocation amortized O(1) while growing across many full 2 MiB carriers.
    first_free: usize,
    /// Exact count of carriers currently having `free_mask == u32::MAX`.
    empty_carriers: usize,
    #[cfg(test)]
    unmapped_carriers: usize,
}

impl SlabCarrierPool {
    const fn new() -> Self {
        Self {
            carriers: Vec::new(),
            warm_stack: Vec::new(),
            first_free: 0,
            empty_carriers: 0,
            #[cfg(test)]
            unmapped_carriers: 0,
        }
    }

    fn take_existing(&mut self) -> Option<*mut u8> {
        if let Some(addr) = self.warm_stack.pop() {
            let carrier_base = addr & !SLAB_CARRIER_MASK;
            let slot = (addr - carrier_base) / SMALL_SLAB_BYTES;
            let bit = 1u32 << slot;
            let idx = self
                .carriers
                .binary_search_by_key(&carrier_base, |c| c.base)
                .expect("warm slab carrier missing");
            let c = &mut self.carriers[idx];
            debug_assert!((c.free_mask & bit) != 0 && (c.warm_mask & bit) != 0);
            if c.free_mask == u32::MAX {
                self.empty_carriers -= 1;
            }
            c.free_mask &= !bit;
            c.warm_mask &= !bit;
            if c.free_mask == 0 && idx == self.first_free {
                self.first_free = idx + 1;
            }
            return Some(addr as *mut u8);
        }
        // Single-pass scan from `first_free`: prefer partially-filled carriers first so live
        // slabs pack into fewer 2 MiB carriers and completely empty carriers can drain/unmap,
        // while advancing `first_free` past any leading full carriers.
        let mut partial_idx = None;
        let mut first_empty = None;
        let mut idx = self.first_free;
        while idx < self.carriers.len() {
            let fm = self.carriers[idx].free_mask;
            if fm == 0 {
                if idx == self.first_free {
                    self.first_free = idx + 1;
                }
            } else if fm != u32::MAX {
                partial_idx = Some(idx);
                break;
            } else if first_empty.is_none() {
                first_empty = Some(idx);
            }
            idx += 1;
        }
        let pick = partial_idx.or(first_empty)?;
        let carrier = &mut self.carriers[pick];
        if carrier.free_mask == u32::MAX {
            self.empty_carriers -= 1;
        }
        let slot = carrier.free_mask.trailing_zeros() as usize;
        let bit = 1u32 << slot;
        carrier.free_mask &= !bit;
        carrier.warm_mask &= !bit;
        if carrier.free_mask == 0 && pick == self.first_free {
            self.first_free = pick + 1;
        }
        Some((carrier.base + slot * SMALL_SLAB_BYTES) as *mut u8)
    }

    fn insert_carrier(&mut self, aligned: usize) {
        let idx = self.carriers.partition_point(|c| c.base < aligned);
        crate::account::allocations::shared(|| self.carriers.insert(
            idx,
            SlabCarrier {
                base: aligned,
                // Slot 0 is handed out immediately; slots 1..31 are untouched (0 resident pages).
                free_mask: !1u32,
                warm_mask: 0,
            },
        ));
        self.first_free = self.first_free.min(idx);
    }

    /// Marks `addr` free in its carrier. Returns `Some(carrier_base)` when the whole
    /// 2 MiB carrier became empty beyond `SPARE_CARRIER_CAP` and was removed for `munmap`.
    fn release_slot(&mut self, addr: usize, keep_warm: bool) -> Option<usize> {
        let carrier_base = addr & !SLAB_CARRIER_MASK;
        let slot = (addr - carrier_base) / SMALL_SLAB_BYTES;
        let bit = 1u32 << slot;
        let idx = self
            .carriers
            .binary_search_by_key(&carrier_base, |c| c.base)
            .expect("freed slab carrier missing");
        let became_empty = {
            let c = &mut self.carriers[idx];
            debug_assert_eq!(c.free_mask & bit, 0);
            c.free_mask |= bit;
            if keep_warm {
                c.warm_mask |= bit;
            }
            c.free_mask == u32::MAX
        };
        self.first_free = self.first_free.min(idx);
        if became_empty {
            self.empty_carriers += 1;
        }
        if keep_warm {
            crate::account::allocations::cache_push(&mut self.warm_stack, addr);
        }
        if became_empty && self.empty_carriers > SPARE_CARRIER_CAP {
            let removed = self.carriers.remove(idx);
            self.empty_carriers -= 1;
            self.first_free = self.first_free.min(self.carriers.len());
            if removed.warm_mask != 0 {
                self.warm_stack
                    .retain(|&a| (a & !SLAB_CARRIER_MASK) != carrier_base);
            }
            #[cfg(test)]
            {
                self.unmapped_carriers += 1;
            }
            return Some(carrier_base);
        }
        debug_assert_eq!(
            self.empty_carriers,
            self.carriers.iter().filter(|c| c.free_mask == u32::MAX).count()
        );
        debug_assert!(self.carriers[..self.first_free].iter().all(|c| c.free_mask == 0));
        None
    }
}

static SLAB_POOL: Mutex<SlabCarrierPool> = Mutex::new(SlabCarrierPool::new());

/// The locks of what is here for the whole runtime ([`make_lock`]).
pub(crate) fn make_locks() {
    use crate::account::allocations::make_lock;
    make_lock(&SLAB_POOL);
}

fn alloc_small_slab_in(pool_lock: &Mutex<SlabCarrierPool>) -> Option<*mut u8> {
    if let Some(ptr) = pool_lock
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take_existing()
    {
        return Some(ptr);
    }
    let page = page_size().unwrap_or(4096);
    if page == 0 || page > SMALL_SLAB_BYTES || !SMALL_SLAB_BYTES.is_multiple_of(page) {
        return None;
    }
    let total = SLAB_CARRIER_BYTES.checked_add(SLAB_CARRIER_BYTES - page)?;
    // SAFETY: anonymous private mapping of `total` bytes; unaligned head/tail trimmed
    // immediately so each carrier occupies a single 2 MiB-aligned VMA.
    let raw = unsafe {
        mmap(
            core::ptr::null_mut(),
            total,
            PROT_READ | PROT_WRITE,
            MAP_PRIVATE | MAP_ANON,
            -1,
            0,
        )
    };
    if raw == MAP_FAILED {
        return None;
    }
    let raw_u8 = raw.cast::<u8>();
    let raw_addr = raw_u8 as usize;
    let aligned = raw_addr.next_multiple_of(SLAB_CARRIER_BYTES);
    let head = aligned - raw_addr;
    let tail = total - head - SLAB_CARRIER_BYTES;
    unsafe {
        if head > 0 {
            unmap_or_end(raw_u8, head);
        }
        if tail > 0 {
            unmap_or_end(raw_u8.add(head + SLAB_CARRIER_BYTES), tail);
        }
        #[cfg(target_os = "linux")]
        libc::madvise(
            aligned as *mut core::ffi::c_void,
            SLAB_CARRIER_BYTES,
            MADV_NOHUGEPAGE,
        );
    }
    {
        let mut pool = pool_lock.lock().unwrap_or_else(|e| e.into_inner());
        pool.insert_carrier(aligned);
    }
    Some(aligned as *mut u8)
}

unsafe fn free_small_slab_in(pool_lock: &Mutex<SlabCarrierPool>, ptr: *mut u8) {
    let addr = ptr as usize;
    let (need_madvise, unmap_base) = {
        let mut pool = pool_lock.lock().unwrap_or_else(|e| e.into_inner());
        if pool.warm_stack.len() < SPARE_SLAB_CAP {
            (false, pool.release_slot(addr, true))
        } else {
            // Keep this slot marked allocated while we release its physical pages outside
            // the lock so no other thread can reuse `ptr` before `madvise` finishes.
            (true, None)
        }
    };
    let unmap_base = if need_madvise {
        // SAFETY: `ptr` is uniquely owned and still marked allocated in its carrier.
        unsafe { libc::madvise(ptr.cast(), SMALL_SLAB_BYTES, MADV_RELEASE) };
        let mut pool = pool_lock.lock().unwrap_or_else(|e| e.into_inner());
        pool.release_slot(addr, false)
    } else {
        unmap_base
    };
    if let Some(carrier_base) = unmap_base {
        // SAFETY: carrier was completely empty and removed from `pool_lock`.
        unsafe { unmap_or_end(carrier_base as *mut u8, SLAB_CARRIER_BYTES) };
    }
}

/// Allocates one [`SMALL_SLAB_BYTES`]-aligned 64 KiB slab carved from a 2 MiB-aligned
/// anonymous carrier. Reuses warm LIFO spares first, then cold slots in existing partially-used
/// carriers, and only maps a fresh 2 MiB carrier (1 VMA for 32 slabs) when all existing
/// carriers are full.
pub(crate) fn alloc_small_slab() -> Option<*mut u8> {
    alloc_small_slab_in(&SLAB_POOL)
}

/// Returns an empty slab from [`alloc_small_slab`] to its 2 MiB carrier. Up to
/// [`SPARE_SLAB_CAP`] (4 MiB) slabs stay warm for zero-fault LIFO reuse; overflow slabs
/// release their physical pages with `MADV_RELEASE` before becoming allocatable again so
/// RSS drops immediately without splitting VMAs, and whole 2 MiB carriers are `munmap`ped
/// once completely empty beyond [`SPARE_CARRIER_CAP`].
///
/// # Safety
/// `ptr` came from `alloc_small_slab()` and has no remaining live references.
pub(crate) unsafe fn free_small_slab(ptr: *mut u8) {
    unsafe { free_small_slab_in(&SLAB_POOL, ptr) };
}

/// Isolated `SlabCarrierPool` instance for deterministic concurrency tests that verify real
/// 2 MiB carrier packing and `munmap` reclamation without interference from parallel tests.
#[cfg(test)]
pub(crate) struct TestSlabCarrierPool(Mutex<SlabCarrierPool>);

#[cfg(test)]
impl TestSlabCarrierPool {
    pub(crate) fn new() -> Self {
        Self(Mutex::new(SlabCarrierPool::new()))
    }

    pub(crate) fn alloc_slab(&self) -> Option<*mut u8> {
        alloc_small_slab_in(&self.0)
    }

    pub(crate) unsafe fn free_slab(&self, ptr: *mut u8) {
        unsafe { free_small_slab_in(&self.0, ptr) };
    }

    pub(crate) fn carrier_count(&self) -> usize {
        self.0.lock().unwrap_or_else(|e| e.into_inner()).carriers.len()
    }

    pub(crate) fn unmapped_carriers(&self) -> usize {
        self.0
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .unmapped_carriers
    }
}

#[cfg(test)]
impl Drop for TestSlabCarrierPool {
    fn drop(&mut self) {
        let pool = self.0.get_mut().unwrap_or_else(|e| e.into_inner());
        for c in pool.carriers.drain(..) {
            if !std::thread::panicking() {
                debug_assert_eq!(c.free_mask, u32::MAX, "TestSlabCarrierPool dropped with live slabs");
            }
            unsafe { unmap_or_end(c.base as *mut u8, SLAB_CARRIER_BYTES) };
        }
    }
}

#[cfg(test)]
mod slab_pool_tests {
    use super::*;

    #[test]
    fn slab_carrier_pool_packs_tracks_first_free_and_reclaims_excess_empty_carriers() {
        let mut pool = SlabCarrierPool::new();
        let mut addrs = Vec::new();
        // Simulate 8 distinct 2 MiB-aligned carriers, filling all 32 slots in each.
        for c in 0..8usize {
            let base = (c + 1) * SLAB_CARRIER_BYTES;
            pool.insert_carrier(base);
            addrs.push(base);
            for _ in 1..SLAB_CARRIER_SLOTS {
                let p = pool.take_existing().expect("partial carrier must satisfy slot") as usize;
                assert_eq!(p & !SLAB_CARRIER_MASK, base);
                addrs.push(p);
            }
            assert_eq!(pool.first_free, c + 1);
            assert_eq!(pool.empty_carriers, 0);
            assert!(pool.take_existing().is_none());
        }
        assert_eq!(pool.carriers.len(), 8);

        // Release all slots cold (keep_warm = false): excess empty carriers beyond
        // `SPARE_CARRIER_CAP` must be returned for `munmap` in exact order.
        let mut unmapped = Vec::new();
        for addr in addrs {
            if let Some(base) = pool.release_slot(addr, false) {
                unmapped.push(base);
            }
        }
        assert_eq!(unmapped.len(), 8 - SPARE_CARRIER_CAP);
        assert_eq!(pool.carriers.len(), SPARE_CARRIER_CAP);
        assert_eq!(pool.empty_carriers, SPARE_CARRIER_CAP);
        assert_eq!(pool.first_free, 0);
    }
}
