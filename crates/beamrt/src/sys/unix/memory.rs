use std::alloc::{GlobalAlloc, Layout, System};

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
    CARRIERS.get_or_init(|| {
        let schedulers = crate::scheduler::Config::default().schedulers;
        crate::carrier::Carriers::new(MmapSource::system(), schedulers + 1)
    })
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
/// [`SINGLE_BLOCK_THRESHOLD`](crate::carrier::SINGLE_BLOCK_THRESHOLD)), keeping its contents; it may move. Linux moves the pages
/// (`mremap`); elsewhere the bytes are copied to a new mapping. Null when the memory is not
/// there (the old block is then untouched).
///
/// # Safety
/// `ptr` came from `map_single(old)` (or this function with `new == old`).
pub(crate) unsafe fn remap_single(ptr: *mut u8, old: usize, new: usize) -> *mut u8 {
    let page = MmapSource::system().page();
    let (old_r, new_r) = (old.div_ceil(page) * page, new.div_ceil(page) * page);
    if old_r == new_r {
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
                core::ptr::copy_nonoverlapping(ptr, p, old.min(new));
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
