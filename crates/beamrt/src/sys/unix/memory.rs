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

/// Reserves a native stack slab and protects guard pages where required.
/// Returns its base address and the guard size for each stack in it.
pub(crate) fn reserve_stack_slab(reserve: usize, capacity: usize, hint: usize) -> (usize, usize) {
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
        crate::fatal::out_of_memory(len);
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
    (base, guard)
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
