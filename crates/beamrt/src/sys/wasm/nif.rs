use std::alloc::{alloc, dealloc, realloc as resize, Layout};
use std::ffi::c_void;
use std::ptr;

pub const EINVAL: i32 = super::errno::EINVAL;

pub const CLOCK_REALTIME: u32 = 0;
pub const CLOCK_MONOTONIC: u32 = 1;
pub const CLOCK_PROCESS_CPUTIME_ID: u32 = 2;

#[allow(non_camel_case_types)]
pub struct timespec {
    pub tv_sec: i64,
    pub tv_nsec: i64,
}

pub fn now(clock: u32) -> timespec {
    let ns = match clock {
        CLOCK_REALTIME => super::clock::system_time_ns(),
        CLOCK_MONOTONIC => super::clock::monotonic_ns() as i128,
        _ => 0,
    };
    timespec {
        tv_sec: ns.div_euclid(1_000_000_000) as i64,
        tv_nsec: ns.rem_euclid(1_000_000_000) as i64,
    }
}

// The NIF API is C-style: callers can free without passing a size. Save the
// allocation size in a private prefix, preserving max_align_t alignment.
const PREFIX: usize = 16;

fn layout(size: usize) -> Option<Layout> {
    Layout::from_size_align(size.max(1).checked_add(PREFIX)?, PREFIX).ok()
}

pub unsafe fn malloc(size: usize) -> *mut c_void {
    let Some(layout) = layout(size) else {
        return ptr::null_mut();
    };
    let base = alloc(layout);
    if base.is_null() {
        return ptr::null_mut();
    }
    base.cast::<usize>().write(layout.size());
    base.add(PREFIX).cast()
}

unsafe fn allocation(base: *mut u8) -> Layout {
    let size = base.cast::<usize>().read();
    Layout::from_size_align_unchecked(size, PREFIX)
}

pub unsafe fn realloc(ptr: *mut c_void, size: usize) -> *mut c_void {
    if ptr.is_null() {
        return malloc(size);
    }
    let Some(layout) = layout(size) else {
        return ptr::null_mut();
    };
    let base = ptr.cast::<u8>().sub(PREFIX);
    let new = resize(base, allocation(base), layout.size());
    if new.is_null() {
        return ptr::null_mut();
    }
    new.cast::<usize>().write(layout.size());
    new.add(PREFIX).cast()
}

pub unsafe fn free(ptr: *mut c_void) {
    if !ptr.is_null() {
        let base = ptr.cast::<u8>().sub(PREFIX);
        dealloc(base, allocation(base));
    }
}

#[cfg(target_os = "wasi")]
extern "C" {
    pub fn snprintf(buf: *mut std::ffi::c_char, n: usize, fmt: *const std::ffi::c_char, ...)
        -> i32;
    pub fn fwrite(ptr: *const c_void, size: usize, n: usize, stream: *mut c_void) -> usize;
}
