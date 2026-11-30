//! Minimal POSIX FFI used by the NIF runtime (no `libc` crate dependency, so
//! `crates/beamrt/Cargo.toml` stays untouched). Linux and macOS share these
//! signatures; platform-specific constants are `cfg`-gated.

#![allow(non_camel_case_types)]

use core::ffi::{c_char, c_int, c_long, c_void};

pub type pthread_t = usize;

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct timespec {
    pub tv_sec: i64,
    pub tv_nsec: c_long,
}

/// `nfds_t` (`unsigned long` on Linux, `unsigned int` on Darwin).
#[cfg(target_os = "macos")]
pub type Nfds = u32;
#[cfg(not(target_os = "macos"))]
pub type Nfds = u64;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct pollfd {
    pub fd: c_int,
    pub events: i16,
    pub revents: i16,
}

pub const POLLIN: i16 = 0x001;
pub const POLLOUT: i16 = 0x004;
pub const POLLERR: i16 = 0x008;
pub const POLLHUP: i16 = 0x010;
pub const POLLNVAL: i16 = 0x020;

pub const RTLD_LAZY: c_int = 0x1;
pub const RTLD_NOW: c_int = 0x2;
#[cfg(target_os = "linux")]
pub const RTLD_LOCAL: c_int = 0;
#[cfg(target_os = "macos")]
pub const RTLD_LOCAL: c_int = 0x4;
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub const RTLD_LOCAL: c_int = 0;

#[cfg(target_os = "macos")]
pub const CLOCK_MONOTONIC: c_int = 6;
#[cfg(not(target_os = "macos"))]
pub const CLOCK_MONOTONIC: c_int = 1;
#[cfg(target_os = "macos")]
pub const CLOCK_PROCESS_CPUTIME_ID: c_int = 12;
#[cfg(not(target_os = "macos"))]
pub const CLOCK_PROCESS_CPUTIME_ID: c_int = 2;
pub const CLOCK_REALTIME: c_int = 0;

pub const EINVAL: c_int = 22;

/// Opaque storage large enough (and 16-byte aligned) for any `pthread_mutex_t`,
/// `pthread_cond_t`, `pthread_rwlock_t` or `pthread_attr_t` on Linux/macOS.
#[repr(C, align(16))]
pub struct PthreadStorage(pub [u8; 256]);

impl PthreadStorage {
    pub const fn zeroed() -> Self {
        Self([0; 256])
    }
    pub fn as_mut_ptr(&mut self) -> *mut c_void {
        self.0.as_mut_ptr().cast()
    }
}

extern "C" {
    pub fn malloc(size: usize) -> *mut c_void;
    pub fn calloc(n: usize, size: usize) -> *mut c_void;
    pub fn realloc(p: *mut c_void, size: usize) -> *mut c_void;
    pub fn free(p: *mut c_void);

    pub fn dlopen(filename: *const c_char, flag: c_int) -> *mut c_void;
    pub fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    pub fn dlclose(handle: *mut c_void) -> c_int;
    pub fn dlerror() -> *mut c_char;

    pub fn pthread_create(
        thread: *mut pthread_t,
        attr: *const c_void,
        start: unsafe extern "C" fn(*mut c_void) -> *mut c_void,
        arg: *mut c_void,
    ) -> c_int;
    pub fn pthread_join(thread: pthread_t, retval: *mut *mut c_void) -> c_int;
    pub fn pthread_exit(retval: *mut c_void) -> !;
    pub fn pthread_self() -> pthread_t;
    pub fn pthread_equal(a: pthread_t, b: pthread_t) -> c_int;
    pub fn pthread_attr_init(attr: *mut c_void) -> c_int;
    pub fn pthread_attr_destroy(attr: *mut c_void) -> c_int;
    pub fn pthread_attr_setstacksize(attr: *mut c_void, size: usize) -> c_int;

    pub fn pthread_mutex_init(m: *mut c_void, attr: *const c_void) -> c_int;
    pub fn pthread_mutex_destroy(m: *mut c_void) -> c_int;
    pub fn pthread_mutex_lock(m: *mut c_void) -> c_int;
    pub fn pthread_mutex_trylock(m: *mut c_void) -> c_int;
    pub fn pthread_mutex_unlock(m: *mut c_void) -> c_int;
    pub fn pthread_cond_init(c: *mut c_void, attr: *const c_void) -> c_int;
    pub fn pthread_cond_destroy(c: *mut c_void) -> c_int;
    pub fn pthread_cond_signal(c: *mut c_void) -> c_int;
    pub fn pthread_cond_broadcast(c: *mut c_void) -> c_int;
    pub fn pthread_cond_wait(c: *mut c_void, m: *mut c_void) -> c_int;
    pub fn pthread_rwlock_init(l: *mut c_void, attr: *const c_void) -> c_int;
    pub fn pthread_rwlock_destroy(l: *mut c_void) -> c_int;
    pub fn pthread_rwlock_rdlock(l: *mut c_void) -> c_int;
    pub fn pthread_rwlock_tryrdlock(l: *mut c_void) -> c_int;
    pub fn pthread_rwlock_wrlock(l: *mut c_void) -> c_int;
    pub fn pthread_rwlock_trywrlock(l: *mut c_void) -> c_int;
    pub fn pthread_rwlock_unlock(l: *mut c_void) -> c_int;

    pub fn clock_gettime(clk: c_int, ts: *mut timespec) -> c_int;

    pub fn poll(fds: *mut pollfd, nfds: Nfds, timeout: c_int) -> c_int;
    pub fn pipe(fds: *mut c_int) -> c_int;
    pub fn read(fd: c_int, buf: *mut c_void, n: usize) -> isize;
    pub fn write(fd: c_int, buf: *const c_void, n: usize) -> isize;
    pub fn close(fd: c_int) -> c_int;

    pub fn snprintf(buf: *mut c_char, n: usize, fmt: *const c_char, ...) -> c_int;
    pub fn fwrite(ptr: *const c_void, size: usize, n: usize, stream: *mut c_void) -> usize;
}

/// Returns the most recent `dlerror()` text (or a generic message).
pub fn last_dl_error() -> String {
    // SAFETY: dlerror returns either NULL or a NUL-terminated thread-local string.
    unsafe {
        let p = dlerror();
        if p.is_null() {
            "unknown dynamic loader error".to_owned()
        } else {
            core::ffi::CStr::from_ptr(p).to_string_lossy().into_owned()
        }
    }
}

pub fn now(clock: c_int) -> timespec {
    let mut ts = timespec::default();
    // SAFETY: valid out-pointer.
    unsafe { clock_gettime(clock, &mut ts) };
    ts
}
