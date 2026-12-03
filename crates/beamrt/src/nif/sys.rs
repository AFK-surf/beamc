//! POSIX FFI used by the NIF runtime.

#![allow(non_camel_case_types)]

use core::ffi::{c_char, c_int, c_void};

// ErlNifTid carries the native pthread handle as an opaque pointer.
pub type pthread_t = usize;
const _: () = assert!(size_of::<pthread_t>() == size_of::<libc::pthread_t>());

pub use libc::{
    clock_gettime, dlclose, dlerror, dlopen, dlsym, timespec, CLOCK_MONOTONIC,
    CLOCK_PROCESS_CPUTIME_ID, CLOCK_REALTIME, EINVAL, RTLD_LOCAL, RTLD_NOW,
};

/// Opaque storage large enough (and 16-byte aligned) for any `pthread_mutex_t`,
/// `pthread_cond_t`, `pthread_rwlock_t` or `pthread_attr_t` on Linux, macOS and OpenBSD.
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

pub fn now(clock: libc::clockid_t) -> timespec {
    let mut ts = timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: valid out-pointer.
    unsafe { clock_gettime(clock, &mut ts) };
    ts
}
