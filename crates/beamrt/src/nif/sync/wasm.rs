use super::{name_of, ErlNifThreadOpts, ErlNifTid};
use crate::sys::errno::{EBUSY, ENOTSUP};
use core::ffi::{c_char, c_int, c_void};
use core::ptr;
use std::ffi::CString;

pub struct ErlNifMutex {
    name: CString,
    locked: bool,
}

pub struct ErlNifCond {
    name: CString,
}

pub struct ErlNifRWLock {
    name: CString,
    readers: usize,
    writing: bool,
}

#[no_mangle]
pub unsafe extern "C" fn enif_mutex_create(name: *mut c_char) -> *mut ErlNifMutex {
    Box::into_raw(Box::new(ErlNifMutex {
        name: name_of(name),
        locked: false,
    }))
}

#[no_mangle]
pub unsafe extern "C" fn enif_mutex_destroy(mtx: *mut ErlNifMutex) {
    if !mtx.is_null() {
        drop(Box::from_raw(mtx));
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_mutex_trylock(mtx: *mut ErlNifMutex) -> c_int {
    if (*mtx).locked {
        return EBUSY;
    }
    (*mtx).locked = true;
    0
}

#[no_mangle]
pub unsafe extern "C" fn enif_mutex_lock(mtx: *mut ErlNifMutex) {
    assert_eq!(enif_mutex_trylock(mtx), 0, "recursive Wasm NIF mutex lock");
}

#[no_mangle]
pub unsafe extern "C" fn enif_mutex_unlock(mtx: *mut ErlNifMutex) {
    (*mtx).locked = false;
}

#[no_mangle]
pub unsafe extern "C" fn enif_mutex_name(mtx: *mut ErlNifMutex) -> *mut c_char {
    (*mtx).name.as_ptr().cast_mut()
}

#[no_mangle]
pub unsafe extern "C" fn enif_cond_create(name: *mut c_char) -> *mut ErlNifCond {
    Box::into_raw(Box::new(ErlNifCond {
        name: name_of(name),
    }))
}

#[no_mangle]
pub unsafe extern "C" fn enif_cond_destroy(cnd: *mut ErlNifCond) {
    if !cnd.is_null() {
        drop(Box::from_raw(cnd));
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_cond_signal(_: *mut ErlNifCond) {}

#[no_mangle]
pub unsafe extern "C" fn enif_cond_broadcast(_: *mut ErlNifCond) {}

#[no_mangle]
pub unsafe extern "C" fn enif_cond_wait(_: *mut ErlNifCond, _: *mut ErlNifMutex) {
    // No thread can signal a sleeping reactor. The C API has no error return.
    panic!("condition-variable waits require threads");
}

#[no_mangle]
pub unsafe extern "C" fn enif_cond_name(cnd: *mut ErlNifCond) -> *mut c_char {
    (*cnd).name.as_ptr().cast_mut()
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_create(name: *mut c_char) -> *mut ErlNifRWLock {
    Box::into_raw(Box::new(ErlNifRWLock {
        name: name_of(name),
        readers: 0,
        writing: false,
    }))
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_destroy(lock: *mut ErlNifRWLock) {
    if !lock.is_null() {
        drop(Box::from_raw(lock));
    }
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_tryrlock(lock: *mut ErlNifRWLock) -> c_int {
    if (*lock).writing {
        return EBUSY;
    }
    (*lock).readers += 1;
    0
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_rlock(lock: *mut ErlNifRWLock) {
    assert_eq!(
        enif_rwlock_tryrlock(lock),
        0,
        "Wasm NIF read lock while writing"
    );
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_runlock(lock: *mut ErlNifRWLock) {
    (*lock).readers -= 1;
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_tryrwlock(lock: *mut ErlNifRWLock) -> c_int {
    if (*lock).writing || (*lock).readers != 0 {
        return EBUSY;
    }
    (*lock).writing = true;
    0
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_rwlock(lock: *mut ErlNifRWLock) {
    assert_eq!(
        enif_rwlock_tryrwlock(lock),
        0,
        "contended Wasm NIF write lock"
    );
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_rwunlock(lock: *mut ErlNifRWLock) {
    (*lock).writing = false;
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_name(lock: *mut ErlNifRWLock) -> *mut c_char {
    (*lock).name.as_ptr().cast_mut()
}

#[no_mangle]
pub unsafe extern "C" fn enif_thread_create(
    _: *mut c_char,
    _: *mut ErlNifTid,
    _: Option<unsafe extern "C" fn(*mut c_void) -> *mut c_void>,
    _: *mut c_void,
    _: *mut ErlNifThreadOpts,
) -> c_int {
    ENOTSUP
}

#[no_mangle]
pub extern "C" fn enif_thread_self() -> ErlNifTid {
    ptr::dangling_mut::<u8>().cast()
}

#[no_mangle]
pub extern "C" fn enif_equal_tids(a: ErlNifTid, b: ErlNifTid) -> c_int {
    (a == b) as c_int
}

#[no_mangle]
pub unsafe extern "C" fn enif_thread_exit(_: *mut c_void) {
    panic!("NIF threads are unavailable on Wasm");
}

#[no_mangle]
pub unsafe extern "C" fn enif_thread_join(_: ErlNifTid, _: *mut *mut c_void) -> c_int {
    ENOTSUP
}

#[no_mangle]
pub unsafe extern "C" fn enif_thread_name(tid: ErlNifTid) -> *mut c_char {
    if tid == enif_thread_self() {
        c"beamrt".as_ptr().cast_mut()
    } else {
        ptr::null_mut()
    }
}
