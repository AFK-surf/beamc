//! `enif_mutex_*`, `enif_cond_*`, `enif_rwlock_*`, `enif_tsd_*` and
//! `enif_thread_*` on top of POSIX threads.

#![allow(clippy::missing_safety_doc)]

use super::ffi::ErlNifThreadOpts;
use super::sys::{self, PthreadStorage};
use core::ffi::{c_char, c_int, c_void, CStr};
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::CString;
use std::sync::atomic::{AtomicI32, Ordering};
use std::sync::{Mutex, OnceLock};

unsafe fn name_of(p: *const c_char) -> CString {
    if p.is_null() {
        CString::default()
    } else {
        CStr::from_ptr(p).to_owned()
    }
}

/// `ErlNifMutex`.
pub struct ErlNifMutex {
    raw: PthreadStorage,
    name: CString,
}

/// `ErlNifCond`.
pub struct ErlNifCond {
    raw: PthreadStorage,
    name: CString,
}

/// `ErlNifRWLock`.
pub struct ErlNifRWLock {
    raw: PthreadStorage,
    name: CString,
}

#[no_mangle]
pub unsafe extern "C" fn enif_mutex_create(name: *mut c_char) -> *mut ErlNifMutex {
    let m = Box::into_raw(Box::new(ErlNifMutex {
        raw: PthreadStorage::zeroed(),
        name: name_of(name),
    }));
    if sys::pthread_mutex_init((*m).raw.as_mut_ptr(), core::ptr::null()) != 0 {
        drop(Box::from_raw(m));
        return core::ptr::null_mut();
    }
    m
}
#[no_mangle]
pub unsafe extern "C" fn enif_mutex_destroy(mtx: *mut ErlNifMutex) {
    if !mtx.is_null() {
        sys::pthread_mutex_destroy((*mtx).raw.as_mut_ptr());
        drop(Box::from_raw(mtx));
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_mutex_trylock(mtx: *mut ErlNifMutex) -> c_int {
    sys::pthread_mutex_trylock((*mtx).raw.as_mut_ptr())
}
#[no_mangle]
pub unsafe extern "C" fn enif_mutex_lock(mtx: *mut ErlNifMutex) {
    sys::pthread_mutex_lock((*mtx).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_mutex_unlock(mtx: *mut ErlNifMutex) {
    sys::pthread_mutex_unlock((*mtx).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_mutex_name(mtx: *mut ErlNifMutex) -> *mut c_char {
    (*mtx).name.as_ptr() as *mut c_char
}

#[no_mangle]
pub unsafe extern "C" fn enif_cond_create(name: *mut c_char) -> *mut ErlNifCond {
    let c = Box::into_raw(Box::new(ErlNifCond {
        raw: PthreadStorage::zeroed(),
        name: name_of(name),
    }));
    if sys::pthread_cond_init((*c).raw.as_mut_ptr(), core::ptr::null()) != 0 {
        drop(Box::from_raw(c));
        return core::ptr::null_mut();
    }
    c
}
#[no_mangle]
pub unsafe extern "C" fn enif_cond_destroy(cnd: *mut ErlNifCond) {
    if !cnd.is_null() {
        sys::pthread_cond_destroy((*cnd).raw.as_mut_ptr());
        drop(Box::from_raw(cnd));
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_cond_signal(cnd: *mut ErlNifCond) {
    sys::pthread_cond_signal((*cnd).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_cond_broadcast(cnd: *mut ErlNifCond) {
    sys::pthread_cond_broadcast((*cnd).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_cond_wait(cnd: *mut ErlNifCond, mtx: *mut ErlNifMutex) {
    sys::pthread_cond_wait((*cnd).raw.as_mut_ptr(), (*mtx).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_cond_name(cnd: *mut ErlNifCond) -> *mut c_char {
    (*cnd).name.as_ptr() as *mut c_char
}

#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_create(name: *mut c_char) -> *mut ErlNifRWLock {
    let l = Box::into_raw(Box::new(ErlNifRWLock {
        raw: PthreadStorage::zeroed(),
        name: name_of(name),
    }));
    if sys::pthread_rwlock_init((*l).raw.as_mut_ptr(), core::ptr::null()) != 0 {
        drop(Box::from_raw(l));
        return core::ptr::null_mut();
    }
    l
}
#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_destroy(l: *mut ErlNifRWLock) {
    if !l.is_null() {
        sys::pthread_rwlock_destroy((*l).raw.as_mut_ptr());
        drop(Box::from_raw(l));
    }
}
#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_tryrlock(l: *mut ErlNifRWLock) -> c_int {
    sys::pthread_rwlock_tryrdlock((*l).raw.as_mut_ptr())
}
#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_rlock(l: *mut ErlNifRWLock) {
    sys::pthread_rwlock_rdlock((*l).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_runlock(l: *mut ErlNifRWLock) {
    sys::pthread_rwlock_unlock((*l).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_tryrwlock(l: *mut ErlNifRWLock) -> c_int {
    sys::pthread_rwlock_trywrlock((*l).raw.as_mut_ptr())
}
#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_rwlock(l: *mut ErlNifRWLock) {
    sys::pthread_rwlock_wrlock((*l).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_rwunlock(l: *mut ErlNifRWLock) {
    sys::pthread_rwlock_unlock((*l).raw.as_mut_ptr());
}
#[no_mangle]
pub unsafe extern "C" fn enif_rwlock_name(l: *mut ErlNifRWLock) -> *mut c_char {
    (*l).name.as_ptr() as *mut c_char
}

// ----- thread-specific data -------------------------------------------------

static NEXT_KEY: AtomicI32 = AtomicI32::new(1);
thread_local! {
    static TSD: RefCell<HashMap<c_int, usize>> = RefCell::new(HashMap::new());
}

#[no_mangle]
pub unsafe extern "C" fn enif_tsd_key_create(_name: *mut c_char, key: *mut c_int) -> c_int {
    *key = NEXT_KEY.fetch_add(1, Ordering::Relaxed);
    0
}
#[no_mangle]
pub extern "C" fn enif_tsd_key_destroy(key: c_int) {
    TSD.with(|m| {
        m.borrow_mut().remove(&key);
    });
}
#[no_mangle]
pub extern "C" fn enif_tsd_set(key: c_int, data: *mut c_void) {
    TSD.with(|m| {
        m.borrow_mut().insert(key, data as usize);
    });
}
#[no_mangle]
pub extern "C" fn enif_tsd_get(key: c_int) -> *mut c_void {
    TSD.with(|m| m.borrow().get(&key).copied().unwrap_or(0) as *mut c_void)
}

// ----- threads ---------------------------------------------------------------

#[no_mangle]
pub unsafe extern "C" fn enif_thread_opts_create(_name: *mut c_char) -> *mut ErlNifThreadOpts {
    Box::into_raw(Box::new(ErlNifThreadOpts {
        suggested_stack_size: -1,
    }))
}
#[no_mangle]
pub unsafe extern "C" fn enif_thread_opts_destroy(opts: *mut ErlNifThreadOpts) {
    if !opts.is_null() {
        drop(Box::from_raw(opts));
    }
}

fn thread_names() -> &'static Mutex<HashMap<usize, CString>> {
    static N: OnceLock<Mutex<HashMap<usize, CString>>> = OnceLock::new();
    N.get_or_init(|| Mutex::new(HashMap::new()))
}

/// `ErlNifTid` is the native `pthread_t` value.
pub type ErlNifTid = *mut c_void;

#[no_mangle]
pub unsafe extern "C" fn enif_thread_create(
    name: *mut c_char,
    tid: *mut ErlNifTid,
    func: Option<unsafe extern "C" fn(*mut c_void) -> *mut c_void>,
    args: *mut c_void,
    opts: *mut ErlNifThreadOpts,
) -> c_int {
    let Some(func) = func else { return sys::EINVAL };
    let mut attr = PthreadStorage::zeroed();
    sys::pthread_attr_init(attr.as_mut_ptr());
    if let Some(o) = opts.as_ref() {
        if o.suggested_stack_size > 0 {
            // Suggested size is in kilowords, like ERTS.
            let bytes = (o.suggested_stack_size as usize * 1024 * core::mem::size_of::<usize>())
                .max(64 * 1024);
            sys::pthread_attr_setstacksize(attr.as_mut_ptr(), bytes);
        }
    }
    let mut th: sys::pthread_t = 0;
    let rc = sys::pthread_create(&mut th, attr.as_mut_ptr(), func, args);
    sys::pthread_attr_destroy(attr.as_mut_ptr());
    if rc != 0 {
        return rc;
    }
    thread_names()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .insert(th, name_of(name));
    *tid = th as ErlNifTid;
    0
}
#[no_mangle]
pub extern "C" fn enif_thread_self() -> ErlNifTid {
    // SAFETY: pthread_self has no preconditions.
    unsafe { sys::pthread_self() as ErlNifTid }
}
#[no_mangle]
pub extern "C" fn enif_equal_tids(a: ErlNifTid, b: ErlNifTid) -> c_int {
    // SAFETY: comparing two pthread_t values.
    (unsafe { sys::pthread_equal(a as usize, b as usize) } != 0) as c_int
}
#[no_mangle]
pub unsafe extern "C" fn enif_thread_exit(resp: *mut c_void) {
    sys::pthread_exit(resp)
}
#[no_mangle]
pub unsafe extern "C" fn enif_thread_join(tid: ErlNifTid, respp: *mut *mut c_void) -> c_int {
    let rc = sys::pthread_join(tid as usize, respp);
    thread_names()
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .remove(&(tid as usize));
    rc
}
#[no_mangle]
pub unsafe extern "C" fn enif_thread_name(tid: ErlNifTid) -> *mut c_char {
    let names = thread_names().lock().unwrap_or_else(|e| e.into_inner());
    match names.get(&(tid as usize)) {
        Some(n) => n.as_ptr() as *mut c_char,
        None => core::ptr::null_mut(),
    }
}
