//! `enif_mutex_*`, `enif_cond_*`, `enif_rwlock_*`, `enif_tsd_*` and
//! `enif_thread_*` for native and single-threaded Wasm targets.

#![allow(clippy::missing_safety_doc)]

use super::ffi::ErlNifThreadOpts;
use core::ffi::{c_char, c_int, c_void, CStr};
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::CString;
use std::sync::atomic::{AtomicI32, Ordering};

unsafe fn name_of(p: *const c_char) -> CString {
    if p.is_null() {
        CString::default()
    } else {
        CStr::from_ptr(p).to_owned()
    }
}

#[cfg(not(target_arch = "wasm32"))]
mod native;
#[cfg(target_arch = "wasm32")]
mod wasm;

#[cfg(not(target_arch = "wasm32"))]
pub use native::*;
#[cfg(target_arch = "wasm32")]
pub use wasm::*;

/// Opaque thread identifier.
pub type ErlNifTid = *mut c_void;

// ----- thread-specific data -------------------------------------------------

pub(crate) static NEXT_KEY: AtomicI32 = AtomicI32::new(1);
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
