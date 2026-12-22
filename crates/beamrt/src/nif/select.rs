//! OTP NIF event ownership and messages on the shared I/O poller.

#![allow(clippy::missing_safety_doc)]

#[cfg(not(target_arch = "wasm32"))]
use super::env::{env_mut, t, EnvKind};
use super::env::ErlNifEnv;
use super::ffi::*;
#[cfg(not(target_arch = "wasm32"))]
use super::heap::{self, Heap, OwnedTerm, NON_VALUE};
#[cfg(not(target_arch = "wasm32"))]
use super::hooks;
#[cfg(not(target_arch = "wasm32"))]
use super::resource::{self, ResourceHdr};
#[cfg(not(target_arch = "wasm32"))]
use crate::io_poller::{self, Interest, Watches};
#[cfg(not(target_arch = "wasm32"))]
use beamc_core::abi;
use core::ffi::{c_int, c_void};
#[cfg(not(target_arch = "wasm32"))]
use std::collections::HashMap;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::{Mutex, OnceLock};

#[cfg(not(target_arch = "wasm32"))]
struct EventResource {
    resource: *mut ResourceHdr,
    stopping: bool,
}

// SAFETY: the event table owns a counted reference until STOP completes.
#[cfg(not(target_arch = "wasm32"))]
unsafe impl Send for EventResource {}

#[cfg(not(target_arch = "wasm32"))]
impl Drop for EventResource {
    fn drop(&mut self) {
        unsafe { resource::release(self.resource) };
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn events() -> &'static Mutex<HashMap<c_int, EventResource>> {
    static EVENTS: OnceLock<Mutex<HashMap<c_int, EventResource>>> = OnceLock::new();
    EVENTS.get_or_init(|| Mutex::new(HashMap::new()))
}

#[cfg(not(target_arch = "wasm32"))]
const KINDS: [(c_int, Interest, c_int, &str); 3] = [
    (
        ERL_NIF_SELECT_READ,
        Interest::Read,
        ERL_NIF_SELECT_READ_CANCELLED,
        "ready_input",
    ),
    (
        ERL_NIF_SELECT_WRITE,
        Interest::Write,
        ERL_NIF_SELECT_WRITE_CANCELLED,
        "ready_output",
    ),
    (
        ERL_NIF_SELECT_ERROR,
        Interest::Error,
        ERL_NIF_SELECT_ERROR_CANCELLED,
        "ready_error",
    ),
];

const FAIL: c_int = i32::MIN;

#[cfg(not(target_arch = "wasm32"))]
#[allow(clippy::too_many_arguments)]
unsafe fn do_select(
    env: *mut ErlNifEnv,
    e: ErlNifEvent,
    mode: c_int,
    obj: *mut c_void,
    pid: *const ErlNifPid,
    msg: ErlNifTerm,
    msg_env: *mut ErlNifEnv,
    custom: bool,
) -> c_int {
    if e < 0 {
        return FAIL | ERL_NIF_SELECT_INVALID_EVENT;
    }
    if obj.is_null() {
        return FAIL | ERL_NIF_SELECT_FAILED;
    }
    let hdr = resource::hdr_of(obj);
    let cbs = (*(*hdr).rtype).callbacks();
    let Ok(poller) = io_poller::for_fd(e) else {
        return FAIL | ERL_NIF_SELECT_FAILED;
    };
    let mut selected = events().lock().unwrap_or_else(|e| e.into_inner());
    if selected
        .get(&e)
        .is_some_and(|reg| reg.resource != hdr || reg.stopping)
    {
        return FAIL | ERL_NIF_SELECT_INVALID_EVENT;
    }
    if mode & ERL_NIF_SELECT_STOP != 0 {
        match selected.entry(e) {
            std::collections::hash_map::Entry::Occupied(mut reg) => {
                reg.get_mut().stopping = true;
                poller.stop(e);
            }
            std::collections::hash_map::Entry::Vacant(reg) => {
                resource::keep(hdr);
                reg.insert(EventResource {
                    resource: hdr,
                    stopping: true,
                });
            }
        }
        drop(selected);
        if let Some(stop) = cbs.stop {
            let mut cenv = ErlNifEnv::new(EnvKind::Callback);
            stop(&mut cenv, obj, e, 1);
        }
        let mut selected = events().lock().unwrap_or_else(|e| e.into_inner());
        let removed = selected.remove(&e);
        drop(selected);
        drop(removed);
        return ERL_NIF_SELECT_STOP_CALLED;
    }
    if mode & ERL_NIF_SELECT_CANCEL != 0 {
        let mut out = 0;
        if selected.contains_key(&e) {
            for (bit, which, cancelled, _) in KINDS {
                if mode & bit != 0 && poller.cancel(e, which) {
                    out |= cancelled;
                }
            }
        }
        return out;
    }
    if cbs.stop.is_none() || KINDS.iter().all(|(bit, _, _, _)| mode & bit == 0) {
        return FAIL | ERL_NIF_SELECT_INVALID_EVENT;
    }
    let target = match pid.as_ref() {
        Some(p) => t(p.pid),
        None => match env_mut(env) {
            Some(en) if en.self_pid != NON_VALUE => en.self_pid,
            _ => return FAIL | ERL_NIF_SELECT_FAILED,
        },
    };
    // Copy first. An unsuccessful registration must leave msg_env intact.
    let custom_msg = custom.then(|| OwnedTerm::new(t(msg)));
    let reference = if custom {
        heap::atom_term(abi::ATOM_UNDEFINED)
    } else {
        t(msg)
    };
    let mut watches = Watches::default();
    for (bit, which, _, tag) in KINDS {
        if mode & bit == 0 {
            continue;
        }
        let owned = match &custom_msg {
            Some(m) => m.clone(),
            None => {
                let mut h = Heap::new();
                let rterm = h.resource(hdr);
                let r = heap::copy_term(reference, &mut h);
                let tuple = h.tuple(&[heap::mk_atom("select"), rterm, r, heap::mk_atom(tag)]);
                OwnedTerm::from_heap(h, tuple)
            }
        };
        watches[which as usize] = Some(Box::new(move || {
            hooks().send(target, owned);
        }));
    }
    if let Err(err) = poller.arm(e, watches) {
        let reason = match err.raw_os_error() {
            Some(libc::EBADF | libc::EINVAL | libc::EPERM) => ERL_NIF_SELECT_INVALID_EVENT,
            _ => ERL_NIF_SELECT_FAILED,
        };
        return FAIL | reason;
    }
    selected.entry(e).or_insert_with(|| {
        resource::keep(hdr);
        EventResource {
            resource: hdr,
            stopping: false,
        }
    });
    if custom {
        if let Some(me) = env_mut(msg_env) {
            me.clear();
        }
    }
    0
}

#[cfg(target_arch = "wasm32")]
#[allow(clippy::too_many_arguments)]
unsafe fn do_select(
    _: *mut ErlNifEnv,
    _: ErlNifEvent,
    _: c_int,
    _: *mut c_void,
    _: *const ErlNifPid,
    _: ErlNifTerm,
    _: *mut ErlNifEnv,
    _: bool,
) -> c_int {
    FAIL | ERL_NIF_SELECT_NOTSUP
}

#[no_mangle]
pub unsafe extern "C" fn enif_select(
    env: *mut ErlNifEnv,
    e: ErlNifEvent,
    mode: c_int,
    obj: *mut c_void,
    pid: *const ErlNifPid,
    reference: ErlNifTerm,
) -> c_int {
    do_select(
        env,
        e,
        mode,
        obj,
        pid,
        reference,
        core::ptr::null_mut(),
        false,
    )
}

#[no_mangle]
pub unsafe extern "C" fn enif_select_x(
    env: *mut ErlNifEnv,
    e: ErlNifEvent,
    mode: c_int,
    obj: *mut c_void,
    pid: *const ErlNifPid,
    msg: ErlNifTerm,
    msg_env: *mut ErlNifEnv,
) -> c_int {
    let custom = mode & ERL_NIF_SELECT_CUSTOM_MSG != 0;
    do_select(
        env,
        e,
        mode & !ERL_NIF_SELECT_CUSTOM_MSG,
        obj,
        pid,
        msg,
        msg_env,
        custom,
    )
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    static CONTROL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    use std::sync::atomic::Ordering::SeqCst;
    CONTROL.fetch_add(usize::from(change), SeqCst);
    let mut fds: Vec<_> = events().lock().unwrap_or_else(|e| e.into_inner()).keys().copied().collect();
    fds.sort();
    format!("{fds:?} {}", CONTROL.load(SeqCst))
}
