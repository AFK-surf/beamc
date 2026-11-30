//! `enif_select` / `enif_select_x`: one-shot readiness notifications delivered
//! as messages, backed by a pluggable [`SelectBackend`]. The default backend is
//! a `poll(2)` netpoll thread; the scheduler (Track 4) can install its own
//! epoll/kqueue netpoller with [`set_select_backend`].

#![allow(clippy::missing_safety_doc)]

use super::env::{env_mut, t, EnvKind, ErlNifEnv};
use super::ffi::*;
use super::heap::{self, Heap, OwnedTerm, Term, NON_VALUE};
use super::resource::{self, ResourceHdr};
use super::{hooks, sys};
use beamc_core::abi;
use core::ffi::{c_int, c_void};
use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

/// Which readiness a registration waits for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Interest {
    Read,
    Write,
    Error,
}

/// A pending one-shot notification.
pub struct Notify {
    pub pid: Term,
    pub msg: OwnedTerm,
}

/// Pluggable netpoll backend.
pub trait SelectBackend: Send + Sync {
    /// Arms a one-shot interest; replaces an existing one of the same kind.
    ///
    /// # Safety
    /// `res` must be a live resource; the backend takes its own reference.
    unsafe fn arm(&self, fd: c_int, res: *mut ResourceHdr, which: Interest, notify: Notify);
    /// Cancels an interest; returns whether one was armed.
    fn cancel(&self, fd: c_int, which: Interest) -> bool;
    /// Drops every interest for `fd` (`ERL_NIF_SELECT_STOP`); returns whether any existed.
    fn stop(&self, fd: c_int) -> bool;
}

struct Reg {
    res: *mut ResourceHdr,
    pending: HashMap<Interest, Notify>,
}

// SAFETY: the registration holds a counted resource reference.
unsafe impl Send for Reg {}

impl Drop for Reg {
    fn drop(&mut self) {
        // SAFETY: the registration owns one reference.
        unsafe { resource::release(self.res) };
    }
}

/// Default backend: a dedicated `poll(2)` thread with a self-pipe for wakeups.
pub struct PollThread {
    regs: Mutex<HashMap<c_int, Reg>>,
    wake_w: c_int,
}

impl PollThread {
    fn start() -> Arc<PollThread> {
        let mut fds = [0 as c_int; 2];
        // SAFETY: valid out-array.
        if unsafe { sys::pipe(fds.as_mut_ptr()) } != 0 {
            panic!("enif_select: pipe() failed");
        }
        let me = Arc::new(PollThread {
            regs: Mutex::new(HashMap::new()),
            wake_w: fds[1],
        });
        let worker = Arc::clone(&me);
        let wake_r = fds[0];
        std::thread::Builder::new()
            .name("beamrt_netpoll".into())
            .spawn(move || worker.run(wake_r))
            .expect("spawn netpoll thread");
        me
    }

    fn wake(&self) {
        let b = [1u8];
        // SAFETY: writing one byte to our own pipe.
        unsafe { sys::write(self.wake_w, b.as_ptr().cast(), 1) };
    }

    fn run(&self, wake_r: c_int) {
        let mut buf = [0u8; 64];
        loop {
            let mut pfds = vec![sys::pollfd {
                fd: wake_r,
                events: sys::POLLIN,
                revents: 0,
            }];
            {
                let regs = self.regs.lock().unwrap_or_else(|e| e.into_inner());
                for (&fd, reg) in regs.iter() {
                    let mut ev = 0i16;
                    if reg.pending.contains_key(&Interest::Read) {
                        ev |= sys::POLLIN;
                    }
                    if reg.pending.contains_key(&Interest::Write) {
                        ev |= sys::POLLOUT;
                    }
                    if ev != 0 || reg.pending.contains_key(&Interest::Error) {
                        pfds.push(sys::pollfd {
                            fd,
                            events: ev,
                            revents: 0,
                        });
                    }
                }
            }
            // SAFETY: valid pollfd array.
            let n = unsafe { sys::poll(pfds.as_mut_ptr(), pfds.len() as sys::Nfds, -1) };
            if n <= 0 {
                continue;
            }
            if pfds[0].revents != 0 {
                // SAFETY: draining our own pipe.
                unsafe { sys::read(wake_r, buf.as_mut_ptr().cast(), buf.len()) };
            }
            let mut fire: Vec<Notify> = Vec::new();
            {
                let mut regs = self.regs.lock().unwrap_or_else(|e| e.into_inner());
                for p in &pfds[1..] {
                    let rev = p.revents;
                    if rev == 0 || rev & sys::POLLNVAL != 0 {
                        continue;
                    }
                    let Some(reg) = regs.get_mut(&p.fd) else {
                        continue;
                    };
                    let err = rev & (sys::POLLERR | sys::POLLHUP) != 0;
                    if rev & sys::POLLIN != 0 || err {
                        fire.extend(reg.pending.remove(&Interest::Read));
                    }
                    if rev & sys::POLLOUT != 0 || err {
                        fire.extend(reg.pending.remove(&Interest::Write));
                    }
                    if rev & sys::POLLERR != 0 {
                        fire.extend(reg.pending.remove(&Interest::Error));
                    }
                    if reg.pending.is_empty() {
                        regs.remove(&p.fd);
                    }
                }
            }
            let h = hooks();
            for n in fire {
                h.send(n.pid, n.msg);
            }
        }
    }
}

impl SelectBackend for PollThread {
    unsafe fn arm(&self, fd: c_int, res: *mut ResourceHdr, which: Interest, notify: Notify) {
        let mut regs = self.regs.lock().unwrap_or_else(|e| e.into_inner());
        let reg = regs.entry(fd).or_insert_with(|| {
            // SAFETY: `res` is live (the caller holds the NIF object).
            unsafe { resource::keep(res) };
            Reg {
                res,
                pending: HashMap::new(),
            }
        });
        reg.pending.insert(which, notify);
        drop(regs);
        self.wake();
    }
    fn cancel(&self, fd: c_int, which: Interest) -> bool {
        let mut regs = self.regs.lock().unwrap_or_else(|e| e.into_inner());
        let Some(reg) = regs.get_mut(&fd) else {
            return false;
        };
        let had = reg.pending.remove(&which).is_some();
        if reg.pending.is_empty() {
            regs.remove(&fd);
        }
        drop(regs);
        self.wake();
        had
    }
    fn stop(&self, fd: c_int) -> bool {
        let had = self
            .regs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&fd)
            .is_some();
        self.wake();
        had
    }
}

fn backend_cell() -> &'static RwLock<Option<Arc<dyn SelectBackend>>> {
    static B: OnceLock<RwLock<Option<Arc<dyn SelectBackend>>>> = OnceLock::new();
    B.get_or_init(|| RwLock::new(None))
}

/// Installs a scheduler-integrated netpoll backend.
pub fn set_select_backend(b: Arc<dyn SelectBackend>) {
    *backend_cell().write().unwrap_or_else(|e| e.into_inner()) = Some(b);
}

fn backend() -> Arc<dyn SelectBackend> {
    if let Some(b) = backend_cell()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .clone()
    {
        return b;
    }
    let mut w = backend_cell().write().unwrap_or_else(|e| e.into_inner());
    w.get_or_insert_with(|| PollThread::start() as Arc<dyn SelectBackend>)
        .clone()
}

const FAIL: c_int = i32::MIN;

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
    let be = backend();
    if mode & ERL_NIF_SELECT_STOP != 0 {
        be.stop(e);
        if let Some(stop) = cbs.stop {
            let mut cenv = ErlNifEnv::new(EnvKind::Callback);
            stop(&mut cenv, obj, e, 1);
        }
        return ERL_NIF_SELECT_STOP_CALLED;
    }
    let kinds: Vec<(c_int, Interest, c_int, &str)> = vec![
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
    if mode & ERL_NIF_SELECT_CANCEL != 0 {
        let mut out = 0;
        for (bit, which, cancelled, _) in kinds {
            if mode & bit != 0 && be.cancel(e, which) {
                out |= cancelled;
            }
        }
        return out;
    }
    if cbs.stop.is_none() {
        return FAIL | ERL_NIF_SELECT_INVALID_EVENT;
    }
    let target = match pid.as_ref() {
        Some(p) => t(p.pid),
        None => match env_mut(env) {
            Some(en) if en.self_pid != NON_VALUE => en.self_pid,
            _ => return FAIL | ERL_NIF_SELECT_FAILED,
        },
    };
    let custom_msg: Option<OwnedTerm> = if custom {
        Some(match env_mut(msg_env) {
            Some(me) => {
                let h = core::mem::take(&mut me.heap);
                me.clear();
                OwnedTerm::from_heap(h, t(msg))
            }
            None => OwnedTerm::new(t(msg)),
        })
    } else {
        None
    };
    let reference = if custom {
        heap::atom_term(abi::ATOM_UNDEFINED)
    } else {
        t(msg)
    };
    for (bit, which, _, tag) in kinds {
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
        be.arm(
            e,
            hdr,
            which,
            Notify {
                pid: target,
                msg: owned,
            },
        );
    }
    0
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
