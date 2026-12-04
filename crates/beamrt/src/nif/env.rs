//! `ErlNifEnv`: a term heap plus the calling context of a NIF.

use super::ffi::{ErlNifTerm, NifFptr};
use super::heap::{Heap, Term, NON_VALUE};
use super::NifModule;
use crate::process::ProcessCtx;
use core::ffi::c_void;

/// What kind of environment this is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EnvKind {
    /// Bound to a calling process for the duration of a NIF call.
    Process,
    /// Created by `enif_alloc_env` (process independent).
    Independent,
    /// Passed to `load`/`upgrade`/`unload` callbacks.
    Load,
    /// Passed to resource `dtor`/`stop`/`down`/`dyncall` callbacks.
    Callback,
}

/// A continuation requested with `enif_schedule_nif`.
pub struct Scheduled {
    pub name: String,
    pub flags: u32,
    pub fptr: NifFptr,
    pub args: Vec<Term>,
}

/// Opaque `ErlNifEnv` handed to C.
pub struct ErlNifEnv {
    pub heap: Heap,
    pub kind: EnvKind,
    pub(crate) module: *const NifModule,
    /// Pid of the calling process (`NON_VALUE` when none).
    pub self_pid: Term,
    /// Calling process context, used for reduction accounting (may be null).
    pub ctx: *mut ProcessCtx,
    /// Pending exception reason (`NON_VALUE` when none).
    pub exception: Term,
    pub(crate) scheduled: Option<Scheduled>,
    /// Percent of the time slice consumed via `enif_consume_timeslice`.
    pub timeslice_pct: i32,
    /// Private data pointer used while the env is a load env.
    pub(crate) load_priv: *mut *mut c_void,
}

impl ErlNifEnv {
    pub fn new(kind: EnvKind) -> Self {
        ErlNifEnv {
            heap: Heap::new(),
            kind,
            module: core::ptr::null(),
            self_pid: NON_VALUE,
            ctx: core::ptr::null_mut(),
            exception: NON_VALUE,
            scheduled: None,
            timeslice_pct: 0,
            load_priv: core::ptr::null_mut(),
        }
    }

    /// A process-bound env for calling a NIF of `module`.
    pub fn for_process(module: *const NifModule, pid: Option<Term>, ctx: *mut ProcessCtx) -> Self {
        let mut e = ErlNifEnv::new(EnvKind::Process);
        e.module = module;
        e.self_pid = pid.unwrap_or(NON_VALUE);
        e.ctx = ctx;
        e
    }

    #[inline]
    pub(crate) fn boxed_for_process(
        module: *const NifModule,
        pid: Option<Term>,
        ctx: *mut ProcessCtx,
    ) -> Box<Self> {
        Box::write(Box::new_uninit(), Self::for_process(module, pid, ctx))
    }

    pub fn module(&self) -> Option<&NifModule> {
        // SAFETY: registered modules are never freed.
        unsafe { self.module.as_ref() }
    }

    pub fn module_name(&self) -> &str {
        self.module().map_or("", |m| m.name.as_str())
    }

    pub fn has_exception(&self) -> bool {
        self.exception != NON_VALUE
    }

    /// Clears terms and pending state (`enif_clear_env`).
    pub fn clear(&mut self) {
        self.heap.clear();
        self.exception = NON_VALUE;
        self.scheduled = None;
    }

    pub fn as_ptr(&mut self) -> *mut ErlNifEnv {
        self
    }
}

/// Raw env pointer → reference; null-safe helper for the C entry points.
///
/// # Safety
/// `env` must be null or a live env.
pub(crate) unsafe fn env_mut<'a>(env: *mut ErlNifEnv) -> Option<&'a mut ErlNifEnv> {
    env.as_mut()
}

#[inline]
pub(crate) fn t(x: ErlNifTerm) -> Term {
    x as Term
}
