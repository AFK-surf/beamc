//! `ErlNifEnv`: a term heap plus the calling context of a NIF.

use super::ffi::{ErlNifTerm, NifFptr};
use super::heap::{Heap, HeapArena, Term, TermHeap, NON_VALUE};
use super::NifModule;
use crate::heap::TermAlloc;
use crate::process::{Process, ProcessCtx};
use core::ffi::c_void;
use core::marker::PhantomData;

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
pub struct ErlNifEnv<'p> {
    pub heap: TermHeap<EnvAllocator<'p>>,
    pub kind: EnvKind,
    pub(crate) module: *const NifModule,
    /// Pid of the calling process (`NON_VALUE` when none).
    pub self_pid: Term,
    /// Reduction accounting for the legacy call entry point with a caller-supplied context.
    ctx: *mut ProcessCtx,
    /// Pending exception reason (`NON_VALUE` when none).
    pub exception: Term,
    pub(crate) scheduled: Option<Scheduled>,
    /// Percent of the time slice consumed via `enif_consume_timeslice`.
    pub timeslice_pct: i32,
    /// Private data pointer used while the env is a load env.
    pub(crate) load_priv: *mut *mut c_void,
}

/// The process loan is scoped to one scheduler thread and cannot be sent or turned into
/// an owned message. Load, resource callbacks and independent envs own their allocator.
pub enum EnvAllocator<'p> {
    Owned(HeapArena),
    Process(&'p mut Process, PhantomData<*mut ()>),
}

impl TermAlloc for EnvAllocator<'_> {
    #[inline]
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        match self {
            Self::Owned(arena) => arena.alloc_words(words),
            Self::Process(process, _) => process.alloc_words(words),
        }
    }

    fn free_words(&self) -> usize {
        match self {
            Self::Owned(arena) => arena.free_words(),
            Self::Process(process, _) => process.free_words(),
        }
    }

    #[inline]
    fn track_offheap(&mut self, obj: *mut u64) {
        match self {
            Self::Owned(arena) => arena.track_offheap(obj),
            Self::Process(process, _) => process.track_offheap(obj),
        }
    }
}

impl ErlNifEnv<'static> {
    pub fn new(kind: EnvKind) -> Self {
        Self::with_allocator(kind, EnvAllocator::Owned(HeapArena::new()))
    }

    /// The legacy caller owns the return arena and may only have a context pointer.
    pub fn for_process(module: *const NifModule, pid: Option<Term>, ctx: *mut ProcessCtx) -> Self {
        let mut e = Self::new(EnvKind::Process);
        e.module = module;
        e.self_pid = pid.unwrap_or(NON_VALUE);
        e.ctx = ctx;
        e
    }

    pub(crate) fn boxed_for_process(
        module: *const NifModule,
        pid: Option<Term>,
        ctx: *mut ProcessCtx,
    ) -> Box<Self> {
        Box::write(Box::new_uninit(), Self::for_process(module, pid, ctx))
    }
}

impl<'p> ErlNifEnv<'p> {
    fn with_allocator(kind: EnvKind, allocator: EnvAllocator<'p>) -> Self {
        ErlNifEnv {
            heap: TermHeap { allocator },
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

    /// The scheduler exclusively owns this process until the NIF returns. Its allocator
    /// uses an overflow fragment instead of collecting, so pointers in argv stay live.
    pub(crate) fn on_process(module: *const NifModule, process: &'p mut Process) -> Self {
        let pid = process.pid().0;
        let mut e = Self::with_allocator(
            EnvKind::Process,
            EnvAllocator::Process(process, PhantomData),
        );
        e.module = module;
        e.self_pid = pid;
        e
    }

    /// The legacy context, if supplied, must still be live and exclusively accessible.
    pub(crate) unsafe fn context(&mut self) -> Option<&mut ProcessCtx> {
        match &mut self.heap.allocator {
            EnvAllocator::Owned(_) => self.ctx.as_mut(),
            EnvAllocator::Process(process, _) => Some(&mut process.ctx),
        }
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

    /// Clears an independent environment (`enif_clear_env`).
    pub fn clear(&mut self) {
        if let (EnvKind::Independent, EnvAllocator::Owned(arena)) =
            (self.kind, &mut self.heap.allocator)
        {
            arena.clear();
            self.exception = NON_VALUE;
            self.scheduled = None;
        }
    }

    pub(crate) fn take_message_heap(&mut self) -> Option<Heap> {
        let (EnvKind::Independent, EnvAllocator::Owned(arena)) =
            (self.kind, &mut self.heap.allocator)
        else {
            return None;
        };
        let heap = TermHeap {
            allocator: core::mem::take(arena),
        };
        self.exception = NON_VALUE;
        self.scheduled = None;
        Some(heap)
    }

    pub fn as_ptr(&mut self) -> *mut Self {
        self
    }
}

/// Raw env pointer → reference; null-safe helper for the C entry points.
///
/// # Safety
/// `env` must be null or a live env.
pub(crate) unsafe fn env_mut<'a, 'p>(env: *mut ErlNifEnv<'p>) -> Option<&'a mut ErlNifEnv<'p>> {
    env.as_mut()
}

#[inline]
pub(crate) fn t(x: ErlNifTerm) -> Term {
    x
}
