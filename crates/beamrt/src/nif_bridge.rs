//! Bridge between process heaps (`crate::heap::TermAlloc`) and `erl_nif` environment
//! arenas (`crate::nif::heap::Heap`), plus the scheduler hooks the NIF layer needs
//! (`enif_send`, `enif_whereis_pid`, ...).
//!
//! Because `crate::nif::heap::Heap` implements `crate::heap::TermAlloc` and shares the
//! exact single-source-of-truth boxed term layouts of `crate::term`/`crate::heap`/`crate::map`/
//! `crate::binary`/`crate::record`, crossing the boundary is a single iterative Cheney
//! deep copy (`crate::heap::copy_term`) with zero layout conversion.

use crate::asm_ctx::BLOCK;
use crate::bif::Exc;
use crate::exports::{fail, xret_addr};
use crate::heap::{self, TermAlloc};
use crate::nif::heap as nh;
use crate::nif::{self, Caller, DirtyKind, NifCall, NifExport, NifOutcome, NifPhase, RuntimeHooks};
use crate::process::{DirtyCall, Process, Y_DIRTY, Y_DIRTY_DONE};
use crate::scheduler;
use crate::term::{self, Eterm};
use std::sync::Arc;

/// Deep-copies a process-heap term into the NIF arena `h` (iterative, zero layout conversion).
#[inline]
pub fn to_nif(t: Eterm, h: &mut nh::Heap) -> nh::Term {
    heap::copy_term(t, h).0
}

/// Deep-copies a NIF environment term onto a process heap / fragment (iterative, zero layout conversion).
#[inline]
pub fn from_nif<A: TermAlloc + ?Sized>(t: nh::Term, a: &mut A) -> Eterm {
    heap::copy_term(Eterm(t), a)
}

/// Process-heap `HDR_RESOURCE_BIN` for resource `res` (takes its own reference, released
/// through the MSO list when the term dies).
///
/// # Safety
/// `res` must be a live resource the caller holds a reference to.
pub unsafe fn make_resource<A: TermAlloc + ?Sized>(
    a: &mut A,
    res: *mut nif::resource::ResourceHdr,
) -> Eterm {
    term::make_resource_box(a, res.cast())
}

/// Runs `nif` on `x_regs[0..arity]` for the calling process: the result goes to `x_regs[0]`
/// and `beamc_xret` is returned; a NIF exception (`enif_raise_exception`, badarg) is
/// raised as `error:Reason` (returns 0).
///
/// Dirty NIFs (`ERL_NIF_DIRTY_JOB_CPU_BOUND` / `IO_BOUND`, including dirty
/// `enif_schedule_nif` continuations) never block the normal scheduler: the call state is
/// parked in `Process::nif_call`, the process yields with `Y_DIRTY` (returns [`BLOCK`]) and
/// is run by the scheduler's dirty CPU/IO pool, where this helper is re-entered (the
/// blocking-thunk resume protocol) and executes the dirty step; it then yields with
/// `Y_DIRTY_DONE` and finishes on a normal scheduler. Meanwhile the normal scheduler
/// thread keeps running other BEAM processes.
pub fn call_nif_xregs(p: &mut Process, nif: &Arc<NifExport>, arity: usize) -> u64 {
    if let Some(call) = p.nif_call.take() {
        return step_nif(p, call);
    }

    let pid = p.pid().0;
    let ctx = p.ctx_ptr();
    let mut call = NifCall::prepare(
        nif,
        Caller {
            pid: Some(pid),
            ctx,
        },
    );
    let args = (0..arity)
        .map(|index| to_nif(p.x(index), &mut call.arg_heap))
        .collect();
    call.set_args(args);

    if let Some(out) = call.run_here(None) {
        return finish_nif(p, call, out);
    }
    park_nif(p, Box::new(call))
}

/// Continues the NIF call parked in `Process::nif_call` (a resolver re-entered after a
/// dirty migration: its own arguments may no longer describe the call, e.g. after
/// `erlang:apply/3` unpacked its argument list into the x registers).
pub fn resume_nif_xregs(p: &mut Process) -> u64 {
    match p.nif_call.take() {
        Some(call) => step_nif(p, call),
        None => 0,
    }
}

fn step_nif(p: &mut Process, mut call: Box<NifCall>) -> u64 {
    let here = match call.phase {
        NifPhase::Normal => None,
        NifPhase::ToDirty(k) => {
            // Now running on a dirty thread of pool `k`.
            p.dirty = None;
            Some(k)
        }
        NifPhase::Back => {
            let out = call.outcome.take().expect("dirty NIF outcome");
            return finish_nif(p, call, out);
        }
    };
    match call.run_here(here) {
        Some(out) if here.is_none() => finish_nif(p, call, out),
        Some(out) => {
            // Done on the dirty thread: deliver on a normal scheduler.
            call.outcome = Some(out);
            call.phase = NifPhase::Back;
            p.nif_call = Some(call);
            p.yield_reason = Y_DIRTY_DONE;
            BLOCK
        }
        None => park_nif(p, call),
    }
}

fn park_nif(p: &mut Process, mut call: Box<NifCall>) -> u64 {
    match call.next_kind() {
        Some(kind) => {
            call.phase = NifPhase::ToDirty(kind);
            p.dirty = Some(DirtyCall {
                io: kind == DirtyKind::Io,
                f: Box::new(|_| 0),
                result: 0,
            });
            p.yield_reason = Y_DIRTY;
        }
        None => {
            // A dirty step scheduled a normal continuation: migrate back first.
            call.phase = NifPhase::Normal;
            p.yield_reason = Y_DIRTY_DONE;
        }
    }
    p.nif_call = Some(call);
    BLOCK
}

// The call owns the argument and environment arenas that can hold the outcome.
fn finish_nif(p: &mut Process, call: impl std::borrow::Borrow<NifCall>, out: NifOutcome) -> u64 {
    match out {
        NifOutcome::Return(t) => {
            let v = from_nif(t, p);
            drop(call);
            p.set_x(0, v);
            xret_addr() as u64
        }
        NifOutcome::Error(reason) => {
            let v = from_nif(reason, p);
            drop(call);
            fail(p, Exc::error(v));
            0
        }
    }
}

/// Scheduler services for the NIF layer (`enif_send`, `enif_whereis_pid`, ...).
pub struct SchedulerHooks;

impl RuntimeHooks for SchedulerHooks {
    fn send(&self, to: nh::Term, msg: nh::OwnedTerm) -> bool {
        let dest = Eterm(to);
        let target = if dest.is_atom() {
            match scheduler::whereis(dest) {
                Some(d) => d,
                None => return false,
            }
        } else {
            dest
        };
        if !target.is_local_pid() || !scheduler::is_alive(target) {
            return false;
        }
        let m = msg.term();
        scheduler::send_external(target, |f| from_nif(m, f));
        true
    }
    fn whereis(&self, name: nh::Term) -> Option<nh::Term> {
        scheduler::whereis(Eterm(name)).map(|t| t.0)
    }
    fn is_process_alive(&self, pid: nh::Term) -> bool {
        Eterm(pid).is_local_pid() && scheduler::is_alive(Eterm(pid))
    }
}

/// Installs [`SchedulerHooks`] into the NIF layer (idempotent).
pub fn install_hooks() {
    nif::set_runtime_hooks(Arc::new(SchedulerHooks));
}
