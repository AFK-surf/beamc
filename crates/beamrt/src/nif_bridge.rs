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
        .map(|index| {
            let arg = p.x(index);
            if arg.is_immed() {
                arg.0
            } else {
                to_nif(arg, call.arg_heap_mut())
            }
        })
        .collect();
    call.set_args(args);

    if let Some(out) = call.run_here(None) {
        let value = copy_nif_outcome(p, out);
        call.recycle_env();
        return finish_nif(p, out, value);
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
            return finish_parked_nif(p, call, out);
        }
    };
    match call.run_here(here) {
        Some(out) if here.is_none() => finish_parked_nif(p, call, out),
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

// Copy the outcome before releasing the call's argument and environment arenas.
fn copy_nif_outcome(p: &mut Process, out: NifOutcome) -> Eterm {
    let (NifOutcome::Return(term) | NifOutcome::Error(term)) = out;
    from_nif(term, p)
}

fn finish_parked_nif(p: &mut Process, call: Box<NifCall>, out: NifOutcome) -> u64 {
    let value = copy_nif_outcome(p, out);
    drop(call);
    finish_nif(p, out, value)
}

fn finish_nif(p: &mut Process, out: NifOutcome, value: Eterm) -> u64 {
    match out {
        NifOutcome::Return(_) => {
            p.set_x(0, value);
            xret_addr() as u64
        }
        NifOutcome::Error(_) => {
            fail(p, Exc::error(value));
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

#[cfg(test)]
mod env_reuse_tests {
    use super::*;
    use crate::nif::env::ErlNifEnv;
    use crate::nif::ffi::{ErlNifTerm, NifFptr, ERL_NIF_DIRTY_JOB_CPU_BOUND};
    use crate::process::{Entry, MIN_HEAP_SIZE};
    use std::cell::Cell;

    thread_local! {
        static CALL_ENV_ADDRESS: Cell<usize> = const { Cell::new(0) };
        static DIRTY_ARG: Cell<ErlNifTerm> = const { Cell::new(0) };
    }

    fn process(id: u64) -> Process {
        Process::new(
            id,
            Entry::Rust(None),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        )
    }

    fn export(fptr: NifFptr) -> Arc<NifExport> {
        Arc::new(NifExport {
            module: 0,
            name: 0,
            arity: 0,
            fptr,
            flags: 0,
            module_ptr: core::ptr::null(),
        })
    }

    unsafe extern "C" fn checked_pid(
        env: *mut ErlNifEnv,
        _argc: i32,
        _argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        CALL_ENV_ADDRESS.set(env.addr());
        let env = &*env;
        if env.kind == nif::env::EnvKind::Process
            && env.exception == nh::NON_VALUE
            && env.scheduled.is_none()
            && env.timeslice_pct == 0
            && env.heap.capacity_words() == 0
            && env.self_pid == (*env.ctx).pid
        {
            env.self_pid as ErlNifTerm
        } else {
            nh::NIL as ErlNifTerm
        }
    }

    unsafe extern "C" fn raise_exception(
        env: *mut ErlNifEnv,
        argc: i32,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        CALL_ENV_ADDRESS.set(env.addr());
        let _ = nif::api::enif_schedule_nif(
            env,
            c"never_run".as_ptr(),
            0,
            Some(checked_pid),
            argc,
            argv,
        );
        let e = &mut *env;
        e.timeslice_pct = 20;
        e.exception = e.heap.tuple(&[nh::small(17)]);
        nh::NON_VALUE as ErlNifTerm
    }

    #[test]
    fn synchronous_nif_reuses_env_after_return_and_exception() {
        let mut first = process(1);
        let mut second = process(2);
        let check = export(checked_pid);
        call_nif_xregs(&mut first, &check, 0);
        let address = CALL_ENV_ADDRESS.get();
        assert_eq!(first.x(0), first.pid());

        assert_eq!(call_nif_xregs(&mut first, &export(raise_exception), 0), 0);
        assert_eq!(CALL_ENV_ADDRESS.get(), address);
        assert_eq!(first.ctx.exc_class, beamc_core::abi::EXC_ERROR);

        call_nif_xregs(&mut second, &check, 0);
        assert_eq!(second.x(0), second.pid());
        assert_eq!(CALL_ENV_ADDRESS.get(), address);
        let reason = Eterm(first.ctx.exc_reason);
        assert_eq!(reason.tuple_elems(), &[Eterm::small(17)]);
    }

    unsafe extern "C" fn nested_call(
        env: *mut ErlNifEnv,
        _argc: i32,
        _argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        let pid = (*env).self_pid;
        let mut child = process(2);
        call_nif_xregs(&mut child, &export(checked_pid), 0);
        nh::bool_term(
            CALL_ENV_ADDRESS.get() != env.addr()
                && child.x(0) == child.pid()
                && (*env).self_pid == pid,
        ) as ErlNifTerm
    }

    #[test]
    fn nested_nif_uses_a_separate_env() {
        let mut parent = process(1);
        call_nif_xregs(&mut parent, &export(nested_call), 0);
        assert_eq!(parent.x(0), Eterm(nh::true_term()));
    }

    unsafe extern "C" fn schedule_dirty(
        env: *mut ErlNifEnv,
        argc: i32,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        CALL_ENV_ADDRESS.set(env.addr());
        nif::api::enif_schedule_nif(
            env,
            c"dirty".as_ptr(),
            ERL_NIF_DIRTY_JOB_CPU_BOUND as i32,
            Some(checked_pid),
            argc,
            argv,
        )
    }

    #[test]
    fn parked_nif_keeps_its_env_across_dirty_migration() {
        let mut parked = process(1);
        let mut other = process(2);
        let check = export(checked_pid);
        assert_eq!(
            call_nif_xregs(&mut parked, &export(schedule_dirty), 0),
            BLOCK
        );
        let address = CALL_ENV_ADDRESS.get();
        assert_eq!(parked.yield_reason, Y_DIRTY);

        call_nif_xregs(&mut other, &check, 0);
        let other_address = CALL_ENV_ADDRESS.get();
        assert_ne!(address, other_address);

        std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    assert_eq!(resume_nif_xregs(&mut parked), BLOCK);
                    assert_eq!(CALL_ENV_ADDRESS.get(), address);
                    assert_eq!(parked.yield_reason, Y_DIRTY_DONE);
                })
                .join()
                .unwrap();
        });
        resume_nif_xregs(&mut parked);
        assert_eq!(parked.x(0), parked.pid());

        call_nif_xregs(&mut other, &check, 0);
        assert_eq!(other.x(0), other.pid());
        assert_eq!(CALL_ENV_ADDRESS.get(), other_address);
    }

    unsafe extern "C" fn return_first_arg(
        _env: *mut ErlNifEnv,
        argc: i32,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        if argc == 1 {
            // SAFETY: a NIF with one argument receives one live term in argv.
            let arg = unsafe { *argv };
            DIRTY_ARG.set(arg);
            arg
        } else {
            nh::NIL as ErlNifTerm
        }
    }

    #[test]
    fn dirty_nif_owns_boxed_arguments_and_preserves_immediate_words() {
        let mut p = process(1);
        let mut nif = export(return_first_arg);
        let decl = Arc::get_mut(&mut nif).unwrap();
        decl.flags = ERL_NIF_DIRTY_JOB_CPU_BOUND;
        decl.arity = 1;
        let boxed = heap::make_tuple(&mut p, &[Eterm::small(7), Eterm::NIL]);

        for arg in [
            Eterm::small(-19),
            crate::atom!("ok"),
            Eterm::NIL,
            p.pid(),
            boxed,
        ] {
            p.set_x(0, arg);
            assert_eq!(call_nif_xregs(&mut p, &nif, 1), BLOCK);
            p.set_x(0, Eterm::small(0));
            std::thread::scope(|scope| {
                scope
                    .spawn(|| {
                        assert_eq!(resume_nif_xregs(&mut p), BLOCK);
                        let dirty_arg = DIRTY_ARG.get() as u64;
                        if arg.is_immed() {
                            assert_eq!(dirty_arg, arg.0);
                        } else {
                            assert_ne!(dirty_arg, arg.0);
                        }
                    })
                    .join()
                    .unwrap();
            });
            resume_nif_xregs(&mut p);
            let value = p.x(0);
            if arg.is_immed() {
                assert_eq!(value, arg);
            } else {
                assert_eq!(value.tuple_elems(), &[Eterm::small(7), Eterm::NIL]);
            }
        }
    }
}
