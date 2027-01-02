//! Calls NIFs on the owning scheduler and migrates dirty calls with the process.
//! Independent arenas share the same term layouts, so terms crossing an ownership
//! boundary can use the common iterative copier.

use crate::asm_ctx::BLOCK;
use crate::bif::Exc;
use crate::exports::{fail, xret_addr};
use crate::heap::{self, TermAlloc};
use crate::nif::heap as nh;
use crate::nif::{self, NifCall, NifExport, NifOutcome, RuntimeHooks};
#[cfg(not(target_arch = "wasm32"))]
use crate::nif::{DirtyKind, NifPhase};
#[cfg(not(target_arch = "wasm32"))]
use crate::process::{DirtyCall, Y_DIRTY, Y_DIRTY_DONE};
use crate::process::Process;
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
    call_nif_xregs_ref(p, nif, arity)
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn call_nif_xregs_ref(p: &mut Process, nif: &NifExport, arity: usize) -> u64 {
    crate::nif::check_gated(nif);
    if let Some(call) = p.nif_call.take() {
        return step_nif(p, call);
    }

    if nif.dirty().is_none() && arity <= 16 {
        return match NifCall::run_normal_inline(nif, p, arity) {
            Ok(out) => finish_nif(p, out),
            Err(call) => park_nif(p, call),
        };
    }

    let mut call = NifCall::prepare(nif, p, arity);
    if let Some(out) = call.run_here(p, None) {
        return finish_nif(p, out);
    }
    park_nif(p, Box::new(call))
}

/// Continues the NIF call parked in `Process::nif_call` (a resolver re-entered after a
/// dirty migration: its own arguments may no longer describe the call, e.g. after
/// `erlang:apply/3` unpacked its argument list into the x registers).
pub fn resume_nif_xregs(p: &mut Process) -> u64 {
    match p.nif_call.take() {
        #[cfg(not(target_arch = "wasm32"))]
        Some(call) => step_nif(p, call),
        #[cfg(target_arch = "wasm32")]
        Some(call) => step_nif_inline(p, *call),
        None => 0,
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn step_nif(p: &mut Process, mut call: Box<NifCall>) -> u64 {
    let here = match call.phase {
        NifPhase::Normal => None,
        NifPhase::ToDirty(k) => {
            // Now running on a dirty thread of pool `k`.
            p.dirty = None;
            Some(k)
        }
        NifPhase::Back(out) => return finish_nif(p, out),
    };
    match call.run_here(p, here) {
        Some(out) if here.is_none() => finish_nif(p, out),
        Some(out) => {
            // The process owns the result. Keep it in the parked call until the
            // normal scheduler installs it in x0 or raises it as an exception.
            call.phase = NifPhase::Back(out);
            p.nif_call = Some(call);
            p.yield_reason = Y_DIRTY_DONE;
            BLOCK
        }
        None => park_nif(p, call),
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn park_nif(p: &mut Process, mut call: Box<NifCall>) -> u64 {
    // Only a normal scheduler refills the slice. Return there even if
    // the scheduled function will itself need a dirty worker.
    match call.next_kind().filter(|_| p.ctx.reds_left.get() > 0) {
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
            // A normal continuation can also exhaust its budget without migrating.
            p.yield_reason = if matches!(call.phase, NifPhase::Normal) {
                crate::process::Y_YIELD
            } else {
                Y_DIRTY_DONE
            };
            call.phase = NifPhase::Normal;
        }
    }
    p.nif_call = Some(call);
    BLOCK
}

#[cfg(target_arch = "wasm32")]
pub(crate) fn call_nif_xregs_ref(p: &mut Process, nif: &NifExport, arity: usize) -> u64 {
    crate::nif::check_gated(nif);
    if p.nif_call.is_some() {
        return resume_nif_xregs(p);
    }
    let call = if nif.dirty().is_none() && arity <= 16 {
        match NifCall::run_normal_inline(nif, p, arity) {
            Ok(out) => return finish_nif(p, out),
            Err(call) if p.ctx.reds_left.get() <= 0 => return suspend_nif(p, *call),
            Err(call) => *call,
        }
    } else {
        NifCall::prepare(nif, p, arity)
    };
    step_nif_inline(p, call)
}

#[cfg(target_arch = "wasm32")]
fn step_nif_inline(p: &mut Process, mut call: NifCall) -> u64 {
    loop {
        let kind = call.next_kind();
        if let Some(out) = call.run_here(p, kind) {
            return finish_nif(p, out);
        }
        if p.ctx.reds_left.get() <= 0 {
            return suspend_nif(p, call);
        }
    }
}

#[cfg(target_arch = "wasm32")]
fn suspend_nif(p: &mut Process, call: NifCall) -> u64 {
    p.nif_call = Some(Box::new(call));
    p.yield_reason = crate::process::Y_YIELD;
    BLOCK
}

fn finish_nif(p: &mut Process, out: NifOutcome) -> u64 {
    match out {
        NifOutcome::Return(term) => {
            p.set_x(0, Eterm(term));
            xret_addr() as u64
        }
        NifOutcome::Error(term) => {
            fail(p, Exc::error(Eterm(term)));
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

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::nif::api;
    use crate::nif::env::ErlNifEnv;
    use crate::nif::ffi::{ErlNifTerm, NifFptr, ERL_NIF_DIRTY_JOB_CPU_BOUND};
    use crate::process::{Entry, MIN_HEAP_SIZE};
    use std::cell::Cell;

    thread_local! {
        static RETURNED: Cell<TermPair> = const { Cell::new(TermPair { arg: nh::NIL, result: nh::NIL }) };
    }

    #[derive(Clone, Copy)]
    struct TermPair {
        arg: nh::Term,
        result: nh::Term,
    }

    fn process() -> Process {
        Process::new(
            1,
            Entry::Rust(None),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        )
    }

    fn export(fptr: NifFptr, arity: u32) -> Arc<NifExport> {
        Arc::new(NifExport {
            module: 0,
            name: 0,
            arity,
            fptr,
            flags: 0,
            module_ptr: core::ptr::null(),
        })
    }

    unsafe extern "C" fn build_terms(
        env: *mut ErlNifEnv,
        argc: i32,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        let Some(arg) = (argc > 0).then(|| *argv.add(argc as usize - 1)) else {
            return api::enif_make_badarg(env);
        };
        let mut list = nh::NIL;
        for _ in 0..4096 {
            list = api::enif_make_list_cell(env, arg, list);
        }
        let mut binary = nh::NIL;
        let data = api::enif_make_new_binary(env, 4096, &mut binary);
        if data.is_null() {
            return api::enif_make_badarg(env);
        }
        data.write_bytes(0x5a, 4096);
        let fields = [arg, list, binary];
        let result = api::enif_make_tuple_from_array(env, fields.as_ptr(), 3);
        RETURNED.set(TermPair {
            arg: arg as nh::Term,
            result: result as nh::Term,
        });
        result
    }

    #[test]
    fn nif_allocates_on_process_heap_and_returns_original_term_words() {
        for arity in [1, 17] {
            let mut p = process();
            let original = heap::make_tuple(&mut p, &[Eterm::small(7)]);
            p.set_x(arity - 1, original);
            assert_ne!(call_nif_xregs(&mut p, &export(build_terms, arity as u32), arity), 0);
            let observed = RETURNED.get();
            assert_eq!(observed.arg, original.0);
            assert_eq!(observed.result, p.x(0).0);
            assert_eq!(p.x(0).tuple_elems()[0], original);
            assert!(p.gc_wanted());

            p.live_x = 1;
            crate::gc::collect(&mut p, 0, true);
            let fields = p.x(0).tuple_elems();
            assert_eq!(fields[0].tuple_elems(), [Eterm::small(7)]);
            assert_eq!(fields[1].proper_list_len(), Some(4096));
            assert!(fields[1].list_iter().all(|item| item == fields[0]));
            assert!(crate::binary::as_bytes(fields[2]).unwrap().iter().all(|&b| b == 0x5a));
        }
    }

    unsafe extern "C" fn return_on_normal(
        env: *mut ErlNifEnv,
        argc: i32,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        if api::enif_thread_type() != nif::ffi::ERL_NIF_THR_NORMAL_SCHEDULER || argc != 1 {
            return api::enif_make_badarg(env);
        }
        *argv
    }

    unsafe extern "C" fn make_on_dirty(
        env: *mut ErlNifEnv,
        argc: i32,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        if api::enif_thread_type() != nif::ffi::ERL_NIF_THR_DIRTY_CPU_SCHEDULER || argc != 1 {
            return api::enif_make_badarg(env);
        }
        let result = build_terms(env, argc, argv);
        api::enif_schedule_nif(env, c"normal".as_ptr(), 0, Some(return_on_normal), 1, &result)
    }

    unsafe extern "C" fn schedule_dirty(
        env: *mut ErlNifEnv,
        argc: i32,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        api::enif_schedule_nif(
            env,
            c"dirty".as_ptr(),
            ERL_NIF_DIRTY_JOB_CPU_BOUND as i32,
            Some(make_on_dirty),
            argc,
            argv,
        )
    }

    #[test]
    fn parked_nif_keeps_arguments_and_results_live_until_return() {
        let mut p = process();
        let original = heap::make_tuple(&mut p, &[Eterm::small(19)]);
        p.set_x(0, original);
        assert_eq!(call_nif_xregs(&mut p, &export(schedule_dirty, 1), 1), BLOCK);
        assert_eq!(p.yield_reason, Y_DIRTY);
        p.set_x(0, Eterm::NIL);
        assert!(!crate::gc::collect_at_suspend(&mut p, true));
        let result = std::thread::scope(|scope| {
            scope.spawn(|| {
                assert_eq!(resume_nif_xregs(&mut p), BLOCK);
                let observed = RETURNED.get();
                assert_eq!(observed.arg, original.0);
                observed.result
            }).join().unwrap()
        });
        assert_eq!(p.yield_reason, Y_DIRTY_DONE);
        assert!(!crate::gc::collect_at_suspend(&mut p, true));
        assert_ne!(resume_nif_xregs(&mut p), 0);
        assert_eq!(p.x(0).0, result);
        assert_eq!(p.x(0).tuple_elems()[0], original);
        assert!(p.nif_call.is_none());
    }

    unsafe extern "C" fn schedule_normal_chain(
        env: *mut ErlNifEnv,
        argc: i32,
        _argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        if argc != 1 {
            return api::enif_make_badarg(env);
        }
        let next_arg = api::enif_make_int64(env, 42);
        api::enif_schedule_nif(
            env,
            c"normal_cont".as_ptr(),
            0,
            Some(return_on_normal),
            1,
            &next_arg,
        )
    }

    unsafe extern "C" fn consume_and_schedule(
        env: *mut ErlNifEnv,
        argc: i32,
        argv: *const ErlNifTerm,
    ) -> ErlNifTerm {
        api::enif_consume_timeslice(env, 100);
        schedule_normal_chain(env, argc, argv)
    }

    #[test]
    fn scheduled_nif_honours_a_consumed_slice_before_dirty_migration() {
        let mut p = process();
        p.set_x(0, Eterm::small(7));
        p.ctx.reds_left.set(beamc_core::abi::CONTEXT_REDS);
        assert_eq!(call_nif_xregs(&mut p, &export(consume_and_schedule, 1), 1), BLOCK);
        assert_eq!(p.yield_reason, crate::process::Y_YIELD);
        p.ctx.reds_left.set(beamc_core::abi::CONTEXT_REDS);
        assert_eq!(resume_nif_xregs(&mut p), xret_addr() as u64);
        assert_eq!(p.x(0), Eterm::small(42));

        p.ctx.reds_left.set(1);
        assert_eq!(call_nif_xregs(&mut p, &export(schedule_dirty, 1), 1), BLOCK);
        assert_eq!(p.yield_reason, crate::process::Y_YIELD);
        assert!(p.dirty.is_none());
        p.ctx.reds_left.set(beamc_core::abi::CONTEXT_REDS);
        assert_eq!(resume_nif_xregs(&mut p), BLOCK);
        assert_eq!(p.yield_reason, Y_DIRTY);
    }

    #[test]
    fn normal_nif_resumes_only_the_scheduled_function() {
        let mut p = process();
        p.ctx.reds_left.set(1);
        p.set_x(0, Eterm::small(7));
        let exp = export(schedule_normal_chain, 1);
        assert_eq!(call_nif_xregs(&mut p, &exp, 1), BLOCK);
        assert_eq!(p.yield_reason, crate::process::Y_YIELD);
        assert!(p.nif_call.is_some());
        p.ctx.reds_left.set(1);
        assert_eq!(resume_nif_xregs(&mut p), xret_addr() as u64);
        assert_eq!(p.x(0), Eterm::small(42));
        assert!(p.nif_call.is_none());
    }

    #[test]
    fn normal_nif_schedule_nif_continuation_via_cached_dispatch() {
        let mut p = process();
        p.set_x(0, Eterm::small(7));
        let exp = export(schedule_normal_chain, 1);
        let nif_ptr = Arc::as_ptr(&exp) as usize;
        let entry = crate::bif_fast::apply_cached_nif(
            &mut p.ctx,
            Eterm::OK.0,
            Eterm::OK.0,
            1,
            nif_ptr,
        );
        assert_eq!(entry, xret_addr() as u64);
        assert_eq!(p.x(0), Eterm::small(42));
        assert!(p.nif_call.is_none());
    }

    #[test]
    fn only_an_independent_environment_can_transfer_its_heap() {
        let mut p = process();
        let mut call = ErlNifEnv::on_process(core::ptr::null(), &mut p);
        let term = call.heap.tuple(&[nh::small(3)]);
        assert!(call.take_message_heap().is_none());
        call.clear();
        assert_eq!(nh::tuple_elems(term), Some(&[nh::small(3)][..]));

        let mut independent = ErlNifEnv::new(nif::env::EnvKind::Independent);
        let copied = nh::copy_term(term, &mut independent.heap);
        let message = nh::OwnedTerm::from_heap(independent.take_message_heap().unwrap(), copied);
        drop(call);
        drop(p);
        assert_eq!(nh::tuple_elems(message.term()), Some(&[nh::small(3)][..]));
    }
}
