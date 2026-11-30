//! Bridge between the process heap terms of compiled BEAM code (`crate::term`/`crate::heap`)
//! and the `erl_nif` environment terms of the NIF layer (`crate::nif::heap`), plus the
//! scheduler hooks the NIF layer needs (`enif_send`, `enif_whereis_pid`, ...).
//!
//! Immediates (small integers, atoms — one shared atom table —, local pids/ports, `[]`) have
//! the same bits on both sides. Boxed terms whose word layouts differ between the two heaps
//! (binaries, maps, references) are converted structurally when they cross the boundary:
//! arguments are copied into the NIF environment's arena, the result (or exception reason)
//! is copied back onto the calling process heap, so a C NIF receives and returns real
//! `ERL_NIF_TERM`s and compiled code receives real `Eterm`s.

use crate::asm_ctx::BLOCK;
use crate::bif::Exc;
use crate::exports::{fail, xret_addr};
use crate::heap::{self, TermAlloc};
use crate::nif::heap::{self as nh, View};
use crate::nif::{self, Caller, DirtyKind, NifCall, NifExport, NifOutcome, NifPhase, RuntimeHooks};
use crate::process::Process;
use crate::process::{DirtyCall, Y_DIRTY, Y_DIRTY_DONE};
use crate::term::Eterm;
use crate::{binary, map, scheduler};
use beamc_core::abi;
use std::sync::Arc;

/// Deep-converts a process-heap term into the NIF arena `h`.
pub fn to_nif(t: Eterm, h: &mut nh::Heap) -> nh::Term {
    if t.is_immed() {
        return t.0;
    }
    if t.is_cons() {
        let mut elems = Vec::new();
        let mut cur = t;
        while cur.is_cons() {
            elems.push(to_nif(cur.head(), h));
            cur = cur.tail();
        }
        let tail = to_nif(cur, h);
        return h.list_with_tail(&elems, tail);
    }
    match t.subtag() {
        abi::HDR_TUPLE => {
            let es: Vec<nh::Term> = t.tuple_elems().iter().map(|e| to_nif(*e, h)).collect();
            h.tuple(&es)
        }
        abi::HDR_FLOAT => h.float(t.float_value()),
        abi::HDR_BIGNUM_POS | abi::HDR_BIGNUM_NEG => {
            h.big_from_mag(t.subtag() == abi::HDR_BIGNUM_NEG, t.payload())
        }
        abi::HDR_HEAP_BIN | abi::HDR_REFC_BIN | abi::HDR_SUB_BIN => {
            if let Some(bytes) = binary::as_bytes(t) {
                return h.binary(bytes);
            }
            let bits = binary::bit_size(t) as usize;
            let bytes = binary::to_bytes(t);
            h.bitstring(&bytes, bits)
        }
        abi::HDR_MAP => {
            let mut pairs = Vec::with_capacity(map::size(t));
            map::for_each(t, &mut |k, v| pairs.push((k, v)));
            let conv: Vec<(nh::Term, nh::Term)> = pairs
                .into_iter()
                .map(|(k, v)| (to_nif(k, h), to_nif(v, h)))
                .collect();
            h.map(&conv, false).unwrap_or(nh::NIL)
        }
        abi::HDR_EXPORT => h.export(t.word(0), t.word(1), t.word_term(2).small_value() as u8),
        abi::HDR_REF => {
            let id = t.word(0);
            h.local_ref(&[id as u32, (id >> 32) as u32])
        }
        // Resources (NIF resources and runtime magic refs such as `atomics`): the same
        // off-heap object, one more reference owned by the NIF arena.
        // SAFETY: the process-heap term keeps the resource alive during the call.
        abi::HDR_RESOURCE_BIN => unsafe {
            h.resource(t.word(0) as *mut nif::resource::ResourceHdr)
        },
        // Closures, native records and other runtime-private objects are passed through
        // opaquely (NIFs may store and return them, not inspect them).
        _ => t.0,
    }
}

/// Deep-converts a NIF environment term onto a process heap / fragment.
pub fn from_nif<A: TermAlloc + ?Sized>(t: nh::Term, a: &mut A) -> Eterm {
    match nh::view(t) {
        View::Small(_) | View::Atom(_) | View::Nil | View::LocalPid(_) | View::LocalPort(_) => {
            Eterm(t)
        }
        View::Cons(_, _) => {
            let mut elems = Vec::new();
            let mut cur = t;
            while let View::Cons(hd, tl) = nh::view(cur) {
                elems.push(from_nif(hd, a));
                cur = tl;
            }
            let tail = from_nif(cur, a);
            heap::make_list_with_tail(a, &elems, tail)
        }
        View::Tuple(es) => {
            let v: Vec<Eterm> = es.iter().map(|e| from_nif(*e, a)).collect();
            heap::make_tuple(a, &v)
        }
        View::Float(f) => heap::make_float(a, f),
        View::Big { neg, limbs } => heap::make_bignum(a, neg, limbs),
        View::Binary { data, bits, .. } => {
            let nbytes = bits.div_ceil(8);
            let bytes = unsafe { core::slice::from_raw_parts(data, nbytes) };
            let bin = heap::make_binary(a, bytes);
            if bits % 8 == 0 {
                bin
            } else {
                heap::make_sub_binary(a, bin, 0, bits as u64)
            }
        }
        View::Map { keys, vals } => {
            let pairs: Vec<(Eterm, Eterm)> = keys
                .iter()
                .zip(vals)
                .map(|(k, v)| (from_nif(*k, a), from_nif(*v, a)))
                .collect();
            map::from_pairs(a, &pairs)
        }
        View::Export {
            module,
            function,
            arity,
        } => heap::make_export(a, Eterm(module), Eterm(function), arity as u32),
        View::LocalRef(words) => {
            let lo = words.first().copied().unwrap_or(0) & 0xFFFF_FFFF;
            let hi = words.get(1).copied().unwrap_or(0) & 0xFFFF_FFFF;
            heap::make_ref(a, lo | (hi << 32), 0)
        }
        // SAFETY: the NIF term keeps `res` alive during the copy.
        View::Resource(res) => unsafe { make_resource(a, res) },
        // Opaque pass-through (runtime objects handed to the NIF unchanged).
        _ => Eterm(t),
    }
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
    // SAFETY: the caller's reference keeps `res` alive while we take ours.
    unsafe { nif::resource::keep(res) };
    let w = a.alloc_words(3);
    // SAFETY: three words were just allocated.
    unsafe {
        *w = crate::term::header(abi::HDR_RESOURCE_BIN, 2);
        *w.add(1) = res as u64;
        *w.add(2) = 0;
    }
    a.track_offheap(w);
    Eterm::make_boxed(w)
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
    let call = match p.nif_call.take() {
        Some(c) => c,
        None => {
            let pid = p.pid().0;
            let ctx = p.ctx_ptr();
            let mut c = NifCall::new(
                nif,
                Caller {
                    pid: Some(pid),
                    ctx,
                },
            );
            let args: Vec<nh::Term> = (0..arity)
                .map(|i| to_nif(p.x(i), &mut c.arg_heap))
                .collect();
            c.set_args(args);
            c
        }
    };
    step_nif(p, call)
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
        None => match call.next_kind() {
            Some(k) => {
                call.phase = NifPhase::ToDirty(k);
                p.nif_call = Some(call);
                p.dirty = Some(DirtyCall {
                    io: k == DirtyKind::Io,
                    f: Box::new(|_| 0),
                    result: 0,
                });
                p.yield_reason = Y_DIRTY;
                BLOCK
            }
            None => {
                // A dirty step scheduled a normal continuation: migrate back first.
                call.phase = NifPhase::Normal;
                p.nif_call = Some(call);
                p.yield_reason = Y_DIRTY_DONE;
                BLOCK
            }
        },
    }
}

fn finish_nif(p: &mut Process, call: Box<NifCall>, out: NifOutcome) -> u64 {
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
