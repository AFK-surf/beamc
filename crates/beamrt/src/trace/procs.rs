//! Process trace flags (`erlang:trace/3`) and the events they produce: `send`, `'receive'`,
//! `procs` (spawn, exit, link, register), and `call` for calls the runtime resolves.
//!
//! The flags of a process live in its [`Shared`] part, so `erlang:trace/3` sets them from
//! any process and each event site pays one relaxed load when tracing is off.

use crate::heap::{self, HeapFrag, OwnedTerm};
use crate::process::{Process, Shared};
use crate::{scheduler, Eterm};
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};

pub(crate) const SEND: u32 = 1 << 0;
pub(crate) const RECEIVE: u32 = 1 << 1;
pub(crate) const PROCS: u32 = 1 << 2;
pub(crate) const CALL: u32 = 1 << 3;
pub(crate) const SET_ON_SPAWN: u32 = 1 << 4;
pub(crate) const SET_ON_FIRST_SPAWN: u32 = 1 << 5;
pub(crate) const TIMESTAMP: u32 = 1 << 6;
pub(crate) const MONOTONIC_TIMESTAMP: u32 = 1 << 7;
pub(crate) const STRICT_MONOTONIC_TIMESTAMP: u32 = 1 << 8;
pub(crate) const ARITY: u32 = 1 << 9;

const TIMESTAMPS: u32 = TIMESTAMP | MONOTONIC_TIMESTAMP | STRICT_MONOTONIC_TIMESTAMP;

/// The flag names of `erlang:trace/3` and `trace_info/2`, in the order OTP lists them.
pub(crate) const NAMES: &[(&str, u32)] = &[
    ("send", SEND),
    ("receive", RECEIVE),
    ("set_on_spawn", SET_ON_SPAWN),
    ("call", CALL),
    ("procs", PROCS),
    ("set_on_first_spawn", SET_ON_FIRST_SPAWN),
    ("arity", ARITY),
    ("timestamp", TIMESTAMP),
    ("monotonic_timestamp", MONOTONIC_TIMESTAMP),
    ("strict_monotonic_timestamp", STRICT_MONOTONIC_TIMESTAMP),
];

/// Every flag `all` stands for that this runtime supports.
pub(crate) const ALL: u32 = SEND | RECEIVE | PROCS | CALL | SET_ON_SPAWN | SET_ON_FIRST_SPAWN | ARITY;

/// The trace flags and tracer of one process.
#[derive(Default)]
pub struct TraceState {
    flags: AtomicU32,
    /// The tracer's pid (an immediate local pid), `0` when untraced.
    tracer: AtomicU64,
}

impl TraceState {
    #[inline]
    pub(crate) fn flags(&self) -> u32 {
        self.flags.load(Ordering::Relaxed)
    }

    pub(crate) fn tracer(&self) -> Option<Eterm> {
        let tracer = self.tracer.load(Ordering::Acquire);
        (self.flags() != 0 && tracer != 0).then_some(Eterm(tracer))
    }

    pub(crate) fn set(&self, flags: u32, tracer: Eterm) {
        if flags == 0 {
            self.flags.store(0, Ordering::Release);
            self.tracer.store(0, Ordering::Release);
        } else {
            self.tracer.store(tracer.0, Ordering::Release);
            self.flags.store(flags, Ordering::Release);
        }
    }
}

/// Flags and tracer for processes created from now on (`erlang:trace(new, ...)`).
static NEW: TraceState = TraceState {
    flags: AtomicU32::new(0),
    tracer: AtomicU64::new(0),
};

pub(crate) fn new_processes() -> &'static TraceState {
    &NEW
}

pub(crate) static TIMESTAMP_SEQUENCE: AtomicU64 = AtomicU64::new(0);

fn timestamp(fragment: &mut HeapFrag, flags: u32) -> Option<Eterm> {
    super::encode_timestamp(
        fragment,
        flags & TIMESTAMP != 0,
        flags & MONOTONIC_TIMESTAMP != 0,
        flags & STRICT_MONOTONIC_TIMESTAMP != 0,
        &TIMESTAMP_SEQUENCE,
    )
}

/// Sends `{trace, Pid, Tag, Fields...}` (`trace_ts` with a timestamp) to the tracer of
/// `state`, which traces `pid` with `flag`. `fields` copies its terms into the fragment.
/// A dead tracer ends the tracing of `pid`, as in ERTS.
fn emit(
    state: &TraceState,
    pid: Eterm,
    flag: u32,
    tag: &str,
    fields: impl FnOnce(&mut HeapFrag) -> Vec<Eterm>,
) {
    let flags = state.flags();
    if flags & flag == 0 {
        return;
    }
    let Some(tracer) = state.tracer() else { return };
    if !tracer.is_local_pid() || scheduler::lookup(tracer.pid_id()).is_none() {
        state.set(0, Eterm::NIL);
        return;
    }
    let tag = crate::atom::atom(tag);
    scheduler::send_external(tracer, |fragment| {
        let ts = timestamp(fragment, flags & TIMESTAMPS);
        let kind = if ts.is_some() { "trace_ts" } else { "trace" };
        let mut items = vec![crate::atom::atom(kind), pid, tag];
        items.extend(fields(fragment));
        items.extend(ts);
        heap::make_tuple(fragment, &items)
    });
}

#[inline]
fn traced(sh: &Shared, flag: u32) -> bool {
    sh.trace.flags() & flag != 0
}

/// Flags of a process `parent` spawns: inherited under `set_on_spawn` /
/// `set_on_first_spawn`, else those set for new processes.
pub(crate) fn inherit(parent: Option<&Shared>, child: &Shared) {
    if let Some(parent) = parent {
        let flags = parent.trace.flags();
        if flags & (SET_ON_SPAWN | SET_ON_FIRST_SPAWN) != 0 {
            if let Some(tracer) = parent.trace.tracer() {
                if flags & SET_ON_SPAWN != 0 {
                    child.trace.set(flags, tracer);
                } else {
                    // The first child takes the flags; the parent stops passing them on.
                    child.trace.set(flags & !SET_ON_FIRST_SPAWN, tracer);
                    parent.trace.set(flags & !SET_ON_FIRST_SPAWN, tracer);
                }
                return;
            }
        }
    }
    if NEW.flags() != 0 {
        if let Some(tracer) = NEW.tracer() {
            child.trace.set(NEW.flags(), tracer);
        }
    }
}

/// Whether a spawn produces events (checked before building them).
#[inline]
pub(crate) fn spawn_traced(parent: Option<&Shared>, child: &Shared) -> bool {
    parent.is_some_and(|sh| traced(sh, PROCS)) || traced(child, PROCS)
}

/// The `{M, F, Args}` of a spawn: `args` is the spawn target (`[{M, F, Args}]` or a fun,
/// which ERTS reports as `{erlang, apply, [Fun, []]}`); else the initial call.
fn spawn_mfa(fragment: &mut HeapFrag, initial: (Eterm, Eterm, u32), args: &[Eterm]) -> Eterm {
    match args {
        [target] if target.is_tuple() && target.tuple_elems().len() == 3 => {
            let [m, f, list] = [target.tuple_elems()[0], target.tuple_elems()[1], target.tuple_elems()[2]];
            let list = heap::copy_term(list, fragment);
            heap::make_tuple(fragment, &[m, f, list])
        }
        [fun] if fun.is_fun() => {
            let fun = heap::copy_term(*fun, fragment);
            let list = heap::make_list(fragment, &[fun, Eterm::NIL]);
            heap::make_tuple(fragment, &[crate::atom!("erlang"), crate::atom!("apply"), list])
        }
        _ => {
            let copied: Vec<Eterm> = args.iter().map(|a| heap::copy_term(*a, fragment)).collect();
            let list = heap::make_list(fragment, &copied);
            heap::make_tuple(fragment, &[initial.0, initial.1, list])
        }
    }
}

/// `spawn` (for the parent) and `spawned` (for the child) with the spawn's `{M, F, Args}`.
pub(crate) fn spawned(
    parent: Option<&Shared>,
    parent_pid: Eterm,
    child: &Shared,
    child_pid: Eterm,
    initial: (Eterm, Eterm, u32),
    args: &[Eterm],
) {
    if let Some(parent) = parent.filter(|sh| traced(sh, PROCS)) {
        emit(&parent.trace, parent_pid, PROCS, "spawn", |fragment| {
            vec![child_pid, spawn_mfa(fragment, initial, args)]
        });
    }
    if traced(child, PROCS) {
        let parent_pid = if parent.is_some() { parent_pid } else { child_pid };
        emit(&child.trace, child_pid, PROCS, "spawned", |fragment| {
            vec![parent_pid, spawn_mfa(fragment, initial, args)]
        });
    }
}

/// A `procs` event with one term: `exit`, `link`, `unlink`, `getting_linked`,
/// `getting_unlinked`, `register`, `unregister`.
pub(crate) fn procs(sh: &Shared, pid: Eterm, tag: &str, term: Eterm) {
    if traced(sh, PROCS) {
        emit(&sh.trace, pid, PROCS, tag, |fragment| vec![heap::copy_term(term, fragment)]);
    }
}

/// `procs` events of the process `pid` names, if it is alive.
pub(crate) fn procs_of(pid: Eterm, tag: &str, term: Eterm) {
    if !pid.is_local_pid() {
        return;
    }
    if let Some(cell) = scheduler::lookup(pid.pid_id()) {
        procs(&cell.sh, pid, tag, term);
    }
}

/// `send` / `send_to_non_existing_process` of `p` sending `msg` to `to`.
pub(crate) fn send(p: &Process, msg: Eterm, to: Eterm, exists: bool) {
    let sh = p.shared();
    if !traced(sh, SEND) {
        return;
    }
    let tag = if exists { "send" } else { "send_to_non_existing_process" };
    emit(&sh.trace, p.pid(), SEND, tag, |fragment| {
        vec![heap::copy_term(msg, fragment), heap::copy_term(to, fragment)]
    });
}

/// Publishes a trace event whose large field was prepared in bounded slices.
fn emit_copied<const N: usize>(
    scope: crate::scope::ScopeRef,
    trace: &TraceState,
    pid: Eterm,
    flag: u32,
    tag: &str,
    payload: OwnedTerm,
    fields: impl FnOnce(&mut HeapFrag, Eterm) -> [Eterm; N],
) -> Option<HeapFrag> {
    let flags = trace.flags();
    let Some(tracer) = trace.tracer().filter(|tracer| flags & flag != 0 && tracer.is_local_pid()) else {
        return Some(payload.frag);
    };
    let mut message = OwnedTerm::build(|frag| {
        let fields = fields(frag, payload.term);
        let ts = timestamp(frag, flags & TIMESTAMPS);
        let kind = if ts.is_some() { "trace_ts" } else { "trace" };
        let mut items = vec![crate::atom::atom(kind), pid, crate::atom::atom(tag)];
        items.extend(fields);
        items.extend(ts);
        heap::make_tuple(frag, &items)
    });
    message.frag.absorb(payload.frag);
    if let Err(crate::mailbox::Signal::Msg(message)) = scheduler::deliver_to_pid(
        scope, tracer.pid_id(), crate::mailbox::Signal::Msg(message), false,
    ) {
        trace.set(0, Eterm::NIL);
        return Some(message.frag);
    }
    None
}

pub(crate) fn send_copied(p: &mut Process, payload: OwnedTerm, to: Eterm, exists: bool) {
    let tag = if exists { "send" } else { "send_to_non_existing_process" };
    if let Some(frag) = emit_copied(p.scope, &p.shared().trace, p.pid(), SEND, tag, payload,
        |frag, term| [term, heap::copy_term(to, frag)],
    ) {
        p.discard_copy(frag);
    }
}

/// The event `exit` with a reason that was copied for it.
pub(crate) fn exited_copied(p: &mut Process, reason: OwnedTerm) {
    if let Some(frag) = emit_copied(p.scope, &p.shared().trace, p.pid(), PROCS, "exit", reason, |_, term| [term]) {
        p.discard_copy(frag);
    }
}

/// A child may inherit its parent's flags, or receive the flags set for new processes.
pub(crate) fn prepare_spawn_events(p: &Process) -> [bool; 2] {
    let trace = &p.shared().trace;
    let flags = trace.flags();
    let from_parent = flags & (SET_ON_SPAWN | SET_ON_FIRST_SPAWN) != 0 && trace.tracer().is_some();
    [flags & PROCS != 0, if from_parent { flags & PROCS != 0 } else { NEW.flags() & PROCS != 0 }]
}

pub(crate) fn spawned_copied(p: &mut Process, child: &Shared, pid: Eterm, payloads: &mut [Option<OwnedTerm>; 2]) {
    let parent_pid = p.pid();
    let mut discarded = [None, None];
    for (i, (ours, trace, other, tag)) in [
        (parent_pid, &p.shared().trace, pid, "spawn"),
        (pid, &child.trace, parent_pid, "spawned"),
    ].into_iter().enumerate() {
        let Some(payload) = payloads[i].take() else { continue };
        discarded[i] = emit_copied(p.scope, trace, ours, PROCS, tag, payload, |frag, term| {
            let mfa = if term.is_fun() {
                let args = heap::make_list(frag, &[term, Eterm::NIL]);
                heap::make_tuple(frag, &[crate::atom!("erlang"), crate::atom!("apply"), args])
            } else {
                term
            };
            [other, mfa]
        });
    }
    for frag in discarded.into_iter().flatten() {
        p.discard_copy(frag);
    }
}

/// `'receive'` of `msg`, just placed in the queue of `p`.
#[inline]
pub(crate) fn received(p: &Process, msg: Eterm) {
    let sh = p.shared();
    if traced(sh, RECEIVE) {
        received_slow(sh, p.pid(), msg);
    }
}

#[cold]
fn received_slow(sh: &Shared, pid: Eterm, msg: Eterm) {
    // A tracer tracing its own receives would trace each event it gets.
    if sh.trace.tracer() == Some(pid) {
        return;
    }
    emit(&sh.trace, pid, RECEIVE, "receive", |fragment| vec![heap::copy_term(msg, fragment)]);
}

/// `call` of `{M, F, Args}` (`{M, F, Arity}` under `arity`).
pub(crate) fn call(p: &Process, m: Eterm, f: Eterm, args: &[Eterm]) {
    let sh = p.shared();
    let flags = sh.trace.flags();
    emit(&sh.trace, p.pid(), CALL, "call", |fragment| {
        let third = if flags & ARITY != 0 {
            Eterm::small(args.len() as i64)
        } else {
            let args: Vec<Eterm> = args.iter().map(|a| heap::copy_term(*a, fragment)).collect();
            heap::make_list(fragment, &args)
        };
        vec![heap::make_tuple(fragment, &[m, f, third])]
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trace_timestamp_modes_and_sequence_ownership() {
        let mut fragment = HeapFrag::new();
        let process_start = TIMESTAMP_SEQUENCE.load(Ordering::Relaxed);
        let seq_start = super::super::TIMESTAMP_SEQUENCE.load(Ordering::Relaxed);
        let process_wall = timestamp(&mut fragment, TIMESTAMPS).unwrap();
        let seq_wall = super::super::seq_timestamp(
            &mut fragment,
            super::super::SEQ_TIMESTAMP | super::super::SEQ_STRICT_MONOTONIC | super::super::SEQ_MONOTONIC,
        ).unwrap();
        for wall in [process_wall, seq_wall] {
            let parts = wall.tuple_elems();
            assert_eq!(parts.len(), 3);
            assert!(parts.iter().all(|part| part.is_small()));
            assert!(parts[0].small_value() >= 0);
            assert!((0..1_000_000).contains(&parts[1].small_value()));
            assert!((0..1_000_000).contains(&parts[2].small_value()));
        }

        assert!(timestamp(&mut fragment, SEND).is_none());
        assert!(super::super::seq_timestamp(&mut fragment, super::super::SEQ_PRINT).is_none());
        assert!(timestamp(&mut fragment, MONOTONIC_TIMESTAMP).unwrap().is_integer());
        assert!(super::super::seq_timestamp(&mut fragment, super::super::SEQ_MONOTONIC).unwrap().is_integer());

        for offset in 0..2 {
            let seq = super::super::seq_timestamp(
                &mut fragment, super::super::SEQ_MONOTONIC | super::super::SEQ_STRICT_MONOTONIC,
            ).unwrap();
            let process = timestamp(
                &mut fragment, MONOTONIC_TIMESTAMP | STRICT_MONOTONIC_TIMESTAMP,
            ).unwrap();
            for (stamp, sequence) in [(seq, seq_start + offset), (process, process_start + offset)] {
                let parts = stamp.tuple_elems();
                assert_eq!(parts.len(), 2);
                assert!(parts[0].is_integer());
                assert_eq!(parts[1], heap::make_uint(&mut fragment, sequence));
            }
        }
    }
}
