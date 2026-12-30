//! The Erlang receiver for emulator log events.

use crate::bif::{BifResult, Exc};
use crate::heap::OwnedTerm;
use crate::mailbox::Signal;
use crate::process::Process;
use crate::{Eterm, heap, map, scheduler};
use std::sync::atomic::{AtomicU64, Ordering};

/// Zero represents the default registered name, independent of atom numbering.
pub(crate) static TARGET: AtomicU64 = AtomicU64::new(0);

fn target(value: u64) -> Eterm {
    if value == 0 {
        crate::atom!("logger")
    } else {
        Eterm(value)
    }
}

pub(crate) fn get() -> Eterm {
    target(TARGET.load(Ordering::Acquire))
}

pub(crate) fn set(receiver: Eterm) -> BifResult {
    let value = if receiver == crate::atom!("logger") {
        0
    } else if receiver == Eterm::UNDEFINED || receiver.is_local_pid() {
        receiver.0
    } else {
        return Err(Exc::badarg());
    };
    Ok(target(TARGET.swap(value, Ordering::AcqRel)))
}

pub(crate) fn process_exited(pid: Eterm) {
    let _ = TARGET.compare_exchange(pid.0, 0, Ordering::AcqRel, Ordering::Acquire);
}

const PROCESS_ERROR: &str = "Error in process ~p with exit value:~n~p~n";

pub(crate) fn process_error(process: &mut Process, reason: Eterm) {
    let pid = process.pid();
    report_error(process, PROCESS_ERROR, |heap| {
        let reason = heap::copy_term(reason, heap);
        heap::make_list(heap, &[pid, reason])
    });
}

/// [`process_error`] with a reason that was copied for it.
pub(crate) fn process_error_copied(process: &mut Process, reason: OwnedTerm) {
    let pid = process.pid();
    let Some(receiver) = error_receiver(process) else {
        return process.discard_copy(reason.frag);
    };
    let event = reason.wrap(|frag, reason| {
        let args = heap::make_list(frag, &[pid, reason]);
        error_event(process, PROCESS_ERROR, args, frag)
    });
    if let Err(Signal::Msg(event)) = scheduler::deliver_to_pid(process.scope, receiver.pid_id(), Signal::Msg(event), false) {
        process.discard_copy(event.frag);
    }
}

pub(crate) fn max_heap_reached(process: &mut Process, limit: usize, words: usize, kill: bool) {
    let pid = process.pid();
    report_error(
        process,
        "Maximum heap size reached in process ~p: ~p words (limit ~p), kill: ~p~n",
        |heap| {
            let words = heap::make_uint(heap, words as u64);
            let limit = heap::make_uint(heap, limit as u64);
            heap::make_list(heap, &[pid, words, limit, Eterm::from_bool(kill)])
        },
    );
}

/// A spawn refused at the process limit: OTP's `erl_create_process` logs
/// `erts_send_error_to_logger_str(group_leader, "Too many processes\n")`, the text as the format
/// and no arguments.
pub(crate) fn too_many_processes(process: &mut Process) {
    report_error(process, "Too many processes\n", |_| Eterm::NIL);
}

/// Who is told of an error of `process`, if anybody is.
fn error_receiver(process: &Process) -> Option<Eterm> {
    let mut receiver = get();
    if receiver == crate::atom!("logger") {
        receiver = scheduler::whereis(receiver)?;
    }
    // A scope's errors are its own: its `logger` gets them, if it has one, and nobody else.
    (receiver.is_local_pid() && receiver != process.pid() && process.scope.find(receiver.pid_id()).is_some())
        .then_some(receiver)
}

fn report_error(
    process: &mut Process,
    message: &str,
    arguments: impl FnOnce(&mut heap::HeapFrag) -> Eterm,
) {
    if let Some(receiver) = error_receiver(process) {
        scheduler::send_external(receiver, |frag| {
            let args = arguments(frag);
            error_event(process, message, args, frag)
        });
    }
}

/// The message that tells of an error, around `args`, which is not copied.
fn error_event(process: &Process, message: &str, args: Eterm, frag: &mut heap::HeapFrag) -> Eterm {
    let time = (crate::sys::clock::system_time_ns().max(0) / 1000) as i64;
    let format = heap::make_charlist(frag, message);
    let group_leader = crate::stdio::group_leader_into(process.shared(), frag);
    let time = heap::make_int(frag, time);
    let error_logger = map::from_pairs(
        frag,
        &[
            (crate::atom!("emulator"), Eterm::TRUE),
            (crate::atom!("tag"), crate::atom!("error")),
        ],
    );
    let meta = map::from_pairs(
        frag,
        &[
            (crate::atom!("pid"), process.pid()),
            (crate::atom!("gl"), group_leader),
            (crate::atom!("time"), time),
            (crate::atom!("error_logger"), error_logger),
        ],
    );
    heap::make_tuple(frag, &[crate::atom!("log"), crate::atom!("error"), format, args, meta])
}
