//! The Erlang receiver for emulator log events.

use crate::bif::{BifResult, Exc};
use crate::process::Process;
use crate::{heap, map, scheduler, Eterm};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

/// Zero represents the default registered name, independent of atom numbering.
static TARGET: AtomicU64 = AtomicU64::new(0);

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

pub(crate) fn process_error(process: &mut Process, reason: Eterm) {
    let mut receiver = get();
    if receiver == crate::atom!("logger") {
        let Some(pid) = scheduler::whereis(receiver) else {
            return;
        };
        receiver = pid;
    }
    let pid = process.pid();
    if !receiver.is_local_pid() || receiver == pid {
        return;
    }
    let group_leader = crate::stdio::group_leader_of(process);
    let time = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |time| time.as_micros() as i64);
    scheduler::send_external(receiver, |frag| {
        let format = heap::make_charlist(frag, "Error in process ~p with exit value:~n~p~n");
        let reason = heap::copy_term(reason, frag);
        let args = heap::make_list(frag, &[pid, reason]);
        let group_leader = heap::copy_term(group_leader, frag);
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
                (crate::atom!("pid"), pid),
                (crate::atom!("gl"), group_leader),
                (crate::atom!("time"), time),
                (crate::atom!("error_logger"), error_logger),
            ],
        );
        heap::make_tuple(
            frag,
            &[
                crate::atom!("log"),
                crate::atom!("error"),
                format,
                args,
                meta,
            ],
        )
    });
}
