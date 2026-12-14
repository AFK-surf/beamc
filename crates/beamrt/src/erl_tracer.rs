//! The `erl_tracer` NIF library, ERTS's default tracer module, which ERTS links
//! statically and `erl_tracer:on_load/0` loads (`erl_init:start/2` calls it at boot). A
//! line-for-line port of OTP 29.1.2's `erts/emulator/nifs/common/erl_tracer_nif.c`:
//! `enabled/3` says whether a trace event goes to the tracer, `trace/5` sends it (a
//! message to a tracer process, or the event in the external format to a tracer port).

use crate::nif::api;
use crate::nif::builtin::{self, Result};
use crate::nif::env::ErlNifEnv;
use crate::nif::ffi::{
    ErlNifBinary, ErlNifEntry, ErlNifPid, ErlNifPort, ERL_NIF_NSEC, ERL_NIF_UNIQUE_MONOTONIC,
};
use crate::nif::heap::{mk_atom, Term};

pub(crate) fn entry() -> &'static ErlNifEntry {
    builtin::entry!(c"erl_tracer", None;
        c"enabled"/3 => enabled, 0;
        c"trace"/5 => trace, 0;
    )
}

fn local_pid(env: &mut ErlNifEnv, term: Term) -> Option<ErlNifPid> {
    let mut pid = ErlNifPid { pid: 0 };
    (unsafe { api::enif_get_local_pid(env, term, &mut pid) } != 0).then_some(pid)
}

fn local_port(env: &mut ErlNifEnv, term: Term) -> Option<ErlNifPort> {
    let mut port = ErlNifPort { port_id: 0 };
    (unsafe { api::enif_get_local_port(env, term, &mut port) } != 0).then_some(port)
}

fn identical(a: Term, b: Term) -> bool {
    api::enif_is_identical(a, b) != 0
}

/// `enabled(Tag, TracerState, Tracee)`: `trace`, unless the tracer is not a live local
/// process or port (`remove` for `trace_status`, else `discard`), or is the tracee itself
/// (`discard`).
fn enabled(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let dead = if identical(args[0], mk_atom("trace_status")) {
        mk_atom("remove")
    } else {
        mk_atom("discard")
    };
    if let Some(mut pid) = local_pid(env, args[1]) {
        if unsafe { api::enif_is_process_alive(env, &mut pid) } == 0 {
            return Ok(dead);
        }
    } else if let Some(mut port) = local_port(env, args[1]) {
        if unsafe { api::enif_is_port_alive(env, &mut port) } == 0 {
            return Ok(dead);
        }
    } else {
        return Ok(dead);
    }
    if identical(args[1], args[2]) {
        return Ok(mk_atom("discard"));
    }
    Ok(mk_atom("trace"))
}

/// The value of `key` in the options map, if it is a non-empty map that has it.
fn option(env: &mut ErlNifEnv, opts: Term, key: &str) -> Option<Term> {
    let mut size = 0usize;
    if unsafe { api::enif_get_map_size(env, opts, &mut size) } == 0 || size == 0 {
        return None;
    }
    let mut value = 0;
    (unsafe { api::enif_get_map_value(env, opts, mk_atom(key), &mut value) } != 0).then_some(value)
}

/// `trace(Tag, TracerState, Tracee, Msg, Opts)`: sends `{trace, Tracee, Tag, Msg}` (or
/// `{trace, Tracee, Tag, Msg, Extra}`, `{seq_trace, Label, Msg}`), then the match-spec
/// result, scheduler id and timestamp the options ask for (`trace_ts` with a timestamp).
/// Always `ok`: a dead tracer is cleaned up by the next `enabled/3`.
fn trace(env: &mut ErlNifEnv, args: &[Term]) -> Result {
    let (pid, port) = match local_pid(env, args[1]) {
        Some(pid) => (Some(pid), None),
        None => match local_port(env, args[1]) {
            Some(port) => (None, Some(port)),
            // Only a local pid or port passes `enabled/3`.
            None => return Ok(mk_atom("ok")),
        },
    };
    let opts = args[4];
    let mut tuple: Vec<Term> = Vec::with_capacity(8);
    if let Some(extra) = option(env, opts, "extra") {
        tuple.extend([mk_atom("trace"), args[2], args[0], args[3], extra]);
    } else if identical(args[0], mk_atom("seq_trace")) {
        tuple.extend([mk_atom("seq_trace"), args[2], args[3]]);
    } else {
        tuple.extend([mk_atom("trace"), args[2], args[0], args[3]]);
    }
    if let Some(result) = option(env, opts, "match_spec_result") {
        tuple.push(result);
    }
    if let Some(id) = option(env, opts, "scheduler_id") {
        tuple.push(id);
    }
    if let Some(kind) = option(env, opts, "timestamp") {
        let ts = if identical(kind, mk_atom("monotonic")) {
            unsafe { api::enif_make_int64(env, api::enif_monotonic_time(ERL_NIF_NSEC)) }
        } else if identical(kind, mk_atom("strict_monotonic")) {
            let mon = unsafe { api::enif_make_int64(env, api::enif_monotonic_time(ERL_NIF_NSEC)) };
            let unique = unsafe { api::enif_make_unique_integer(env, ERL_NIF_UNIQUE_MONOTONIC) };
            unsafe { api::enif_make_tuple_from_array(env, [mon, unique].as_ptr(), 2) }
        } else if identical(kind, mk_atom("timestamp")) {
            unsafe { api::enif_now_time(env) }
        } else if identical(kind, mk_atom("cpu_timestamp")) {
            unsafe { api::enif_cpu_time(env) }
        } else {
            // ERTS only passes the four kinds above.
            return Ok(mk_atom("ok"));
        };
        tuple.push(ts);
        if tuple[0] == mk_atom("trace") {
            tuple[0] = mk_atom("trace_ts");
        }
    }
    let msg = unsafe { api::enif_make_tuple_from_array(env, tuple.as_ptr(), tuple.len() as u32) };
    if let Some(port) = port {
        let mut bin = ErlNifBinary {
            size: 0,
            data: core::ptr::null_mut(),
            ref_bin: core::ptr::null_mut(),
            spare: [0; 2],
        };
        if unsafe { api::enif_term_to_binary(env, msg, &mut bin) } == 0 {
            return Ok(mk_atom("ok"));
        }
        let data = unsafe { api::enif_make_binary(env, &mut bin) };
        // A port that died is cleaned up by the next `enabled/3`.
        let _ = unsafe { api::enif_port_command(env, &port, core::ptr::null_mut(), data) };
        unsafe { api::enif_release_binary(&mut bin) };
    } else if let Some(pid) = pid {
        let _ = unsafe { api::enif_send(env, &pid, core::ptr::null_mut(), msg) };
    }
    Ok(mk_atom("ok"))
}
