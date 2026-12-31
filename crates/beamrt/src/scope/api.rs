//! What `beamc_scope` (`lib/beamc_scope`) is made of. A program knows a scope by the pid of its
//! first process, and its owner is told of its end as of that of any process it monitors: the
//! process that runs the scope.

use super::runner::{self, Started};
use super::{home, border::Visit};
use crate::bif::{BifResult, Exc};
use crate::heap;
use crate::process::Process;
use crate::scheduler::SpawnOpts;
use crate::term::Eterm;

/// `beamc_rt:scope_start(Memory, Module, {M, F, Args})`: a scope that may hold `Memory` bytes and
/// runs the Island that `Module` is of, whose first process calls `M:F(Args...)`. It is
/// `{Runner, Monitor, First}`: the process that runs the scope, the caller's monitor on it and the
/// first process.
pub(crate) fn scope_start(p: &mut Process, args: &[Eterm]) -> BifResult {
    let &[memory, module, call] = args else { return Err(Exc::badarg()) };
    let limit = memory.as_small().filter(|&bytes| bytes > 0).ok_or_else(Exc::badarg)?;
    if !module.is_atom() || !call.is_tuple() || call.tuple_elems().len() != 3 {
        return Err(Exc::badarg());
    }
    let mut opts = SpawnOpts::default();
    let call: [Eterm; 3] = call.tuple_elems().try_into().expect("a tuple of three");
    let target = crate::exports::spawn_target(p, &call, &mut opts)?;
    let runs = crate::program::island_of(module.atom_id());
    let entry = crate::exports::spawned_entry();
    let Started { runner, monitor, entry, .. } = runner::open(p, runs, limit as u64, entry, opts, target)?;
    Ok(heap::make_tuple(p, &[runner, monitor, entry]))
}

/// The scope a program knows by `pid`, unless it is gone.
fn scope_of(pid: Eterm) -> Result<Option<Visit>, Exc> {
    if !pid.is_local_pid() {
        return Err(Exc::badarg());
    }
    match home(pid.pid_id()) {
        Some(scope) if scope.island.is_none() => Err(Exc::badarg()),
        scope => Ok(scope),
    }
}

/// `beamc_rt:scope_stop(First)`: ends the scope. Its owner is told when that is done.
pub(crate) fn scope_stop(_: &mut Process, args: &[Eterm]) -> BifResult {
    if let Some(scope) = scope_of(args[0])? {
        scope.island().stop();
    }
    Ok(Eterm::OK)
}

/// `beamc_rt:scope_info(First)`: `{Bytes, MostBytes, Processes}`, or `undefined` for a scope that
/// is gone.
pub(crate) fn scope_info(p: &mut Process, args: &[Eterm]) -> BifResult {
    let Some(scope) = scope_of(args[0])? else {
        return Ok(Eterm::UNDEFINED);
    };
    let account = scope.account();
    let used = account.used();
    // (Another thread that has just added to it may not have come to the peak yet.)
    let held = [used.max(0) as u64, account.peak().max(used).max(0) as u64, scope.process_count() as u64];
    let held = held.map(|n| heap::make_uint(p, n));
    Ok(heap::make_tuple(p, &held))
}
