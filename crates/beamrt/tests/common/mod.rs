//! Shared by the integration tests: a failed assertion in the body of a test's process fails that
//! test. The runtime itself ends the program on any panic of a Rust process body
//! (`scheduler::rust_entry`), which would end every other test of the binary with it.
#![allow(dead_code)]

use beamrt::atom::atom;
use beamrt::heap::OwnedTerm;
use beamrt::process::Proc;
use beamrt::scheduler::{self, SpawnOpts};
use beamrt::Eterm;
use std::any::Any;
use std::collections::HashMap;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::{Arc, Mutex};

type Panic = Box<dyn Any + Send>;

/// By the process a test waits for: the panic of a [`checked`] body it started, or `None` once
/// that process has exited and its test goes on.
static FAILED: Mutex<Option<HashMap<u64, Option<Panic>>>> = Mutex::new(None);

/// Runs `body`; the panic of a failed assertion, if any. The runtime unwinds a body too, to end
/// it (`KillToken`): only a panic with a message is an assertion, all else goes on unwinding.
fn failure(body: impl FnOnce()) -> Option<Panic> {
    let panic = catch_unwind(AssertUnwindSafe(body)).err()?;
    if !panic.is::<String>() && !panic.is::<&str>() {
        resume_unwind(panic);
    }
    Some(panic)
}

/// [`scheduler::spawn_and_wait`], with a panic of `f` (or of a [`checked`] body of a process it
/// starts) raised again on the calling thread once the process has exited.
pub fn spawn_and_wait(f: impl FnOnce(&mut Proc) + Send + 'static, opts: SpawnOpts) -> OwnedTerm {
    let own = Arc::new(Mutex::new((0, None)));
    let slot = own.clone();
    let exit = scheduler::spawn_and_wait(
        move |p| {
            slot.lock().unwrap().0 = p.pid().pid_id();
            if let Some(panic) = failure(|| f(p)) {
                slot.lock().unwrap().1 = Some(panic);
            }
        },
        opts,
    );
    let (id, panic) = std::mem::take(&mut *own.lock().unwrap());
    let started = FAILED.lock().unwrap().get_or_insert_default().insert(id, None);
    // The first cause: a started process that failed has killed `f`'s process.
    if let Some(panic) = started.flatten().or(panic) {
        resume_unwind(panic);
    }
    exit
}

/// The body of a process started by `test`, the process of [`spawn_and_wait`]: a panic of `f`
/// kills `test`, which may be waiting for a message of this process, and fails its test. A panic
/// after `test` has exited has no test left to fail: it ends the program, as without `checked`.
pub fn checked(
    test: Eterm,
    f: impl FnOnce(&mut Proc) + Send + 'static,
) -> impl FnOnce(&mut Proc) + Send + 'static {
    move |p| {
        if let Some(panic) = failure(|| f(p)) {
            let mut failed = FAILED.lock().unwrap();
            let first = failed.get_or_insert_default().entry(test.pid_id()).or_insert(Some(panic));
            if first.is_none() {
                eprintln!("a process failed after the test that started it had ended");
                std::process::abort();
            }
            drop(failed);
            p.exit_signal(test, atom("kill"));
        }
    }
}
