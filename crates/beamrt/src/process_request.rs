//! Ordered requests to another process. The owning scheduler invokes the
//! request after processing the signals ahead of it.

use crate::bif::{BifResult, Exc};
use crate::heap::{self, OwnedTerm};
use crate::mailbox::Signal;
use crate::process::{Priority, Process, Y_WAIT};
use crate::scheduler;
use crate::term::Eterm;
use std::sync::{atomic::Ordering, Arc, Mutex};

type Operation = dyn FnOnce(Option<&mut Process>) + Send;

pub struct Request(Box<Operation>);

impl Request {
    fn new(action: impl FnOnce(Option<&mut Process>) + Send + 'static) -> Self {
        Self(Box::new(action))
    }

    #[cfg(test)]
    pub(crate) fn noop() -> Self {
        Self::new(|_| {})
    }
}

impl Request {
    pub(crate) fn run(self, target: Option<&mut Process>) {
        (self.0)(target);
    }
}

fn send(target: Eterm, request: Request) {
    if let Some(receiver) = scheduler::lookup(target.pid_id()) {
        scheduler::push_signal(&receiver, Signal::ProcessRequest(request), false);
    } else {
        request.run(None);
    }
}

fn reply(
    from: Eterm,
    target: Eterm,
    tag: OwnedTerm,
    work: impl FnOnce(Option<&mut Process>) -> Eterm + Send + 'static,
) {
    send(
        target,
        Request(Box::new(move |target| {
            let value = work(target);
            scheduler::send_external(from, |heap| {
                let tag = heap::copy_term(tag.term(), heap);
                let value = heap::copy_term(value, heap);
                heap::make_tuple(heap, &[tag, value])
            });
        })),
    );
}

fn rpc(
    caller: &mut Process,
    target: Eterm,
    work: impl FnOnce(Option<&mut Process>) -> Eterm + Send + 'static,
) -> Option<Eterm> {
    scheduler::lookup(target.pid_id())?;
    let reference = heap::make_ref(caller, scheduler::new_ref_id(), 0);
    reply(caller.pid(), target, OwnedTerm::copy_of(reference), work);
    Some(reference)
}

pub(crate) fn is_process_alive(caller: &mut Process, args: &[Eterm]) -> BifResult {
    let (target, reference) = (args[0], args[1]);
    if !target.is_local_pid() || !reference.is_local_ref() {
        return Err(Exc::badarg());
    }
    reply(
        caller.pid(),
        target,
        OwnedTerm::copy_of(reference),
        |target| Eterm::from_bool(target.is_some()),
    );
    Ok(Eterm::OK)
}

/// Ordered `erlang:is_process_alive/1`: routes through the target's signal queue
/// (`Signal::ProcessRequest`) just like `process_info/2`, so any exit signal already
/// sent by `process` to `target` is processed before the liveness check answers.
pub(crate) fn is_process_alive_sync(process: &mut Process, args: &[Eterm]) -> BifResult {
    let target = args[0];
    if !target.is_local_pid() {
        return Err(Exc::badarg());
    }
    if target == process.pid() {
        return Ok(Eterm::TRUE);
    }
    wait_for(process, crate::bif::BIF_IS_PROCESS_ALIVE, move |complete| {
        send(
            target,
            Request(Box::new(move |target| {
                complete.finish(Ok(OwnedTerm::immediate(Eterm::from_bool(target.is_some()))));
            })),
        );
    })
}

pub(crate) fn group_leader(caller: &mut Process, args: &[Eterm]) -> BifResult {
    let (leader, target) = (args[0], args[1]);
    if args.len() == 2 {
        return Ok(crate::stdio::set_group_leader(leader, target).unwrap_or(Eterm::BADARG));
    }
    let reference = args[2];
    if !leader.is_pid()
        || !target.is_local_pid()
        || !reference.is_ref()
        || crate::term::node_of(reference) != crate::term::local_node()
    {
        return Err(Exc::badarg());
    }
    let leader = OwnedTerm::copy_of(leader);
    reply(
        caller.pid(),
        target,
        OwnedTerm::copy_of(reference),
        move |target| {
            target.map_or(Eterm::BADARG, |target| {
                crate::stdio::install_group_leader(target.shared(), leader);
                Eterm::TRUE
            })
        },
    );
    Ok(Eterm::OK)
}

pub(crate) fn process_flag(caller: &mut Process, args: &[Eterm]) -> BifResult {
    let target = args[0];
    if target == caller.pid() {
        return Ok(
            crate::bif::process_flag_shared(caller, args[1], args[2]).unwrap_or(Eterm::BADARG)
        );
    }
    if !target.is_local_pid() {
        return Ok(crate::atom!("badtype"));
    }
    let flags = OwnedTerm::build(|heap| {
        let flag = heap::copy_term(args[1], heap);
        let value = heap::copy_term(args[2], heap);
        heap::make_tuple(heap, &[flag, value])
    });
    Ok(rpc(caller, target, move |target| {
        target.map_or(Eterm::BADARG, |target| {
            let args = flags.term().tuple_elems();
            crate::bif::process_flag_shared(target, args[0], args[1]).unwrap_or(Eterm::BADARG)
        })
    })
    .unwrap_or(crate::atom!("badtype")))
}

fn display_backtrace(target: &mut Process) -> Eterm {
    // A diagnostic dump: deeper than an exception's `backtrace_depth`.
    const DISPLAY_DEPTH: usize = 64;
    let frames = crate::gc::capture_trace(target, DISPLAY_DEPTH);
    let trace = crate::gc::build_stacktrace_limited(target, &frames, DISPLAY_DEPTH);
    eprintln!("Process {} backtrace: {trace}", target.pid());
    Eterm::TRUE
}

pub(crate) fn process_display(caller: &mut Process, args: &[Eterm]) -> BifResult {
    if args[1] != crate::atom!("backtrace") {
        return Ok(crate::atom!("badopt"));
    }
    if args[0] == caller.pid() {
        return Ok(display_backtrace(caller));
    }
    if !args[0].is_local_pid() {
        return Ok(Eterm::BADARG);
    }
    Ok(rpc(caller, args[0], |target| {
        target.map_or(Eterm::BADARG, display_backtrace)
    })
    .unwrap_or(Eterm::BADARG))
}

const PROCESS_INFO_KEYS: &[&str] = &[
    "registered_name",
    "current_function",
    "initial_call",
    "status",
    "message_queue_len",
    "links",
    "dictionary",
    "trap_exit",
    "error_handler",
    "priority",
    "group_leader",
    "memory",
    "total_heap_size",
    "heap_size",
    "stack_size",
    "reductions",
    "garbage_collection",
    "suspending",
];

fn atom(name: &str) -> Eterm {
    crate::atom::atom(name)
}

fn gc_info(process: &mut Process) -> Eterm {
    let settings = [
        (atom("max_heap_size"), process.max_heap.as_map(process)),
        (
            atom("min_bin_vheap_size"),
            heap::make_uint(process, process.heap.min_bin_vheap_size as u64),
        ),
        (
            atom("min_heap_size"),
            heap::make_uint(process, process.heap.min_heap as u64),
        ),
        (
            atom("fullsweep_after"),
            heap::make_uint(process, u64::from(process.heap.fullsweep_after)),
        ),
        (
            atom("minor_gcs"),
            heap::make_uint(process, u64::from(process.heap.minor_since_major)),
        ),
    ];
    let mut result = Eterm::NIL;
    for (key, value) in settings.into_iter().rev() {
        let item = heap::make_tuple(process, &[key, value]);
        result = heap::make_cons(process, item, result);
    }
    result
}

fn info_value(process: &mut Process, key: &str, inspecting_self: bool) -> Option<Eterm> {
    let value = match key {
        "registered_name" => scheduler::registered_name(process.pid()).unwrap_or(Eterm::NIL),
        "current_stacktrace" => {
            let frames = crate::gc::capture_trace(process, crate::bif_apps::backtrace_depth());
            crate::gc::build_stacktrace(process, &frames)
        }
        "current_function" | "initial_call" => {
            let frames = (key == "current_function").then(|| {
                let pcs = crate::gc::capture_trace(process, 1);
                crate::gc::symbolize(&pcs)
            });
            let (module, function, arity) = frames
                .as_ref()
                .and_then(|frames| frames.first())
                .map_or(process.initial_call, |frame| {
                    (
                        Eterm::from_atom(frame.module),
                        Eterm::from_atom(frame.function),
                        u32::from(frame.arity),
                    )
                });
            heap::make_tuple(process, &[module, function, Eterm::small(i64::from(arity))])
        }
        "status" => atom(if inspecting_self {
            "running"
        } else if !process.suspended_by.is_empty() {
            "suspended"
        } else if (process.yield_reason == Y_WAIT || process.hibernating) && process.mbox.is_empty()
        {
            "waiting"
        } else {
            "runnable"
        }),
        "messages" => {
            let messages: Vec<_> = process.mbox.terms().collect();
            let copies: Vec<_> = messages
                .into_iter()
                .map(|message| heap::copy_term(message, process))
                .collect();
            heap::make_list(process, &copies)
        }
        "message_queue_len" => heap::make_int(process, process.mbox.len() as i64),
        "message_queue_data" => process.mbox.data().atom(),
        "links" => {
            let links: Vec<_> = process.links.iter().map(|link| link.peer).collect();
            heap::make_list(process, &links)
        }
        "dictionary" => crate::bif::dictionary_list(process),
        "async_dist" => Eterm::from_bool(process.async_dist),
        "trap_exit" => Eterm::from_bool(process.trap_exit),
        "monitors" => {
            let mut list = Eterm::NIL;
            for index in 0..process.monitors.len() {
                let crate::process::MonEntry::Out {
                    target,
                    registered_name,
                    ..
                } = process.monitors[index]
                else {
                    continue;
                };
                let kind = if target.is_local_port() {
                    "port"
                } else {
                    "process"
                };
                let object = if let Some(name) = registered_name {
                    heap::make_tuple(process, &[name, crate::term::local_node()])
                } else {
                    target
                };
                let entry = heap::make_tuple(process, &[atom(kind), object]);
                list = heap::make_cons(process, entry, list);
            }
            list
        }
        "monitored_by" => {
            let watchers: Vec<_> = process
                .monitors
                .iter()
                .filter_map(|entry| match entry {
                    crate::process::MonEntry::In { watcher, .. } => Some(*watcher),
                    _ => None,
                })
                .collect();
            heap::make_list(process, &watchers)
        }
        "error_handler" => atom("error_handler"),
        "priority" => Priority::from_u8(process.shared().priority.load(Ordering::Relaxed)).atom(),
        "group_leader" => crate::stdio::group_leader_of(process),
        "memory" => heap::make_uint(process, process.memory_bytes() as u64),
        "total_heap_size" => heap::make_int(process, process.heap_words() as i64),
        "last_calls" => {
            if let Some(history) = process.call_history.as_ref() {
                let entries: Vec<_> = history.calls.iter().copied().collect();
                let mut terms = Vec::with_capacity(entries.len());
                for (module, function, arity) in entries {
                    terms.push(heap::make_tuple(
                        process,
                        &[atom(module), atom(function), Eterm::small(arity.into())],
                    ));
                }
                heap::make_list(process, &terms)
            } else {
                Eterm::FALSE
            }
        }
        "heap_size" => heap::make_int(process, process.heap.young.words() as i64),
        "min_bin_vheap_size" => heap::make_uint(process, process.heap.min_bin_vheap_size as u64),
        "stack_size" => {
            let sp = if process.ctx.saved_sp == 0 {
                process.switch_sp
            } else {
                process.ctx.saved_sp
            };
            heap::make_int(process, (process.stack_hi.saturating_sub(sp) / 8) as i64)
        }
        "reductions" => heap::make_int_i128(process, i128::from(process.reductions)),
        "max_heap_size" => process.max_heap.as_map(process),
        "garbage_collection" => gc_info(process),
        // Single-item forms of the `garbage_collection` settings (OTP accepts both).
        "min_heap_size" => heap::make_uint(process, process.heap.min_heap as u64),
        "fullsweep_after" => heap::make_uint(process, u64::from(process.heap.fullsweep_after)),
        "suspending" => {
            let entries: Vec<_> = process
                .suspensions
                .iter()
                .copied()
                .filter(|(pid, _)| scheduler::is_alive(*pid))
                .collect();
            let mut list = Eterm::NIL;
            for (pid, count) in entries.into_iter().rev() {
                let entry = heap::make_tuple(
                    process,
                    &[pid, Eterm::small(i64::from(count)), Eterm::small(0)],
                );
                list = heap::make_cons(process, entry, list);
            }
            list
        }
        _ => return None,
    };
    Some(value)
}

struct InfoKeys {
    keys: Vec<Eterm>,
    single: bool,
    omit_empty_registered_name: bool,
}

impl InfoKeys {
    fn parse(options: Option<Eterm>) -> Result<Self, Exc> {
        let (keys, single) = match options {
            None => (
                PROCESS_INFO_KEYS.iter().map(|key| atom(key)).collect(),
                false,
            ),
            Some(key) if key.is_atom() => (vec![key], true),
            Some(keys)
                if keys.proper_list_len().is_some()
                    && keys.list_iter().all(|key| key.is_atom()) =>
            {
                (keys.list_iter().collect(), false)
            }
            _ => return Err(Exc::badarg()),
        };
        Ok(Self {
            keys,
            single,
            omit_empty_registered_name: options.is_none(),
        })
    }

    fn collect(&self, process: &mut Process, self_info: bool) -> BifResult {
        let mut result = Eterm::NIL;
        for &key in self.keys.iter().rev() {
            let name = crate::atom::name(key.atom_id()).ok_or_else(Exc::badarg)?;
            let value = info_value(process, name, self_info).ok_or_else(Exc::badarg)?;
            if name == "registered_name" && value.is_nil() {
                if self.single {
                    return Ok(Eterm::NIL);
                }
                if self.omit_empty_registered_name {
                    continue;
                }
            }
            let tuple = heap::make_tuple(process, &[key, value]);
            if self.single {
                return Ok(tuple);
            }
            result = heap::make_cons(process, tuple, result);
        }
        Ok(result)
    }
}

type Response = Arc<Mutex<Option<Result<OwnedTerm, Exc>>>>;

pub(crate) struct Completion {
    id: u64,
    response: Response,
}

impl Completion {
    pub(crate) fn finish(self, result: Result<OwnedTerm, Exc>) {
        *self.response.lock().unwrap_or_else(|e| e.into_inner()) = Some(result);
        if let Some(receiver) = scheduler::lookup(self.id) {
            scheduler::push_signal(&receiver, Signal::RequestComplete, false);
        }
    }
}

pub(crate) fn wait_for(
    process: &mut Process,
    id: usize,
    begin: impl FnOnce(Completion),
) -> BifResult {
    use crate::bif::{set_trap, take_trap, EXC_WAIT};
    let response = if let Some(response) = take_trap::<Response>(process, id) {
        *response
    } else {
        let response = Arc::new(Mutex::new(None));
        begin(Completion {
            id: process.id,
            response: Arc::clone(&response),
        });
        response
    };
    let result = response.lock().unwrap_or_else(|e| e.into_inner()).take();
    match result {
        Some(result) => result.map(|owned| heap::copy_term(owned.term, process)),
        None => {
            let mut trap = set_trap(process, id, response);
            trap.class = EXC_WAIT;
            Err(trap)
        }
    }
}

pub(crate) fn process_info(process: &mut Process, args: &[Eterm]) -> BifResult {
    let target = args[0];
    if !target.is_local_pid() {
        return Err(Exc::badarg());
    }
    let keys = InfoKeys::parse(args.get(1).copied())?;
    if target == process.pid() {
        scheduler::fetch_signals(process);
        return keys.collect(process, true);
    }
    wait_for(process, crate::bif::BIF_PROCESS_INFO, move |complete| {
        send(
            target,
            Request(Box::new(move |target| {
                let result = target
                    .map_or(Ok(Eterm::UNDEFINED), |target| keys.collect(target, false))
                    .map(OwnedTerm::copy_of);
                complete.finish(result);
            })),
        );
    })
}

#[derive(Default)]
struct SuspendOptions {
    asynchronous: bool,
    unless_suspending: bool,
    tag: Option<Eterm>,
}

impl SuspendOptions {
    fn parse(mut list: Eterm) -> Option<Self> {
        let mut options = Self::default();
        while list.is_cons() {
            let option = list.head();
            if option == atom("asynchronous") {
                options.asynchronous = true;
            } else if option == atom("unless_suspending") {
                options.unless_suspending = true;
            } else if option.is_tuple() {
                let &[name, tag] = option.tuple_elems() else {
                    return None;
                };
                if name != atom("asynchronous") {
                    return None;
                }
                options.asynchronous = true;
                options.tag = Some(tag);
            } else {
                return None;
            }
            list = list.tail();
        }
        list.is_nil().then_some(options)
    }
}

fn apply_suspend(target: &mut Process, owner: Eterm) {
    if target.suspended_by.is_empty() {
        scheduler::pause_recv_timer(target);
    }
    if !target.suspended_by.contains(&owner) {
        target.suspended_by.push(owner);
    }
}

pub(crate) fn suspend_process(process: &mut Process, args: &[Eterm]) -> BifResult {
    let target = args[0];
    if !target.is_local_pid() || target == process.pid() {
        return Ok(Eterm::BADARG);
    }
    let Some(options) = SuspendOptions::parse(args[1]) else {
        return Ok(atom("badopt"));
    };
    let caller = process.pid();
    let live = scheduler::is_alive(target);
    let result = if !live {
        if options.asynchronous {
            Eterm::TRUE
        } else {
            Eterm::BADARG
        }
    } else if let Some((_, count)) = process
        .suspensions
        .iter_mut()
        .find(|(pid, _)| *pid == target)
    {
        if options.unless_suspending {
            Eterm::FALSE
        } else {
            let Some(next) = count.checked_add(1) else {
                return Ok(Eterm::SYSTEM_LIMIT);
            };
            *count = next;
            Eterm::TRUE
        }
    } else {
        process.suspensions.push((target, 1));
        Eterm::TRUE
    };
    if options.asynchronous {
        if let Some(tag) = options.tag {
            reply(caller, target, OwnedTerm::copy_of(tag), move |target| {
                target.map_or(Eterm::BADARG, |target| {
                    apply_suspend(target, caller);
                    atom("suspended")
                })
            });
        } else if live {
            send(
                target,
                Request(Box::new(move |target| {
                    if let Some(target) = target {
                        apply_suspend(target, caller);
                    }
                })),
            );
        }
        return Ok(result);
    }
    if !live {
        return Ok(result);
    }
    let reference = heap::make_ref(process, scheduler::new_ref_id(), 0);
    reply(
        caller,
        target,
        OwnedTerm::copy_of(reference),
        move |target| {
            target.map_or(Eterm::BADARG, |target| {
                apply_suspend(target, caller);
                result
            })
        },
    );
    Ok(reference)
}

fn release_suspension(owner: Eterm, target: Eterm) {
    send(
        target,
        Request(Box::new(move |target| {
            if let Some(target) = target {
                target.suspended_by.retain(|&pid| pid != owner);
            }
        })),
    );
}

pub(crate) fn resume_process(process: &mut Process, args: &[Eterm]) -> BifResult {
    let target = args[0];
    if !target.is_local_pid() || target == process.pid() || !scheduler::is_alive(target) {
        return Err(Exc::badarg());
    }
    let index = process
        .suspensions
        .iter()
        .position(|(pid, _)| *pid == target)
        .ok_or_else(Exc::badarg)?;
    let count = &mut process.suspensions[index].1;
    *count -= 1;
    if *count == 0 {
        process.suspensions.swap_remove(index);
        release_suspension(process.pid(), target);
    }
    Ok(Eterm::TRUE)
}

pub(crate) fn release_suspensions(process: &mut Process) {
    let owner = process.pid();
    for (target, _) in std::mem::take(&mut process.suspensions) {
        release_suspension(owner, target);
    }
}

enum Task {
    Collect { major: bool },
    CheckCode,
}

pub(crate) fn garbage_collect(process: &mut Process, args: &[Eterm]) -> BifResult {
    let target = args[0];
    if !target.is_local_pid() {
        return Err(Exc::badarg());
    }
    let options = args.get(1).copied().unwrap_or(Eterm::NIL);
    if options.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    let mut mode = atom("major");
    let mut request_id = None;
    for option in options.list_iter() {
        if !option.is_tuple() {
            return Err(Exc::badarg());
        }
        match option.tuple_elems() {
            [key, value] if *key == atom("type") => mode = *value,
            [key, value] if *key == atom("async") => request_id = Some(*value),
            _ => return Err(Exc::badarg()),
        }
    }
    if target == process.pid() && request_id.is_none() {
        return crate::bif::internal_garbage_collect(process, &[mode]);
    }
    let task = Task::collect(mode)?;
    if let Some(id) = request_id {
        let requester = process.pid();
        let id = OwnedTerm::copy_of(id);
        submit_task(target, task, move |result| {
            scheduler::send_external(requester, |heap| {
                let id = heap::copy_term(id.term(), heap);
                heap::make_tuple(heap, &[atom("garbage_collect"), id, result])
            });
        });
        Ok(atom("async"))
    } else {
        wait_for(process, crate::bif::BIF_GARBAGE_COLLECT, move |complete| {
            submit_task(target, task, move |result| {
                complete.finish(Ok(OwnedTerm::immediate(result)));
            });
        })
    }
}

impl Task {
    fn collect(mode: Eterm) -> Result<Self, Exc> {
        if mode == atom("major") || mode == atom("minor") {
            Ok(Self::Collect {
                major: mode == atom("major"),
            })
        } else {
            Err(Exc::badarg())
        }
    }
}

fn submit_task(target: Eterm, task: Task, reply: impl FnOnce(Eterm) + Send + 'static) {
    let request = Request::new(move |target| {
        let result = match (target, task) {
            (Some(target), Task::Collect { major }) => {
                crate::gc::collect_at_suspend(target, major);
                Eterm::TRUE
            }
            // Closed-world AOT code has no previous generation of a module.
            _ => Eterm::FALSE,
        };
        reply(result);
    });
    if let Some(target) = scheduler::lookup(target.pid_id()) {
        scheduler::push_signal(&target, Signal::SystemTask(request), false);
    } else {
        request.run(None);
    }
}

pub(crate) fn request_system_task(process: &mut Process, args: &[Eterm]) -> BifResult {
    let (requester, target, priority, operation) = match *args {
        [pid, priority, operation] => (process.pid(), pid, priority, operation),
        [requester, pid, priority, operation] => (requester, pid, priority, operation),
        _ => return Err(Exc::badarg()),
    };
    if !requester.is_local_pid()
        || !target.is_local_pid()
        || !operation.is_tuple()
        || (Priority::from_atom(priority).is_none() && priority != atom("inherit"))
    {
        return Err(Exc::badarg());
    }
    let &[tag, request_id, argument] = operation.tuple_elems() else {
        return Err(Exc::badarg());
    };
    let task = if tag == atom("garbage_collect") {
        Task::collect(argument)?
    } else if tag == atom("check_process_code") && argument.is_atom() {
        Task::CheckCode
    } else {
        return Err(Exc::badarg());
    };

    if matches!(task, Task::CheckCode)
        && args.len() == 4
        && scheduler::lookup(target.pid_id()).is_some_and(|target| {
            target.sh.state.load(Ordering::Acquire) == crate::process::ST_DIRTY_RUNNING
        })
    {
        return Ok(atom("dirty_execution"));
    }
    let request_id = OwnedTerm::copy_of(request_id);
    submit_task(target, task, move |result| {
        scheduler::send_external(requester, |heap| {
            let id = heap::copy_term(request_id.term(), heap);
            heap::make_tuple(heap, &[tag, id, result])
        });
    });
    Ok(Eterm::OK)
}

pub(crate) fn dirty_process_handle_signals(process: &mut Process, args: &[Eterm]) -> BifResult {
    let handler = process.initial_call.0 == atom("erts_dirty_process_signal_handler")
        && process.shared().system.load(Ordering::Acquire);
    if !handler {
        return Err(Exc::error(atom("notsup")));
    }
    if !args[0].is_local_pid() {
        return Ok(Eterm::FALSE);
    }
    let Some(target) = scheduler::lookup(args[0].pid_id()) else {
        return Ok(atom("noproc"));
    };
    if target.sh.state.load(Ordering::Acquire) != crate::process::ST_DIRTY_RUNNING {
        return Ok(atom("normal"));
    }
    Ok(if target.sh.inbound.is_empty() {
        Eterm::OK
    } else {
        atom("more")
    })
}
