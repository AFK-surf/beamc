//! Ordered requests to another process. The owning scheduler invokes the
//! request after processing the signals ahead of it.

use crate::bif::{BifResult, Exc};
use crate::heap::{self, OwnedTerm};
use crate::mailbox::Signal;
use crate::process::{Priority, Process, Y_WAIT};
use crate::scheduler;
use crate::scope::{charge_look, current, pass_wide, refuse_foreign};
use crate::term::Eterm;
use std::sync::{atomic::Ordering, Arc, Mutex};

type Operation = dyn FnOnce(Option<&mut Process>) + Send;

pub struct Request(Box<Operation>);

impl Request {
    fn new(action: impl FnOnce(Option<&mut Process>) + Send + 'static) -> Self {
        Self(Box::new(action))
    }

    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn noop() -> Self {
        Self::new(|_| {})
    }

    /// The request `group_leader(Leader, Pid, Ref)` sends `Pid` (its reply left out).
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn group_leader(leader: Eterm) -> Self {
        let install = install_leader(OwnedTerm::copy_of(leader));
        Self::new(move |target| {
            install(target);
        })
    }

    /// The request `suspend_process(Pid, Opts)` sends `Pid` from `owner` (its reply left out).
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn suspend(owner: Eterm) -> Self {
        Self::new(move |target| {
            if let Some(target) = target {
                apply_suspend(target, owner);
            }
        })
    }

    /// The request `resume_process(Pid)` sends `Pid` from `owner` when it ends its last
    /// suspension (`release_suspension`).
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn release(owner: Eterm) -> Self {
        Self::new(release_suspension_of(owner))
    }

    /// The request `process_flag(Pid, Flag, Value)` sends `Pid` (its reply left out).
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn process_flag(flag: Eterm, value: Eterm) -> Self {
        let set = set_flag(OwnedTerm::build(|heap| {
            heap::make_tuple(heap, &[flag, value])
        }));
        Self::new(move |target| {
            set(target);
        })
    }

    /// The request `process_info(Pid, Items)` sends `Pid`. `asker` gets the answer as a message, not as the end of a
    /// wait. The items are those that tell of the process's state; left out are its memory, its reductions, where it
    /// is and its last calls, which depend on how far it has got when it is asked. `priority_messages` can depend on
    /// it too, when the call is what makes the first priority alias; `all_signals` has made one before, so here it is
    /// `true` in either order. No certified program sends this request (`R-RT-FETCH-APART`).
    #[cfg(all(test, not(target_arch = "wasm32")))]
    pub(crate) fn process_info(asker: Eterm) -> Self {
        let mut asked = Asked::default();
        for name in [
            "registered_name", "initial_call", "status", "messages", "message_queue_len", "message_queue_data",
            "links", "monitors", "monitored_by", "dictionary", "label", "parent", "priority_messages",
            "sequential_trace_token", "async_dist", "trap_exit", "error_handler", "priority", "group_leader",
            "max_heap_size", "min_heap_size", "min_bin_vheap_size", "fullsweep_after", "suspending",
        ] {
            asked.add(atom(name)).expect("an item");
        }
        let request = asked.request();
        Self::new(move |target| {
            let answer = request(target).expect("an answer");
            scheduler::send_external(asker, |heap| heap::copy_term(answer.term(), heap));
        })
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
    refuse_foreign(target)?;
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
    refuse_foreign(target)?;
    wait_for(process, crate::bif::BIF_IS_PROCESS_ALIVE, move |complete| {
        send(
            target,
            Request(Box::new(move |target| {
                complete.finish(Ok(OwnedTerm::immediate(Eterm::from_bool(target.is_some()))));
            })),
        );
    })
}

/// `group_leader(Leader, Pid)` where no other local process has to act: the caller sets its own
/// leader, and a process of another node gets a control message (no answer comes back). `None`
/// for another local process.
fn group_leader_now(caller: &mut Process, leader: Eterm, target: Eterm) -> Option<BifResult> {
    if !leader.is_pid() || !target.is_pid() {
        return Some(Err(Exc::badarg()));
    }
    if target == caller.pid() {
        crate::stdio::install_group_leader(caller.shared(), OwnedTerm::copy_of(leader));
        return Some(Ok(Eterm::TRUE));
    }
    if let Err(e) = refuse_foreign(target) {
        return Some(Err(e));
    }
    (!target.is_local_pid()).then(|| {
        if current().reaches_nodes() {
            crate::dist::control::group_leader(leader, target)
        } else {
            Ok(Eterm::TRUE)
        }
    })
}

/// `erlang:group_leader/2`: another local process sets its leader when it handles the request,
/// after the signals sent to it before. So after `exit(Pid, kill)` the call is `badarg`, never
/// `true` for a process about to die (OTP 29.1.2 `erlang.erl`, `erts_internal:group_leader/3`).
pub(crate) fn group_leader_sync(process: &mut Process, args: &[Eterm]) -> BifResult {
    let (leader, target) = (args[0], args[1]);
    if let Some(result) = group_leader_now(process, leader, target) {
        return result;
    }
    let install = install_leader(OwnedTerm::copy_of(leader));
    wait_for(process, crate::bif::BIF_GROUP_LEADER, move |complete| {
        send(
            target,
            Request::new(move |target| {
                complete.finish(match install(target) {
                    Eterm::TRUE => Ok(OwnedTerm::immediate(Eterm::TRUE)),
                    _ => Err(Exc::badarg()),
                });
            }),
        );
    })
}

/// A `DOP_GROUP_LEADER` from another node: `target`, a local process, takes `leader`. Nothing is
/// answered, and a process that is gone has no group leader to set.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn send_group_leader(leader: Eterm, target: Eterm) {
    let install = install_leader(OwnedTerm::copy_of(leader));
    send(
        target,
        Request::new(move |target| {
            install(target);
        }),
    );
}

pub(crate) fn group_leader(caller: &mut Process, args: &[Eterm]) -> BifResult {
    let (leader, target) = (args[0], args[1]);
    if args.len() == 2 {
        // `false`: the caller goes on with `group_leader/3`, which is ordered.
        return Ok(group_leader_now(caller, leader, target)
            .unwrap_or(Ok(Eterm::FALSE))
            .unwrap_or(Eterm::BADARG));
    }
    let reference = args[2];
    if !leader.is_pid()
        || !target.is_local_pid()
        || !reference.is_ref()
        || crate::term::node_of(reference) != crate::term::local_node()
    {
        return Err(Exc::badarg());
    }
    refuse_foreign(target)?;
    reply(
        caller.pid(),
        target,
        OwnedTerm::copy_of(reference),
        install_leader(OwnedTerm::copy_of(leader)),
    );
    Ok(Eterm::OK)
}

/// What `group_leader/2,3` have the target run when it handles the request: make `leader` its
/// group leader.
fn install_leader(
    leader: OwnedTerm,
) -> impl FnOnce(Option<&mut Process>) -> Eterm + Send + 'static {
    move |target| {
        target.map_or(Eterm::BADARG, |target| {
            crate::stdio::install_group_leader(target.shared(), leader);
            Eterm::TRUE
        })
    }
}

/// What `process_flag/3` has the target run when it handles the request: set the flag of the
/// `{Flag, Value}` tuple `flags`.
fn set_flag(flags: OwnedTerm) -> impl FnOnce(Option<&mut Process>) -> Eterm + Send + 'static {
    move |target| {
        target.map_or(Eterm::BADARG, |target| {
            let args = flags.term().tuple_elems();
            crate::bif::process_flag_shared(target, args[0], args[1]).unwrap_or(Eterm::BADARG)
        })
    }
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
    Ok(rpc(caller, target, set_flag(flags)).unwrap_or(crate::atom!("badtype")))
}

/// `process_info(Pid, backtrace)`: a text dump in the shape of ERTS's (program counter,
/// then one return address per frame), as a binary.
fn backtrace_text<A: heap::TermAlloc + ?Sized>(process: &mut Process, out: &mut A) -> Eterm {
    const DEPTH: usize = 64;
    let pcs = crate::gc::capture_trace(process, DEPTH);
    // Quoted as ERTS prints them: tools parse these names back (gproc's `info/2`).
    let name = crate::term::format_atom;
    let addresses = current().sees_addresses();
    let text = format_backtrace(&pcs, addresses, |pc| {
        crate::gc::symbolize(&[pc])
            .iter()
            .map(|fr| format!("{}:{}/{}", name(fr.module), name(fr.function), fr.arity))
            .collect()
    });
    heap::make_binary(out, text.as_bytes())
}

/// The ERTS backtrace text for `pcs`, `resolve` naming the functions at a PC (several when
/// inlined). Each PC is resolved on its own, so a PC without code info keeps its place as
/// `(unknown function)`. Without `addresses` they read as 0. An empty trace still has its `Program counter` line.
fn format_backtrace(pcs: &[usize], addresses: bool, resolve: impl Fn(usize) -> Vec<String>) -> String {
    let mut text = String::new();
    if pcs.is_empty() {
        text.push_str("Program counter: 0x0000000000000000 (unknown function)\n\n");
    }
    for (i, &pc) in pcs.iter().enumerate() {
        let mut mfas: Vec<String> = resolve(pc).into_iter().map(|mfa| mfa + " + 0").collect();
        if mfas.is_empty() {
            mfas.push("unknown function".to_string());
        }
        let pc = if addresses { pc } else { 0 };
        for (k, mfa) in mfas.iter().enumerate() {
            if i == 0 && k == 0 {
                text.push_str(&format!("Program counter: 0x{pc:016x} ({mfa})\n\n"));
            } else {
                text.push_str(&format!("Return addr 0x{pc:016x} ({mfa})\n"));
            }
        }
    }
    text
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

fn atom(name: &str) -> Eterm {
    crate::atom::atom(name)
}

/// Words of the process's stack in use.
fn stack_words(process: &Process) -> usize {
    let sp = process.ctx.saved_sp();
    #[cfg(not(target_arch = "wasm32"))]
    let bytes = process.stack_hi().saturating_sub(if sp == 0 {
        process.switch_sp()
    } else {
        sp
    });
    #[cfg(target_arch = "wasm32")]
    let bytes = process.stack.as_ref().map_or(0, |stack| stack.live_bytes(sp));
    bytes / 8
}

/// `process_info(P, garbage_collection_info)`: the collector's state, in words, with OTP
/// 29's keys in its order (`erts_process_gc_info`, `erl_gc.c`). `mbuf_size` counts the
/// heap fragments attached to the process: received message fragments merged into it, BIF
/// overflow and survivors that did not fit the young block. Messages still queued in the
/// mailbox are not counted (OTP adds those of an `on_heap` queue), as in `total_heap_size`.
fn gc_state<A: heap::TermAlloc + ?Sized>(process: &mut Process, out: &mut A) -> Eterm {
    let h = &process.heap;
    let young = h.young.start() as usize;
    let mbuf = h.frag_words
        + h.overflow.used_words()
        + h.survivors.iter().map(|f| f.used_words()).sum::<usize>()
        + h.aside_words();
    let (bin, bin_limit, old_bin, old_bin_limit) = h.binary_heap_state();
    let values = [
        ("old_heap_block_size", h.old.as_ref().map_or(0, |b| b.words())),
        ("heap_block_size", h.young.words()),
        ("mbuf_size", mbuf),
        ("recent_size", h.high_water.saturating_sub(young) / 8),
        ("stack_size", stack_words(process)),
        ("old_heap_size", h.old_used_words()),
        ("heap_size", (process.ctx.heap_top() as usize).saturating_sub(young) / 8),
        ("bin_vheap_size", bin),
        ("bin_vheap_block_size", bin_limit),
        ("bin_old_vheap_size", old_bin),
        ("bin_old_vheap_block_size", old_bin_limit),
    ];
    let mut result = Eterm::NIL;
    for (key, value) in values.into_iter().rev() {
        let value = heap::make_uint(out, value as u64);
        let item = heap::make_tuple(out, &[atom(key), value]);
        result = heap::make_cons(out, item, result);
    }
    result
}

fn gc_info<A: heap::TermAlloc + ?Sized>(process: &mut Process, out: &mut A) -> Eterm {
    let settings = [
        (atom("max_heap_size"), process.max_heap.as_map(out)),
        (
            atom("min_bin_vheap_size"),
            heap::make_uint(out, process.heap.min_bin_vheap_size as u64),
        ),
        (
            atom("min_heap_size"),
            heap::make_uint(out, process.heap.min_heap as u64),
        ),
        (
            atom("fullsweep_after"),
            heap::make_uint(out, u64::from(process.heap.fullsweep_after)),
        ),
        (
            atom("minor_gcs"),
            heap::make_uint(out, u64::from(process.heap.minor_since_major)),
        ),
    ];
    let mut result = Eterm::NIL;
    for (key, value) in settings.into_iter().rev() {
        let item = heap::make_tuple(out, &[key, value]);
        result = heap::make_cons(out, item, result);
    }
    result
}

fn info_value<A: heap::TermAlloc + ?Sized>(
    process: &mut Process,
    out: &mut A,
    item: Item,
    inspecting_self: bool,
) -> Option<Eterm> {
    let value = match item {
        // What a sensitive process holds reads as if there were none of it.
        Item::Messages | Item::Dictionary | Item::Binary if process.sensitive => Eterm::NIL,
        Item::LastCalls if process.sensitive => Eterm::FALSE,
        Item::Backtrace if process.sensitive => heap::make_binary(out, b""),
        Item::RegisteredName => scheduler::registered_name(process.pid()).unwrap_or(Eterm::NIL),
        Item::CurrentStacktrace => {
            let frames = crate::gc::capture_trace(process, crate::bif_apps::backtrace_depth());
            crate::gc::build_stacktrace(out, &frames)
        }
        Item::CurrentFunction | Item::InitialCall => {
            let frames = (item == Item::CurrentFunction).then(|| {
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
            heap::make_tuple(out, &[module, function, Eterm::small(i64::from(arity))])
        }
        Item::Status => {
            // A message no clause took does not keep the process from waiting; one that came since wakes it.
            let waiting = if process.hibernating {
                process.mbox.is_empty()
            } else {
                process.yield_reason == Y_WAIT && !process.mbox.wait_has_message()
            };
            atom(if inspecting_self {
                "running"
            } else if !process.suspended_by.is_empty() {
                "suspended"
            } else if waiting {
                "waiting"
            } else {
                "runnable"
            })
        }
        Item::Messages => {
            if !pass_wide(process.mbox.len()) {
                return None;
            }
            let messages: Vec<_> = process.mbox.terms().collect();
            let copies: Vec<_> = messages
                .into_iter()
                .map(|message| heap::copy_term(message, out))
                .collect();
            heap::make_list(out, &copies)
        }
        Item::MessageQueueLen => heap::make_int(out, process.mbox.len() as i64),
        Item::Binary => {
            // Off-heap (refc) binaries the heap references: `{Id, Size, RefCount}`.
            let objs: Vec<*mut u64> = process
                .heap
                .mso
                .iter()
                .chain(process.heap.old_mso.iter())
                .copied()
                .collect();
            if !pass_wide(objs.len()) {
                return None;
            }
            // The number is where the binary is.
            let named = current().sees_addresses();
            let mut items = Vec::with_capacity(objs.len());
            for obj in objs {
                // SAFETY: MSO entries of `process` stay live while it is inspected.
                if let Some((id, size, refc)) = unsafe { heap::refc_binary_info(obj) } {
                    let id = heap::make_uint(out, if named { id as u64 } else { 0 });
                    let size = heap::make_uint(out, size as u64);
                    let refc = heap::make_uint(out, refc as u64);
                    items.push(heap::make_tuple(out, &[id, size, refc]));
                }
            }
            heap::make_list(out, &items)
        }
        Item::Backtrace => backtrace_text(process, out),
        Item::CurrentLocation => {
            let pcs = crate::gc::capture_trace(process, 1);
            let frame = crate::gc::symbolize(&pcs).into_iter().next();
            let (m, f, a, line) = frame.map_or(
                (
                    process.initial_call.0,
                    process.initial_call.1,
                    process.initial_call.2,
                    0,
                ),
                |fr| {
                    (
                        Eterm::from_atom(fr.module),
                        Eterm::from_atom(fr.function),
                        u32::from(fr.arity),
                        fr.line,
                    )
                },
            );
            let loc = if line > 0 {
                let l = heap::make_tuple(out, &[atom("line"), Eterm::small(i64::from(line))]);
                heap::make_list(out, &[l])
            } else {
                Eterm::NIL
            };
            heap::make_tuple(out, &[m, f, Eterm::small(i64::from(a)), loc])
        }
        Item::MessageQueueData => process.mbox.data().atom(),
        Item::Links => {
            if !pass_wide(process.links.len()) {
                return None;
            }
            let links: Vec<_> = process
                .links
                .iter()
                .map(|link| heap::copy_term(link.peer, out))
                .collect();
            heap::make_list(out, &links)
        }
        Item::Dictionary => {
            if current().is_ending() {
                return None;
            }
            dictionary_list(process, out)
        }
        // `proc_lib:set_label/1` keeps it in the dictionary (OTP 27+ `process_info/2` item).
        Item::Label => process
            .dict
            .get(atom("$process_label"))
            .map_or(Eterm::UNDEFINED, |label| heap::copy_term(label, out)),
        Item::Parent if process.spawned_by.is_pid() && current().may_name(process.spawned_by) => heap::copy_term(process.spawned_by, out),
        Item::Parent => Eterm::UNDEFINED,
        // Whether an alias, monitor or link of the process takes priority messages.
        Item::PriorityMessages => Eterm::from_bool(
            process.aliases.iter().any(|&(_, priority)| priority)
                || process.links.iter().any(|link| link.priority)
                || process.monitors.iter().any(|entry| {
                    matches!(entry, crate::process::MonEntry::Out { priority: true, .. })
                }),
        ),
        Item::SequentialTraceToken => crate::trace::seq_token_term(process, out),
        Item::AsyncDist => Eterm::from_bool(process.async_dist),
        Item::TrapExit => Eterm::from_bool(process.trap_exit),
        Item::Monitors => {
            if !pass_wide(process.monitors.len()) {
                return None;
            }
            let mut list = Eterm::NIL;
            for entry in &process.monitors {
                let crate::process::MonEntry::Out {
                    target,
                    registered_name,
                    ..
                } = *entry
                else {
                    continue;
                };
                // Built in a fragment: boxed terms (remote pids) are copied, not shared.
                let target = heap::copy_term(target, out);
                let kind = if target.is_local_port() {
                    "port"
                } else if registered_name.is_none() && target.is_atom() {
                    "time_offset"
                } else {
                    "process"
                };
                let object = if let Some(name) = registered_name {
                    heap::make_tuple(out, &[Eterm::from_atom(name), crate::term::local_node()])
                } else {
                    target
                };
                let entry = heap::make_tuple(out, &[atom(kind), object]);
                list = heap::make_cons(out, entry, list);
            }
            list
        }
        Item::MonitoredBy => {
            if !pass_wide(process.monitors.len()) {
                return None;
            }
            let watchers: Vec<_> = process
                .monitors
                .iter()
                .filter_map(|entry| match entry {
                    crate::process::MonEntry::In { watcher, .. } => Some(*watcher).filter(|&w| current().may_name(w)),
                    _ => None,
                })
                .collect();
            let watchers: Vec<_> = watchers
                .into_iter()
                .map(|w| heap::copy_term(w, out))
                .collect();
            heap::make_list(out, &watchers)
        }
        Item::ErrorHandler => process.error_handler,
        Item::Priority => Priority::from_u8(process.shared().priority.load(Ordering::Relaxed)).atom(),
        Item::GroupLeader => group_leader_in(process, out),
        Item::Memory => heap::make_uint(out, process.memory_bytes() as u64),
        Item::TotalHeapSize => heap::make_int(out, process.heap_words() as i64),
        Item::LastCalls => {
            if let Some(history) = process.call_history.as_ref() {
                let entries: Vec<_> = history.calls.iter().copied().collect();
                let mut terms = Vec::with_capacity(entries.len());
                for (module, function, arity) in entries {
                    terms.push(heap::make_tuple(
                        out,
                        &[atom(module), atom(function), Eterm::small(arity.into())],
                    ));
                }
                heap::make_list(out, &terms)
            } else {
                Eterm::FALSE
            }
        }
        Item::HeapSize => heap::make_int(out, process.heap.young.words() as i64),
        Item::MinBinVheapSize => heap::make_uint(out, process.heap.min_bin_vheap_size as u64),
        Item::StackSize => heap::make_int(out, stack_words(process) as i64),
        Item::Reductions => heap::make_int_i128(out, i128::from(process.reductions)),
        Item::MaxHeapSize => process.max_heap.as_map(out),
        Item::GarbageCollection => gc_info(process, out),
        Item::GarbageCollectionInfo => gc_state(process, out),
        // Single-item forms of the `garbage_collection` settings (OTP accepts both).
        Item::MinHeapSize => heap::make_uint(out, process.heap.min_heap as u64),
        Item::FullsweepAfter => heap::make_uint(out, u64::from(process.heap.fullsweep_after)),
        Item::Suspending => {
            let entries: Vec<_> = process
                .suspensions
                .iter()
                .copied()
                .filter(|(pid, _)| scheduler::is_alive(*pid))
                .collect();
            let mut list = Eterm::NIL;
            for (pid, count) in entries.into_iter().rev() {
                let pid = heap::copy_term(pid, out);
                let entry =
                    heap::make_tuple(out, &[pid, Eterm::small(i64::from(count)), Eterm::small(0)]);
                list = heap::make_cons(out, entry, list);
            }
            list
        }
    };
    Some(value)
}

/// The process dictionary as `[{Key, Value}]`, built in `out`.
fn dictionary_list<A: heap::TermAlloc + ?Sized>(process: &Process, out: &mut A) -> Eterm {
    let mut list = Eterm::NIL;
    for (key, value) in process.dict.sorted_entries().into_iter().rev() {
        let key = heap::copy_term(key, out);
        let value = heap::copy_term(value, out);
        let item = heap::make_tuple(out, &[key, value]);
        list = heap::make_cons(out, item, list);
    }
    list
}

/// The group leader, built in `out`.
fn group_leader_in<A: heap::TermAlloc + ?Sized>(process: &mut Process, out: &mut A) -> Eterm {
    let sh = process.shared();
    crate::stdio::group_leader_into(sh, out)
}

/// `Key` of a `{dictionary, Key}` item.
fn dictionary_item_key(item: Eterm) -> Option<Eterm> {
    if !item.is_tuple() {
        return None;
    }
    match item.tuple_elems() {
        [tag, key] if *tag == crate::atom!("dictionary") => Some(*key),
        _ => None,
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

/// Whether the process is inside a [`wait_for`]. What that keeps holds no word of the heap.
pub(crate) fn waits_for_answer(trap: &crate::process::Trap) -> bool {
    trap.saved::<Response>().is_some()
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

/// The items of `process_info/2` but `{dictionary, Key}`, each with its name.
macro_rules! items {
    ($($item:ident $name:literal,)*) => {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Item {
            $($item,)*
        }

        impl Item {
            const ALL: &'static [Self] = &[$(Self::$item,)*];

            fn name(self) -> &'static str {
                match self {
                    $(Self::$item => $name,)*
                }
            }

            fn named(name: &str) -> Option<Self> {
                match name {
                    $($name => Some(Self::$item),)*
                    _ => None,
                }
            }
        }
    };
}

items! {
    RegisteredName "registered_name",
    CurrentStacktrace "current_stacktrace",
    CurrentFunction "current_function",
    InitialCall "initial_call",
    Status "status",
    Messages "messages",
    MessageQueueLen "message_queue_len",
    Binary "binary",
    Backtrace "backtrace",
    CurrentLocation "current_location",
    MessageQueueData "message_queue_data",
    Links "links",
    Dictionary "dictionary",
    Label "label",
    Parent "parent",
    PriorityMessages "priority_messages",
    SequentialTraceToken "sequential_trace_token",
    AsyncDist "async_dist",
    TrapExit "trap_exit",
    Monitors "monitors",
    MonitoredBy "monitored_by",
    ErrorHandler "error_handler",
    Priority "priority",
    GroupLeader "group_leader",
    Memory "memory",
    TotalHeapSize "total_heap_size",
    LastCalls "last_calls",
    HeapSize "heap_size",
    MinBinVheapSize "min_bin_vheap_size",
    StackSize "stack_size",
    Reductions "reductions",
    MaxHeapSize "max_heap_size",
    GarbageCollection "garbage_collection",
    GarbageCollectionInfo "garbage_collection_info",
    MinHeapSize "min_heap_size",
    FullsweepAfter "fullsweep_after",
    Suspending "suspending",
}

/// What `process_info/1` tells of, in this order.
const DEFAULT_ITEMS: [Item; 18] = [
    Item::RegisteredName, Item::CurrentFunction, Item::InitialCall, Item::Status, Item::MessageQueueLen,
    Item::Links, Item::Dictionary, Item::TrapExit, Item::ErrorHandler, Item::Priority, Item::GroupLeader,
    Item::Memory, Item::TotalHeapSize, Item::HeapSize, Item::StackSize, Item::Reductions,
    Item::GarbageCollection, Item::Suspending,
];

impl Item {
    fn of(item: Eterm) -> Option<Self> {
        item.is_atom().then(|| crate::atom::name(item.atom_id()))?.and_then(Self::named)
    }

    fn bit(self) -> u64 {
        1 << self as usize
    }
}

/// Reductions a process is charged for answering a process_info request.
const PROCESS_INFO_REDS: u64 = 10;

/// What is asked for, each thing once however often it is.
#[derive(Default)]
struct Asked {
    /// The [`Item::bit`] of each item.
    items: u64,
    /// `Key` of each `{dictionary, Key}`.
    keys: crate::process::ProcDict,
}

impl Asked {
    fn add(&mut self, item: Eterm) -> Result<(), Exc> {
        if let Some(key) = dictionary_item_key(item) {
            self.keys.put(key, Eterm::NIL);
        } else {
            self.items |= Item::of(item).ok_or_else(Exc::badarg)?.bit();
        }
        Ok(())
    }

    /// The same, for another process to look at.
    fn request(self) -> impl FnOnce(Option<&mut Process>) -> Result<OwnedTerm, Exc> + Send {
        let keys = OwnedTerm::build(|out| {
            let keys: Vec<_> = self.keys.keys().map(|key| heap::copy_term(key, out)).collect();
            heap::make_list(out, &keys)
        });
        told_by(move |target| values(target, self.items, keys.term().list_iter(), false))
    }
}

/// What another process has `tell` tell of it; `undefined` if it is gone.
fn told_by(tell: impl FnOnce(&mut Process) -> Result<OwnedTerm, Exc> + Send) -> impl FnOnce(Option<&mut Process>) -> Result<OwnedTerm, Exc> + Send {
    move |target| {
        let Some(target) = target else {
            return Ok(OwnedTerm::immediate(Eterm::UNDEFINED));
        };
        // Handling the request costs the target reductions, as in ERTS.
        target.reductions = target.reductions.saturating_add(PROCESS_INFO_REDS);
        tell(target)
    }
}

/// What is told of a process, built in a fragment: inspecting a process must not grow its heap (`memory`,
/// `heap_size` of the next call would see the previous reply).
fn build(tell: impl FnOnce(&mut heap::HeapFrag) -> Option<Eterm>) -> Result<OwnedTerm, Exc> {
    let mut told = true;
    let owned = OwnedTerm::build(|out| {
        tell(out).unwrap_or_else(|| {
            told = false;
            Eterm::NIL
        })
    });
    if told { Ok(owned) } else { Err(Exc::badarg()) }
}

/// What the dictionary has for `key`, built in `out`.
fn entry(process: &Process, out: &mut heap::HeapFrag, key: Eterm) -> Eterm {
    let value = process.dict.get(key).filter(|_| !process.sensitive);
    value.map_or(Eterm::UNDEFINED, |value| heap::copy_term(value, out))
}

/// `{Item, Value}`. `known` is what `item` is, if not `{dictionary, Key}`.
fn pair(process: &mut Process, item: Eterm, known: Option<Item>, inspecting_self: bool) -> Result<OwnedTerm, Exc> {
    build(|out| {
        let value = match known {
            Some(known) => info_value(process, out, known, inspecting_self)?,
            None => entry(process, out, dictionary_item_key(item)?),
        };
        if known == Some(Item::RegisteredName) && value.is_nil() {
            return Some(value);
        }
        let item = heap::copy_term(item, out);
        Some(heap::make_tuple(out, &[item, value]))
    })
}

/// `{Items, Value, ...}`, or `{Items, Value, ..., #{Key => Value}}` if there are any `keys`: the values of the
/// `items` in the order of their bits, all of one moment.
fn values(process: &mut Process, items: u64, keys: impl Iterator<Item = Eterm>, inspecting_self: bool) -> Result<OwnedTerm, Exc> {
    build(|out| {
        let mut values = vec![Eterm::small(items as i64)];
        for &item in Item::ALL.iter().filter(|item| items & item.bit() != 0) {
            values.push(info_value(process, out, item, inspecting_self)?);
        }
        let entries: Vec<_> = keys.map(|key| (heap::copy_term(key, out), entry(process, out, key))).collect();
        if !entries.is_empty() {
            values.push(crate::map::from_pairs(out, &entries));
        }
        Some(heap::make_tuple(out, &values))
    })
}

/// What [`values`] have for `item`.
fn value_of(values: Eterm, item: Item) -> Eterm {
    let values = values.tuple_elems();
    let items = values[0].as_small().expect("the items") as u64;
    values[1 + (items & (item.bit() - 1)).count_ones() as usize]
}

/// A list of items, as far as it is read.
struct Asking {
    rest: Eterm,
    asked: Asked,
}

/// Reads `items` in as many turns as that takes.
fn read_items(process: &mut Process, items: Eterm) -> Result<Asked, Exc> {
    use crate::bif::{budget_chunk, set_trap, take_trap, BIF_INFO_ITEMS};
    let begun = take_trap::<Asking>(process, BIF_INFO_ITEMS);
    let mut asking = begun.map_or_else(|| Asking { rest: items, asked: Asked::default() }, |asking| *asking);
    let mut steps = 0;
    while asking.rest.is_cons() {
        let item = asking.rest.head();
        let had = process.ctx.reds_left;
        dictionary_item_key(item).inspect(|&key| charge_look(process, key));
        asking.asked.add(item)?;
        asking.rest = asking.rest.tail();
        // (A long key is worth more than an element.)
        if budget_chunk(process, &mut steps) || had > 0 && process.ctx.reds_left <= 0 {
            return Err(set_trap(process, BIF_INFO_ITEMS, asking));
        }
    }
    if asking.rest.is_nil() { Ok(asking.asked) } else { Err(Exc::badarg()) }
}

/// The answer to a list of items, as far as it is made.
struct Told {
    rest: Eterm,
    values: Eterm,
    list: heap::ListBuilder,
}

pub(crate) fn process_info(process: &mut Process, args: &[Eterm]) -> BifResult {
    let target = args[0];
    if !target.is_local_pid() {
        return Err(Exc::badarg());
    }
    match args.get(1) {
        None => info_of_default(process, target),
        Some(&item) if is_info_item(item) => info_of_one(process, target, item),
        Some(&items) => info_of_list(process, target, items),
    }
}

fn is_info_item(item: Eterm) -> bool {
    item.is_atom() || dictionary_item_key(item).is_some()
}

fn info_of_one(process: &mut Process, target: Eterm, item: Eterm) -> BifResult {
    if has_asked(process) {
        return answer(process);
    }
    let known = Item::of(item);
    if known.is_none() && item.is_atom() {
        return Err(Exc::badarg());
    }
    if target == process.pid() {
        return of_self(process, |process| pair(process, item, known, true));
    }
    let item = OwnedTerm::copy_of(item);
    ask(process, target, || told_by(move |target| pair(target, item.term(), known, false)))
}

/// `process_info/1`: a name is told of only if there is one.
fn info_of_default(process: &mut Process, target: Eterm) -> BifResult {
    let values = values_of(process, target, |_| {
        Ok(Asked { items: DEFAULT_ITEMS.iter().fold(0, |items, item| items | item.bit()), ..Asked::default() })
    })?;
    if values == Eterm::UNDEFINED {
        return Ok(values);
    }
    let mut list = Eterm::NIL;
    for item in DEFAULT_ITEMS.into_iter().rev() {
        let value = value_of(values, item);
        if item != Item::RegisteredName || !value.is_nil() {
            let pair = heap::make_tuple(process, &[atom(item.name()), value]);
            list = heap::make_cons(process, pair, list);
        }
    }
    Ok(list)
}

/// The items are read in turns, the process is asked once for all that they come to, and the answer has them in
/// turns as they were asked for, again where they were asked for again.
fn info_of_list(process: &mut Process, target: Eterm, items: Eterm) -> BifResult {
    use crate::bif::{budget_chunk, set_trap, take_trap, BIF_INFO_ANSWER};
    let mut told = if let Some(told) = take_trap::<Told>(process, BIF_INFO_ANSWER) {
        *told
    } else {
        let values = values_of(process, target, |process| read_items(process, items))?;
        if values == Eterm::UNDEFINED {
            return Ok(values);
        }
        Told { rest: items, values, list: heap::ListBuilder::new() }
    };
    let mut steps = 0;
    while told.rest.is_cons() {
        let item = told.rest.head();
        let had = process.ctx.reds_left;
        let value = if let Some(key) = dictionary_item_key(item) {
            charge_look(process, key);
            let values = told.values.tuple_elems();
            crate::map::get(values[values.len() - 1], key).expect("it was asked for")
        } else {
            value_of(told.values, Item::of(item).expect("an item"))
        };
        let pair = heap::make_tuple(process, &[item, value]);
        told.list.push(process, pair);
        told.rest = told.rest.tail();
        if budget_chunk(process, &mut steps) || had > 0 && process.ctx.reds_left <= 0 {
            return Err(set_trap(process, BIF_INFO_ANSWER, told));
        }
    }
    Ok(told.list.finish(Eterm::NIL))
}

/// The [`values`] of what `asked` comes to; `undefined` of a process that is gone.
fn values_of(process: &mut Process, target: Eterm, asked: impl FnOnce(&mut Process) -> Result<Asked, Exc>) -> BifResult {
    if has_asked(process) {
        return answer(process);
    }
    let asked = asked(process)?;
    if target == process.pid() {
        return of_self(process, |process| values(process, asked.items, asked.keys.keys(), true));
    }
    ask(process, target, || asked.request())
}

fn of_self(process: &mut Process, tell: impl FnOnce(&mut Process) -> Result<OwnedTerm, Exc>) -> BifResult {
    scheduler::fetch_signals(process);
    let told = tell(process)?;
    Ok(heap::copy_term(told.term(), process))
}

/// Has `target` run what `request` makes, and waits for what that tells.
fn ask<R>(process: &mut Process, target: Eterm, request: impl FnOnce() -> R) -> BifResult
where
    R: FnOnce(Option<&mut Process>) -> Result<OwnedTerm, Exc> + Send + 'static,
{
    refuse_foreign(target)?;
    wait_for(process, crate::bif::BIF_PROCESS_INFO, move |complete| {
        let request = request();
        send(target, Request::new(move |target| complete.finish(request(target))));
    })
}

/// Whether the process has [`ask`]ed.
fn has_asked(process: &Process) -> bool {
    process.trap.as_ref().is_some_and(waits_for_answer)
}

fn answer(process: &mut Process) -> BifResult {
    wait_for(process, crate::bif::BIF_PROCESS_INFO, |_| {})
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
    refuse_foreign(target)?;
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
            // A target that ended on the way is `exited`; one already gone is `badarg`.
            let gone = if live { atom("exited") } else { Eterm::BADARG };
            reply(caller, target, OwnedTerm::copy_of(tag), move |target| {
                target.map_or(gone, |target| {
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

pub(crate) fn release_suspension(owner: Eterm, target: Eterm) {
    send(target, Request::new(release_suspension_of(owner)));
}

/// What `release_suspension` has the target run: `owner` no longer suspends it.
fn release_suspension_of(owner: Eterm) -> impl FnOnce(Option<&mut Process>) + Send + 'static {
    move |target| {
        if let Some(target) = target {
            target.suspended_by.retain(|&pid| pid != owner);
        }
    }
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

enum Task {
    Collect { major: bool },
    CheckCode,
}

struct CollectOptions {
    mode: Eterm,
    request_id: Option<Eterm>,
}

impl crate::bif::Fold for CollectOptions {
    const ID: usize = crate::bif::BIF_COLLECT_OPTIONS;
}

pub(crate) fn garbage_collect(process: &mut Process, args: &[Eterm]) -> BifResult {
    if crate::bif::has_collected_itself(process) {
        return Ok(Eterm::TRUE);
    }
    let target = args[0];
    if !target.is_local_pid() {
        return Err(Exc::badarg());
    }
    if process.trap.as_ref().is_some_and(|trap| trap.bif == crate::bif::BIF_GARBAGE_COLLECT) {
        return wait_for(process, crate::bif::BIF_GARBAGE_COLLECT, |_| {});
    }
    let options = args.get(1).copied().unwrap_or(Eterm::NIL);
    let first = CollectOptions { mode: atom("major"), request_id: None };
    let CollectOptions { mode, request_id } = crate::bif::fold_options(process, options, first, |told, option, _| {
        match if option.is_tuple() { option.tuple_elems() } else { &[] } {
            [key, value] if *key == atom("type") => told.mode = *value,
            [key, value] if *key == atom("async") => told.request_id = Some(*value),
            _ => return Err(Exc::badarg()),
        }
        Ok(())
    })?;
    if target == process.pid() && request_id.is_none() {
        return crate::bif::internal_garbage_collect(process, &[mode]);
    }
    let task = Task::collect(mode)?;
    refuse_foreign(target)?;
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

/// Collects `target`; when it waits for another process's answer ([`wait_for`]), once it has that, before it waits again.
/// `run_system_tasks` has emptied the queue it runs: a task in it is a collection owed already, and one is enough (a full
/// one if any was asked for: `collect_at_suspend` has noted that).
fn collect_now_or_after_the_answer(target: &mut Process, major: bool) {
    let waits = target.trap.as_ref().is_some_and(waits_for_answer);
    let later = crate::gc::collect_at_suspend(target, major) == crate::gc::Collected::Later;
    if later && waits && target.system_tasks.is_empty() {
        target.system_tasks.push(Request::new(|target| {
            if let Some(target) = target {
                collect_now_or_after_the_answer(target, false);
            }
        }));
    }
}

fn submit_task(target: Eterm, task: Task, reply: impl FnOnce(Eterm) + Send + 'static) {
    let request = Request::new(move |target| {
        let result = match (target, task) {
            (Some(target), Task::Collect { major }) => {
                collect_now_or_after_the_answer(target, major);
                if target.gc.is_some() {
                    // It is collected when the task after this one runs, unless it ends before.
                    let answer = Request::new(move |target| reply(Eterm::from_bool(target.is_some())));
                    return target.system_tasks.push(answer);
                }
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
    refuse_foreign(target)?;
    refuse_foreign(requester)?;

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

#[cfg(test)]
mod backtrace_tests {
    use super::format_backtrace;

    #[test]
    fn unresolved_pcs_keep_their_place() {
        let text = format_backtrace(&[0x10, 0x20, 0x30], true, |pc| match pc {
            0x10 => vec!["m:f/1".into()],
            0x30 => vec!["m:inner/0".into(), "m:outer/2".into()],
            _ => Vec::new(),
        });
        assert_eq!(
            text,
            "Program counter: 0x0000000000000010 (m:f/1 + 0)\n\n\
             Return addr 0x0000000000000020 (unknown function)\n\
             Return addr 0x0000000000000030 (m:inner/0 + 0)\n\
             Return addr 0x0000000000000030 (m:outer/2 + 0)\n"
        );
    }

    #[test]
    fn an_empty_trace_has_a_program_counter_line() {
        let text = format_backtrace(&[], true, |_| Vec::new());
        assert_eq!(text, "Program counter: 0x0000000000000000 (unknown function)\n\n");
    }
}

#[cfg(test)]
mod gc_state_tests {
    use super::*;
    use crate::process::{Entry, MIN_BIN_VHEAP_SIZE};

    fn field(list: Eterm, key: &str) -> u64 {
        let items: Vec<Eterm> = list.list_iter().collect();
        let keys: Vec<_> = items.iter().map(|t| t.tuple_elems()[0]).collect();
        assert_eq!(
            keys,
            [
                "old_heap_block_size",
                "heap_block_size",
                "mbuf_size",
                "recent_size",
                "stack_size",
                "old_heap_size",
                "heap_size",
                "bin_vheap_size",
                "bin_vheap_block_size",
                "bin_old_vheap_size",
                "bin_old_vheap_block_size",
            ]
            .map(atom)
        );
        let item = items.iter().find(|t| t.tuple_elems()[0] == atom(key)).unwrap();
        item.tuple_elems()[1].as_small().unwrap() as u64
    }

    /// `process_info(P, garbage_collection_info)` reports the collector's real binary
    /// heap state: a new binary is charged to the young generation; a collection that
    /// finds it dead clears the charge and keeps the budget at its floor.
    #[test]
    fn garbage_collection_info_reports_the_binary_heap() {
        let mut p = Process::new(1, Entry::Rust(None), 256, crate::asm_ctx::alloc_stack(65536));
        let mut out = crate::heap::HeapFrag::new();
        let info = gc_state(&mut p, &mut out);
        assert_eq!(field(info, "bin_vheap_size"), 0);
        assert_eq!(field(info, "bin_vheap_block_size"), MIN_BIN_VHEAP_SIZE as u64);
        assert_eq!(field(info, "bin_old_vheap_block_size"), MIN_BIN_VHEAP_SIZE as u64);
        assert_eq!(field(info, "heap_block_size"), p.heap.young.words() as u64);
        assert_eq!(field(info, "old_heap_block_size"), 0);

        let _bin = heap::make_binary(&mut p, &vec![1u8; 1 << 20]);
        let info = gc_state(&mut p, &mut out);
        assert_eq!(field(info, "bin_vheap_size"), (1 << 20) / 8);
        assert!(field(info, "heap_size") > 0);

        // A rooted tuple survives the collection: the whole young heap is then data that
        // survived one GC (`recent_size == heap_size`), and the dead binary's charge is gone.
        let kept = heap::make_tuple(&mut p, &[Eterm::small(1), Eterm::small(2), Eterm::small(3)]);
        p.set_x(0, kept);
        p.live_x = 1;
        crate::gc::collect(&mut p, 0, false);
        let info = gc_state(&mut p, &mut out);
        assert_eq!(field(info, "bin_vheap_size"), 0);
        assert_eq!(field(info, "bin_vheap_block_size"), MIN_BIN_VHEAP_SIZE as u64);
        assert!(field(info, "heap_size") >= 4);
        assert_eq!(field(info, "recent_size"), field(info, "heap_size"));
        assert_eq!(field(info, "mbuf_size"), 0);
        assert_eq!(field(info, "old_heap_size"), 0);
        assert_eq!(field(info, "stack_size"), stack_words(&p) as u64);

        // An attached message fragment counts in `mbuf_size` with its used words.
        let mut frag = crate::heap::HeapFrag::new();
        let _msg = heap::make_tuple(&mut frag, &[Eterm::small(7); 9]);
        let used = frag.used_words() as u64;
        p.attach_frag(frag);
        let info = gc_state(&mut p, &mut out);
        assert_eq!(field(info, "mbuf_size"), used);

        // A second minor collection with the tuple still rooted promotes it to the old block.
        crate::gc::collect(&mut p, 0, false);
        let info = gc_state(&mut p, &mut out);
        assert!(field(info, "old_heap_size") >= 4);
        assert!(field(info, "old_heap_block_size") >= field(info, "old_heap_size"));
    }
}
