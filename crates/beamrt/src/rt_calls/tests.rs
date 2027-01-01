use super::*;
use crate::asm_ctx::*;
use crate::heap::OwnedTerm;
use crate::mailbox::{RemoteSignal, Signal};
use crate::process::{Link, Y_YIELD};
use std::sync::atomic::AtomicBool;

/// One change of one item of the world, and back.
type Control = (&'static str, fn(&mut Process, Eterm), fn(&mut Process));

const OWN: &[Control] = &[
    ("identity", |p, _| p.hibernating = true, |p| p.hibernating = false),
    ("links", |p, other| p.links.push(Link { peer: other, priority: false }), |p| p.links.truncate(1)),
    (
        "monitors",
        |p, other| p.monitors.push(MonEntry::Out { ref_id: 1, target: other, registered_name: None, tag: Eterm::OK, priority: false }),
        |p| p.monitors.retain(|_| false),
    ),
    ("late_downs", |p, _| p.late_downs.push((1, false)), |p| p.late_downs.clear()),
    ("aliases", |p, _| p.aliases.push((1, false)), |p| p.aliases.clear()),
    ("suspensions", |p, other| p.suspensions.push((other, 1)), |p| p.suspensions.clear()),
    ("system_tasks", |p, _| p.literal_sweep_requested = true, |p| p.literal_sweep_requested = false),
    ("flags", |p, _| p.trap_exit = true, |p| p.trap_exit = false),
    ("exit", |p, _| p.exit_reason = Some(OwnedTerm::immediate(Eterm::NIL)), |p| p.exit_reason = None),
    ("name", |p, _| p.name = Some(Eterm::OK), |p| p.name = None),
    ("ports", |p, _| p.ports.push(99), |p| p.ports.truncate(1)),
    ("seq_trace", |p, _| p.long_message_queue = Some(1), |p| p.long_message_queue = None),
    ("recv_timer", |p, _| p.paused_recv_ms = Some(1), |p| p.paused_recv_ms = None),
    ("mailbox", |p, _| p.mbox.push(OwnedTerm::immediate(Eterm::OK), false), clear_mailbox),
    ("mailbox_scan", |p, _| assert_ne!(p.mbox.marker_reserve(), u64::MAX), |_| ()),
    ("unfinished_call", |p, _| p.pending_bif = (1, 1), |p| p.pending_bif = (0, 0)),
    ("dictionary", |p, _| assert!(p.dict.put(Eterm::OK, Eterm::OK).is_none()), |p| assert!(p.dict.erase(Eterm::OK).is_some())),
    ("signals", |p, _| p.shared().prio_hint.store(7, Ordering::SeqCst), |p| p.shared().prio_hint.store(0, Ordering::SeqCst)),
    ("wait_generation", |p, _| p.shared().wait_gen.flip(), |p| p.shared().wait_gen.flip()),
    ("standing", |p, _| p.shared().priority.flip(), |p| p.shared().priority.flip()),
    (
        "group_leader",
        |p, other| *p.shared().group_leader.lock().unwrap() = Some(OwnedTerm::immediate(other)),
        |p| *p.shared().group_leader.lock().unwrap() = None,
    ),
    ("traced", |p, _| p.shared().trace.set(1, Eterm::NIL), |p| p.shared().trace.set(0, Eterm::NIL)),
    ("descriptors", |_, _| assert_eq!(unsafe { libc::dup2(1, 999) }, 999), |_| assert_eq!(unsafe { libc::close(999) }, 0)),
    ("stack", |_, _| callers_frame()[100].flip(), |_| callers_frame()[100].flip()),
    ("output", |_, _| assert_eq!(unsafe { libc::write(2, b"x".as_ptr().cast(), 1) }, 1), |_| ()),
];

fn yield_slice(p: &mut Process) {
    call(p, beamrt_yield_thunk as *const (), [0; 3]);
}

fn clear_mailbox(p: &mut Process) {
    p.mbox.reset();
    while p.mbox.peek().is_some() {
        p.mbox.remove();
    }
    p.mbox.reset();
}

/// An ETS table, a persistent term, a dictionary and two more processes: something to lose.
fn furnish(p: &mut Process) -> Eterm {
    let opts = crate::ets::TableOpts::default();
    crate::ets::new_table(Eterm::OK.0, opts, Eterm::from_pid(1).0).unwrap();
    crate::ets::pterm::put(Eterm::OK.0, Eterm::OK.0);
    let big = heap::make_binary(p, &[7; 200]);
    let list = heap::make_list(p, &[big, Eterm::small(1)]);
    let float = heap::make_float(p, 1.5);
    let tuple = heap::make_tuple(p, &[list, float]);
    p.dict.put(Eterm::small(1), tuple);
    let name = heap::make_charlist(p, "tcp_inet");
    let name = heap::make_tuple(p, &[crate::atom!("spawn_driver"), name]);
    crate::port::open_port(p, name, Eterm::NIL).expect("a port");
    let other = idle_process();
    // Until it waits.
    while !scheduler::waits(other) {
        yield_slice(p);
    }
    other
}

/// Each item of the world changed by itself is the one reported, and no item is without such a check.
#[test]
fn every_item_of_the_world_is_read() {
    in_a_process_alone("rt_calls::tests::every_item_of_the_world_is_read", |p| {
        let other = furnish(p);
        let ((), seen) = observe(p, |_| ());
        assert_eq!((seen.events, seen.changed), (vec![], vec![]));
        let mut checked = Vec::new();
        let mut check = |p: &mut Process, item: &'static str, change: &dyn Fn(&mut Process)| {
            let ((), seen) = observe(p, change);
            assert_eq!((seen.events, seen.changed), (vec![], vec![item]));
            checked.push(item);
        };
        for (item, change, undo) in OWN {
            check(p, item, &|p| change(p, other));
            undo(p);
        }
        for (item, word) in WORDS {
            check(p, item, &|_| word.flip());
            word.flip();
        }
        for (item, _) in scheduler::world(p.id) {
            check(p, item, &|_| scheduler::change_world(item, other));
        }
        for (item, table) in TABLES {
            check(p, item, &|_| drop(table(true)));
            crate::trace::procs::new_processes().set(0, Eterm::NIL);
        }
        // Their changes go through the fields of a port and of a table.
        for (item, table) in TABLES.iter().filter(|(item, _)| ["open_ports", "ets"].contains(item)) {
            for _ in 0..6 {
                let ((), seen) = observe(p, |_| drop(table(true)));
                assert_eq!(seen.changed, [*item]);
            }
        }
        checked.retain(|item| *item != "output");
        checked.sort();
        assert_eq!(checked, World::now(p).0.into_keys().collect::<Vec<_>>());
        println!("{} items", checked.len());
    });
}

/// Each kind of event is recorded, with its message.
#[test]
fn every_event_is_recorded() {
    in_a_process_alone("rt_calls::tests::every_event_is_recorded", |p| {
        let other = furnish(p);
        let one = |p: &mut Process, what: &dyn Fn(&mut Process), event: Event| {
            assert_eq!(observe(p, what).1.events, [event]);
        };
        one(p, &|p| assert!(scheduler::send(Some(p), other, Eterm::small(5), false).is_ok()), Event::Sent(show(other), "5".into()));
        let own_pid = bif::lookup(crate::atom!("erlang"), crate::atom!("self"), 0).unwrap();
        one(p, &|p| assert!(bif::call(p, own_pid, &[]).is_ok()), Event::Builtin("erlang:self/0".into()));
        p.mbox.push(OwnedTerm::immediate(Eterm::small(6)), false);
        p.mbox.peek();
        one(p, &|p| assert_eq!(scheduler::recv_remove(p), Eterm::small(6)), Event::Received("6".into()));
        one(p, &|p| yield_slice(p), Event::SwitchedOut(Y_YIELD));
        *LOG.lock().unwrap() = Some(Vec::new());
        let short = scheduler::spawn_rust(|_| (), SpawnOpts::default(), None);
        for _ in 0..5 {
            yield_slice(p);
        }
        let log = LOG.lock().unwrap().take().unwrap();
        assert!(log.contains(&(short.pid_id(), Event::Ended)), "{log:?}");
    });
}

/// [`observe`], but for new atoms that are the runtime's own words: it makes each when it first needs it
/// (the names of the builtins together, with the table of them), where OTP has them from the start
/// (but for the mark of a raw trace, which OTP has not). Only
/// what asks whether an atom is there, or how many there are, tells, and none of it is admitted. Any other new atom
/// counts.
fn observe_naming<R>(p: &mut Process, f: impl FnOnce(&mut Process) -> R) -> (R, Seen) {
    const OWN_WORDS: [&str; 12] = [
        "badsig", "-fun-", "apply", "erl_erts_errors", "error_info", "infinity", "line", "module", "noproc", "process", "DOWN",
        "$beamrt_raw_stacktrace",
    ];
    let before = crate::atom::count();
    let (result, mut seen) = observe(p, f);
    let own = |id| {
        let name = crate::atom::name(id as u32).unwrap();
        OWN_WORDS.contains(&name) || bif::registered().iter().any(|b| b.module == name || b.name == name)
    };
    let new = before..crate::atom::count();
    if new.clone().all(own) {
        seen.changed.retain(|item| *item != "atoms");
    } else {
        println!("new atoms: {:?}", new.map(|id| crate::atom::name(id as u32).unwrap()).collect::<Vec<_>>());
    }
    (result, seen)
}

/// The columns of one row of `MachEv.entryOf` this file judges (`R-RT-ROW-DATA`).
#[derive(Debug)]
struct Row {
    key: String,
    world: bool,
    mailbox: bool,
    collects: bool,
    suspends: bool,
    may_exit: bool,
}

/// The rows of `MachEv.entryOf`, read off the Lean text.
fn lean_rows() -> Vec<Row> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join("proofs/BeamcProofs/Sim/MachEv.lean");
    let text = std::fs::read_to_string(path).unwrap();
    let (_, table) = text.split_once("def entryOf : Callee → Option RtEntry").unwrap();
    let (table, _) = table.split_once("| _ => none").unwrap();
    let rows = table.split("some ⟨").skip(1).map(|row| row.split_once('⟩').unwrap().0);
    rows.map(|row| {
        // key, kind, footprint, collects, [ctx fields], suspends, mayExit, admitted
        let (before, after) = row.split_once('[').unwrap_or_else(|| row.split_once("excFields").unwrap());
        let before: Vec<&str> = before.split(',').map(str::trim).collect();
        let after: Vec<&str> = after.rsplit(',').map(str::trim).take(3).collect();
        let bool = |text: &str| text.parse::<bool>().unwrap();
        assert!(["fp", "0"].iter().any(|start| before[2].starts_with(start)), "{row}");
        Row {
            key: before[0].split('.').next_back().unwrap().to_owned(),
            world: before[2].contains("fpWorld"),
            mailbox: before[2].contains("fpMailbox"),
            collects: bool(before[3]),
            suspends: bool(after[2]),
            may_exit: bool(after[1]),
        }
    })
    .collect()
}

/// Puts a message and an exit signal that would kill into the queue, if it is empty.
fn signals_waiting(p: &mut Process, other: Eterm) {
    let me = scheduler::lookup(p.id).unwrap();
    if me.sh.inbound.is_empty() {
        scheduler::send(None, p.pid(), Eterm::small(99), false).ok().unwrap();
        scheduler::push_signal(&me, killing(other), false);
    }
}

fn killing(from: Eterm) -> Signal {
    let kind = crate::mailbox::ExitKind::Direct { kill_self_on_normal: false };
    Signal::Exit { from, reason: OwnedTerm::immediate(crate::atom!("killed")), kind }
}

/// Calls the thunk of row `key` with whatever signals wait in the queue: the call does what `events` say
/// and changes `changed`, both within the row's footprint, and leaves the signals for the next `receive`
/// or yield to take.
#[track_caller]
fn quiet<const N: usize>(p: &mut Process, key: &str, thunk: *const (), args: [u64; N], events: &[Event], changed: &[&str]) -> u64 {
    let row = lean_rows().into_iter().find(|row| row.key == key).unwrap_or_else(|| panic!("no row {key}"));
    assert!(row.suspends || !events.iter().any(|event| matches!(event, Event::SwitchedOut(_))));
    for item in changed {
        let receive = ["mailbox", "mailbox_scan", "recv_timer", "timer_wheel", "wait_generation"].contains(item);
        assert!(if receive { row.mailbox } else { row.world }, "{key} has no such footprint: {item}");
    }
    let waiting = p.shared().inbound.pending();
    // The young heap, from its start to the top the call finds.
    let heap = |p: &Process, top: usize| {
        let start = p.heap.young.start() as usize;
        // SAFETY: allocated words of the running process's heap.
        (start, unsafe { core::slice::from_raw_parts(start as *const u64, (top - start) / 8) }.to_vec())
    };
    let top = p.ctx.heap_top as usize;
    let (young, parts) = (heap(p, top), HeapParts::now(p));
    let overflow_registers = |p: &Process| (abi::CTX_X_REG_COUNT..abi::CTX_X_MAX_ARGS).map(|i| p.x(i).0).collect::<Vec<_>>();
    // Each holds a number of its own, no pointer: a collection has nothing to move there.
    for i in abi::CTX_X_REG_COUNT..abi::CTX_X_MAX_ARGS {
        p.set_x(i, Eterm::small(i as i64));
    }
    let registers = overflow_registers(p);
    let (result, seen) = observe_naming(p, |p| call(p, thunk, args));
    if !row.collects {
        assert_eq!(p.heap.young.start() as usize, young.0, "{key} collects nothing and has another young heap");
        assert!(p.ctx.heap_top as usize >= top);
        assert!(heap(p, top) == young, "{key} collects nothing and changed the young heap");
        assert_eq!(HeapParts::now(p).lost_since(&parts), [""; 0], "{key} collects nothing");
    }
    // (`RowSat.21`; `ApplyFun` alone writes there, its captures: `bufWrites`.)
    if key != "ApplyFun" {
        assert!(overflow_registers(p) == registers, "{key} changed the overflow registers");
    }
    for item in &seen.changed {
        if !changed.contains(item) {
            println!("{item}: {:?} -> {:?}", seen.before.0.get(item), seen.after.0.get(item));
        }
    }
    assert_eq!((seen.events.as_slice(), seen.changed.as_slice()), (events, changed));
    assert_eq!(p.shared().inbound.pending(), waiting);
    assert!(seen.after.0["unfinished_call"].starts_with("[false, false, false, false]"));
    result
}

/// The exception a call left in `ctx`: its class and reason.
fn raised(p: &mut Process) -> (u64, String) {
    let exception = (p.ctx.exc_class, show(Eterm(p.ctx.exc_reason)));
    p.ctx.exc_class = abi::EXC_NONE;
    p.ctx.exc_reason = Eterm::NIL.0;
    p.ctx.exc_trace = Eterm::NIL.0;
    p.raw_trace.clear();
    exception
}

/// `call` compares every word of the caller's stack and every callee-saved register: a routine that writes
/// the word given, and one that changes the last of the registers, are noticed, each as itself.
#[test]
fn a_call_that_does_not_keep_is_noticed() {
    #[unsafe(naked)]
    unsafe extern "C" fn writes() {
        #[cfg(target_arch = "x86_64")]
        core::arch::naked_asm!("mov [rsi], rdx", "ret");
        #[cfg(target_arch = "aarch64")]
        core::arch::naked_asm!("str x2, [x1]", "ret");
    }
    #[unsafe(naked)]
    unsafe extern "C" fn clobbers() {
        #[cfg(target_arch = "x86_64")]
        core::arch::naked_asm!("mov r12, rsi", "ret");
        #[cfg(target_arch = "aarch64")]
        core::arch::naked_asm!("mov x25, x1", "ret");
    }
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join("proofs/BeamcProofs/Sim/MachEv.lean");
    let text = std::fs::read_to_string(path).unwrap();
    let arch = if cfg!(target_arch = "x86_64") { "def Arch.x86 : Arch where" } else { "def Arch.a64 : Arch where" };
    let csrs = text.split_once(arch).unwrap().1.split_once("csrs := [").unwrap().1.split_once(']').unwrap().0;
    assert_eq!(csrs, if cfg!(target_arch = "x86_64") { "3, 5, 12" } else { "19, 20, 21, 22, 23, 24, 25" });
    in_a_process_alone("rt_calls::tests::a_call_that_does_not_keep_is_noticed", |p| {
        for word in [&callers_frame()[0], &callers_frame()[511]] {
            let was = word.load(Ordering::SeqCst);
            let (_, broken) = call_and_compare(p, writes as *const (), [word.as_ptr() as u64, was, 0]);
            assert_eq!(broken, [""; 0]);
            let (_, broken) = call_and_compare(p, writes as *const (), [word.as_ptr() as u64, was + 1, 0]);
            assert_eq!(broken, [format!("stack word {:p}", word.as_ptr())]);
            word.store(was, Ordering::SeqCst);
        }
        let (_, broken) = call_and_compare(p, clobbers as *const (), [1, 0, 0]);
        assert_eq!(broken, [format!("callee-saved register {}", N_KEPT - 1)]);
    });
}

/// `RowSem.raise`: with a class it records the exception, with class 0 it keeps the pending one.
#[test]
fn raise_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::raise_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        for class in [abi::EXC_ERROR, abi::EXC_EXIT, abi::EXC_THROW] {
            let reason = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
            assert_eq!(quiet(p, "Raise", beamrt_raise_thunk as *const (), [class, reason.0, 0], &[], &[]), abi::TERM_THE_NON_VALUE);
            assert_eq!(quiet(p, "Raise", beamrt_raise_thunk as *const (), [0, 0, 0], &[], &[]), abi::TERM_THE_NON_VALUE);
            assert_eq!(raised(p), (class, "{ok,1}".into()));
        }
    });
}

/// `RowSem.prim`: `GetException` gives the pending exception as terms, and `ReRaise` makes it pending again with
/// the class its raw trace carries and with the reason given: for a trace of few addresses, of so many that they
/// are an off-heap binary, with the frame of a builtin, and for a list given to `erlang:raise/3`.
#[test]
fn handler_primitives_do_nothing_else() {
    in_a_process_alone("rt_calls::tests::handler_primitives_do_nothing_else", |p| {
        // `TableHeader`, then the `PrimTableEntry` of `GetException` and of `ReRaise`.
        static TABLE: [u32; 10] = [2, 0, 18, 0, 0, 0, 22, 0, 0, 0];
        crate::prim::set_prim_table(TABLE.as_ptr() as usize);
        let other = furnish(p);
        signals_waiting(p, other);
        let prim = beamrt_prim_thunk as *const ();
        let name = |class| match class {
            abi::EXC_ERROR => "error",
            abi::EXC_EXIT => "exit",
            _ => "throw",
        };
        for class in [abi::EXC_ERROR, abi::EXC_EXIT, abi::EXC_THROW] {
            for (addresses, trace) in [(0, "none"), (1, "none"), (8, "none"), (9, "none"), (64, "none"), (3, "frame"), (0, "list")] {
                let reason = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
                let frame = match trace {
                    "frame" => heap::make_tuple(p, &[crate::atom!("erlang"), crate::atom!("exit"), Eterm::small(1), Eterm::NIL]),
                    "list" => heap::make_list(p, &[Eterm::OK]),
                    _ => Eterm::NIL,
                };
                let shown = show(frame);
                (p.ctx.exc_class, p.ctx.exc_reason, p.ctx.exc_trace) = (class, reason.0, frame.0);
                p.raw_trace = (1..=addresses).map(|i| 0x1000 * i).collect();
                let addresses = p.raw_trace.clone();
                assert_eq!(quiet(p, "Prim", prim, [0, 0, 0], &[], &[]), 1);
                assert_eq!(p.ctx.exc_class, abi::EXC_NONE);
                assert_eq!((show(p.x(0)), show(p.x(1))), (name(class).into(), "{ok,1}".into()));
                p.raw_trace.clear();
                p.ctx.exc_trace = Eterm::NIL.0;
                p.set_x(0, p.x(2));
                p.set_x(1, Eterm::small(5));
                assert_eq!(quiet(p, "Prim", prim, [1, 2, 0], &[], &[]), 0);
                assert_eq!((&p.raw_trace, show(Eterm(p.ctx.exc_trace))), (&addresses, shown));
                assert_eq!(raised(p), (class, "5".into()));
            }
            // `PrimOp::Raise` (code 23) with its 8-byte LE exception class payload.
            let mut tbl = [0u32; 2 + 4 + 2];
            tbl[0] = 1; // count
            tbl[2] = 23; // PRIM_RAISE
            tbl[3] = 0; // payload_off
            tbl[4] = 8; // payload_len
            let cls_bytes = class.to_le_bytes();
            tbl[6] = u32::from_le_bytes(cls_bytes[0..4].try_into().unwrap());
            tbl[7] = u32::from_le_bytes(cls_bytes[4..8].try_into().unwrap());
            crate::prim::set_prim_table(tbl.as_ptr() as usize);
            p.set_x(0, Eterm::small(7));
            assert_eq!(quiet(p, "Prim", prim, [0, 1, 0], &[], &[]), 0);
            assert_eq!(raised(p), (class, "7".into()));
            crate::prim::set_prim_table(TABLE.as_ptr() as usize);
        }
    });
}

/// `RowSem.grow`.
#[test]
fn grow_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::grow_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        for frame in [0, 8, 16, 1000, 4096, 100_000] {
            quiet(p, "grow", beamrt_grow_stack_thunk as *const (), [frame, 0, 0], &[], &[]);
        }
    });
}

/// `RowSem.termCmp`.
#[test]
fn term_comparison_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::term_comparison_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        let map = |p: &mut Process, last: i64| {
            let mut pairs: Vec<_> = (0..40).map(|i| (Eterm::small(i), Eterm::small(i))).collect();
            pairs.push((Eterm::OK, Eterm::small(last)));
            let inner = crate::map::from_pairs(p, &pairs);
            heap::make_list(p, &[inner])
        };
        let terms = [
            Eterm::small(1),
            Eterm::OK,
            heap::make_bignum(p, false, &[0, 1 << 26]),
            heap::make_float(p, 1.0),
            heap::make_binary(p, &[1; 300]),
            map(p, 1),
            map(p, 2),
        ];
        for (i, a) in terms.iter().enumerate() {
            for (j, b) in terms.iter().enumerate() {
                for exact in [0, 1] {
                    let result = quiet(p, "BifCmp", beamrt_bif_cmp_thunk as *const (), [a.0, b.0, exact], &[], &[]);
                    let equal = i == j || (exact == 0 && (i, j) == (0, 3) || exact == 0 && (i, j) == (3, 0));
                    assert_eq!(result == 0, equal, "{i} {j} {exact}");
                }
            }
        }
    });
}

/// `RowSem.arith`: the result is the specification's (`mixedArithmetic`, `arithClass`), or `THE_NON_VALUE` with its
/// exception. The integers are judged by `i128`, a word for one that fits and a bignum for one that does not.
#[test]
fn addition_and_subtraction_do_nothing_else() {
    in_a_process_alone("rt_calls::tests::addition_and_subtraction_do_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        let rows = [("BifAdd", beamrt_bif_add_thunk as *const ()), ("BifSub", beamrt_bif_sub_thunk as *const ())];
        let (max, min) = (crate::term::MAX_SMALL as i128, crate::term::MIN_SMALL as i128);
        let integers = [0, 1, -1, max, min, max + 1, min - 1, 1 << 64, -(1 << 64), (1 << 100) + 12345, -(1 << 100)];
        for a in integers {
            for b in integers {
                let args = [heap::make_int_i128(p, a).0, heap::make_int_i128(p, b).0, 0];
                for ((key, thunk), expected) in rows.into_iter().zip([a + b, a - b]) {
                    let result = Eterm(quiet(p, key, thunk, args, &[], &[]));
                    assert_eq!(show(result), expected.to_string(), "{key} {a} {b}");
                    assert_eq!(result.is_small(), (min..=max).contains(&expected), "{key} {a} {b}");
                    assert_eq!(p.ctx.exc_class, abi::EXC_NONE);
                }
            }
        }
        let float = |p: &mut Process, value: f64| heap::make_float(p, value);
        let big = heap::make_int_i128(p, 1 << 100);
        // Halfway between two floats (they are 2^48 apart here): to the even one, below and above. Past every
        // float: no finite result.
        let (down, up) = ((1 << 100) + (1 << 47), (1 << 100) + (3 << 47));
        let ties = [down, up].map(|n: i128| heap::make_int_i128(p, n));
        let past = heap::make_bignum(p, false, &[&[0; 16][..], &[1]].concat());
        let numbers = [
            (float(p, 1.5), 1.5),
            (float(p, -0.0), -0.0),
            (float(p, 0.0), 0.0),
            (float(p, 1.0e308), 1.0e308),
            (float(p, -1.0e308), -1.0e308),
            (Eterm::small(2), 2.0),
            (big, 2f64.powi(100)),
            (ties[0], 2f64.powi(100)),
            (ties[1], 2f64.powi(100) + 2f64.powi(49)),
            (past, f64::INFINITY),
        ];
        let no_number = [Eterm::OK, Eterm::NIL, heap::make_binary(p, &[1]), heap::make_tuple(p, &[Eterm::small(1)])];
        let (badarith, limit) = ((abi::EXC_ERROR, "badarith".to_owned()), (abi::EXC_ERROR, "system_limit".to_owned()));
        for (a, x) in numbers {
            for (b, y) in numbers.into_iter().filter(|(b, _)| a.is_float() || b.is_float()) {
                for ((key, thunk), expected) in rows.into_iter().zip([x + y, x - y]) {
                    let result = quiet(p, key, thunk, [a.0, b.0, 0], &[], &[]);
                    if expected.is_finite() {
                        assert_eq!(Eterm(result).float_value().to_bits(), expected.to_bits(), "{key} {x} {y}");
                        assert_eq!(p.ctx.exc_class, abi::EXC_NONE);
                    } else {
                        assert_eq!((result, raised(p)), (abi::TERM_THE_NON_VALUE, badarith.clone()), "{key} {x} {y}");
                    }
                }
            }
            for other in no_number {
                for (key, thunk) in rows {
                    for args in [[a.0, other.0, 0], [other.0, a.0, 0], [other.0, other.0, 0]] {
                        assert_eq!((quiet(p, key, thunk, args, &[], &[]), raised(p)), (abi::TERM_THE_NON_VALUE, badarith.clone()));
                    }
                }
            }
        }
        // The largest integer there is, and one past it.
        let largest = [false, true].map(|negative| heap::make_bignum(p, negative, &vec![u64::MAX; crate::bignum::BIG_ARITY_MAX]));
        for (args, (key, thunk)) in [[largest[0].0, largest[0].0, 0], [largest[0].0, largest[1].0, 0]].into_iter().zip(rows) {
            assert_eq!((quiet(p, key, thunk, args, &[], &[]), raised(p)), (abi::TERM_THE_NON_VALUE, limit.clone()));
        }
        // A result that needs more words than the heap has left goes beside it: nothing is collected.
        let (collections, free) = (p.heap.gc_count, p.heap_free());
        assert!(free < crate::bignum::BIG_ARITY_MAX);
        let result = Eterm(quiet(p, "BifSub", rows[1].1, [largest[0].0, Eterm::small(1).0, 0], &[], &[]));
        assert_eq!(quiet(p, "BifAdd", rows[0].1, [result.0, largest[1].0, 0], &[], &[]), Eterm::small(-1).0);
        assert_eq!(p.heap.gc_count, collections);
    });
}

/// `RowSem.gcAlloc`: whether there is room, or it takes a minor or a major collection or a larger heap.
/// The binary nobody refers to is freed, the one the dictionary holds is not.
#[test]
fn heap_allocation_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::heap_allocation_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        let gc = beamrt_gc_alloc_thunk as *const ();
        let live = || crate::binary::LIVE_RC_BINARIES.load(Ordering::SeqCst);
        quiet(p, "GcAlloc", gc, [1, 0, 0], &[], &[]);
        for major in [false, true] {
            for words in [p.heap_free() as u64 + 1, 50_000] {
                for _ in 0..50 {
                    heap::make_list(p, &[Eterm::NIL; 8]);
                }
                let held = live();
                heap::make_binary(p, &[3; 4000]);
                assert_eq!(live(), held + 1);
                p.heap.minor_since_major = if major { p.heap.fullsweep_after } else { 0 };
                let collections = p.heap.gc_count;
                quiet(p, "GcAlloc", gc, [words, 0, 0], &[], &[]);
                assert!(p.heap.gc_count > collections);
                assert!(p.heap_free() as u64 >= words);
                if major {
                    assert_eq!(live(), held);
                }
                let kept = show(p.dict.get(Eterm::small(1)).unwrap());
                assert!(kept.contains("7,7,7"), "{kept}");
            }
        }
    });
}

/// `Relocated` moves the heap of the process that collects and of no other: one that waits meanwhile, with all the parts
/// of a heap, a dictionary, messages, a link and monitors of terms, and two binaries off the heap that both hold, has every
/// word and every byte where it was. One of the two the collector lets go of, the other it keeps.
#[test]
fn a_collection_leaves_the_heap_of_another_process() {
    static OTHER: AtomicUsize = AtomicUsize::new(0);
    type Kept = (usize, Vec<u64>, HeapParts);
    /// The young heap up to its top, and the rest.
    fn heap_of(p: &Process) -> Kept {
        let start = p.heap.young.start() as usize;
        // SAFETY: allocated words of a process that runs or waits.
        let young = unsafe { core::slice::from_raw_parts(start as *const u64, (p.ctx.heap_top as usize - start) / 8) };
        (start, young.to_vec(), HeapParts::now(p))
    }
    fn differs(now: &Kept, before: &Kept) -> bool {
        (now.0, &now.1) != (before.0, &before.1) || !now.2.lost_since(&before.2).is_empty() || !before.2.lost_since(&now.2).is_empty()
    }
    /// (Compiled, as `persistent_term` lends to no other.)
    extern "C" fn furnished(ctx: *mut ProcessCtx) -> u64 {
        let other = unsafe { crate::process::from_ctx(ctx) };
        every_part(other);
        let mut far = |id| crate::term::make_ext_pid(other, crate::atom!("far@host"), id, 0, 1);
        let [peer, target, watcher] = [1, 2, 3].map(&mut far);
        other.links.push(Link { peer, priority: false });
        other.monitors.push(MonEntry::Out { ref_id: 1, target, registered_name: None, tag: crate::atom!("DOWN"), priority: false });
        other.monitors.push(MonEntry::In { ref_id: 2, watcher, priority: false });
        OTHER.store(ctx as usize, Ordering::SeqCst);
        assert!(unsafe { crate::process::Proc::from_raw(other) }.receive(|_| false, None).is_none());
        Eterm::OK.0
    }
    in_a_process_alone("rt_calls::tests::a_collection_leaves_the_heap_of_another_process", |p| {
        let opts = SpawnOpts { stack_reserve: 8 << 20, ..Default::default() };
        let pid = scheduler::spawn_compiled(furnished as *const () as usize, &[], opts, None).pid;
        let settled = |p: &mut Process| {
            while !scheduler::waits(pid) {
                // (Not by `call`: the other process makes some, and one at a time is seen.)
                unsafe { crate::process::Proc::from_raw(p) }.yield_now();
            }
        };
        settled(p);
        let shared = [8, 9].map(|byte| heap::make_binary(p, &[byte; 300]));
        p.dict.put(Eterm::small(1), shared[0]);
        for binary in shared {
            scheduler::send(None, pid, binary, false).ok().unwrap();
            settled(p);
        }
        // SAFETY: it waits for ever, and the only scheduler runs `p`.
        let other = unsafe { &*(OTHER.load(Ordering::SeqCst) as *const Process) };
        assert_eq!((other.mbox.terms().count(), other.shared().inbound.pending()), (3, 0));
        let at = |binary: Eterm| crate::binary::root_rc_binary(binary).unwrap();
        let shared = shared.map(at);
        let holders = |i: usize| unsafe { (*shared[i]).hdr.refc.load(Ordering::SeqCst) };
        assert_eq!([holders(0), holders(1)], [2, 2]);
        let before = heap_of(other);
        for rc in shared {
            assert!(before.2.binaries.iter().any(|binary| binary.0 == rc as usize));
        }
        for major in [false, true] {
            for _ in 0..50 {
                heap::make_list(p, &[Eterm::NIL; 8]);
            }
            // Only a major one makes it 0.
            p.heap.minor_since_major = if major { p.heap.fullsweep_after } else { 1 };
            let (collections, kept) = (p.heap.gc_count, p.dict.get(Eterm::small(1)).unwrap());
            let words = p.heap_free() as u64 + 1;
            quiet(p, "GcAlloc", beamrt_gc_alloc_thunk as *const (), [words, 0, 0], &[], &[]);
            assert!(p.heap.gc_count > collections);
            assert_eq!(p.heap.minor_since_major == 0, major);
            let moved = p.dict.get(Eterm::small(1)).unwrap();
            assert!(moved != kept && at(moved) == shared[0]);
            assert_eq!([holders(0), holders(1)], [2, 1]);
            assert!(!differs(&heap_of(other), &before), "{:?}", heap_of(other).2.lost_since(&before.2));
        }
        // One word of any part of it changed is noticed, and one of its young heap.
        let kinds = ["a binary", "a fragment of survivors", "a heap fragment", "a persistent term", "a queued message", "an overflow fragment", "the old heap"];
        assert_eq!(before.2.kinds(), kinds);
        assert!(!before.1.is_empty());
        for at in before.2.places().into_iter().map(|(_, at)| at).chain([before.0]) {
            let word = at as *mut u64;
            // SAFETY: a word of the heap of a process that waits, or of the bytes of a binary; it is put back.
            unsafe { *word ^= 1 << 40 };
            let noticed = differs(&heap_of(other), &before);
            unsafe { *word ^= 1 << 40 };
            assert!(noticed);
        }
        assert!(!differs(&heap_of(other), &before));
    });
}

/// A closure of `arity` with `free` captures whose code is at `code`.
fn closure(p: &mut Process, code: u64, arity: u64, free: usize) -> Eterm {
    for i in 0..free {
        p.set_x(i, Eterm::small(i as i64));
    }
    Eterm(call(p, beamrt_make_fun_thunk as *const (), [code, arity, free as u64]))
}

/// `RowSem.makeFun`. The first closure of a lambda records its identity, once.
#[test]
fn make_fun_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::make_fun_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        let lambdas = || exports::FUN_ENTRIES.lock().unwrap().as_ref().map_or(0, |all| all.len());
        for (code, free) in [(0x1000, 0), (0x2000, 3), (0x3000, 200)] {
            for i in 0..free {
                p.set_x(i, Eterm::small(i as i64));
            }
            let mut before = lambdas();
            for new in [1, 0, 0] {
                let fun = Eterm(quiet(p, "MakeFun", beamrt_make_fun_thunk as *const (), [code, 2, free as u64], &[], &[]));
                assert!(fun.is_fun());
                assert_eq!(lambdas(), before + new);
                before += new;
            }
        }
    });
}

/// `RowSem.applyFun`: a closure, too many arguments and captures, a wrong arity, no fun; an export fun of
/// another arity, of its own (`resolveMfa`: with an entry, and with none), and of a builtin.
#[test]
fn apply_fun_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::apply_fun_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        let apply = beamrt_apply_fun_thunk as *const ();
        let fun = closure(p, 0x1000, 2, 3);
        assert_eq!(quiet(p, "ApplyFun", apply, [fun.0, 2, 0], &[], &[]), 0x1000);
        assert_eq!((0..3).map(|i| p.x(2 + i)).collect::<Vec<_>>(), [0, 1, 2].map(Eterm::small));
        assert_eq!(quiet(p, "ApplyFun", apply, [fun.0, 1, 0], &[], &[]), 0);
        assert!(raised(p).1.starts_with("{badarity,"));
        // The arguments and the captures fill the registers, and are one too many. (`quiet` sets the arguments
        // past the sixteenth.)
        let full = closure(p, 0x2000, 56, 200);
        assert_eq!(quiet(p, "ApplyFun", apply, [full.0, 56, 0], &[], &[]), 0x2000);
        let filled = (16..56).chain(0..200).map(Eterm::small).collect::<Vec<_>>();
        assert_eq!((16..abi::CTX_X_MAX_ARGS).map(|i| p.x(i)).collect::<Vec<_>>(), filled);
        for arity in [57, 100] {
            let wide = closure(p, 0x2000, arity, 200);
            assert_eq!(quiet(p, "ApplyFun", apply, [wide.0, arity, 0], &[], &[]), 0);
            assert_eq!(raised(p), (abi::EXC_ERROR, "system_limit".into()));
        }
        let export = heap::make_export(p, crate::atom!("lists"), crate::atom!("map"), 2);
        assert_eq!(quiet(p, "ApplyFun", apply, [export.0, 1, 0], &[], &[]), 0);
        assert!(raised(p).1.starts_with("{badarity,"));
        assert_eq!(quiet(p, "ApplyFun", apply, [Eterm::small(7).0, 1, 0], &[], &[]), 0);
        assert_eq!(raised(p), (abi::EXC_ERROR, "{badfun,7}".into()));
        exports::register_export(crate::atom!("lists"), crate::atom!("map"), 2, 0x3000);
        for _ in 0..2 {
            assert_eq!(quiet(p, "ApplyFun", apply, [export.0, 2, 0], &[], &[]), 0x3000);
        }
        let none = heap::make_export(p, crate::atom!("lists"), crate::atom!("map"), 3);
        assert_eq!(quiet(p, "ApplyFun", apply, [none.0, 3, 0], &[], &[]), 0);
        assert_eq!(raised(p), (abi::EXC_ERROR, "undef".into()));
        let exit = heap::make_export(p, crate::atom!("erlang"), crate::atom!("exit"), 1);
        p.set_x(0, Eterm::small(6));
        assert_eq!(quiet(p, "ApplyFun", apply, [exit.0, 1, 0], &[Event::Builtin("erlang:exit/1".into())], &[]), 0);
        assert_eq!(raised(p), (abi::EXC_EXIT, "6".into()));
        // Export funs of `erlang:apply/2` and `erlang:apply/3` unwrap through `resolveUnwrapped`.
        call(p, beamrt_gc_alloc_thunk as *const (), [1 << 14, 0, 0]);
        let (erlang, apply_atom) = (crate::atom!("erlang"), crate::atom!("apply"));
        let (m, f) = (crate::atom!("lists"), crate::atom!("map"));
        let fun = closure(p, 0x1000, 2, 3);
        let export = heap::make_export(p, m, f, 2);
        let exit = heap::make_export(p, erlang, crate::atom!("exit"), 1);
        let apply2 = heap::make_export(p, erlang, apply_atom, 2);
        let apply3 = heap::make_export(p, erlang, apply_atom, 3);
        let two_args = heap::make_list(p, &[Eterm::small(0), Eterm::small(1)]);
        p.set_x(0, fun);
        p.set_x(1, two_args);
        assert_eq!(quiet(p, "ApplyFun", apply, [apply2.0, 2, 0], &[], &[]), 0x1000);
        assert_eq!((0..5).map(|i| p.x(i)).collect::<Vec<_>>(), [0, 1, 0, 1, 2].map(Eterm::small));
        p.set_x(0, export);
        p.set_x(1, two_args);
        assert_eq!(quiet(p, "ApplyFun", apply, [apply2.0, 2, 0], &[], &[]), 0x3000);
        p.set_x(0, m);
        p.set_x(1, f);
        p.set_x(2, two_args);
        assert_eq!(quiet(p, "ApplyFun", apply, [apply3.0, 3, 0], &[], &[]), 0x3000);
        p.set_x(0, m);
        p.set_x(1, f);
        let one_arg = heap::make_list(p, &[Eterm::small(0)]);
        p.set_x(2, one_arg);
        assert_eq!(quiet(p, "ApplyFun", apply, [apply3.0, 3, 0], &[], &[]), 0);
        assert_eq!(raised(p), (abi::EXC_ERROR, "undef".into()));
        let abs_args = heap::make_list(p, &[Eterm::small(-4)]);
        p.set_x(0, erlang);
        p.set_x(1, crate::atom!("abs"));
        p.set_x(2, abs_args);
        assert_eq!(quiet(p, "ApplyFun", apply, [apply3.0, 3, 0], &[Event::Builtin("erlang:abs/1".into())], &[]), exports::xret_addr() as u64);
        assert_eq!(p.x(0), Eterm::small(4));
        p.set_x(0, exit);
        let exit_arg = heap::make_list(p, &[Eterm::small(9)]);
        p.set_x(1, exit_arg);
        assert_eq!(quiet(p, "ApplyFun", apply, [apply2.0, 2, 0], &[Event::Builtin("erlang:exit/1".into())], &[]), 0);
        assert_eq!(raised(p), (abi::EXC_EXIT, "9".into()));
        let improper = heap::make_cons(p, Eterm::small(1), Eterm::small(1));
        p.set_x(0, m);
        p.set_x(1, f);
        p.set_x(2, improper);
        assert_eq!(quiet(p, "ApplyFun", apply, [apply3.0, 3, 0], &[], &[]), 0);
        assert_eq!(raised(p), (abi::EXC_ERROR, "badarg".into()));
    });
}

/// `RowSem.applyMfa .terms` and `resolveMfa`: an export found, none, an arity past any function's, a module
/// or a function that is no atom.
#[test]
fn apply_mfa_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::apply_mfa_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        let apply = beamrt_apply_mfa_thunk as *const ();
        let (m, f) = (crate::atom!("lists"), crate::atom!("map"));
        exports::register_export(m, f, 2, 0x1000);
        for _ in 0..2 {
            assert_eq!(quiet(p, "ApplyMfa", apply, [m.0, f.0, 2], &[], &[]), 0x1000);
        }
        for arity in [1, 255, 256, 1000] {
            assert_eq!(quiet(p, "ApplyMfa", apply, [m.0, f.0, arity], &[], &[]), 0);
            assert_eq!(raised(p), (abi::EXC_ERROR, "undef".into()), "{arity}");
        }
        for (m, f) in [(Eterm::small(1), f), (m, Eterm::NIL)] {
            assert_eq!(quiet(p, "ApplyMfa", apply, [m.0, f.0, 2], &[], &[]), 0);
            assert_eq!(raised(p), (abi::EXC_ERROR, "badarg".into()));
        }
    });
}

/// `resolveUnwrapped`: what a dynamic call of `erlang:apply/2,3` unwraps to, at one level and at two. An export found
/// and none, a closure, every way an unwrapping fails, a builtin that returns and one that raises: the events and the
/// world are those of the call it unwraps to.
#[test]
fn apply_mfa_unwraps_and_does_nothing_else() {
    in_a_process_alone(
        "rt_calls::tests::apply_mfa_unwraps_and_does_nothing_else",
        |p| {
            // Room for every argument list, so that no call collects.
            call(p, beamrt_gc_alloc_thunk as *const (), [1 << 15, 0, 0]);
            let other = furnish(p);
            signals_waiting(p, other);
            let (erlang, apply) = (crate::atom!("erlang"), crate::atom!("apply"));
            let (m, f) = (crate::atom!("lists"), crate::atom!("map"));
            exports::register_export(m, f, 2, 0x1000);
            let fun = closure(p, 0x2000, 2, 3);
            let export = heap::make_export(p, m, f, 2);
            let one = Eterm::small(1);
            let numbers = |n: i64| (0..n).map(Eterm::small).collect::<Vec<_>>();
            let improper = heap::make_cons(p, one, one);
            let undef = || Some((abi::EXC_ERROR, "undef"));
            let badarg = || Some((abi::EXC_ERROR, "badarg"));
            let limit = || Some((abi::EXC_ERROR, "system_limit"));
            // The callee (`Ok`: a module and a function, `Err`: a fun), its arguments, the entry and what is raised.
            type Case = (
                Result<(Eterm, Eterm), Eterm>,
                Result<Vec<Eterm>, Eterm>,
                u64,
                Option<(u64, &'static str)>,
            );
            let cases: Vec<Case> = vec![
                (Ok((m, f)), Ok(numbers(2)), 0x1000, None),
                (Err(export), Ok(numbers(2)), 0x1000, None),
                (Err(fun), Ok(numbers(2)), 0x2000, None),
                (Ok((m, f)), Ok(numbers(3)), 0, undef()),
                (Ok((m, f)), Ok(numbers(256)), 0, undef()),
                (Ok((m, f)), Ok(numbers(1024)), 0, limit()),
                (Ok((one, f)), Ok(numbers(2)), 0, badarg()),
                (Ok((m, one)), Ok(numbers(1024)), 0, badarg()),
                (Ok((m, f)), Err(improper), 0, badarg()),
                (Err(fun), Err(one), 0, badarg()),
                (
                    Err(fun),
                    Ok(numbers(1)),
                    0,
                    Some((abi::EXC_ERROR, "{badarity,")),
                ),
                (
                    Err(export),
                    Ok(numbers(256)),
                    0,
                    Some((abi::EXC_ERROR, "{badarity,")),
                ),
                (
                    Err(one),
                    Ok(numbers(1)),
                    0,
                    Some((abi::EXC_ERROR, "{badfun,1}")),
                ),
                (
                    Err(one),
                    Ok(numbers(256)),
                    0,
                    Some((abi::EXC_ERROR, "{badfun,1}")),
                ),
                (
                    Ok((erlang, crate::atom!("abs"))),
                    Ok(vec![Eterm::small(-4)]),
                    exports::xret_addr() as u64,
                    None,
                ),
                (
                    Ok((erlang, crate::atom!("exit"))),
                    Ok(vec![one]),
                    0,
                    Some((abi::EXC_EXIT, "1")),
                ),
            ];
            for (callee, args, entry, exception) in cases {
                for levels in [1, 2] {
                    let list = args
                        .as_ref()
                        .map_or_else(|tail| *tail, |args| heap::make_list(p, args));
                    let mut given =
                        callee.map_or_else(|fun| vec![fun, list], |(m, f)| vec![m, f, list]);
                    if levels == 2 {
                        let list = heap::make_list(p, &given);
                        given = vec![erlang, apply, list];
                    }
                    assert!(!p.gc_wanted());
                    for (i, arg) in given.iter().enumerate() {
                        p.set_x(i, *arg);
                    }
                    let builtin = callee.ok().filter(|(m, _)| *m == erlang);
                    let events: Vec<_> = builtin
                        .map(|(_, f)| {
                            Event::Builtin(format!(
                                "erlang:{}/1",
                                crate::atom::name(f.atom_id()).unwrap()
                            ))
                        })
                        .into_iter()
                        .collect();
                    let call = [erlang.0, apply.0, given.len() as u64];
                    assert_eq!(
                        quiet(
                            p,
                            "ApplyMfa",
                            beamrt_apply_mfa_thunk as *const (),
                            call,
                            &events,
                            &[]
                        ),
                        entry
                    );
                    match exception {
                        Some((class, reason)) => {
                            let raised = raised(p);
                            assert!(
                                raised.0 == class && raised.1.starts_with(reason),
                                "{raised:?}, not {reason}"
                            );
                        }
                        None if builtin.is_some() => assert_eq!(p.x(0), Eterm::small(4)),
                        None => {
                            let captures = if entry == 0x2000 { 3 } else { 0 };
                            let expected = (0..2)
                                .chain(0..captures)
                                .map(Eterm::small)
                                .collect::<Vec<_>>();
                            assert_eq!(
                                (0..expected.len()).map(|i| p.x(i)).collect::<Vec<_>>(),
                                expected
                            );
                        }
                    }
                }
            }
        },
    );
}

/// `RowSem.recvNext` and `RowSem.recvRemove`, on either lane, with the timer of the `receive` running or
/// not: going on to the next message leaves the timer alone; taking one is the event and disarms it.
#[test]
fn receiving_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::receiving_does_nothing_else", |p| {
        furnish(p);
        for priority in [false, true] {
            for timer in [false, true] {
                clear_mailbox(p);
                if timer {
                    scheduler::recv_wait_body(p, 600_000);
                    assert!(p.recv_timer.is_some());
                    clear_mailbox(p);
                }
                scheduler::send(None, p.pid(), Eterm::small(99), false).ok().unwrap();
                let two = heap::make_tuple(p, &[Eterm::small(2)]);
                p.mbox.push(OwnedTerm::immediate(Eterm::small(1)), priority);
                p.mbox.push(OwnedTerm::copy_of(two), priority);
                p.mbox.peek();
                // One further in the lane of the message, and nothing else of the scan: not the other lane's
                // cursor, no marker.
                let at = |lane: usize| if priority { (lane, 0) } else { (0, lane) };
                let markers = p.mbox.scan_position().rsplit(' ').next().unwrap().to_owned();
                let scan = |p: &Process, lane, peeked: u32| {
                    assert_eq!(p.mbox.scan_position(), format!("{:?} {peeked} [] {markers}", at(lane)));
                };
                scan(p, 0, 1 + priority as u32);
                assert_eq!(quiet(p, "recvNext", beamrt_recv_next_thunk as *const (), [0; 3], &[], &["mailbox_scan"]), 0);
                scan(p, 1, 0);
                assert_eq!(p.recv_timer.is_some(), timer);
                p.mbox.peek();
                let changed: &[&str] = if timer {
                    &["mailbox", "mailbox_scan", "recv_timer", "timer_wheel", "wait_generation"]
                } else {
                    &["mailbox", "mailbox_scan"]
                };
                let taken = quiet(p, "RecvRemove", beamrt_recv_remove_thunk as *const (), [0; 3], &[Event::Received("{2}".into())], changed);
                assert_eq!(show(Eterm(taken)), "{2}");
                scan(p, 0, 0);
                assert_eq!(p.mbox.terms().collect::<Vec<_>>(), [Eterm::small(1)]);
                // With no message looked at there is none to go on from, and none to take.
                assert_eq!(quiet(p, "recvNext", beamrt_recv_next_thunk as *const (), [0; 3], &[], &[]), 0);
                assert_eq!(quiet(p, "RecvRemove", beamrt_recv_remove_thunk as *const (), [0; 3], &[], &[]), abi::TERM_THE_NON_VALUE);
                scan(p, 0, 0);
            }
        }
        // With messages on both lanes, those of the one looked at already, and a marker between them: only the
        // cursor of the message's own lane goes on, and taking it sets both back and keeps the marker.
        clear_mailbox(p);
        let two = heap::make_tuple(p, &[Eterm::small(2)]);
        p.mbox.push(OwnedTerm::immediate(Eterm::small(10)), true);
        p.mbox.push(OwnedTerm::immediate(Eterm::small(1)), false);
        let marker = p.mbox.marker_reserve();
        p.mbox.push(OwnedTerm::immediate(Eterm::small(11)), true);
        p.mbox.push(OwnedTerm::copy_of(two), false);
        for i in [10, 11] {
            assert_eq!(p.mbox.peek(), Some(Eterm::small(i)));
            p.mbox.advance();
        }
        let scan = |p: &Process, at: (usize, usize), peeked: u32| {
            let markers = [(marker, 0, (1, 1))];
            assert_eq!(p.mbox.scan_position(), format!("{at:?} {peeked} {markers:?} {}", marker + 1));
        };
        assert_eq!(p.mbox.peek(), Some(Eterm::small(1)));
        scan(p, (2, 0), 1);
        assert_eq!(quiet(p, "recvNext", beamrt_recv_next_thunk as *const (), [0; 3], &[], &["mailbox_scan"]), 0);
        scan(p, (2, 1), 0);
        let looked_at = p.mbox.peek().unwrap();
        let received = [Event::Received("{2}".into())];
        let taken = quiet(p, "RecvRemove", beamrt_recv_remove_thunk as *const (), [0; 3], &received, &["mailbox", "mailbox_scan"]);
        assert_eq!(taken, looked_at.0);
        scan(p, (0, 0), 0);
        assert_eq!(p.mbox.terms().collect::<Vec<_>>(), [10, 11, 1].map(Eterm::small));
        // Going on to the next message leaves the timer to end the wait it was set for.
        clear_mailbox(p);
        let wait = beamrt_recv_wait_thunk as *const ();
        scheduler::recv_wait_body(p, 60);
        clear_mailbox(p);
        p.mbox.push(OwnedTerm::immediate(Eterm::small(1)), false);
        p.mbox.peek();
        call(p, beamrt_recv_next_thunk as *const (), [0; 3]);
        let start = std::time::Instant::now();
        assert_eq!(call(p, wait, [Eterm::small(600_000).0, 0, 0]), 1);
        assert!(start.elapsed().as_secs() < 60);
        // The next wait runs its own time, not what was left of the old one.
        clear_mailbox(p);
        p.mbox.push(OwnedTerm::immediate(Eterm::small(1)), false);
        scheduler::recv_wait_body(p, 20);
        p.mbox.peek();
        call(p, beamrt_recv_remove_thunk as *const (), [0; 3]);
        let start = std::time::Instant::now();
        assert_eq!(call(p, beamrt_recv_wait_thunk as *const (), [Eterm::small(150).0, 0, 0]), 1);
        assert!(start.elapsed().as_millis() >= 150, "{:?}", start.elapsed());
    });
}

/// `RowSem.yield`: the slice is given up once, whether or not there is somebody to run meanwhile.
///
/// A signal that arrives before is taken, and does what it says and no more. The contract has no such run
/// (`abiTable.signals` admits no arrival: `F0-ONE-PROCESS`, `SIGNAL-FETCH-COMMUTE`), so those cases check
/// beamrt, not the row.
#[test]
fn yielding_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::yielding_does_nothing_else", |p| {
        let other = furnish(p);
        let yielded = [Event::SwitchedOut(Y_YIELD)];
        let look = |p: &mut Process| {
            let seen = observe_naming(p, yield_slice).1;
            assert_eq!(seen.events, yielded);
            seen
        };
        for _ in 0..3 {
            assert_eq!(look(p).changed, [""; 0]);
        }
        static TURNS: AtomicUsize = AtomicUsize::new(0);
        scheduler::spawn_rust(
            |p| loop {
                TURNS.fetch_add(1, Ordering::SeqCst);
                p.yield_now();
            },
            SpawnOpts::default(),
            None,
        );
        yield_slice(p);
        let turns = TURNS.load(Ordering::SeqCst);
        for _ in 0..3 {
            assert_eq!(look(p).changed, [""; 0]);
        }
        assert!(TURNS.load(Ordering::SeqCst) >= turns + 3);
        let me = scheduler::lookup(p.id).unwrap();
        type Arrival<'a> = (&'a dyn Fn(&mut Process), &'a [&'a str], &'a str, &'a str);
        let signals: [Arrival; 4] = [
            (&|p| scheduler::send(None, p.pid(), Eterm::small(5), false).ok().unwrap(), &["mailbox", "signals"], "mailbox", "[\"5\"]"),
            (
                &|_| scheduler::push_signal(&me, Signal::Link { from: other }, false),
                &["links", "signals"],
                "links",
                &format!("{:?}", [(show(Eterm::from_port(p.ports[0])), false), (show(other), false)]),
            ),
            (
                &|_| scheduler::push_signal(&me, Signal::Monitor { from: other, ref_id: 77, priority: false }, false),
                &["monitors", "signals"],
                "monitors",
                &format!("{:?}", [("in", 77, show(other), None::<u32>, None::<String>, false)]),
            ),
            // The monitor of a pid already gone: its `'DOWN'` is sent when the slice is given up.
            (
                &|p| assert!(scheduler::monitor(p, Eterm::from_pid(u64::MAX >> 10)).is_ref()),
                &["late_downs", "mailbox", "monitors"],
                "monitors",
                &format!("{:?}", [("in", 77, show(other), None::<u32>, None::<String>, false)]),
            ),
        ];
        for (arrive, changed, item, now) in signals {
            arrive(p);
            let messages = p.mbox.len();
            let seen = look(p);
            assert_eq!((seen.changed.as_slice(), seen.after.0[item].as_str()), (changed, now));
            assert_eq!(p.mbox.len(), messages + usize::from(changed.contains(&"mailbox")));
        }
        assert!(show(p.mbox.terms().last().unwrap()).starts_with("{'DOWN',"));
        // Another process's question is answered: it has one message more.
        let asker = scheduler::lookup(other.pid_id()).unwrap();
        let reference = heap::make_ref(p, 1, 0);
        // SAFETY: the only scheduler runs this process.
        crate::process_request::is_process_alive(unsafe { asker.proc_mut() }, &[p.pid(), reference]).unwrap();
        let seen = look(p);
        assert_eq!(seen.changed, ["processes", "signals"]);
        while !scheduler::waits(other) {
            yield_slice(p);
        }
        assert_eq!(unsafe { asker.proc_mut() }.mbox.terms().map(show).collect::<Vec<_>>(), ["{#Ref<0.0.0.1>,true}"]);
    });
}

// ---------------------------------------------------------------------------------------------------
// The statics
// ---------------------------------------------------------------------------------------------------

/// How a `static` or `thread_local!` of beamrt is dealt with.
enum Static {
    /// [`World`] reads it: the item of that name, or for `Seen("")` the item `file:NAME` of [`WORDS`].
    Seen(&'static str),
    /// Nobody can ask for it: why.
    Inside(&'static str),
}
use Static::{Inside, Seen as InWorld};

const MEMORY: Static = Inside("free memory and figures of memory: only erlang:memory/0,1 and system_info/1 tell");
const CACHE: Static = Inside("a copy of what is elsewhere, or scratch space of one call");
const FIXED: Static = Inside("written before the first process runs, or a constant made on first use");
const WORD: Static = InWorld("");
const OWN_USE: Static = Inside("the memory of one builtin or NIF API function, which only that function writes and none is admitted");

/// Every `static` of the native runtime, by file. Wasm-only files are left out.
const STATICS: &[(&str, &str, Static)] = &[
    ("account.rs", "ROOT", MEMORY),
    ("account/allocations.rs", "ACTIVE", CACHE),
    ("fatal.rs", "LIMIT SCOPES", MEMORY),
    ("account.rs", "LINE RUNNING", CACHE),
    ("alloc_info.rs", "MAXIMA MSEG_CARRIERS MSEG_POOL_HITS MSEG_REQUESTS SYS_CARRIERS", MEMORY),
    ("asm_ctx.rs", "POOLS REFUSE_STACKS SLAB_RELEASES", MEMORY),
    ("atom.rs", "TABLE", InWorld("atoms")),
    ("atom.rs", "A NAME_CACHE SEED WORDS", CACHE),
    ("bif.rs", "$family BIFS DIRECT_BIFS GATED_BIF INDEX LINKED_FAMILIES LOGICAL_CPUS MODULE_BIF_FAMILIES WASM_BIFS", FIXED),
    ("bif_apps.rs", "BACKTRACE_DEPTH", WORD),
    ("bif_apps.rs", "BOOT_ARGS UNITS", FIXED),
    ("bif_ext.rs", "ETS_SCRATCH", CACHE),
    ("bif_ext.rs", "T TYPE", FIXED),
    ("bignum.rs", "SCRATCH", CACHE),
    ("binary.rs", "INLINE_DEPOT INLINE_SLAB_TLS LIVE_RC_BINARIES", MEMORY),
    ("certified.rs", "ENABLED", WORD),
    ("code_reg.rs", "EMBEDDED_APPS EMBEDDED_FILES RELEASE", FIXED),
    ("dist.rs", "IDENTITY", WORD),
    ("dist.rs", "CTR", Inside("stirs the random numbers of handshakes, and is in nothing that is sent")),
    ("dist.rs", "PRIMARY", Inside("whether the node has had its first name, which `IDENTITY` shows")),
    ("dist/control.rs", "TABLE", InWorld("connections")),
    ("dist/etf.rs", "SALT", FIXED),
    ("erts_debug.rs", "INTERNAL_STATE RE_LOOP_LIMIT UNICODE_LOOP_LIMIT", WORD),
    ("ets.rs", "SUPER_USER_COUNT", WORD),
    // `S` is the set that `SUPER_USER_COUNT` counts, and a thread's stripe, dealt out by `NEXT`.
    ("ets.rs", "S", InWorld("ets.rs:SUPER_USER_COUNT")),
    ("ets.rs", "NEXT RECENT_TABLES", CACHE),
    ("ets.rs", "TURN", Inside("tests only")),
    ("ets/counters.rs", "NEXT S", CACHE),
    ("ets/lock.rs", "NEXT SLOT", CACHE),
    ("ets/pterm.rs", "IDX NEXT", CACHE),
    ("exports.rs", "EXPORT_GENERATION FIRST_PROCESS", WORD),
    // Every write of the table counts the generation up.
    ("exports.rs", "EXPORTS", InWorld("exports.rs:EXPORT_GENERATION")),
    ("exports.rs", "PLAIN_ARGS", InWorld("arguments")),
    ("exports.rs", "EXPORT_CACHE EXPORT_SNAPSHOT FUN_CACHE PUB_FUN_CACHE", CACHE),
    ("exports.rs", "FUN_ENTRIES", Inside("the identities of lambdas, by first use: `lambdas_are_the_same_whichever_is_first`")),
    ("exports.rs", "READY XRET", FIXED),
    ("fatal.rs", "ENTERED MARK OVERDUE TRYING", Inside("how far a fail-stop has come: the instance is ending")),
    ("fatal.rs", "FATAL", Inside("Wasm only")),
    ("gc.rs", "CODE_GEN", WORD),
    ("gc/marks.rs", "MISSED", Inside("test-only unmapped suspension count")),
    ("gc.rs", "CODE", InWorld("gc.rs:CODE_GEN")),
    ("gc.rs", "CODE_SNAPSHOT STACK_MAP_CACHE", CACHE),
    ("gc.rs", "GC_MAJOR GC_MINOR GC_WORDS_COPIED GC_WORDS_RECLAIMED", Inside("statistics(garbage_collection) alone tells")),
    ("heap.rs", "BLOCK_POOL SHARED_BLOCKS SHARED_BLOCKS_COUNT SLAB_CLASSES SMALL_DEPOT", MEMORY),
    ("heap.rs", "FALLBACK_SHARD NEXT", CACHE),
    ("heap.rs", "UNKNOWN_FUNS", FIXED),
    (
        "heap.rs",
        "INLINE_LITERALS LITERALS LITERAL_BYTES LITERAL_MAX LITERAL_MIN LITERAL_WRITER UNORDERED_LITERAL_MAX UNORDERED_LITERAL_MIN",
        Inside("where the literals are: written when a program or a persistent term is put in, an item of its own"),
    ),
    ("io_poller.rs", "PENDING_WORK", WORD),
    ("io_poller.rs", "INTEGRATED_ENABLED POLLERS", FIXED),
    ("mailbox.rs", "NODE_DEPOT NODE_POOL", MEMORY),
    ("max_heap.rs", "DEFAULT", WORD),
    ("net/inet_sendfile.rs", "ACTIVE_JOBS", WORD),
    ("net/mod.rs", "ENTRY FUNCS", FIXED),
    ("net/prim_inet.rs", "NEXT_DRIVER_SERIAL", WORD),
    ("net/prim_inet.rs", "EXITS", Inside("the way to the thread that ends ports: a port that ends is an item")),
    ("net/prim_inet.rs", "PORT_EXITS", Inside("Wasm only")),
    ("net/prim_inet.rs", "TCP_READ_BUF TCP_SEND_VEC", CACHE),
    ("net/prim_socket.rs", "REGISTRY", InWorld("sockets")),
    ("net/prim_socket.rs", "USE_REGISTRY", WORD),
    ("nif.rs", "NIF_GEN", WORD),
    ("nif.rs", "R", InWorld("nif_libraries")),
    // Filled from a library as it is loaded, which counts the generation up.
    ("nif.rs", "NIF_EXPORTS_BY_MODULE NIF_MODULES", InWorld("nif.rs:NIF_GEN")),
    ("nif.rs", "CPU H IO NO_NIF_MODULES", FIXED),
    ("nif.rs", "LOADING", Inside("whose library is being loaded: `load_nif/2` of the same module waits, and answers when it is not")),
    ("nif.rs", "EXPORT_CACHE LAST_RESULT THREAD_TYPE", CACHE),
    ("nif/api.rs", "LAST_NOW MONITOR_COUNTER REF_COUNTER UNIQUE", WORD),
    ("nif/api.rs", "ERTS OTP SALT", FIXED),
    ("nif/builtin.rs", "ENTRY FUNCTIONS", FIXED),
    ("nif/exports.rs", "ENIF_EXPORTS", FIXED),
    ("nif/resource.rs", "R REFS", InWorld("nif_types")),
    ("nif/select.rs", "EVENTS", InWorld("selected_descriptors")),
    ("nif/select.rs", "CONTROL", Inside("tests only")),
    ("nif/sync.rs", "NEXT_KEY", WORD),
    ("nif/sync.rs", "TSD", OWN_USE),
    ("nif/sync/native.rs", "N", OWN_USE),
    ("on_load.rs", "HOOKS", InWorld("on_load_hooks")),
    ("os_signals.rs", "PENDING RELAY_FD", WORD),
    ("os_signals.rs", "RELAY", InWorld("os_signals.rs:RELAY_FD")),
    ("os_signals.rs", "SCHEDULER_MASK", FIXED),
    ("pad.rs", "NEXT_STRIPE STRIPE", CACHE),
    ("port.rs", "FD_READERS", WORD),
    ("port.rs", "T", InWorld("open_ports")),
    ("port.rs", "TURN", Inside("tests only")),
    ("port.rs", "HOST_PORTS QUEUED_PORTS", Inside("Wasm only")),
    ("port.rs", "SPAWNER", Inside("the way to the thread that starts programs: a port that opens is an item")),
    ("port/inet_gethost.rs", "RESOLVER h_errno", OWN_USE),
    ("prim.rs", "PACKED_PRIM_TABLE PRIM_TABLE", FIXED),
    ("prim.rs", "PRIM_DESC_CACHE", CACHE),
    ("program.rs", "FUN_REGISTRY ISLANDS PROGRAM", FIXED),
    ("program/literals.rs", "MATERIALIZED", CACHE),
    ("re/mod.rs", "TYPE", FIXED),
    ("record.rs", "DECLS", InWorld("record_declarations")),
    ("scheduler.rs", "NEXT_REF", WORD),
    ("scheduler.rs", "RT", InWorld("processes")),
    ("scheduler.rs", "EXIT_WAITERS", InWorld("exit_waiters")),
    ("scheduler.rs", "EXT_SEND", FIXED),
    ("scheduler.rs", "SCHED_ID", CACHE),
    ("scheduler.rs", "STALE_RECV_TIMERS", Inside("a count of the runtime's own mishaps: erts_debug alone tells")),
    ("scheduler.rs", "USER_EXIT", Inside("wakes the executable's main thread when the last process ends: `processes`")),
    ("scheduler_diag.rs", "WALL_TIME", WORD),
    // The names, tables, persistent terms and timers of the root scope are in `RT`, and `World` reads each.
    ("scope.rs", "CURRENT", CACHE),
    ("scope/border.rs", "LOANS", FIXED),
    ("scope/confined.rs", "CONFINED", FIXED),
    ("stdio.rs", "CURRENT_USER", WORD),
    ("stdio.rs", "STANDARD_ERROR USER", FIXED),
    ("sys/unix/fd.rs", "ONCE", FIXED),
    ("sys/unix/memory.rs", "CARRIERS SLAB_POOL", MEMORY),
    ("system_logger.rs", "TARGET", WORD),
    ("trace.rs", "SEQ_GENERATION SEQ_TRACER TIMESTAMP_SEQUENCE", WORD),
    ("trace.rs", "SESSIONS", InWorld("trace_sessions")),
    ("trace.rs", "ID", OWN_USE),
    ("trace.rs", "LEGACY TYPE", FIXED),
    ("trace/calls.rs", "ACTIVE", WORD),
    ("trace/calls.rs", "PATTERNS", InWorld("trace_patterns")),
    ("trace/procs.rs", "NEW", InWorld("trace_new")),
    ("trace/procs.rs", "TIMESTAMP_SEQUENCE", WORD),
    ("trace/system.rs", "ACTIVE LARGE_HEAP LONG_GC LONG_SCHEDULE MQ_GEN MQ_HIGH MQ_LOW", WORD),
    ("trace/system.rs", "MONITOR", InWorld("system_monitor")),
    ("zlib.rs", "CHUNK_OUTPUT IDLE_DEFLATER IDLE_INFLATER", CACHE),
];

/// The lines of the sources, with their file, but for comments, test modules (also those in a file of their own) and
/// the files only Wasm builds.
pub(crate) fn source_lines() -> Vec<(String, String)> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let (mut dirs, mut found, mut test_files) = (vec![root.clone()], Vec::new(), Vec::new());
    while let Some(dir) = dirs.pop() {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let file = path.strip_prefix(&root).unwrap().to_str().unwrap().to_owned();
            if path.is_dir() {
                dirs.push(path);
                continue;
            }
            if !file.ends_with(".rs") || file.starts_with("rt_calls") || file.contains("wasm") || file.ends_with("tests.rs") {
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap();
            let mut in_tests = false;
            let (mut cfg_test, mut only_test) = (false, false);
            for line in text.lines().filter(|line| !line.trim_start().starts_with("//")) {
                in_tests = in_tests && line != "}" || cfg_test && (line.starts_with("mod ") || line.starts_with("pub(crate) mod ")) && line.ends_with('{');
                if let Some(name) = line.strip_prefix("mod ").and_then(|line| line.strip_suffix(';')).filter(|_| only_test) {
                    let dir = file.trim_end_matches(".rs").trim_end_matches("lib");
                    test_files.push(std::path::Path::new(dir).join(format!("{name}.rs")).to_str().unwrap().to_owned());
                }
                cfg_test = line.starts_with("#[cfg(") && line.contains("test");
                only_test = line.starts_with("#[cfg(test") || line.starts_with("#[cfg(all(test");
                if !in_tests {
                    found.push((file.clone(), line.to_owned()));
                }
            }
        }
    }
    found.retain(|(file, _)| !test_files.contains(file));
    found
}

/// The `static`s of the sources: `(file, name)`, from file scope, functions, `thread_local!` and macros alike.
fn statics_in_the_sources() -> Vec<(String, String)> {
    let mut found = Vec::new();
    for (file, line) in source_lines() {
        if line.contains("TEST_LOCAL_NODE") {
            continue;
        }
        for (at, _) in line.match_indices("static ") {
            let before = line[..at].chars().next_back();
            let name = line[at + 7..].trim_start_matches("mut ").split(':').next().unwrap();
            let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
            // `&'static T` is no declaration, nor is `static` in the middle of a word.
            if before.is_none_or(|c| !word(c) && c != '\'') && line[at..].contains(':') && !name.is_empty() && name.chars().all(word) {
                found.push((file.clone(), name.to_owned()));
            }
        }
    }
    found.sort();
    found.dedup();
    found
}

/// Where the runtime describes a local fun (a `FunEntry`) or writes the cell of one, and who calls that. A descriptor
/// is made in two places, and a certified instance ends in the first for a fun the image has no row for, in the second (the
/// decoder) for one its program has not written out in this run (`certified::gate_local_fun`); each cell gets the descriptor of one of the two,
/// or the one of `heap.rs` that stands in for the second's, which is in the cell's last word. What is left copies cells.
const FUNS: &[(&str, &str, usize)] = &[
    ("exports.rs", "FunEntry {", 1),
    ("program.rs", "FunEntry {", 1),
    ("heap.rs", "FunEntry {", 1),
    ("exports.rs", "gate_local_fun(", 1),
    ("program.rs", "gate_local_fun(", 1),
    ("exports.rs", " fun_entry(", 1),
    ("nif/heap.rs", "resolve_fun_entry(", 1),
    // (split, as `scripts/check-beamrt-ssot.sh` reads this file for a header written by hand)
    ("heap.rs", concat!("header(", "abi", "::HDR_FUN"), 1),
    ("heap.rs", " alloc_fun(", 3),
    ("exports.rs", "make_fun_from_x(", 1),
    ("nif/heap.rs", "heap::make_fun(", 1),
    ("nif/heap.rs", "heap::make_unknown_fun(", 1),
    // `beamrt_make_fun_thunk`'s fast path, x86-64 and AArch64: the descriptor is `PUB_FUN_CACHE`'s, which `fun_entry` fills
    ("asm_ctx.rs", "{hdr_fun}", 2),
];

/// META-LOAD, `ValidEntryValue.localFun`: another place that builds a local fun has to be listed, and so be judged.
#[test]
fn local_funs_are_built_only_where_listed() {
    let mut found = std::collections::BTreeMap::new();
    for (file, line) in source_lines() {
        if file == "certified.rs" || ["fn ", "struct ", "impl ", "-> &"].iter().any(|def| line.contains(def)) {
            continue;
        }
        for way in FUNS.iter().map(|&(_, way, _)| way).collect::<std::collections::BTreeSet<_>>() {
            let n = line.matches(way).count();
            if n > 0 {
                *found.entry((file.clone(), way)).or_insert(0) += n;
            }
        }
    }
    let listed = FUNS.iter().map(|&(file, way, n)| ((file.to_owned(), way), n)).collect();
    assert_eq!(found, listed);
}

/// Where the runtime ends the whole instance by itself, how often a file does it so, and when: META-RT's list of what
/// `abi.failStopAt` marks. A panic is one more way (`fatal::panicked`, the hook of every program).
const ENDS: &[(&str, &str, usize, &str)] = &[
    ("fatal.rs", "libc::_exit(", 6, "no memory, no unmapping, a stack mapped too low, a worker thread the OS would not spawn; a call, or a local fun, a certified image does not admit; its line waits over a second"),
    ("fatal.rs", "std::process::abort(", 3, "a collection that left too little room; a panic; its line waits over a second"),
    ("bif.rs", "std::process::exit(", 2, "erlang:halt/2"),
    ("bif.rs", "std::process::abort(", 1, "erlang:halt/2 with abort"),
    ("scheduler.rs", "std::process::abort(", 2, "a stack that overflowed its reservation; a panic in a Rust host without the hook"),
    ("asm_ctx.rs", "\"ud2\"", 4, "behind a call or jump that does not come back (x86-64)"),
    ("asm_ctx.rs", "\"brk #", 4, "the same on AArch64"),
];

/// Functions of beamrt with such a name that end no instance.
const NO_ENDS: [&str; 3] = ["Exc::exit(", "crate::dist::control::exit(", "$crate::nif::builtin::raise("];

/// Another place that ends the instance has to be listed, and so be one META-RT names. A function counts by its name,
/// whatever path it is called by; methods and definitions do not. Not seen: such a function passed as a value, or
/// imported under another name.
#[test]
fn the_instance_ends_only_where_listed() {
    const CALLS: &str = "exit _exit _Exit quick_exit abort raise kill killpg pthread_kill tgkill tkill sigqueue \
        execl execle execlp execv execve execvp execvpe execveat fexecve posix_spawn";
    const TEXTS: [&str; 11] =
        ["intrinsics::abort", "SYS_exit", "SYS_kill", "SYS_tgkill", "SYS_execve", ".exec(", "\"ud2\"", "\"brk #", "\"int3", "\"hlt", "\"udf"];
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut found = std::collections::BTreeMap::new();
    for (file, line) in source_lines() {
        let mut add = |way: &str| *found.entry((file.clone(), way.to_owned())).or_insert(0) += 1;
        for (at, _) in line.match_indices('(') {
            let start = line[..at].rfind(|c| !word(c) && c != ':' && c != '$').map_or(0, |i| i + 1);
            let (before, path) = (&line[..start], &line[start..=at]);
            let name = path[..path.len() - 1].rsplit(':').next().unwrap();
            if CALLS.split_whitespace().any(|call| call == name)
                && !before.ends_with('.')
                && !before.ends_with("fn ")
                && !NO_ENDS.contains(&path)
            {
                add(path);
            }
        }
        for text in TEXTS {
            (0..line.matches(text).count()).for_each(|_| add(text));
        }
    }
    let listed = ENDS.iter().map(|&(file, way, n, _)| ((file.to_owned(), way.to_owned()), n)).collect();
    assert_eq!(found, listed);
}

/// A `static` added to beamrt has to say whether others can see it, and one that they can see is read.
#[test]
fn every_static_is_classified() {
    let mut listed = Vec::new();
    for (file, names, class) in STATICS {
        for name in names.split_whitespace() {
            listed.push((file.to_string(), name.to_owned()));
            let item = match class {
                InWorld("") => format!("{file}:{name}"),
                InWorld(item) => item.to_string(),
                Inside(why) => {
                    assert!(!why.is_empty());
                    continue;
                }
            };
            let read = WORDS.iter().any(|(word, _)| *word == item)
                || TABLES.iter().any(|(table, _)| *table == item)
                || scheduler::world(0).iter().any(|(table, _)| *table == item);
            assert!(read, "{file} {name}: the world has no {item}");
        }
    }
    listed.sort();
    let found = statics_in_the_sources();
    let missing: Vec<_> = found.iter().filter(|s| !listed.contains(s)).collect();
    let stale: Vec<_> = listed.iter().filter(|s| !found.contains(s)).collect();
    assert!(missing.is_empty() && stale.is_empty(), "not classified: {missing:?}\nno longer there: {stale:?}");
}

/// Which of two lambdas is used first changes nothing anybody can ask of them.
#[test]
fn lambdas_are_the_same_whichever_is_first() {
    in_a_process_alone("rt_calls::tests::lambdas_are_the_same_whichever_is_first", |p| {
        let mut seen = Vec::new();
        // Other addresses for the second order: an identity once recorded stays.
        for (base, order) in [(0x1000, [0, 1]), (0x9000, [1, 0])] {
            let mut funs = [Eterm::NIL; 2];
            for i in order {
                funs[i] = closure(p, base + 0x100 * i as u64, 2, 1);
            }
            let told = funs.map(|fun| {
                // SAFETY: a local fun's first word is its entry.
                let entry = unsafe { &*(fun.word(0) as *const crate::term::FunEntry) };
                (entry.module, entry.name, entry.arity, entry.num_free, entry.index, entry.uniq)
            });
            seen.push((told, crate::term::eq_exact(funs[0], funs[1]), funs[0] == funs[0]));
        }
        assert_eq!(seen[0], seen[1]);
    });
}

/// What turns tracing and system monitors on is not admitted, so no certified program has them on.
#[test]
fn nothing_admitted_turns_tracing_on() {
    use beamc_core::mach_verify::linear::table::ADMITTED;
    let on = ["system_monitor", "system_profile", "system_flag", "seq_trace"];
    assert!(!ADMITTED.is_empty());
    for row in ADMITTED {
        let tracing = row.function.starts_with("trace") || on.contains(&row.function) || ["trace", "seq_trace", "dbg"].contains(&row.module);
        assert!(!tracing, "{}:{}", row.module, row.function);
    }
}

/// `RowSem.send`: the event is the send, the message is with the receiver, and nothing else has happened. A
/// name nobody has is `badarg`.
#[test]
fn send_sends_and_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::send_sends_and_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        let send = beamrt_send_thunk as *const ();
        let message = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
        let sent = |dest| Event::Sent(show(dest), "{ok,1}".into());
        assert_eq!(quiet(p, "Send", send, [other.0, message.0, 0], &[sent(other)], &["processes"]), message.0);
        let dead = Eterm::from_pid(u64::MAX >> 10);
        assert_eq!(quiet(p, "Send", send, [dead.0, message.0, 0], &[sent(dead)], &[]), message.0);
        // To a name the event is to the name.
        let name = crate::atom!("rt_calls_name");
        assert!(scheduler::register_name(name, other));
        assert_eq!(quiet(p, "Send", send, [name.0, message.0, 0], &[sent(name)], &["processes"]), message.0);
        // With this node beside it, too; there a name nobody has is no error.
        let node = crate::term::local_node();
        for (name, changed) in [(name, &["processes"][..]), (crate::atom!("a_name_nobody_has"), &[])] {
            let there = heap::make_tuple(p, &[name, node]);
            assert_eq!(quiet(p, "Send", send, [there.0, message.0, 0], &[sent(there)], changed), message.0);
        }
        // To an alias the event is to the alias.
        // SAFETY: the only scheduler runs this process.
        unsafe { scheduler::lookup(other.pid_id()).unwrap().proc_mut() }.aliases.push((1, false));
        let alias = heap::make_ref(p, 1, other.pid_id());
        assert_eq!(quiet(p, "Send", send, [alias.0, message.0, 0], &[sent(alias)], &["processes"]), message.0);
        // What is sent to oneself waits in one's own queue, and so does what a port has to say of a message
        // it does not take.
        let port = Eterm::from_port(p.ports[0]);
        for dest in [p.pid(), port] {
            let (answer, seen) = observe_naming(p, |p| call(p, send, [dest.0, message.0, 0]));
            assert_eq!((answer, seen.events), (message.0, vec![sent(dest)]));
            assert_eq!(seen.changed, ["signals"], "{}", show(dest));
        }
        assert_eq!(quiet(p, "Send", send, [Eterm::OK.0, message.0, 0], &[], &[]), abi::TERM_THE_NON_VALUE);
        // The trace is raw: where the call was made, in `call_thunk`, and no frame of compiled code above.
        assert_eq!(Eterm(p.ctx.exc_trace), Eterm::NIL);
        let [at] = p.raw_trace[..] else { panic!("{:x?}", p.raw_trace) };
        assert!((1..400).contains(&at.wrapping_sub(call_thunk as *const () as usize)), "{at:#x}");
        assert_eq!(raised(p), (abi::EXC_ERROR, "badarg".into()));
        let received = scheduler::lookup(other.pid_id()).unwrap();
        clear_signals(p);
        while !scheduler::waits(other) {
            yield_slice(p);
        }
        // SAFETY: the only scheduler runs this process.
        assert_eq!(unsafe { received.proc_mut() }.mbox.terms().map(show).collect::<Vec<_>>(), ["{ok,1}"; 4]);
    });
}

/// The first argument of `beamrt_call_bif_direct` for `module:name/arity`, if compiled code may call it so.
fn direct_key(module: &str, name: &str, arity: usize) -> Option<u64> {
    use beamc_core::abi_names::direct_bif::{split_key, MFAS};
    let bits = (0..32).find(|bit| split_key(1 << bit).1 == 1).unwrap();
    let id = MFAS.iter().position(|&(m, f, a)| (m, f, usize::from(a)) == (module, name, arity))?;
    Some((id as u64) << bits | u64::from(crate::atom::atom(module).atom_id()))
}

/// `bifDirect.6` and `resolveMfa.3.then`: the thunks put a builtin's answer into the return register, or
/// `x0` with `beamc_xret` returned, and its exception into `ctx`; the event is the builtin's.
#[test]
fn builtins_answer_through_the_thunks() {
    in_a_process_alone("rt_calls::tests::builtins_answer_through_the_thunks", |p| {
        crate::certified::enable();
        bif::link_all_bif_families();
        let other = furnish(p);
        signals_waiting(p, other);
        let (error, exit) = (abi::EXC_ERROR, abi::EXC_EXIT);
        let improper = heap::make_cons(p, Eterm::small(97), Eterm::OK);
        let opts = crate::ets::TableOpts { named_table: true, ..Default::default() };
        let table = crate::atom!("thunk_table");
        crate::ets::new_table(table.0, opts, p.pid().0).unwrap();
        let object = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
        let map = crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))]);
        let same = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
        let args = heap::make_list(p, &[object]);
        let info = heap::make_tuple(p, &[crate::atom!("error_info"), map]);
        let options = heap::make_list(p, &[info]);
        // The answer (`_`: a number), or what it raises.
        type Case<'a> = (&'a str, &'a str, Vec<Eterm>, Result<&'a str, (u64, &'a str)>);
        p.dict.put(Eterm::OK, Eterm::small(4));
        let far = crate::term::make_ext_pid(p, crate::atom!("far@host"), 1, 0, 1);
        let two = heap::make_list(p, &[Eterm::small(1), object]);
        let (bytes, byte_list) = (heap::make_binary(p, &[1, 2]), heap::make_list(p, &[1, 2].map(Eterm::small)));
        // (An object that is taken out of the table, the table's others.)
        crate::ets::whereis(table.0).unwrap().insert(p.pid().0, &[Eterm::small(5), Eterm::small(6)].map(|key| heap::make_tuple(p, &[key]).0)).unwrap();
        let (ordered, sixth) = (crate::atom!("thunk_ordered"), heap::make_tuple(p, &[Eterm::small(6)]));
        let opts = crate::ets::TableOpts { named_table: true, ty: crate::ets::TableType::OrderedSet, ..Default::default() };
        crate::ets::new_table(ordered.0, opts, p.pid().0).unwrap();
        crate::ets::whereis(ordered.0).unwrap().insert(p.pid().0, &[object.0, sixth.0]).unwrap();
        let ctr_row = heap::make_tuple(p, &[Eterm::small(99), Eterm::small(0)]);
        crate::ets::whereis(table.0).unwrap().insert(p.pid().0, &[ctr_row.0]).unwrap();
        let at = crate::bif_ext::atomics_new(p, &[Eterm::small(2), Eterm::NIL]).unwrap();
        let ct = crate::bif_ext::counters_new(p, &[Eterm::small(2), Eterm::NIL]).unwrap();
        let ms_body = heap::make_list(p, &[Eterm::TRUE]);
        let ms_rule = heap::make_tuple(p, &[crate::atom!("_"), Eterm::NIL, ms_body]);
        let ms = heap::make_list(p, &[ms_rule]);
        let hay = heap::make_binary(p, b"a,b,a");
        let pat = heap::make_binary(p, b",");
        let tup = heap::make_tuple(p, &[Eterm::small(1)]);
        let (float, digits, decimal) = (heap::make_float(p, 1.5), heap::make_charlist(p, "ok"), heap::make_binary(p, b"-12"));
        let cases: [Case; 463] = [
            ("erlang", "get_module_info", vec![Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "get_module_info", vec![Eterm::small(1), Eterm::OK], Err((error, "badarg"))),
            ("erlang", "halt", vec![Eterm::OK, Eterm::NIL], Err((error, "badarg"))),
            ("erlang", "load_nif", vec![improper, Eterm::NIL], Err((error, "badarg"))),
            ("erlang", "nif_error", vec![Eterm::small(5)], Err((error, "5"))),
            ("erlang", "exit", vec![Eterm::small(6)], Err((exit, "6"))),
            ("erlang", "monotonic_time", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "monotonic_time", vec![crate::atom!("second")], Ok("_")),
            ("erlang", "display", vec![Eterm::small(7)], Ok("true")),
            ("erlang", "alias", vec![Eterm::OK], Err((error, "badarg"))),
            ("ets", "whereis", vec![Eterm::OK], Ok("undefined")),
            ("ets", "safe_fixtable", vec![table, Eterm::TRUE], Ok("true")),
            ("os", "system_time", vec![crate::atom!("second")], Ok("_")),
            ("maps", "remove", vec![Eterm::OK, map], Ok("#{}")),
            ("ets", "insert", vec![table, object], Ok("true")),
            ("ets", "member", vec![table, Eterm::OK], Ok("true")),
            ("persistent_term", "put", vec![Eterm::OK, Eterm::OK], Ok("ok")),
            ("ets", "lookup", vec![table, Eterm::OK], Ok("[{ok,1}]")),
            ("ets", "lookup_element", vec![table, Eterm::OK, Eterm::small(2)], Ok("1")),
            ("persistent_term", "get", vec![Eterm::OK], Ok("ok")),
            ("persistent_term", "get", vec![Eterm::small(8), Eterm::TRUE], Ok("true")),
            ("erlang", "whereis", vec![Eterm::OK], Ok("undefined")),
            ("erlang", "whereis", vec![Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "get", vec![Eterm::OK], Ok("4")),
            ("erlang", "get", vec![Eterm::TRUE], Ok("undefined")),
            ("erlang", "node", vec![], Ok("'nonode@nohost'")),
            ("erlang", "nodes", vec![], Ok("[]")),
            ("erlang", "node", vec![other], Ok("'nonode@nohost'")),
            ("erlang", "node", vec![far], Ok("'far@host'")),
            ("erlang", "node", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "band", vec![Eterm::small(6), Eterm::small(3)], Ok("2")),
            ("erlang", "bor", vec![Eterm::small(6), Eterm::small(3)], Ok("7")),
            ("erlang", "bxor", vec![Eterm::small(6), Eterm::small(3)], Ok("5")),
            ("erlang", "bxor", vec![Eterm::small(6), Eterm::OK], Err((error, "badarith"))),
            ("erlang", "error", vec![Eterm::small(8)], Err((error, "8"))),
            ("erlang", "error", vec![Eterm::small(8), args], Err((error, "8"))),
            ("erlang", "error", vec![Eterm::small(8), args, options], Err((error, "8"))),
            ("erlang", "throw", vec![Eterm::small(9)], Err((abi::EXC_THROW, "9"))),
            ("erlang", "atom_to_list", vec![Eterm::OK], Ok("\"ok\"")),
            ("erlang", "atom_to_list", vec![Eterm::small(1)], Err((error, "badarg"))),
            // (Two terms on the heap: equal words and immediates are decided before the builtin runs.)
            ("erlang", "=:=", vec![object, same], Ok("true")),
            ("erlang", "=/=", vec![object, same], Ok("false")),
            // (Too short to yield: `YIELDING` has the long ones.)
            ("erlang", "++", vec![two, Eterm::OK], Ok("[1,{ok,1}|ok]")),
            ("erlang", "++", vec![improper, Eterm::NIL], Err((error, "badarg"))),
            ("lists", "member", vec![same, two], Ok("true")),
            ("lists", "member", vec![same, improper], Err((error, "badarg"))),
            ("lists", "reverse", vec![two, Eterm::OK], Ok("[{ok,1},1|ok]")),
            ("lists", "reverse", vec![improper, Eterm::NIL], Err((error, "badarg"))),
            ("lists", "keyfind", vec![Eterm::small(1), Eterm::small(2), two], Ok("{ok,1}")),
            ("lists", "keyfind", vec![Eterm::small(1), Eterm::small(0), two], Err((error, "badarg"))),
            ("erlang", "length", vec![two], Ok("2")),
            ("erlang", "length", vec![improper], Err((error, "badarg"))),
            ("erlang", "integer_to_list", vec![Eterm::small(-12)], Ok("\"-12\"")),
            ("erlang", "integer_to_list", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "--", vec![two, two], Ok("[]")),
            ("erlang", "--", vec![improper, Eterm::NIL], Err((error, "badarg"))),
            ("erlang", "bsl", vec![Eterm::small(-3), Eterm::small(5)], Ok("-96")),
            ("erlang", "bsl", vec![Eterm::OK, Eterm::small(1)], Err((error, "badarith"))),
            ("erlang", "bsr", vec![Eterm::small(-3), Eterm::small(1)], Ok("-2")),
            ("erlang", "bsr", vec![Eterm::small(1), Eterm::OK], Err((error, "badarith"))),
            ("erlang", "div", vec![Eterm::small(-7), Eterm::small(2)], Ok("-3")),
            ("erlang", "div", vec![Eterm::small(7), Eterm::small(0)], Err((error, "badarith"))),
            ("maps", "merge", vec![map, map], Ok("#{ok=>1}")),
            ("maps", "merge", vec![map, Eterm::OK], Err((error, "{badmap,ok}"))),
            ("lists", "keymember", vec![Eterm::small(1), Eterm::small(2), two], Ok("true")),
            ("lists", "keymember", vec![Eterm::small(1), Eterm::small(0), two], Err((error, "badarg"))),
            ("erlang", "binary_to_list", vec![bytes], Ok("[1,2]")),
            ("erlang", "binary_to_list", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "list_to_binary", vec![byte_list], Ok("<<1,2>>")),
            ("erlang", "list_to_binary", vec![two], Err((error, "badarg"))),
            ("erlang", "hd", vec![heap::make_list(p, &[Eterm::small(6)])], Ok("6")),
            ("erlang", "hd", vec![Eterm::NIL], Err((error, "badarg"))),
            ("erlang", "self", vec![], Ok("the caller")),
            ("erlang", "list_to_atom", vec![digits], Ok("ok")),
            ("erlang", "list_to_atom", vec![two], Err((error, "badarg"))),
            ("erlang", "is_atom", vec![Eterm::OK], Ok("true")),
            ("erlang", "is_atom", vec![two], Ok("false")),
            ("erlang", "byte_size", vec![bytes], Ok("2")),
            ("erlang", "byte_size", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "-", vec![Eterm::small(7)], Ok("-7")),
            ("erlang", "-", vec![Eterm::OK], Err((error, "badarith"))),
            ("erlang", "-", vec![Eterm::small(7), Eterm::small(9)], Ok("-2")),
            ("erlang", "-", vec![Eterm::small(7), Eterm::OK], Err((error, "badarith"))),
            ("erlang", "float_to_list", vec![float], Ok("\"1.50000000000000000000e+00\"")),
            ("erlang", "float_to_list", vec![Eterm::small(1)], Err((error, "badarg"))),
            ("erts_internal", "binary_to_integer", vec![decimal, Eterm::small(10)], Ok("-12")),
            ("erts_internal", "binary_to_integer", vec![bytes, Eterm::small(10)], Ok("badarg")),
            ("ets", "first", vec![ordered], Ok("6")),
            ("ets", "first", vec![Eterm::OK], Err((error, "badarg"))),
            ("ets", "next", vec![ordered, Eterm::small(6)], Ok("ok")),
            ("ets", "next", vec![table, Eterm::FALSE], Err((error, "badarg"))),
            ("ets", "delete", vec![table, Eterm::small(5)], Ok("true")),
            ("ets", "delete", vec![Eterm::OK, Eterm::small(5)], Err((error, "badarg"))),
            ("ets", "delete_object", vec![table, sixth], Ok("true")),
            ("ets", "delete_object", vec![table, Eterm::OK], Err((error, "badarg"))),
            ("ets", "new", vec![table, Eterm::NIL], Ok("a reference")),
            ("ets", "new", vec![table, Eterm::OK], Err((error, "badarg"))),
            ("erlang", "make_ref", vec![], Ok("a reference")),
            ("erlang", "rem", vec![Eterm::small(-7), Eterm::small(2)], Ok("-1")),
            ("erlang", "rem", vec![Eterm::small(7), Eterm::small(0)], Err((error, "badarith"))),
            ("erlang", "iolist_to_binary", vec![byte_list], Ok("<<1,2>>")),
            ("erlang", "iolist_to_binary", vec![two], Err((error, "badarg"))),
            ("erlang", "integer_to_list", vec![Eterm::small(255), Eterm::small(16)], Ok("\"FF\"")),
            ("erlang", "integer_to_list", vec![Eterm::small(255), Eterm::small(1)], Err((error, "badarg"))),
            ("maps", "keys", vec![map], Ok("[ok]")),
            ("maps", "keys", vec![Eterm::OK], Err((error, "{badmap,ok}"))),
            ("maps", "from_list", vec![args], Ok("#{ok=>1}")),
            ("maps", "from_list", vec![two], Err((error, "badarg"))),
            ("lists", "keysearch", vec![Eterm::small(1), Eterm::small(2), two], Ok("{value,{ok,1}}")),
            ("lists", "keysearch", vec![Eterm::small(1), Eterm::small(0), two], Err((error, "badarg"))),
            ("erlang", "element", vec![Eterm::small(1), object], Ok("ok")),
            ("erlang", "element", vec![Eterm::small(0), object], Err((error, "badarg"))),
            ("erlang", "map_get", vec![Eterm::OK, map], Ok("1")),
            ("erlang", "map_get", vec![Eterm::OK, Eterm::NIL], Err((error, "{badmap,[]}"))),
            ("erlang", ">=", vec![Eterm::small(2), Eterm::small(2)], Ok("true")),
            ("erlang", ">=", vec![Eterm::small(1), Eterm::small(2)], Ok("false")),
            ("maps", "find", vec![Eterm::OK, map], Ok("{ok,1}")),
            ("maps", "find", vec![Eterm::OK, Eterm::NIL], Err((error, "{badmap,[]}"))),
            ("erlang", "is_map_key", vec![Eterm::OK, map], Ok("true")),
            ("erlang", "is_map_key", vec![Eterm::OK, Eterm::NIL], Err((error, "{badmap,[]}"))),
            ("erlang", "map_size", vec![map], Ok("1")),
            ("erlang", "map_size", vec![Eterm::OK], Err((error, "{badmap,ok}"))),
            ("maps", "put", vec![Eterm::OK, Eterm::small(2), map], Ok("#{ok=>2}")),
            ("maps", "put", vec![Eterm::OK, Eterm::small(2), Eterm::NIL], Err((error, "{badmap,[]}"))),
            ("erlang", "tuple_size", vec![object], Ok("2")),
            ("erlang", "tuple_size", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "max", vec![Eterm::small(2), Eterm::small(3)], Ok("3")),
            ("erlang", "min", vec![Eterm::small(2), Eterm::small(3)], Ok("2")),
            ("maps", "take", vec![Eterm::OK, map], Ok("{1,#{}}")),
            ("maps", "take", vec![Eterm::OK, Eterm::NIL], Err((error, "{badmap,[]}"))),
            ("erlang", "+", vec![Eterm::small(2), Eterm::small(3)], Ok("5")),
            ("erlang", "+", vec![Eterm::OK, Eterm::small(1)], Err((error, "badarith"))),
            ("erlang", "*", vec![Eterm::small(2), Eterm::small(3)], Ok("6")),
            ("erlang", "*", vec![Eterm::OK, Eterm::small(2)], Err((error, "badarith"))),
            ("erlang", "not", vec![Eterm::TRUE], Ok("false")),
            ("erlang", "not", vec![Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "split_binary", vec![heap::make_binary(p, b"abcd"), Eterm::small(2)], Ok("{<<\"ab\">>,<<\"cd\">>}")),
            ("erlang", "split_binary", vec![Eterm::OK, Eterm::small(0)], Err((error, "badarg"))),
            ("ets", "take", vec![ordered, Eterm::small(99)], Ok("[]")),
            ("ets", "take", vec![crate::atom::atom("not_a_table"), Eterm::OK], Err((error, "badarg"))),
            ("erlang", "abs", vec![Eterm::small(-3)], Ok("3")),
            ("erlang", "abs", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "monotonic_time", vec![], Ok("_")),
            ("ets", "info", vec![crate::atom::atom("not_a_table"), crate::atom::atom("size")], Ok("undefined")),
            ("erlang", "tl", vec![heap::make_list(p, &[Eterm::small(1), Eterm::small(2)])], Ok("[2]")),
            ("erlang", "tl", vec![Eterm::NIL], Err((error, "badarg"))),
            ("erlang", "bit_size", vec![heap::make_binary(p, b"ab")], Ok("16")),
            ("erlang", "bit_size", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "setelement", vec![Eterm::small(2), heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)]), Eterm::small(9)], Ok("{1,9}")),
            ("erlang", "setelement", vec![Eterm::small(0), Eterm::OK, Eterm::OK], Err((error, "badarg"))),
            ("maps", "is_key", vec![Eterm::OK, Eterm::NIL], Err((error, "{badmap,[]}"))),
            ("maps", "update", vec![Eterm::OK, Eterm::small(1), Eterm::NIL], Err((error, "{badmap,[]}"))),
            ("erlang", "bnot", vec![Eterm::small(5)], Ok("-6")),
            ("erlang", "bnot", vec![Eterm::OK], Err((error, "badarith"))),
            ("erlang", "and", vec![Eterm::TRUE, Eterm::FALSE], Ok("false")),
            ("erlang", "and", vec![Eterm::small(1), Eterm::TRUE], Err((error, "badarg"))),
            ("erlang", "or", vec![Eterm::FALSE, Eterm::TRUE], Ok("true")),
            ("erlang", "or", vec![Eterm::small(1), Eterm::FALSE], Err((error, "badarg"))),
            ("erlang", "xor", vec![Eterm::TRUE, Eterm::FALSE], Ok("true")),
            ("erlang", "xor", vec![Eterm::small(1), Eterm::FALSE], Err((error, "badarg"))),
            ("erlang", "float", vec![Eterm::small(3)], Ok("3.000000e+00")),
            ("erlang", "float", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "trunc", vec![heap::make_float(p, 3.7)], Ok("3")),
            ("erlang", "trunc", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "round", vec![heap::make_float(p, 3.7)], Ok("4")),
            ("erlang", "round", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "ceil", vec![heap::make_float(p, 3.2)], Ok("4")),
            ("erlang", "ceil", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "floor", vec![heap::make_float(p, 3.7)], Ok("3")),
            ("erlang", "floor", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "size", vec![heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])], Ok("2")),
            ("erlang", "size", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "==", vec![Eterm::small(1), heap::make_float(p, 1.0)], Ok("true")),
            ("erlang", "/=", vec![Eterm::small(1), Eterm::small(2)], Ok("true")),
            ("erlang", "<", vec![Eterm::small(1), Eterm::small(2)], Ok("true")),
            ("erlang", "=<", vec![Eterm::small(2), Eterm::small(1)], Ok("false")),
            ("erlang", ">", vec![Eterm::small(2), Eterm::small(1)], Ok("true")),
            ("erlang", "is_binary", vec![bytes], Ok("true")),
            ("erlang", "is_bitstring", vec![bytes], Ok("true")),
            ("erlang", "is_boolean", vec![Eterm::TRUE], Ok("true")),
            ("erlang", "is_float", vec![float], Ok("true")),
            ("erlang", "is_function", vec![Eterm::OK], Ok("false")),
            ("erlang", "is_integer", vec![Eterm::small(42)], Ok("true")),
            ("erlang", "is_list", vec![Eterm::NIL], Ok("true")),
            ("erlang", "is_map", vec![map], Ok("true")),
            ("erlang", "is_number", vec![float], Ok("true")),
            ("erlang", "is_pid", vec![p.pid()], Ok("true")),
            ("erlang", "is_port", vec![Eterm::OK], Ok("false")),
            ("erlang", "is_reference", vec![heap::make_ref(p, 1, p.id)], Ok("true")),
            ("erlang", "is_tuple", vec![object], Ok("true")),
            ("erlang", "is_function", vec![Eterm::OK, Eterm::small(1)], Ok("false")),
            ("erlang", "is_function", vec![Eterm::OK, Eterm::small(-1)], Err((error, "badarg"))),
            ("erlang", "is_record", vec![object, Eterm::OK], Ok("true")),
            ("erlang", "is_record", vec![object, Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "is_record", vec![heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]), Eterm::OK, Eterm::small(2)], Ok("true")),
            ("erlang", "is_record", vec![object, Eterm::small(1), Eterm::small(2)], Err((error, "badarg"))),
            ("erlang", "is_integer", vec![Eterm::small(5), Eterm::small(1), Eterm::small(10)], Ok("true")),
            ("erlang", "is_integer", vec![Eterm::small(5), Eterm::OK, Eterm::small(10)], Err((error, "badarg"))),
            ("erlang", "+", vec![Eterm::small(7)], Ok("7")),
            ("erlang", "+", vec![Eterm::OK], Err((error, "badarith"))),
            ("erlang", "/", vec![Eterm::small(6), Eterm::small(2)], Ok("3.000000e+00")),
            ("erlang", "/", vec![Eterm::small(1), Eterm::small(0)], Err((error, "badarith"))),
            ("erlang", "binary_part", vec![heap::make_binary(p, b"abcd"), Eterm::small(1), Eterm::small(2)], Ok("<<\"bc\">>")),
            ("erlang", "binary_part", vec![bytes, Eterm::small(99), Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "insert_element", vec![Eterm::small(1), heap::make_tuple(p, &[Eterm::small(2)]), Eterm::small(1)], Ok("{1,2}")),
            ("erlang", "insert_element", vec![Eterm::small(0), object, Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "delete_element", vec![Eterm::small(1), heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])], Ok("{2}")),
            ("erlang", "delete_element", vec![Eterm::small(0), object], Err((error, "badarg"))),
            ("maps", "get", vec![Eterm::OK, map], Ok("1")),
            ("maps", "get", vec![Eterm::small(99), map], Err((error, "{badkey,99}"))),
            ("binary", "first", vec![bytes], Ok("1")),
            ("binary", "first", vec![heap::make_binary(p, b"")], Err((error, "badarg"))),
            ("binary", "last", vec![bytes], Ok("2")),
            ("binary", "last", vec![heap::make_binary(p, b"")], Err((error, "badarg"))),
            ("binary", "at", vec![bytes, Eterm::small(1)], Ok("2")),
            ("binary", "at", vec![bytes, Eterm::small(99)], Err((error, "badarg"))),
            ("binary", "part", vec![heap::make_binary(p, b"abcd"), heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])], Ok("<<\"bc\">>")),
            ("binary", "part", vec![bytes, heap::make_tuple(p, &[Eterm::small(99), Eterm::small(1)])], Err((error, "badarg"))),
            ("binary", "part", vec![heap::make_binary(p, b"abcd"), Eterm::small(1), Eterm::small(2)], Ok("<<\"bc\">>")),
            ("binary", "part", vec![bytes, Eterm::small(99), Eterm::small(1)], Err((error, "badarg"))),
            ("erts_internal", "cmp_term", vec![Eterm::small(1), Eterm::small(2)], Ok("-1")),
            ("math", "sqrt", vec![Eterm::small(4)], Ok("2.000000e+00")),
            ("math", "sqrt", vec![Eterm::small(-1)], Err((error, "badarith"))),
            ("math", "floor", vec![heap::make_float(p, 3.7)], Ok("3.000000e+00")),
            ("math", "floor", vec![Eterm::OK], Err((error, "badarg"))),
            ("math", "ceil", vec![heap::make_float(p, 3.2)], Ok("4.000000e+00")),
            ("math", "ceil", vec![Eterm::OK], Err((error, "badarg"))),
            ("math", "log", vec![Eterm::small(1)], Ok("0.000000e+00")),
            ("math", "log", vec![Eterm::small(0)], Err((error, "badarith"))),
            ("math", "log2", vec![Eterm::small(4)], Ok("2.000000e+00")),
            ("math", "log2", vec![Eterm::small(0)], Err((error, "badarith"))),
            ("math", "log10", vec![Eterm::small(100)], Ok("2.000000e+00")),
            ("math", "log10", vec![Eterm::small(0)], Err((error, "badarith"))),
            ("math", "exp", vec![Eterm::small(0)], Ok("1.000000e+00")),
            ("math", "exp", vec![Eterm::OK], Err((error, "badarg"))),
            ("math", "pow", vec![Eterm::small(2), Eterm::small(3)], Ok("8.000000e+00")),
            ("math", "pow", vec![Eterm::OK, Eterm::small(2)], Err((error, "badarg"))),
            ("erlang", "binary_part", vec![heap::make_binary(p, b"abcd"), heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])], Ok("<<\"bc\">>")),
            ("erlang", "binary_part", vec![bytes, heap::make_tuple(p, &[Eterm::small(99), Eterm::small(1)])], Err((error, "badarg"))),
            ("erlang", "float_to_binary", vec![float], Ok("<<\"1.50000000000000000000e+00\">>")),
            ("erlang", "float_to_binary", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "float_to_binary", vec![float, { let d = heap::make_tuple(p, &[crate::atom!("decimals"), Eterm::small(1)]); heap::make_list(p, &[d]) }], Ok("<<\"1.5\">>")),
            ("erlang", "float_to_binary", vec![Eterm::OK, Eterm::NIL], Err((error, "badarg"))),
            ("erlang", "float_to_list", vec![float, { let d = heap::make_tuple(p, &[crate::atom!("decimals"), Eterm::small(1)]); heap::make_list(p, &[d]) }], Ok("\"1.5\"")),
            ("erlang", "float_to_list", vec![Eterm::OK, Eterm::NIL], Err((error, "badarg"))),
            ("erlang", "binary_to_float", vec![heap::make_binary(p, b"1.5")], Ok("1.500000e+00")),
            ("erlang", "binary_to_float", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "list_to_float", vec![heap::make_charlist(p, "1.5")], Ok("1.500000e+00")),
            ("erlang", "list_to_float", vec![Eterm::OK], Err((error, "badarg"))),
            ("erts_internal", "time_unit", vec![], Ok("1000000000")),
            ("erts_internal", "perf_counter_unit", vec![], Ok("1000000000")),
            ("erlang", "integer_to_binary", vec![Eterm::small(42)], Ok("<<\"42\">>")),
            ("erlang", "integer_to_binary", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "integer_to_binary", vec![Eterm::small(255), Eterm::small(16)], Ok("<<\"FF\">>")),
            ("erlang", "integer_to_binary", vec![Eterm::small(255), Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "atom_to_binary", vec![Eterm::OK, crate::atom!("utf8")], Ok("<<\"ok\">>")),
            ("erlang", "atom_to_binary", vec![Eterm::small(1), crate::atom!("utf8")], Err((error, "badarg"))),
            ("binary", "encode_unsigned", vec![Eterm::small(258)], Ok("<<1,2>>")),
            ("binary", "encode_unsigned", vec![Eterm::small(-1)], Err((error, "badarg"))),
            ("binary", "encode_unsigned", vec![Eterm::small(258), crate::atom!("little")], Ok("<<2,1>>")),
            ("binary", "encode_unsigned", vec![Eterm::small(258), Eterm::OK], Err((error, "badarg"))),
            ("binary", "decode_unsigned", vec![heap::make_binary(p, &[1, 2])], Ok("258")),
            ("binary", "decode_unsigned", vec![Eterm::OK], Err((error, "badarg"))),
            ("binary", "decode_unsigned", vec![heap::make_binary(p, &[2, 1]), crate::atom!("little")], Ok("258")),
            ("binary", "decode_unsigned", vec![Eterm::OK, crate::atom!("little")], Err((error, "badarg"))),
            ("binary", "referenced_byte_size", vec![heap::make_binary(p, b"abcd")], Ok("4")),
            ("binary", "referenced_byte_size", vec![Eterm::OK], Err((error, "badarg"))),
            ("unicode", "bin_is_7bit", vec![heap::make_binary(p, b"abc")], Ok("true")),
            ("unicode", "bin_is_7bit", vec![Eterm::OK], Ok("false")),
            ("erlang", "binary_to_atom", vec![heap::make_binary(p, b"ok"), crate::atom!("utf8")], Ok("ok")),
            ("erlang", "binary_to_atom", vec![Eterm::OK, crate::atom!("utf8")], Err((error, "badarg"))),
            ("erlang", "binary_to_existing_atom", vec![heap::make_binary(p, b"ok"), crate::atom!("utf8")], Ok("ok")),
            ("erlang", "binary_to_existing_atom", vec![Eterm::OK, crate::atom!("utf8")], Err((error, "badarg"))),
            ("erlang", "list_to_existing_atom", vec![heap::make_charlist(p, "ok")], Ok("ok")),
            ("erlang", "list_to_existing_atom", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "system_time", vec![], Ok("an integer")),
            ("erlang", "system_time", vec![crate::atom!("second")], Ok("_")),
            ("os", "system_time", vec![], Ok("an integer")),
            ("erlang", "timestamp", vec![], Ok("a tuple")),
            ("erlang", "time_offset", vec![], Ok("an integer")),
            ("erlang", "time_offset", vec![crate::atom!("second")], Ok("an integer")),
            ("os", "timestamp", vec![], Ok("a tuple")),
            ("os", "perf_counter", vec![], Ok("an integer")),
            ("erlang", "iolist_size", vec![heap::make_binary(p, b"abc")], Ok("3")),
            ("erlang", "iolist_size", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "iolist_to_iovec", vec![heap::make_binary(p, b"abc")], Ok("[<<\"abc\">>]")),
            ("erlang", "iolist_to_iovec", vec![Eterm::OK], Err((error, "badarg"))),
            ("binary", "list_to_bin", vec![heap::make_charlist(p, "abc")], Ok("<<\"abc\">>")),
            ("binary", "list_to_bin", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "binary_to_list", vec![heap::make_binary(p, b"abcd"), Eterm::small(2), Eterm::small(3)], Ok("\"bc\"")),
            ("erlang", "binary_to_list", vec![heap::make_binary(p, b"abcd"), Eterm::small(3), Eterm::small(2)], Err((error, "badarg"))),
            ("erlang", "bitstring_to_list", vec![heap::make_binary(p, &[1, 2])], Ok("[1,2]")),
            ("erlang", "bitstring_to_list", vec![Eterm::OK], Err((error, "badarg"))),
            ("maps", "values", vec![crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])], Ok("[1]")),
            ("maps", "values", vec![Eterm::OK], Err((error, "{badmap,ok}"))),
            ("erlang", "md5", vec![heap::make_binary(p, b"abc")], Ok("<<144,1,80,152,60,210,79,176,214,150,63,125,40,225,127,114>>")),
            ("erlang", "md5", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "crc32", vec![heap::make_binary(p, b"abc")], Ok("891568578")),
            ("erlang", "crc32", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "crc32", vec![Eterm::small(0), heap::make_binary(p, b"abc")], Ok("891568578")),
            ("erlang", "crc32", vec![Eterm::OK, heap::make_binary(p, b"abc")], Err((error, "badarg"))),
            ("erlang", "adler32", vec![heap::make_binary(p, b"abc")], Ok("38600999")),
            ("erlang", "adler32", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "adler32", vec![Eterm::small(1), heap::make_binary(p, b"abc")], Ok("38600999")),
            ("erlang", "adler32", vec![Eterm::OK, heap::make_binary(p, b"abc")], Err((error, "badarg"))),
            ("erlang", "tuple_to_list", vec![heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])], Ok("[1,2]")),
            ("erlang", "tuple_to_list", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "unique_integer", vec![], Ok("an integer")),
            ("erlang", "get", vec![], Ok("a list")),
            ("ets", "is_compiled_ms", vec![Eterm::OK], Ok("false")),
            ("maps", "from_keys", vec![heap::make_list(p, &[Eterm::OK]), Eterm::small(1)], Ok("#{ok=>1}")),
            ("maps", "from_keys", vec![Eterm::OK, Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "make_tuple", vec![Eterm::small(2), Eterm::OK], Ok("{ok,ok}")),
            ("erlang", "make_tuple", vec![Eterm::OK, Eterm::OK], Err((error, "badarg"))),
            ("erlang", "make_tuple", vec![Eterm::small(3), Eterm::OK, { let pair = heap::make_tuple(p, &[Eterm::small(2), Eterm::small(9)]); heap::make_list(p, &[pair]) }], Ok("{ok,9,ok}")),
            ("erlang", "make_tuple", vec![Eterm::small(3), Eterm::OK, Eterm::OK], Err((error, "badarg"))),
            ("binary", "copy", vec![heap::make_binary(p, b"ab")], Ok("<<\"ab\">>")),
            ("binary", "copy", vec![Eterm::OK], Err((error, "badarg"))),
            ("binary", "copy", vec![heap::make_binary(p, b"ab"), Eterm::small(3)], Ok("<<\"ababab\">>")),
            ("binary", "copy", vec![Eterm::OK, Eterm::small(3)], Err((error, "badarg"))),
            ("erlang", "phash2", vec![Eterm::small(1)], Ok("2614250")),
            ("erlang", "phash2", vec![Eterm::small(1), Eterm::small(100)], Ok("62")),
            ("erlang", "phash2", vec![Eterm::small(1), Eterm::OK], Err((error, "badarg"))),
            ("erlang", "phash", vec![Eterm::small(1), Eterm::small(100)], Ok("28")),
            ("erlang", "phash", vec![Eterm::small(1), Eterm::OK], Err((error, "badarg"))),
            ("erlang", "external_size", vec![Eterm::OK], Ok("5")),
            ("erlang", "external_size", vec![Eterm::OK, Eterm::NIL], Ok("5")),
            ("erlang", "external_size", vec![Eterm::OK, Eterm::OK], Err((error, "badarg"))),
            ("ets", "info", vec![crate::atom::atom("not_a_table")], Ok("undefined")),
            ("ets", "info", vec![Eterm::small(1)], Err((error, "badarg"))),
            ("ets", "last", vec![ordered], Ok("ok")),
            ("ets", "last", vec![Eterm::OK], Err((error, "badarg"))),
            ("ets", "prev", vec![ordered, Eterm::OK], Ok("6")),
            ("ets", "prev", vec![table, Eterm::FALSE], Err((error, "badarg"))),
            ("ets", "first_lookup", vec![ordered], Ok("{6,[{6}]}")),
            ("ets", "first_lookup", vec![Eterm::OK], Err((error, "badarg"))),
            ("ets", "last_lookup", vec![ordered], Ok("{ok,[{ok,1}]}")),
            ("ets", "last_lookup", vec![Eterm::OK], Err((error, "badarg"))),
            ("ets", "next_lookup", vec![ordered, Eterm::small(6)], Ok("{ok,[{ok,1}]}")),
            ("ets", "next_lookup", vec![table, Eterm::FALSE], Err((error, "badarg"))),
            ("ets", "prev_lookup", vec![ordered, Eterm::OK], Ok("{6,[{6}]}")),
            ("ets", "prev_lookup", vec![table, Eterm::FALSE], Err((error, "badarg"))),
            ("ets", "rename", vec![Eterm::OK, crate::atom::atom("thunk_rn_bad")], Err((error, "badarg"))),
            ("ets", "rename", vec![crate::atom::atom("thunk_rn_missing"), crate::atom::atom("thunk_rn_dst")], Err((error, "badarg"))),
            ("ets", "setopts", vec![ordered, heap::make_tuple(p, &[crate::atom!("heir"), crate::atom!("none")])], Ok("true")),
            ("ets", "setopts", vec![Eterm::OK, Eterm::NIL], Err((error, "badarg"))),
            ("atomics", "get", vec![at, Eterm::small(2)], Ok("0")),
            ("atomics", "get", vec![Eterm::OK, Eterm::small(1)], Err((error, "badarg"))),
            ("atomics", "put", vec![at, Eterm::small(1), Eterm::small(7)], Ok("ok")),
            ("atomics", "put", vec![Eterm::OK, Eterm::small(1), Eterm::small(7)], Err((error, "badarg"))),
            ("atomics", "add", vec![at, Eterm::small(1), Eterm::small(3)], Ok("ok")),
            ("atomics", "add", vec![Eterm::OK, Eterm::small(1), Eterm::small(3)], Err((error, "badarg"))),
            ("atomics", "add_get", vec![at, Eterm::small(1), Eterm::small(3)], Ok("an integer")),
            ("atomics", "add_get", vec![Eterm::OK, Eterm::small(1), Eterm::small(3)], Err((error, "badarg"))),
            ("atomics", "exchange", vec![at, Eterm::small(1), Eterm::small(9)], Ok("an integer")),
            ("atomics", "exchange", vec![Eterm::OK, Eterm::small(1), Eterm::small(9)], Err((error, "badarg"))),
            ("erts_internal", "counters_get", vec![ct, Eterm::small(2)], Ok("0")),
            ("erts_internal", "counters_get", vec![Eterm::OK, Eterm::small(1)], Err((error, "badarg"))),
            ("erts_internal", "counters_put", vec![ct, Eterm::small(1), Eterm::small(5)], Ok("ok")),
            ("erts_internal", "counters_put", vec![Eterm::OK, Eterm::small(1), Eterm::small(5)], Err((error, "badarg"))),
            ("ets", "insert_new", vec![ordered, object], Ok("false")),
            ("ets", "insert_new", vec![Eterm::OK, object], Err((error, "badarg"))),
            ("ets", "update_counter", vec![table, Eterm::small(99), Eterm::small(1)], Ok("an integer")),
            ("ets", "update_counter", vec![Eterm::OK, Eterm::OK, Eterm::small(1)], Err((error, "badarg"))),
            ("ets", "update_element", vec![ordered, Eterm::small(99), heap::make_tuple(p, &[Eterm::small(2), Eterm::small(9)])], Ok("false")),
            ("ets", "update_element", vec![Eterm::OK, Eterm::OK, Eterm::NIL], Err((error, "badarg"))),
            ("ets", "slot", vec![ordered, Eterm::small(2)], Ok("'$end_of_table'")),
            ("ets", "slot", vec![Eterm::OK, Eterm::small(0)], Err((error, "badarg"))),
            ("ets", "match_spec_compile", vec![ms], Ok("a ref")),
            ("ets", "match_spec_compile", vec![Eterm::OK], Err((error, "badarg"))),
            ("erts_internal", "counters_add", vec![ct, Eterm::small(1), Eterm::small(2)], Ok("ok")),
            ("erts_internal", "counters_add", vec![Eterm::OK, Eterm::small(1), Eterm::small(2)], Err((error, "badarg"))),
            ("erts_internal", "map_next", vec![Eterm::small(0), crate::map::from_pairs(p, &[]), crate::atom::atom("iterator")], Ok("none")),
            ("erts_internal", "map_next", vec![Eterm::small(0), Eterm::OK, crate::atom::atom("iterator")], Err((error, "badarg"))),
            ("erts_internal", "map_next", vec![Eterm::OK, crate::map::from_pairs(p, &[]), crate::atom::atom("iterator")], Err((error, "badarg"))),
            ("erlang", "unique_integer", vec![Eterm::NIL], Ok("an integer")),
            ("erlang", "unique_integer", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "append_element", vec![tup, Eterm::small(2)], Ok("{1,2}")),
            ("erlang", "append_element", vec![Eterm::OK, Eterm::small(2)], Err((error, "badarg"))),
            ("erlang", "decode_packet", vec![crate::atom::atom("raw"), hay, Eterm::NIL], Ok(r#"{ok,<<"a,b,a">>,<<>>}"#)),
            ("erlang", "decode_packet", vec![crate::atom::atom("raw"), Eterm::OK, Eterm::NIL], Err((error, "badarg"))),
            ("binary", "split", vec![hay, pat], Ok(r#"[<<"a">>,<<"b,a">>]"#)),
            ("binary", "split", vec![Eterm::OK, pat], Err((error, "badarg"))),
            ("binary", "split", vec![hay, pat, heap::make_list(p, &[crate::atom::atom("global")])], Ok(r#"[<<"a">>,<<"b">>,<<"a">>]"#)),
            ("binary", "split", vec![hay, pat, Eterm::OK], Err((error, "badarg"))),
            ("binary", "match", vec![hay, pat], Ok("{1,1}")),
            ("binary", "match", vec![Eterm::OK, pat], Err((error, "badarg"))),
            ("binary", "match", vec![hay, pat, Eterm::NIL], Ok("{1,1}")),
            ("binary", "match", vec![hay, pat, Eterm::OK], Err((error, "badarg"))),
            ("binary", "matches", vec![hay, pat], Ok("[{1,1},{3,1}]")),
            ("binary", "matches", vec![Eterm::OK, pat], Err((error, "badarg"))),
            ("binary", "matches", vec![hay, pat, Eterm::NIL], Ok("[{1,1},{3,1}]")),
            ("binary", "matches", vec![hay, pat, Eterm::OK], Err((error, "badarg"))),
            ("binary", "compile_pattern", vec![pat], Ok("a compiled pattern")),
            ("binary", "compile_pattern", vec![Eterm::small(123)], Err((error, "badarg"))),
            ("ets", "match_spec_run_r", vec![Eterm::NIL, crate::bif_ext::ets_match_spec_compile(p, &[ms]).unwrap(), Eterm::NIL], Ok("[]")),
            ("ets", "match_spec_run_r", vec![Eterm::small(123), Eterm::OK, Eterm::NIL], Err((error, "badarg"))),
            ("erlang", "term_to_binary", vec![Eterm::OK], Ok("<<131,119,2,111,107>>")),
            ("erlang", "term_to_binary", vec![Eterm::small(1)], Ok("<<131,97,1>>")),
            ("erlang", "term_to_binary", vec![Eterm::OK, Eterm::NIL], Ok("<<131,119,2,111,107>>")),
            ("erlang", "term_to_binary", vec![Eterm::OK, Eterm::OK], Err((error, "badarg"))),
            ("erlang", "term_to_iovec", vec![Eterm::OK], Ok("[<<131,119,2,111,107>>]")),
            ("erlang", "term_to_iovec", vec![Eterm::small(1)], Ok("[<<131,97,1>>]")),
            ("erlang", "term_to_iovec", vec![Eterm::OK, Eterm::NIL], Ok("[<<131,119,2,111,107>>]")),
            ("erlang", "term_to_iovec", vec![Eterm::OK, Eterm::OK], Err((error, "badarg"))),
            ("erlang", "system_info", vec![crate::atom!("wordsize")], Ok("8")),
            ("erlang", "system_info", vec![Eterm::small(123)], Err((error, "badarg"))),
            ("os", "getenv", vec![heap::make_charlist(p, "__BEAMC_NO_SUCH_ENV_VAR__")], Ok("false")),
            ("os", "getenv", vec![Eterm::small(123)], Err((error, "badarg"))),
            ("erlang", "module_loaded", vec![crate::atom!("erlang")], Ok("true")),
            ("erlang", "module_loaded", vec![Eterm::small(123)], Err((error, "badarg"))),
            ("file", "native_name_encoding", vec![], Ok("utf8")),
            ("erlang", "registered", vec![], Ok("a list")),
            ("erlang", "processes", vec![], Ok("a list")),
            ("erlang", "ports", vec![], Ok("a list")),
            ("erlang", "has_prepared_code_on_load", vec![crate::atom!("erlang")], Err((error, "badarg"))),
            ("erlang", "has_prepared_code_on_load", vec![Eterm::small(123)], Err((error, "badarg"))),
            ("erlang", "display_string", vec![crate::atom!("stdout"), heap::make_charlist(p, "")], Ok("true")),
            ("erlang", "display_string", vec![Eterm::small(123), Eterm::OK], Err((error, "badarg"))),
            ("erlang", "list_to_tuple", vec![heap::make_list(p, &[Eterm::small(1), Eterm::small(2)])], Ok("{1,2}")),
            ("erlang", "list_to_tuple", vec![Eterm::OK], Err((error, "badarg"))),
            ("unicode", "characters_to_list", vec![heap::make_binary(p, b"hi"), crate::atom!("utf8")], Ok("\"hi\"")),
            ("unicode", "characters_to_list", vec![Eterm::OK, crate::atom!("utf8")], Err((error, "badarg"))),
            ("erlang", "function_exported", vec![crate::atom!("erlang"), crate::atom!("length"), Eterm::small(1)], Ok("true")),
            ("erlang", "function_exported", vec![Eterm::small(123), crate::atom!("length"), Eterm::small(1)], Err((error, "badarg"))),
            ("unicode", "characters_to_binary", vec![heap::make_charlist(p, "hi"), crate::atom!("utf8")], Ok("<<\"hi\">>")),
            ("unicode", "characters_to_binary", vec![Eterm::OK, crate::atom!("utf8")], Err((error, "badarg"))),
            ("erlang", "pid_to_list", vec![p.pid()], Ok("a list")),
            ("erlang", "pid_to_list", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "port_to_list", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "is_builtin", vec![crate::atom!("erlang"), crate::atom!("length"), Eterm::small(1)], Ok("true")),
            ("erlang", "is_builtin", vec![Eterm::small(123), crate::atom!("length"), Eterm::small(1)], Err((error, "badarg"))),
            ("erlang", "md5_update", vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("md5_init"), 0).unwrap(), &[]).unwrap(), heap::make_binary(p, b"a")], Ok("a binary")),
            ("erlang", "md5_update", vec![Eterm::OK, heap::make_binary(p, b"a")], Err((error, "badarg"))),
            ("erlang", "nodes", vec![crate::atom!("visible")], Ok("[]")),
            ("erlang", "nodes", vec![Eterm::small(123)], Err((error, "badarg"))),
            ("erts_internal", "list_to_integer", vec![heap::make_charlist(p, "42"), Eterm::small(10)], Ok("{42,[]}")),
            ("erts_internal", "list_to_integer", vec![Eterm::OK, Eterm::small(10)], Ok("not_a_list")),
            ("erlang", "loaded", vec![], Ok("a list")),
            ("erlang", "md5_final", vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("md5_init"), 0).unwrap(), &[]).unwrap()], Ok("a binary")),
            ("erlang", "md5_final", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "md5_init", vec![], Ok("a binary")),
            ("erlang", "nodes", vec![crate::atom!("visible"), crate::map::from_pairs(p, &[])], Ok("[]")),
            ("erlang", "nodes", vec![Eterm::small(123), Eterm::OK], Err((error, "badarg"))),
            ("erlang", "pre_loaded", vec![], Ok("a list")),
            ("erlang", "ref_to_list", vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("make_ref"), 0).unwrap(), &[]).unwrap()], Ok("a list")),
            ("erlang", "ref_to_list", vec![Eterm::OK], Err((error, "badarg"))),
            ("os", "getpid", vec![], Ok("a list")),
            ("net_kernel", "dflag_unicode_io", vec![p.pid()], Ok("true")),
            ("io", "printable_range", vec![], Ok("latin1")),
            ("error_logger", "warning_map", vec![], Ok("warning")),
            ("string", "list_to_float", vec![heap::make_charlist(p, "1.5")], Ok("{1.500000e+00,[]}")),
            ("string", "list_to_float", vec![Eterm::OK], Ok("{error,not_a_list}")),
            ("re", "run", vec![heap::make_binary(p, b"abc"), heap::make_binary(p, b"b"), Eterm::NIL], Ok("{match,[{1,1}]}")),
            ("re", "run", vec![heap::make_binary(p, b"abc"), Eterm::small(123), Eterm::NIL], Err((error, "badarg"))),
            ("re", "run", vec![heap::make_binary(p, b"abc"), heap::make_binary(p, b"b")], Ok("{match,[{1,1}]}")),
            ("re", "run", vec![heap::make_binary(p, b"abc"), Eterm::small(123)], Err((error, "badarg"))),
            ("erlang", "cancel_timer", vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("make_ref"), 0).unwrap(), &[]).unwrap()], Ok("false")),
            ("erlang", "cancel_timer", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "read_timer", vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("make_ref"), 0).unwrap(), &[]).unwrap()], Ok("false")),
            ("erlang", "read_timer", vec![Eterm::OK], Err((error, "badarg"))),
            ("erlang", "fun_info", vec![Eterm::OK, crate::atom!("arity")], Err((error, "badarg"))),
            ("erlang", "fun_info_mfa", vec![Eterm::OK], Err((error, "badarg"))),
        ];
        for row in beamc_core::mach_verify::linear::table::ADMITTED {
            let key = (row.module, row.function, row.arity);
            assert!(cases.iter().any(|(m, f, args, _)| (*m, *f, args.len()) == key), "{key:?} has no case");
        }
        // Once unseen: they make the atoms of their own words on first use (`observe_naming`); the thunk makes the one of an
        // exception's error_info in `lists`.
        crate::atom::atom("erl_stdlib_errors");
        crate::atom::atom("erl_kernel_errors");
        for (module, name, args, _) in &cases {
            let index = bif::lookup(crate::atom::atom(module), crate::atom::atom(name), args.len()).unwrap();
            let _ = bif::call(p, index, args);
        }
        // A dynamic call runs a builtin only by the program's own atoms (`bif::gate_by_name`).
        crate::atom::link_known();
        for (module, name, args, answers) in cases {
            let arity = args.len();
            // Compiled code reaches the others by name alone.
            let key = direct_key(module, name, arity);
            let by_name_only = ["get_module_info", "halt", "load_nif", "nif_error", "display", "nodes",
                "getenv", "module_loaded", "native_name_encoding", "registered", "processes",
                "ports", "has_prepared_code_on_load", "display_string",
                "function_exported", "pid_to_list", "port_to_list", "is_builtin",
                "md5_update", "loaded", "md5_final", "md5_init", "pre_loaded",
                "ref_to_list", "getpid", "dflag_unicode_io", "printable_range",
                "warning_map", "fun_info", "fun_info_mfa"].contains(&name)
                || (module, name) == ("persistent_term", "put")
                || (module, name) == ("erts_internal", "list_to_integer")
                || (module, name) == ("string", "list_to_float");
            assert_eq!(key.is_none(), by_name_only, "{module}:{name}/{arity}");
            let word = |i: usize| args.get(i).map_or(0, |arg| arg.0);
            let event = [Event::Builtin(format!("{module}:{name}/{arity}"))];
            let changed: &[&str] = match (name, answers) {
                ("display", _) => &["output"],
                ("new", Ok(_)) => &["ets", "scheduler.rs:NEXT_REF"],
                ("update_counter", Ok(_)) => &["ets"],
                ("make_ref", _) => &["scheduler.rs:NEXT_REF"],
                ("match_spec_compile", Ok(_)) => &["scheduler.rs:NEXT_REF"],
                ("unique_integer", Ok(_)) => &["scheduler.rs:NEXT_REF"],
                ("compile_pattern", Ok(_)) => &["scheduler.rs:NEXT_REF"],
                _ => &[],
            };
            let direct = key.map(|key| {
                let args = [key, word(0), word(1), word(2)];
                let answer = quiet(p, "bifDirect", beamrt_call_bif_direct as *const (), args, &event, changed);
                (Eterm(answer), raised(p))
            });
            for (i, arg) in args.iter().enumerate() {
                p.set_x(i, *arg);
            }
            let (m, f) = (crate::atom::atom(module), crate::atom::atom(name));
            let status = quiet(p, "ApplyMfa", beamrt_apply_mfa_thunk as *const (), [m.0, f.0, arity as u64], &event, changed);
            let applied = (p.x(0), raised(p));
            match answers {
                Err((class, reason)) => {
                    let exception = (class, reason.to_string());
                    assert_eq!((status, &applied.1), (0, &exception), "{name}");
                    if let Some(direct) = direct {
                        assert_eq!(direct, (Eterm::THE_NON_VALUE, exception), "{name}");
                    }
                }
                Ok(expected) => {
                    assert_eq!(status, exports::xret_addr() as u64, "{name}");
                    for (answer, exception) in direct.into_iter().chain([applied]) {
                        let as_expected = match expected {
                            "_" => answer.is_small(),
                            "an integer" => answer.is_integer(),
                            "a list" => answer.is_list(),
                            "a binary" => answer.is_binary(),
                            "a tuple" => answer.is_tuple(),
                            "the caller" => answer == p.pid(),
                            "a reference" => answer.is_local_ref(),
                            "a ref" => show(answer).starts_with("#Ref<"),
                            "a compiled pattern" => show(answer).starts_with("{bm,#Ref<"),
                            _ => show(answer) == expected,
                        };
                        assert!(as_expected, "{name}: {}", show(answer));
                        assert_eq!(exception.0, abi::EXC_NONE);
                    }
                }
            }
        }
    });
}

fn clear_signals(p: &mut Process) {
    scheduler::fetch_signals(p);
    p.pending_exit.take();
    clear_mailbox(p);
}

/// The rows with `mayExit = false` return with an exit pending and leave it as it is (`RowSat.17`). An exit
/// signal that has arrived is what the next look at the queue makes pending (`exitFetched`), and a second
/// one does not take its place.
#[test]
fn a_pending_exit_stays() {
    in_a_process_alone("rt_calls::tests::a_pending_exit_stays", |p| {
        let other = furnish(p);
        let me = scheduler::lookup(p.id).unwrap();
        scheduler::push_signal(&me, killing(other), false);
        let ((), seen) = observe(p, scheduler::fetch_signals);
        assert_eq!((seen.events.as_slice(), seen.changed.as_slice()), ([].as_slice(), ["exit", "signals"].as_slice()));
        let later = crate::mailbox::ExitKind::Direct { kill_self_on_normal: false };
        // Nor does anything that comes after it become a message: to its senders the process has ended.
        p.trap_exit = true;
        p.aliases.push((1, true));
        p.monitor_aliases.push((1, crate::process::AliasMode::Reply));
        p.monitors.push(MonEntry::Out { ref_id: 3, target: other, registered_name: None, tag: crate::atom!("DOWN"), priority: false });
        let term = || OwnedTerm::immediate(Eterm::OK);
        scheduler::push_signal(&me, Signal::Exit { from: other, reason: term(), kind: later }, false);
        scheduler::push_signal(&me, Signal::AliasMsg { alias: 1, msg: term() }, false);
        scheduler::push_signal(&me, Signal::PrioMsg { alias: 1, msg: term() }, true);
        scheduler::push_signal(&me, Signal::MonitorDown { ref_id: 3, reason: term() }, false);
        scheduler::send(None, p.pid(), Eterm::OK, false).ok().unwrap();
        scheduler::fetch_signals(p);
        assert_eq!(p.mbox.terms().map(show).collect::<Vec<_>>(), [""; 0]);
        // Nor is anything gone that such a message would have told of: the monitor, an alias.
        assert!(p.monitors.iter().any(|m| matches!(m, MonEntry::Out { ref_id: 3, .. })));
        assert_eq!(p.aliases, [(1, true)]);
        p.trap_exit = false;
        for i in 0..2 {
            p.mbox.push(OwnedTerm::immediate(Eterm::small(i)), false);
        }
        p.mbox.peek();
        let one = Eterm::small(1).0;
        let mut ms = Box::new([0u64; 4]);
        let bin = heap::make_binary(p, &[1, 2, 3, 4]);
        type Call<'a> = (&'a str, *const (), [u64; 3], &'a [Event], &'a [&'a str]);
        let calls: [Call; 11] = [
            ("Raise", beamrt_raise_thunk as *const (), [abi::EXC_ERROR, one, 0], &[], &[]),
            ("grow", beamrt_grow_stack_thunk as *const (), [64, 0, 0], &[], &[]),
            ("BifCmp", beamrt_bif_cmp_thunk as *const (), [one, one, 0], &[], &[]),
            ("BifAdd", beamrt_bif_add_thunk as *const (), [one, one, 0], &[], &[]),
            ("BifSub", beamrt_bif_sub_thunk as *const (), [one, one, 0], &[], &[]),
            ("BifMul", beamrt_bif_mul_thunk as *const (), [one, one, 0], &[], &[]),
            ("recvNext", beamrt_recv_next_thunk as *const (), [0; 3], &[], &["mailbox_scan"]),
            ("RecvRemove", beamrt_recv_remove_thunk as *const (), [0; 3], &[Event::Received("1".into())], &["mailbox", "mailbox_scan"]),
            ("Send", beamrt_send_thunk as *const (), [other.0, one, 0], &[Event::Sent(show(other), "1".into())], &["processes"]),
            ("BsStartMatch", beamrt_bs_start_match_thunk as *const (), [ms.as_mut_ptr() as u64, bin.0, 0], &[], &[]),
            ("BsMatch", beamrt_bs_match_thunk as *const (), [ms.as_mut_ptr() as u64, crate::binary::BSM_GET_TAIL as u64, crate::binary::BSM_SIZE_ALL], &[], &[]),
        ];
        let mut stay: Vec<_> = lean_rows().into_iter().filter(|row| !row.may_exit).map(|row| row.key).collect();
        stay.sort();
        let mut called: Vec<_> = calls.iter().map(|call| call.0.to_owned()).collect();
        called.sort();
        assert_eq!(called, stay);
        for (key, thunk, args, events, changed) in calls {
            if key == "RecvRemove" {
                p.mbox.peek();
            }
            quiet(p, key, thunk, args, events, changed);
        }
        raised(p);
        // So do the others, where they have no reason to collect (`mayExit` says that they may end it).
        bif::link_all_bif_families();
        let (m, f, second) = (crate::atom!("lists"), crate::atom!("map"), crate::atom!("second").0);
        exports::register_export(m, f, 2, 0x1000);
        let fun = closure(p, 0x1000, 2, 3);
        assert!(!p.gc_wanted());
        quiet(p, "GcAlloc", beamrt_gc_alloc_thunk as *const (), [1, 0, 0], &[], &[]);
        quiet(p, "MakeFun", beamrt_make_fun_thunk as *const (), [0x1000, 2, 0], &[], &[]);
        assert_eq!(quiet(p, "ApplyFun", beamrt_apply_fun_thunk as *const (), [fun.0, 2, 0], &[], &[]), 0x1000);
        assert_eq!(quiet(p, "ApplyMfa", beamrt_apply_mfa_thunk as *const (), [m.0, f.0, 2], &[], &[]), 0x1000);
        let key = m.atom_id() as u64 | (f.atom_id() as u64) << 16 | 2 << 32;
        assert_eq!(quiet(p, "applyMfaPacked", beamrt_apply_mfa_packed_thunk as *const (), [key, 0, 0], &[], &[]), 0x1000);
        let event = [Event::Builtin("erlang:monotonic_time/1".into())];
        let key = direct_key("erlang", "monotonic_time", 1).unwrap();
        let index = bif::lookup(crate::atom!("erlang"), crate::atom!("monotonic_time"), 1).unwrap();
        let _ = bif::call(p, index, &[Eterm::OK]); // its own words: `observe_naming`
        quiet(p, "bifDirect", beamrt_call_bif_direct as *const (), [key, second, 0], &event, &[]);
        assert!(p.mbox.peek().is_some());
        quiet(p, "RecvPeek", beamrt_recv_peek_thunk as *const (), [0; 3], &[], &[]);
        assert_eq!(p.pending_exit.take().unwrap().term, crate::atom!("killed"));
        raised(p);
    });
}

/// A heap that has all of its parts: an old block, fragments attached and queued, an overflow fragment,
/// survivors of a collection that did not fit, and binaries of each, one of them appended to in place; and a
/// term borrowed from `persistent_term`.
fn every_part(p: &mut Process) {
    let binary = |p: &mut Process, byte| heap::make_binary(p, &[byte; 300]);
    let old = [binary(p, 1), Eterm::small(1)];
    let old = heap::make_list(p, &old);
    p.dict.put(crate::atom!("old"), old);
    for _ in 0..3 {
        call(p, beamrt_gc_alloc_thunk as *const (), [p.heap_free() as u64 + 1, 0, 0]);
    }
    // More than twice what was live after the collection before, and no room asked for: the copy spills, and
    // is not tried again.
    let list = heap::make_list(p, &[Eterm::small(5); 20_000]);
    p.dict.put(crate::atom!("survives"), list);
    crate::gc::collect(p, 0, false);
    assert!(!p.heap.survivors.is_empty());
    for (i, key) in [(2, crate::atom!("message")), (3, crate::atom!("queued"))] {
        let message = [binary(p, i), Eterm::small(i.into())];
        let message = heap::make_tuple(p, &message);
        if i == 2 {
            let OwnedTerm { term, frag } = OwnedTerm::copy_of(message);
            p.attach_frag(frag);
            p.dict.put(key, term);
        } else {
            p.mbox.push(OwnedTerm::copy_of(message), false);
        }
    }
    // The first append makes a binary with room, the second is in place: the first term's binary has more
    // bytes than it was made with.
    let mut grown = p.dict.get(crate::atom!("message")).unwrap().tuple_elems()[0];
    let mut places = Vec::new();
    for byte in [4, 5] {
        grown = crate::binary::bs_create(p, &[whole_binary(grown), one_byte(byte)]).ok().unwrap();
        places.push(grown.word(1));
    }
    assert_eq!(places[0], places[1]);
    p.dict.put(crate::atom!("grown"), grown);
    let room = p.heap_free();
    let list = heap::make_list(p, &vec![Eterm::NIL; room / 2 + 1]);
    p.dict.put(crate::atom!("overflow"), list);
    borrow(p, crate::atom!("borrowed"), 6);
}

/// Puts `{Binary, I}` into `persistent_term` and keeps, under the same key, the stored term itself.
fn borrow(p: &mut Process, key: Eterm, i: u8) -> Eterm {
    let value = [heap::make_binary(p, &[i; 300]), Eterm::small(i.into())];
    let value = heap::make_tuple(p, &value);
    crate::ets::pterm::put_term(None, key, value, false);
    let borrowed = crate::ets::pterm::get_for_process(p, key).unwrap();
    assert!(p.literal_borrower && borrowed != value);
    p.dict.put(key, borrowed);
    borrowed
}

fn whole_binary(value: Eterm) -> crate::binary::BsSegment {
    let size = crate::atom!("all").0;
    crate::binary::BsSegment { kind: crate::binary::BS_BINARY, flags: crate::binary::BS_FLAG_DEFAULT_SIZE, value: value.0, size, unit: 8, _pad: 0 }
}

fn one_byte(value: i64) -> crate::binary::BsSegment {
    let (value, size) = (Eterm::small(value).0, Eterm::small(8).0);
    crate::binary::BsSegment { kind: crate::binary::BS_INTEGER, flags: 0, value, size, unit: 1, _pad: 0 }
}

/// `ReprKept` and `HeapView.Le` of `RowSat.14.else` outside the young heap, and `RowSat.19`, `.20`: a call that
/// does not collect leaves every word of the old block and of the fragments, and every byte of the binaries;
/// and after any call all of these lie apart from the young heap, the stack and `ctx` (`call` looks).
#[test]
fn a_call_that_does_not_collect_keeps_the_heap() {
    in_a_process_alone("rt_calls::tests::a_call_that_does_not_collect_keeps_the_heap", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        every_part(p);
        let kinds = ["a binary", "a fragment of survivors", "a heap fragment", "a persistent term", "a queued message", "an overflow fragment", "the old heap"];
        assert_eq!(HeapParts::now(p).kinds(), kinds);
        // Two more borrowed terms, which another process replaces and erases: they stay.
        let lent = [("replaced", 7), ("erased", 8)].map(|(key, i)| (crate::atom::atom(key), i));
        let borrowed = lent.map(|(key, i)| borrow(p, key, i));
        let shown = borrowed.map(show);
        let parts = HeapParts::now(p);
        crate::ets::pterm::put_term(None, lent[0].0, Eterm::OK, false);
        assert!(crate::ets::pterm::erase_term(None, lent[1].0));
        crate::scope::current().terms.request_reap();
        crate::ets::pterm::reap(crate::scope::current());
        assert_eq!(HeapParts::now(p).lost_since(&parts), [""; 0]);
        for i in abi::CTX_X_REG_COUNT..abi::CTX_X_MAX_ARGS {
            p.set_x(i, Eterm::small(i as i64));
        }
        // Each part changed by itself is the one reported.
        let whole = HeapParts::now(p);
        let mut controlled: Vec<_> = whole.places().into_iter().map(|(what, _)| what).collect();
        controlled.sort();
        controlled.dedup();
        assert_eq!(controlled, kinds);
        for (what, at) in whole.places() {
            let word = at as *mut u64;
            // SAFETY: a word of the process's heap, or of the bytes of a binary; it is put back.
            unsafe { *word ^= 1 << 40 };
            let lost = HeapParts::now(p).lost_since(&whole);
            unsafe { *word ^= 1 << 40 };
            assert_eq!(lost.len(), 1, "{what}: {lost:?}");
            assert!(lost[0].starts_with(what), "{what}: {lost:?}");
        }
        assert_eq!(HeapParts::now(p).lost_since(&whole), [""; 0]);
        // Verify `overlaps` detects an overlap with the young heap regardless of address order.
        let mut bad = HeapParts::now(p);
        bad.words.push(("overlap probe", p.heap.young.start() as usize, vec![0]));
        let overlap = bad.overlaps(p);
        assert_eq!(overlap.len(), 1, "{overlap:?}");
        assert!(overlap[0].contains(" over "), "{overlap:?}");
        // A literal area, apart from all of them, for the calls below.
        static AREA: [u64; 4] = [0; 4];
        heap::register_literal_area(AREA.as_ptr() as usize, 32);
        assert_eq!(whole.overlaps(p), [""; 0]);
        assert!(heap::literal_areas().contains(&(AREA.as_ptr() as usize, AREA.as_ptr() as usize + 32)));

        let queued = p.mbox.peek().unwrap();
        let held = p.dict.get(crate::atom!("old")).unwrap();
        let (one, big) = (Eterm::small(1).0, heap::make_bignum(p, false, &[1, 1]).0);
        let mut ms = Box::new([0u64; 4]);
        let bin = heap::make_binary(p, &[1, 2, 3, 4]);
        type Call<'a> = (&'a str, *const (), [u64; 3], &'a [Event], &'a [&'a str]);
        let sent = [Event::Sent(show(other), show(held))];
        let received = [Event::Received(show(queued))];
        let calls: [Call; 10] = [
            ("Raise", beamrt_raise_thunk as *const (), [abi::EXC_ERROR, held.0, 0], &[], &[]),
            ("grow", beamrt_grow_stack_thunk as *const (), [100_000, 0, 0], &[], &[]),
            ("BifCmp", beamrt_bif_cmp_thunk as *const (), [held.0, queued.0, 0], &[], &[]),
            ("BifAdd", beamrt_bif_add_thunk as *const (), [one, big, 0], &[], &[]),
            ("BifSub", beamrt_bif_sub_thunk as *const (), [one, big, 0], &[], &[]),
            ("Send", beamrt_send_thunk as *const (), [other.0, held.0, 0], &sent, &["processes"]),
            ("RecvPeek", beamrt_recv_peek_thunk as *const (), [0; 3], &[], &[]),
            ("RecvRemove", beamrt_recv_remove_thunk as *const (), [0; 3], &received, &["mailbox", "mailbox_scan"]),
            ("recvNext", beamrt_recv_next_thunk as *const (), [0; 3], &[], &[]),
            ("BsStartMatch", beamrt_bs_start_match_thunk as *const (), [ms.as_mut_ptr() as u64, bin.0, 0], &[], &[]),
        ];
        let mut keep: Vec<_> = lean_rows().into_iter().filter(|row| !row.collects).map(|row| row.key).collect();
        keep.sort();
        let mut called: Vec<_> = calls.iter().map(|call| call.0).collect();
        called.sort();
        assert_eq!(called, keep);
        for (key, thunk, args, events, changed) in calls {
            quiet(p, key, thunk, args, events, changed);
        }
        raised(p);
        // A look that takes a message from the signals collects nothing either. (No killing one: with that and
        // nothing to look at the process would end.)
        clear_signals(p);
        let message = p.dict.get(crate::atom!("message")).unwrap();
        scheduler::send(None, p.pid(), message, false).ok().unwrap();
        let parts = HeapParts::now(p);
        let (_, seen) = observe_naming(p, |p| call(p, beamrt_recv_peek_thunk as *const (), [0; 3]));
        assert!(seen.changed.contains(&"mailbox"), "{:?}", seen.changed);
        assert_eq!(HeapParts::now(p).lost_since(&parts), [""; 0]);
        signals_waiting(p, other);
        // Through all of these calls the replaced and the erased term stayed where they were. A collection of the
        // process itself copies them, and only then do they go.
        assert_eq!(lent.map(|(key, _)| p.dict.get(key).unwrap()), borrowed);
        assert_eq!(borrowed.map(show), shown);
        let (before, parts) = (show(held), HeapParts::now(p));
        let words = p.heap_free() as u64 + 1;
        call(p, beamrt_gc_alloc_thunk as *const (), [words, 0, 0]); // (not `quiet`: it takes back the request to sweep)
        crate::ets::pterm::reap(crate::scope::current());
        let copies = lent.map(|(key, _)| p.dict.get(key).unwrap());
        assert!(copies.iter().zip(borrowed).all(|(copy, borrowed)| *copy != borrowed));
        assert_eq!(copies.map(show), shown);
        let gone = HeapParts::now(p).lost_since(&parts);
        assert_eq!(gone.iter().filter(|part| part.starts_with("a persistent term")).count(), 2);
        // A collection moves what it finds in all of them, and leaves it apart.
        for major in [false, true] {
            every_part(p);
            p.heap.minor_since_major = if major { p.heap.fullsweep_after } else { 0 };
            let words = p.heap_free() as u64 + 1;
            quiet(p, "GcAlloc", beamrt_gc_alloc_thunk as *const (), [words, 0, 0], &[], &[]);
            assert_eq!(show(p.dict.get(crate::atom!("old")).unwrap()), before);
            clear_mailbox(p);
        }
        // One that is not apart is noticed. (Last, as an area stays registered.)
        let parts = HeapParts::now(p);
        let (_, at) = parts.places()[0];
        assert_eq!(parts.overlaps(p), [""; 0]);
        heap::register_literal_area(at, 8);
        assert_eq!(parts.overlaps(p).len(), 1);
    });
}

/// A value that `persistent_term:get/1` hands out is the stored words themselves. Here another thread replaces and
/// erases them all the time, also while the process asks and while it collects: what the process holds stays word
/// for word where it was until it collects, and equal after that.
/// It goes on until a change came during a get and during a collection: the other thread may wait for a processor.
#[test]
fn a_borrowed_term_stays_while_another_replaces_it() {
    const ROUNDS: usize = 600;
    const LONGEST: std::time::Duration = std::time::Duration::from_secs(60);
    const HELD: usize = 6;
    in_a_process_alone("rt_calls::tests::a_borrowed_term_stays_while_another_replaces_it", |p| {
        bif::link_all_bif_families();
        let key = crate::atom!("lent");
        // What the other thread stores: terms of its own, which no collection here moves.
        let stored = ["lent_0", "lent_1", "lent_2", "lent_3"].map(|name| {
            let name = crate::atom::atom(name);
            borrow(p, name, name.0 as u8);
            crate::ets::pterm::get(name.0).unwrap()
        });
        let shown = stored.each_ref().map(|slab| show(Eterm(slab.term())));
        let slots: [Eterm; HELD] = core::array::from_fn(|i| Eterm::small(i as i64));
        let get = direct_key("persistent_term", "get", 1).unwrap();
        // (Not on this stack, every word of which `call` compares.)
        let allowed = &*Box::new(AtomicUsize::new(0));
        let [begun, changed, begun_before, changed_after, changed_before, begun_after] = &MEANWHILE;
        // How often a change began or ended while a thunk ran: of get, of a collection.
        let (mut in_get, mut in_collection, mut answers, mut moved) = (0, 0, std::collections::BTreeSet::new(), 0);
        let mut held: [Option<usize>; HELD] = [None; HELD];
        std::thread::scope(|threads| {
            threads.spawn(|| {
                for i in 0.. {
                    // A few changes at a time, or what is retired would only grow.
                    while i >= allowed.load(Ordering::SeqCst) {
                        std::hint::spin_loop();
                    }
                    if allowed.load(Ordering::SeqCst) == usize::MAX {
                        break;
                    }
                    begun.fetch_add(1, Ordering::SeqCst);
                    if i % 5 == 4 {
                        crate::ets::pterm::erase_term(None, key);
                    } else {
                        crate::ets::pterm::put_term(None, key, Eterm(stored[i % 5].term()), false);
                    }
                    changed.fetch_add(1, Ordering::SeqCst);
                }
            });
            // The other thread ends also when a check here fails.
            struct Over<'a>(&'a AtomicUsize);
            impl Drop for Over<'_> {
                fn drop(&mut self) {
                    self.0.store(usize::MAX, Ordering::SeqCst);
                }
            }
            let _over = Over(allowed);
            let differ = |a: &AtomicUsize, b: &AtomicUsize| a.load(Ordering::SeqCst) != b.load(Ordering::SeqCst);
            let meanwhile = || usize::from(differ(begun_before, begun_after) || differ(changed_before, changed_after));
            let start = std::time::Instant::now();
            for r in 0.. {
                let all = in_get > 0 && in_collection > 0 && answers.len() == stored.len() && moved > 0;
                if r >= ROUNDS && (all || start.elapsed() > LONGEST) {
                    println!("{r} rounds in {:?}", start.elapsed());
                    break;
                }
                allowed.fetch_add(3, Ordering::SeqCst);
                let answer = Eterm(call(p, beamrt_call_bif_direct as *const (), [get, key.0, 0, 0]));
                in_get += meanwhile();
                if answer == Eterm::THE_NON_VALUE {
                    assert_eq!(raised(p).0, abi::EXC_ERROR);
                } else {
                    let what = shown.iter().position(|text| *text == show(answer)).expect("one of those stored");
                    p.dict.put(slots[r % HELD], answer);
                    held[r % HELD] = Some(what);
                    answers.insert(what);
                }
                let parts = HeapParts::now(p);
                // What is lent is listed: a borrow that was not recorded would show here.
                let lent = |(what, start, words): &(&str, usize, Vec<u64>)| {
                    *what == "a persistent term" && (*start..start + 8 * words.len()).contains(&answer.ptr_addr())
                };
                assert!(answer == Eterm::THE_NON_VALUE || parts.words.iter().any(lent), "round {r}");
                (0..200).for_each(|_| std::hint::spin_loop());
                crate::scope::current().terms.request_reap();
                crate::ets::pterm::reap(crate::scope::current());
                assert_eq!(HeapParts::now(p).lost_since(&parts), [""; 0]);
                assert_eq!(parts.overlaps(p), [""; 0]);
                if r % 4 == 3 {
                    scheduler::fetch_signals(p);
                    let before = slots.map(|slot| p.dict.get(slot));
                    // Full, so that a word is enough to collect. (Asking for more than is free grows the heap each time.)
                    let top = p.ctx.heap_top();
                    p.ctx.set_heap_limit(top);
                    // 21 in four rounds, no multiple of 5, or the same gets would find the same terms each time.
                    allowed.fetch_add(9, Ordering::SeqCst);
                    call(p, beamrt_gc_alloc_thunk as *const (), [1, 0, 0]);
                    in_collection += meanwhile();
                    moved += slots.iter().zip(before).filter(|(slot, before)| p.dict.get(**slot) != *before).count();
                }
                for (slot, what) in slots.iter().zip(&held) {
                    if let Some(what) = what {
                        assert_eq!(show(p.dict.get(*slot).unwrap()), shown[*what], "round {r}");
                    }
                }
            }
        });
        println!("changes {changed:?}: during {in_get} gets, {in_collection} collections; answers {answers:?}; {moved} terms moved");
        assert!(in_get > 0 && in_collection > 0 && answers.len() == stored.len() && moved > 0);
    });
}

/// The per-row exit clause of `RowSat.17`, where a call takes the exit itself: it does not return with it, the
/// process ends inside. (MakeFun and ApplyFun neither fetch nor collect before they return: `quiet` has a
/// killing signal wait in every call and finds no exit pending afterwards. `RecvPeek` with a message to look at does
/// return with one: `an_arrival_is_all_that_looking_and_waiting_bring`.)
#[test]
fn an_exit_taken_in_a_call_ends_the_process_there() {
    fn kill(p: &mut Process) {
        let me = scheduler::lookup(p.id).unwrap();
        scheduler::push_signal(&me, killing(Eterm::from_pid(990_003)), false);
    }
    /// A heap that is over its limit and has to be collected, and a stack map for the place `call_thunk` calls
    /// from, without which no collection is tried. (The limit ends the process before the stack is walked.)
    fn too_large(p: &mut Process) {
        call(p, beamrt_gc_alloc_thunk as *const (), [1, 0, 0]);
        crate::gc::register_code_module(crate::gc::CodeModule {
            name: Eterm::NIL,
            base: p.ctx.saved_pc() - 8,
            len: 16,
            stack_maps: vec![abi::StackMapEntry { pc_offset: 8, frame_size: 16, roots: Vec::new() }],
            pcln: Vec::new(),
        });
        let limit = [("size", Eterm::small(1000)), ("kill", Eterm::TRUE), ("error_logger", Eterm::FALSE)];
        let limit = crate::map::from_pairs(p, &limit.map(|(key, value)| (crate::atom::atom(key), value)));
        assert!(crate::max_heap::process_flag(p, limit).is_ok());
        let list = heap::make_list(p, &[Eterm::NIL; 5000]);
        p.dict.put(Eterm::OK, list);
        assert!(p.gc_wanted() && p.pending_exit.is_none());
    }
    let cases: [(&str, Body); 13] = [
        ("Yield", |p| {
            kill(p);
            call(p, beamrt_yield_thunk as *const (), [0; 3]);
        }),
        ("Yield, pending before", |p| {
            kill(p);
            scheduler::fetch_signals(p);
            assert!(p.pending_exit.is_some());
            call(p, beamrt_yield_thunk as *const (), [0; 3]);
        }),
        ("RecvWait, pending before", |p| {
            kill(p);
            scheduler::fetch_signals(p);
            assert!(p.pending_exit.is_some());
            call(p, beamrt_recv_wait_thunk as *const (), [Eterm::small(600_000).0, 0, 0]);
        }),
        ("RecvPeek", |p| {
            kill(p);
            call(p, beamrt_recv_peek_thunk as *const (), [0; 3]);
        }),
        ("RecvWait", |p| {
            kill(p);
            call(p, beamrt_recv_wait_thunk as *const (), [Eterm::small(600_000).0, 0, 0]);
        }),
        ("RecvWait, over at once", |p| {
            kill(p);
            call(p, beamrt_recv_wait_thunk as *const (), [Eterm::small(0).0, 0, 0]);
        }),
        ("RecvWait, while it waits", |p| {
            let me = scheduler::lookup(p.id).unwrap();
            scheduler::spawn_rust(move |by| scheduler::push_signal(&me, killing(by.pid()), false), SpawnOpts::default(), None);
            call(p, beamrt_recv_wait_thunk as *const (), [Eterm::small(600_000).0, 0, 0]);
        }),
        ("GcAlloc, heap", |p| {
            too_large(p);
            call(p, beamrt_gc_alloc_thunk as *const (), [50_000, 0, 0]);
        }),
        ("ApplyMfa, heap", |p| {
            let (m, f) = (crate::atom!("lists"), crate::atom!("map"));
            exports::register_export(m, f, 2, 0x1000);
            too_large(p);
            call(p, beamrt_apply_mfa_thunk as *const (), [m.0, f.0, 2]);
        }),
        ("applyMfaPacked, heap", |p| {
            let (m, f) = (crate::atom!("lists"), crate::atom!("map"));
            exports::register_export(m, f, 2, 0x1000);
            too_large(p);
            let key = m.atom_id() as u64 | (f.atom_id() as u64) << 16 | 2 << 32;
            call(p, beamrt_apply_mfa_packed_thunk as *const (), [key, 0, 0]);
        }),
        ("bifDirect, heap", |p| {
            bif::link_all_bif_families();
            too_large(p);
            let key = direct_key("erlang", "monotonic_time", 1).unwrap();
            call(p, beamrt_call_bif_direct as *const (), [key, crate::atom!("second").0, 0]);
        }),
        ("Prim, heap", |p| {
            // A primitive table (`TableHeader`, one `PrimTableEntry`) whose descriptor 0 is `GetException`.
            static TABLE: [u32; 6] = [1, 0, 18, 0, 0, 0];
            crate::prim::set_prim_table(TABLE.as_ptr() as usize);
            too_large(p);
            call(p, beamrt_prim_thunk as *const (), [0, 0, 0]);
        }),
        ("Yield, heap", |p| {
            too_large(p);
            call(p, beamrt_yield_thunk as *const (), [0; 3]);
        }),
    ];
    // The rows that may end the process: these, and those that end it nowhere themselves.
    let mut rows: Vec<_> = cases.iter().map(|(name, _)| name.split(',').next().unwrap()).collect();
    rows.extend(["MakeFun", "ApplyFun"]);
    rows.sort();
    rows.dedup();
    let mut may_exit: Vec<_> = lean_rows().into_iter().filter(|row| row.may_exit).map(|row| row.key).collect();
    may_exit.sort();
    assert_eq!(rows, may_exit);
    in_processes_that_are_killed("rt_calls::tests::an_exit_taken_in_a_call_ends_the_process_there", &cases);
}

/// `ArrivalsOk.exitFetched`: an exit signal that ends the process is what the next fetch makes pending, with its
/// reason, whichever way it came; a message sent before it is taken, one that comes after it is not. (Not
/// here: signals of another node.)
#[test]
fn an_exit_that_has_arrived_is_what_the_next_fetch_brings() {
    use crate::mailbox::ExitKind::{Alias, Direct, Link, PortClosed};
    in_a_process_alone("rt_calls::tests::an_exit_that_has_arrived_is_what_the_next_fetch_brings", |p| {
        let other = furnish(p);
        let me = scheduler::lookup(p.id).unwrap();
        scheduler::alias(p, false, false);
        let alias = p.aliases.last().unwrap().0;
        let (peer, port) = (Eterm::from_pid(990_001), Eterm::from_port(990_002));
        let direct = |kill_self_on_normal| Direct { kill_self_on_normal };
        let boom = heap::make_tuple(p, &[crate::atom!("boom"), Eterm::small(1)]);
        let (kill, killed, own) = (Eterm::KILL, "killed", p.pid());
        let mut check = |trap: bool, from: Eterm, reason: Eterm, kind: crate::mailbox::ExitKind, want: Option<&str>| {
            let linked = matches!(kind, Link | PortClosed);
            if linked {
                p.add_link(from, None);
            }
            p.trap_exit = trap;
            let push = |signal| scheduler::push_signal(&me, signal, false);
            push(Signal::Msg(OwnedTerm::immediate(Eterm::small(1))));
            push(Signal::Exit { from, reason: OwnedTerm::copy_of(reason), kind });
            push(Signal::Msg(OwnedTerm::immediate(Eterm::small(2))));
            push(Signal::Exit { from: other, reason: OwnedTerm::immediate(crate::atom!("second")), kind: direct(false) });
            push(Signal::Msg(OwnedTerm::immediate(Eterm::small(3))));
            let ((), seen) = observe(p, scheduler::fetch_signals);
            assert_eq!(seen.events, []);
            assert_eq!(seen.changed.contains(&"links"), linked, "{:?}", seen.changed);
            let pending = p.pending_exit.take().map(|exit| show(exit.term));
            let messages: Vec<_> = p.mbox.terms().map(show).collect();
            clear_signals(p);
            // Where the first does not end the process it is ignored or, trapping exits, a message; the second is
            // then the one that does, or a message too.
            match (want, trap) {
                // (Of what comes after the one that ends it nothing becomes a message, the second exit included.)
                (Some(want), _) => assert_eq!((pending.as_deref(), messages), (Some(want), vec!["1".to_owned()])),
                (None, false) => assert_eq!((pending.as_deref(), messages.len()), (Some("second"), 2)),
                (None, true) => assert_eq!((pending, messages.len()), (None, 5)),
            }
        };
        let to_alias = || Alias { id: alias, priority: false };
        check(false, peer, boom, Link, Some("{boom,1}"));
        check(false, peer, kill, Link, Some("kill")); // a link hands `kill` on as any reason
        check(false, port, boom, Link, Some("{boom,1}"));
        check(false, port, boom, PortClosed, Some("{boom,1}"));
        check(false, peer, boom, direct(false), Some("{boom,1}"));
        check(false, own, Eterm::NORMAL, direct(true), Some("normal"));
        check(false, peer, boom, to_alias(), Some("{boom,1}"));
        for trap in [false, true] {
            check(trap, peer, kill, direct(false), Some(killed));
            check(trap, peer, kill, to_alias(), Some(killed));
        }
        check(false, peer, Eterm::NORMAL, Link, None);
        check(false, peer, Eterm::NORMAL, direct(false), None);
        for kind in [Link, direct(false), direct(true), to_alias()] {
            check(true, peer, boom, kind, None);
        }
        check(true, peer, kill, Link, None); // and to one that traps exits it is a message like any
    });
}

/// OTP's timers are never early. Each is set just before the runtime's clock comes to the next millisecond,
/// where one counted from the millisecond that is ending is over most of a millisecond early; the scheduler
/// looks at its timers after that and before the time is up.
#[test]
fn a_timer_is_never_early() {
    in_a_process_alone("rt_calls::tests::a_timer_is_never_early", |p| {
        let spin = |until: &dyn Fn() -> bool| {
            while !until() {
                std::hint::spin_loop();
            }
        };
        let mut looked = [0; 2];
        for ms in [1u8, 2, 5].repeat(1000) {
            let full = std::time::Duration::from_millis(ms.into());
            let kind = usize::from(looked[0] > looked[1]);
            spin(&|| scheduler::runtime().start.elapsed().subsec_nanos() % 1_000_000 >= 800_000);
            let start = std::time::Instant::now();
            if kind == 0 {
                scheduler::recv_wait_body(p, ms.into());
            } else {
                scheduler::send_after(ms.into(), p.pid(), OwnedTerm::immediate(Eterm::OK));
            }
            spin(&|| start.elapsed() >= full - std::time::Duration::from_micros(500));
            call(p, beamrt_yield_thunk as *const (), [0; 3]);
            scheduler::fetch_signals(p);
            let over = match p.recv_timer {
                Some(timer) => p.shared().timed_out.load(Ordering::SeqCst) == timer,
                None => p.mbox.peek().is_some(),
            };
            // (Not if this thread was kept from running meanwhile.)
            if start.elapsed() < full {
                assert!(!over, "{} {ms} is over after {:?}", ["receive after", "send_after"][kind], start.elapsed());
                looked[kind] += 1;
            }
            // Over in the end, and gone before the next.
            if kind == 0 {
                assert_eq!(call(p, beamrt_recv_wait_thunk as *const (), [Eterm::small(ms.into()).0, 0, 0]), 1);
            } else {
                if p.mbox.peek().is_none() {
                    assert_eq!(call(p, beamrt_recv_wait_thunk as *const (), [Eterm::small(600_000).0, 0, 0]), 0);
                }
                assert_eq!(p.mbox.peek(), Some(Eterm::OK));
                call(p, beamrt_recv_remove_thunk as *const (), [0; 3]);
            }
            assert!(start.elapsed() >= full);
            // A timer for a point in time: not over before it, and not a millisecond after.
            spin(&|| scheduler::runtime().start.elapsed().subsec_nanos() % 1_000_000 >= 800_000);
            let before = scheduler::runtime().now_ms_up();
            let abs = heap::make_tuple(p, &[crate::atom!("abs"), Eterm::TRUE]);
            let opts = heap::make_list(p, &[abs]);
            let (at, me) = (Eterm::small(before as i64 + 60_000), p.pid());
            let timer = crate::bif_apps::send_after4(p, &[at, me, Eterm::OK, opts]).ok().unwrap();
            let left = scheduler::cancel_timer(timer.word(0)).unwrap();
            assert!(left <= 60_000 && left + scheduler::runtime().now_ms_up() >= before + 60_000, "{left}");
            // Suspended early in a millisecond: what has been waited and what is left are all of the time.
            spin(&|| scheduler::runtime().start.elapsed().subsec_nanos() % 1_000_000 >= 800_000);
            let start = std::time::Instant::now();
            scheduler::recv_wait_body(p, 50);
            spin(&|| scheduler::runtime().start.elapsed().subsec_nanos() % 1_000_000 < 300_000);
            scheduler::pause_recv_timer(p);
            let left = std::time::Duration::from_millis(p.paused_recv_ms.take().unwrap());
            assert!(start.elapsed() + left >= std::time::Duration::from_millis(50), "{:?} and {left:?}", start.elapsed());
            if looked.iter().all(|&n| n >= 5) {
                return;
            }
        }
        panic!("the machine never let the timers be looked at in time: {looked:?}");
    });
}

/// A timer that is over ends the wait, also when a message has come since it began (OTP 29.1.2): the message
/// is there for the next receive. Only the poll a wait begins with suspends all the same, once, so messages
/// that keep coming do not keep a wait from ending.
#[test]
fn a_timer_that_is_over_goes_before_a_message() {
    in_a_process_alone("rt_calls::tests::a_timer_that_is_over_goes_before_a_message", |p| {
        furnish(p);
        let wait = beamrt_recv_wait_thunk as *const ();
        let send = |p: &Process, i| scheduler::send(None, p.pid(), Eterm::small(i), false).ok().unwrap();
        for scanned in [false, true] {
            clear_mailbox(p);
            if scanned {
                assert_eq!(p.mbox.peek(), None);
            }
            scheduler::recv_wait_body(p, 1);
            let timer = p.recv_timer.unwrap();
            while p.shared().timed_out.load(Ordering::SeqCst) != timer {
                call(p, beamrt_yield_thunk as *const (), [0; 3]);
            }
            send(p, 7);
            let (answer, seen) = observe_naming(p, |p| call(p, wait, [Eterm::small(1).0, 0, 0]));
            assert_eq!((answer, seen.events), (1, vec![]));
            assert_eq!(seen.changed, ["mailbox", "mailbox_scan", "recv_timer", "signals", "wait_generation"]);
            assert_eq!(p.mbox.peek(), Some(Eterm::small(7)));
        }
        // A wait that a message ended before its time: the next has the same timer. It is over when that wait
        // begins, which suspends once, and a message comes meanwhile.
        clear_mailbox(p);
        scheduler::recv_wait_body(p, 1);
        send(p, 8);
        assert_eq!(scheduler::recv_wait_body(p, 1), 1);
        let timer = p.recv_timer.unwrap();
        while p.shared().timed_out.load(Ordering::SeqCst) != timer {
            call(p, beamrt_yield_thunk as *const (), [0; 3]);
        }
        assert_eq!(scheduler::recv_wait_body(p, 1), BLOCK);
        send(p, 9);
        assert_eq!(scheduler::recv_wait_body(p, 1), 0);
        assert_eq!(p.mbox.terms().collect::<Vec<_>>(), [8, 9].map(Eterm::small));
    });
}

/// The same where a request to suspend stopped the timer with no time left: the new wait suspends once, and
/// then its time is up. A wait that does not begin with the poll is over at once.
#[test]
fn a_new_wait_with_no_time_left_suspends_once() {
    in_a_process_alone("rt_calls::tests::a_new_wait_with_no_time_left_suspends_once", |p| {
        furnish(p);
        let wait = beamrt_recv_wait_thunk as *const ();
        clear_mailbox(p);
        p.paused_recv_ms = Some(0);
        let (answer, seen) = observe_naming(p, |p| call(p, wait, [Eterm::small(600_000).0, 0, 0]));
        assert_eq!((answer, seen.events.as_slice()), (1, &[Event::SwitchedOut(crate::process::Y_WAIT)][..]));
        assert_eq!(p.paused_recv_ms, None);
        assert_eq!(p.mbox.peek(), None);
        p.paused_recv_ms = Some(0);
        let (answer, seen) = observe_naming(p, |p| call(p, wait, [Eterm::small(600_000).0, 0, 0]));
        assert_eq!((answer, seen.events.as_slice()), (1, &[][..]));
    });
}

/// `RowSem.recvPeek` and `RowSem.recvWait` with nothing arriving: looking is no event and moves the scan
/// alone; a wait gives the slice up once if it has to wait, and is no event if it need not. (With
/// one arriving: the next test.)
#[test]
fn looking_and_waiting_do_nothing_else() {
    in_a_process_alone("rt_calls::tests::looking_and_waiting_do_nothing_else", |p| {
        furnish(p);
        let (peek, wait) = (beamrt_recv_peek_thunk as *const (), beamrt_recv_wait_thunk as *const ());
        let none = abi::TERM_THE_NON_VALUE;
        let (long, short, zero) = ([Eterm::small(600_000).0, 0, 0], [Eterm::small(30).0, 0, 0], [Eterm::small(0).0, 0, 0]);
        let waited = [Event::SwitchedOut(crate::process::Y_WAIT)];
        // A look that finds nothing is remembered, until the wait that follows it ends.
        assert_eq!(quiet(p, "RecvPeek", peek, [0; 3], &[], &["mailbox_scan"]), none);
        assert_eq!(quiet(p, "RecvPeek", peek, [0; 3], &[], &[]), none);
        assert_eq!(quiet(p, "RecvWait", wait, zero, &[], &["mailbox_scan"]), 1);
        assert_eq!(quiet(p, "RecvWait", wait, zero, &[], &[]), 1);
        assert_eq!(quiet(p, "RecvWait", wait, short, &waited, &["wait_generation"]), 1);
        assert_eq!(quiet(p, "RecvPeek", peek, [0; 3], &[], &["mailbox_scan"]), none);
        assert_eq!(quiet(p, "RecvWait", wait, short, &waited, &["mailbox_scan", "wait_generation"]), 1);
        for priority in [false, true] {
            clear_mailbox(p);
            for i in [1, 2] {
                p.mbox.push(OwnedTerm::immediate(Eterm::small(i)), priority);
            }
            // Messages that are there when a wait begins do not end it, looked at or not.
            assert_eq!(quiet(p, "RecvWait", wait, short, &waited, &["wait_generation"]), 1);
            for i in [1, 2] {
                assert_eq!(quiet(p, "RecvPeek", peek, [0; 3], &[], &["mailbox_scan"]), Eterm::small(i).0);
                assert_eq!(quiet(p, "RecvPeek", peek, [0; 3], &[], &[]), Eterm::small(i).0);
                p.mbox.advance();
            }
            assert_eq!(quiet(p, "RecvPeek", peek, [0; 3], &[], &["mailbox_scan"]), none);
            // The scan starts over when the time is up.
            assert_eq!(quiet(p, "RecvWait", wait, short, &waited, &["mailbox_scan", "wait_generation"]), 1);
            assert_eq!(p.mbox.peek(), Some(Eterm::small(1)));
            // One in the queue that came after a look found nothing ends the wait before it starts, once.
            p.mbox.advance();
            p.mbox.advance();
            while p.mbox.peek().is_some() {
                p.mbox.advance();
            }
            p.mbox.push(OwnedTerm::immediate(Eterm::small(3)), priority);
            assert_eq!(quiet(p, "RecvWait", wait, long, &[], &["mailbox_scan"]), 0);
            assert_eq!(quiet(p, "RecvWait", wait, short, &waited, &["mailbox_scan", "wait_generation"]), 1);
        }
    });
}

/// The two again, with a signal there to take: they are the runtime's door for signals, and what has arrived
/// is all that changes. A look takes ordinary signals only when it finds nothing in the queue, a wait always.
#[test]
fn an_arrival_is_all_that_looking_and_waiting_bring() {
    in_a_process_alone("rt_calls::tests::an_arrival_is_all_that_looking_and_waiting_bring", |p| {
        furnish(p);
        let (peek, wait) = (beamrt_recv_peek_thunk as *const (), beamrt_recv_wait_thunk as *const ());
        let arrive = |p: &mut Process, i| scheduler::send(None, p.pid(), Eterm::small(i), false).ok().unwrap();
        let look = |p: &mut Process, thunk, args: [u64; 3]| observe_naming(p, |p| call(p, thunk, args));
        arrive(p, 1);
        let (found, seen) = look(p, peek, [0; 3]);
        assert_eq!(found, Eterm::small(1).0);
        assert_eq!((seen.events, seen.changed), (vec![], vec!["mailbox", "mailbox_scan", "signals"]));
        assert_eq!(seen.after.0["mailbox"], "[\"1\"]");
        // The queue has a message to look at: the next stays where it is.
        arrive(p, 2);
        let (found, seen) = look(p, peek, [0; 3]);
        assert_eq!((found, seen.events, seen.changed), (Eterm::small(1).0, vec![], vec![]));
        p.mbox.advance();
        // It ends a wait that follows a look that found nothing, before it starts.
        assert_eq!(p.mbox.peek(), None);
        let (answer, seen) = look(p, wait, [Eterm::small(30).0, 0, 0]);
        assert_eq!((answer, seen.events), (0, vec![]));
        assert_eq!(seen.changed, ["mailbox", "mailbox_scan", "signals"]);
        // It does not end one that follows no such look, although nobody has fetched it.
        arrive(p, 3);
        let (answer, seen) = look(p, wait, [Eterm::small(30).0, 0, 0]);
        assert_eq!((answer, seen.events), (1, vec![Event::SwitchedOut(crate::process::Y_WAIT)]));
        assert_eq!(seen.changed, ["mailbox", "mailbox_scan", "signals", "wait_generation"]);
        arrive(p, 3);
        assert_eq!(p.mbox.terms().map(show).collect::<Vec<_>>(), ["1", "2", "3"]);
        // One that is over at once takes what is there, all the same.
        while p.mbox.peek().is_some() {
            p.mbox.advance();
        }
        assert_eq!(p.shared().inbound.pending(), 1);
        let (answer, seen) = look(p, wait, [Eterm::small(0).0, 0, 0]);
        assert_eq!((answer, seen.events), (1, vec![]));
        assert_eq!(seen.changed, ["mailbox", "mailbox_scan", "signals"]);
        assert_eq!(p.mbox.terms().map(show).collect::<Vec<_>>(), ["1", "2", "3", "3"]);
        // Everything there is comes in one look, in its order.
        clear_signals(p);
        for i in [5, 6, 7] {
            arrive(p, i);
        }
        let (found, seen) = look(p, peek, [0; 3]);
        assert_eq!((found, seen.events), (Eterm::small(5).0, vec![]));
        assert_eq!(seen.changed, ["mailbox", "mailbox_scan", "signals"]);
        assert_eq!(seen.after.0["mailbox"], "[\"5\", \"6\", \"7\"]");
        // A priority message is taken by a look that finds nothing, too.
        clear_mailbox(p);
        p.aliases.push((1, true));
        let me = scheduler::lookup(p.id).unwrap();
        let msg = OwnedTerm::immediate(Eterm::small(8));
        scheduler::push_signal(&me, Signal::PrioMsg { alias: 1, msg }, true);
        let (found, seen) = look(p, peek, [0; 3]);
        assert_eq!((found, seen.events), (Eterm::small(8).0, vec![]));
        assert_eq!(seen.changed, ["mailbox", "mailbox_scan", "signals"]);
        assert_eq!(seen.after.0["mailbox"], "[\"8\"]");
        clear_mailbox(p);
        for i in [5, 6, 7] {
            p.mbox.push(OwnedTerm::immediate(Eterm::small(i)), false);
        }
        assert_eq!(p.mbox.peek(), Some(Eterm::small(5)));
        // A priority message is fetched although there is one to look at, and found before it; one to an
        // alias that is no more is dropped. (When a fatal exit signal is fetched here, `recv_peek_impl`
        // exits immediately via `exit_helper` instead of returning a message; see `pending_exit_tests`.)
        for alias in [2, 1] {
            let msg = OwnedTerm::immediate(Eterm::small(7 + alias as i64));
            scheduler::push_signal(&me, Signal::PrioMsg { alias, msg }, true);
        }
        arrive(p, 9);
        let (found, seen) = look(p, peek, [0; 3]);
        assert_eq!((found, seen.events), (Eterm::small(8).0, vec![]));
        assert_eq!(seen.changed, ["mailbox", "mailbox_scan", "signals"]);
        assert_eq!(p.mbox.terms().map(show).collect::<Vec<_>>(), ["8", "5", "6", "7", "9"]);
        p.aliases.clear();
        // One that is no immediate term is the term that was sent, on the lane it was sent on.
        clear_signals(p);
        let bytes = heap::make_binary(p, &[9; 100]);
        let sent = heap::make_tuple(p, &[bytes, Eterm::small(1)]);
        p.aliases.push((1, true));
        scheduler::send(None, p.pid(), sent, false).ok().unwrap();
        scheduler::push_signal(&me, Signal::PrioMsg { alias: 1, msg: OwnedTerm::copy_of(bytes) }, true);
        let (found, _) = look(p, peek, [0; 3]);
        assert_eq!(show(Eterm(found)), show(bytes));
        assert_eq!(p.mbox.terms().map(show).collect::<Vec<_>>(), [show(bytes), show(sent)]);
        p.aliases.clear();
        // One that arrives while the process waits ends the wait.
        clear_signals(p);
        let me = p.pid();
        scheduler::spawn_rust(move |_| scheduler::send(None, me, Eterm::small(4), false).ok().unwrap(), SpawnOpts::default(), None);
        let (answer, seen) = look(p, wait, [Eterm::small(600_000).0, 0, 0]);
        assert_eq!(answer, 0);
        assert_eq!(seen.events, [Event::SwitchedOut(crate::process::Y_WAIT)]);
        assert_eq!(seen.after.0["mailbox"], "[\"4\"]");
        // The sender is no more, and the timer runs until the message is taken.
        assert_eq!(seen.changed, ["mailbox", "processes", "recv_timer", "timer_wheel", "wait_generation"]);
    });
}

/// `RowSem.recvWait` that waits and polls again (`Resume.poll`): what its timeout says, and what a message that
/// comes meanwhile does to it.
#[test]
fn a_wait_polls_again_as_it_was_asked() {
    in_a_process_alone("rt_calls::tests::a_wait_polls_again_as_it_was_asked", |p| {
        furnish(p);
        let wait = |p: &mut Process, timeout: u64| {
            let me = p.pid();
            // (The sender before is to have ended.)
            yield_slice(p);
            // It runs once this process has switched out, that is while it waits.
            scheduler::spawn_rust(move |_| scheduler::send(None, me, Eterm::small(4), false).ok().unwrap(), SpawnOpts::default(), None);
            observe_naming(p, |p| call(p, beamrt_recv_wait_thunk as *const (), [timeout, 0, 0]))
        };
        let out = || Event::SwitchedOut(crate::process::Y_WAIT);
        // Two messages, both looked at.
        let looked_at = |p: &mut Process| {
            clear_mailbox(p);
            for i in [1, 2] {
                p.mbox.push(OwnedTerm::immediate(Eterm::small(i)), false);
                assert_eq!(p.mbox.peek(), Some(Eterm::small(i)));
                p.mbox.advance();
            }
            assert!(p.mbox.scan_position().starts_with("(0, 2) 0 "));
        };
        // Once unseen: the runtime makes an atom at the end of the first sender.
        looked_at(p);
        wait(p, crate::atom!("infinity").0);
        // Without a time, by either word for it, no timer is set: the message ends the wait, and the scan goes
        // on from where it was.
        for timeout in [abi::TERM_THE_NON_VALUE, crate::atom!("infinity").0] {
            looked_at(p);
            let (answer, seen) = wait(p, timeout);
            assert_eq!((answer, seen.events), (0, vec![out()]));
            assert_eq!(seen.changed, ["mailbox", "processes"]);
            assert!(p.mbox.scan_position().starts_with("(0, 2) 0 "));
            assert_eq!(p.mbox.peek(), Some(Eterm::small(4)));
        }
        // The next wait of a `receive` without clauses is a wait of its own, which that message does not end, and
        // its time is not counted anew: one timer is set for the two and is over, as in a wait that nothing comes to.
        let generations = |seen: &Seen| {
            let set = |world: &World| world.0["wait_generation"].split(' ').next().unwrap().parse::<u64>().unwrap();
            set(&seen.after) - set(&seen.before)
        };
        looked_at(p);
        let time = Eterm::small(300).0;
        let (_, undisturbed) = observe_naming(p, |p| call(p, beamrt_recv_wait_thunk as *const (), [time, 0, 0]));
        looked_at(p);
        let start = std::time::Instant::now();
        let (answer, woken) = wait(p, time);
        assert_eq!((answer, &woken.events), (0, &vec![out()]));
        let (answer, over) = observe_naming(p, |p| call(p, beamrt_recv_wait_thunk as *const (), [time, 0, 0]));
        assert!(start.elapsed().as_millis() >= 300);
        assert_eq!((answer, &over.events), (1, &vec![out()]));
        assert_eq!(generations(&woken) + generations(&over), generations(&undisturbed));
        assert!(p.mbox.scan_position().starts_with("(0, 0) 0 "));
        assert_eq!(p.mbox.terms().collect::<Vec<_>>(), [1, 2, 4].map(Eterm::small));
    });
}

/// `RowSem.applyMfa .packed`, the form a certified image uses: the thunk takes the key apart and goes on as
/// `ApplyMfa`: an export found, none, a builtin that returns, one that raises.
#[test]
fn packed_apply_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::packed_apply_does_nothing_else", |p| {
        let other = furnish(p);
        signals_waiting(p, other);
        let packed = beamrt_apply_mfa_packed_thunk as *const ();
        let key = |m: Eterm, f: Eterm, arity: u64| {
            let (m, f) = (m.atom_id() as u64, f.atom_id() as u64);
            assert!(m < 1 << 16 && f < 1 << 16);
            [m | f << 16 | arity << 32, 0, 0]
        };
        let (m, f) = (crate::atom!("lists"), crate::atom!("map"));
        exports::register_export(m, f, 2, 0x1000);
        for _ in 0..2 {
            assert_eq!(quiet(p, "applyMfaPacked", packed, key(m, f, 2), &[], &[]), 0x1000);
        }
        for arity in [1, 17, 255] {
            assert_eq!(quiet(p, "applyMfaPacked", packed, key(m, f, arity), &[], &[]), 0);
            assert_eq!(raised(p), (abi::EXC_ERROR, "undef".into()));
        }
        let erlang = crate::atom!("erlang");
        let (time, exit) = (crate::atom!("monotonic_time"), crate::atom!("exit"));
        let index = bif::lookup(erlang, time, 1).unwrap();
        let _ = bif::call(p, index, &[Eterm::OK]); // its own words: `observe_naming`
        p.set_x(0, Eterm::small(1000));
        let event = [Event::Builtin("erlang:monotonic_time/1".into())];
        assert_eq!(quiet(p, "applyMfaPacked", packed, key(erlang, time, 1), &event, &[]), exports::xret_addr() as u64);
        assert!(p.x(0).is_small() && raised(p).0 == abi::EXC_NONE);
        p.set_x(0, Eterm::small(6));
        let event = [Event::Builtin("erlang:exit/1".into())];
        assert_eq!(quiet(p, "applyMfaPacked", packed, key(erlang, exit, 1), &event, &[]), 0);
        assert_eq!(raised(p), (abi::EXC_EXIT, "6".into()));
    });
}

/// Every row of `entryOf` is called here.
#[test]
fn every_row_is_called() {
    let text = include_str!("tests.rs");
    let rows = lean_rows();
    assert!(rows.len() >= 15, "{rows:?}");
    for row in rows {
        let quiet = [format!("(p, \"{}\",", row.key), format!("(\"{}\", beamrt_", row.key)];
        let called = quiet.iter().any(|call| text.contains(call)) || row.key == "Yield";
        assert!(called, "{}", row.key);
    }
}

// ---------------------------------------------------------------------------------------------------
// Taking the signals that wait before a builtin, or after it (`FETCH-LOCAL`, CUT-WORLD-AHEAD)
// ---------------------------------------------------------------------------------------------------

/// The builtins certified code may call, and those next to be admitted, by their arguments; then the controls,
/// which the order is not to leave alone.
type Arguments = fn(&mut Process) -> Vec<Eterm>;
const COMMUTE: &[(&str, &str, Arguments)] = &[
    ("erlang", "get_module_info", |_| vec![Eterm::OK]),
    ("erlang", "get_module_info", |_| vec![Eterm::OK, crate::atom!("module")]),
    // A module of the program: all of it, and what is decoded for the question.
    ("erlang", "get_module_info", |_| vec![a_module()]),
    ("erlang", "get_module_info", |_| vec![a_module(), crate::atom!("module")]),
    ("erlang", "get_module_info", |_| vec![a_module(), crate::atom!("attributes")]),
    ("erlang", "get_module_info", |_| vec![a_module(), crate::atom!("nothing")]),
    ("erlang", "display", |p| vec![heap::make_tuple(p, &[Eterm::OK, Eterm::small(7)])]),
    ("erlang", "halt", |_| vec![Eterm::OK, Eterm::NIL]),
    // Refused for its options, the first of which is a good one.
    ("erlang", "halt", |p| {
        let flush = heap::make_tuple(p, &[crate::atom!("flush"), Eterm::TRUE]);
        vec![Eterm::small(0), heap::make_list(p, &[flush, Eterm::OK])]
    }),
    ("erlang", "load_nif", |_| vec![Eterm::OK, Eterm::NIL]),
    // From no module.
    ("erlang", "load_nif", |p| vec![heap::make_charlist(p, "x"), Eterm::NIL]),
    // What `load_nif/2` does in a module that has one of the libraries beamrt carries.
    ("a library", "prim_tty", |_| vec![]),
    ("a library", "erl_tracer", |_| vec![]),
    ("a library", "prim_socket", |_| vec![]),
    ("a library", "prim_net", |_| vec![]),
    ("a library", "prim_file", |_| vec![]),
    ("a library", "prim_buffer", |_| vec![]),
    ("a library", "zlib", |_| vec![]),
    ("erlang", "nif_error", |_| vec![Eterm::small(5)]),
    ("erlang", "exit", |_| vec![Eterm::small(6)]),
    ("erlang", "error", |_| vec![Eterm::small(6)]),
    // The arguments given, then none, then what is no list; and what the third argument may say.
    ("erlang", "error", |p| vec![Eterm::small(6), heap::make_list(p, &[Eterm::OK, Eterm::small(7)])]),
    ("erlang", "error", |_| vec![Eterm::small(6), crate::atom!("none")]),
    ("erlang", "error", |p| vec![Eterm::small(6), heap::make_cons(p, Eterm::OK, Eterm::OK)]),
    ("erlang", "error", |p| {
        let map = crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))]);
        let info = heap::make_tuple(p, &[crate::atom!("error_info"), map]);
        vec![Eterm::small(6), heap::make_list(p, &[Eterm::OK]), heap::make_list(p, &[info])]
    }),
    ("erlang", "error", |_| vec![Eterm::small(6), Eterm::NIL, Eterm::OK]),
    ("erlang", "throw", |p| vec![heap::make_tuple(p, &[Eterm::OK, Eterm::small(6)])]),
    ("erlang", "atom_to_list", |_| vec![crate::atom!("commute_table")]),
    ("erlang", "atom_to_list", |_| vec![Eterm::small(1)]),
    ("erlang", "=:=", |p| [1, 1].map(|i| heap::make_tuple(p, &[Eterm::OK, Eterm::small(i)])).to_vec()),
    ("erlang", "=/=", |p| [1, 2].map(|i| heap::make_tuple(p, &[Eterm::OK, Eterm::small(i)])).to_vec()),
    // (Those that may yield, on arguments too short for it: a yield takes the signals that wait, as it says it does.
    // `signals_that_come_while_a_builtin_yields_change_nothing_in_its_answer`.)
    ("erlang", "++", |p| vec![few(p, Eterm::NIL), Eterm::OK]),
    ("erlang", "++", |p| vec![few(p, Eterm::OK), Eterm::NIL]),
    ("lists", "member", |p| vec![heap::make_tuple(p, &[Eterm::OK, Eterm::small(3)]), few(p, Eterm::NIL)]),
    ("lists", "member", |p| vec![Eterm::OK, few(p, Eterm::OK)]),
    ("lists", "reverse", |p| vec![few(p, Eterm::NIL), Eterm::OK]),
    ("lists", "reverse", |p| vec![few(p, Eterm::OK), Eterm::NIL]),
    ("lists", "keyfind", |p| vec![Eterm::small(3), Eterm::small(2), few(p, Eterm::NIL)]),
    ("lists", "keyfind", |p| vec![Eterm::OK, Eterm::small(2), few(p, Eterm::OK)]),
    ("erlang", "length", |p| vec![few(p, Eterm::NIL)]),
    ("erlang", "length", |p| vec![few(p, Eterm::OK)]),
    ("erlang", "integer_to_list", |p| vec![heap::make_bignum(p, true, &[1, 2, 3])]),
    ("erlang", "integer_to_list", |_| vec![Eterm::OK]),
    ("erlang", "--", |p| vec![few(p, Eterm::NIL), few(p, Eterm::NIL)]),
    ("erlang", "--", |p| vec![few(p, Eterm::OK), Eterm::NIL]),
    ("erlang", "bsl", |p| vec![heap::make_bignum(p, true, &[1, 2, 3]), Eterm::small(1000)]),
    ("erlang", "bsl", |_| vec![Eterm::OK, Eterm::small(1)]),
    ("erlang", "bsr", |p| vec![heap::make_bignum(p, true, &[1, 2, 3]), Eterm::small(65)]),
    ("erlang", "bsr", |_| vec![Eterm::small(1), Eterm::OK]),
    ("erlang", "div", |p| vec![heap::make_bignum(p, true, &[1, 2, 3]), heap::make_bignum(p, false, &[4, 5])]),
    ("erlang", "div", |_| vec![Eterm::small(1), Eterm::small(0)]),
    ("maps", "merge", |p| [0, 20].map(|from| numbers(p, from..from + 40)).to_vec()),
    ("maps", "merge", |p| vec![numbers(p, 0..40), Eterm::OK]),
    ("lists", "keymember", |p| vec![Eterm::small(3), Eterm::small(2), few(p, Eterm::NIL)]),
    ("lists", "keymember", |p| vec![Eterm::OK, Eterm::small(2), few(p, Eterm::OK)]),
    ("erlang", "binary_to_list", |p| vec![heap::make_binary(p, &[7; 100])]),
    ("erlang", "binary_to_list", |_| vec![Eterm::OK]),
    ("erlang", "list_to_binary", |p| vec![heap::make_list(p, &[Eterm::small(7); 100])]),
    ("erlang", "list_to_binary", |p| vec![few(p, Eterm::NIL)]),
    ("erlang", "rem", |p| vec![heap::make_bignum(p, true, &[1, 2, 3]), heap::make_bignum(p, false, &[4, 5])]),
    ("erlang", "rem", |_| vec![Eterm::small(1), Eterm::small(0)]),
    ("erlang", "iolist_to_binary", |p| vec![heap::make_list(p, &[Eterm::small(7); 100])]),
    ("erlang", "iolist_to_binary", |p| vec![heap::make_binary(p, &[7; 100])]),
    ("erlang", "iolist_to_binary", |p| vec![few(p, Eterm::NIL)]),
    ("erlang", "integer_to_list", |p| vec![heap::make_bignum(p, true, &[1, 2, 3]), Eterm::small(36)]),
    ("erlang", "integer_to_list", |_| vec![Eterm::small(1), Eterm::small(1)]),
    ("maps", "keys", |p| vec![numbers(p, 0..40)]),
    ("maps", "keys", |_| vec![Eterm::OK]),
    ("maps", "from_list", |p| vec![pairs(p, 40, Eterm::NIL)]),
    ("maps", "from_list", |p| vec![pairs(p, 40, Eterm::OK)]),
    ("lists", "keysearch", |p| vec![Eterm::small(3), Eterm::small(2), few(p, Eterm::NIL)]),
    ("lists", "keysearch", |p| vec![Eterm::OK, Eterm::small(2), few(p, Eterm::OK)]),
    // An atom there is, one there is not, what is no name.
    ("erlang", "list_to_atom", |p| vec![heap::make_charlist(p, "commute_table")]),
    ("erlang", "list_to_atom", |p| vec![heap::make_charlist(p, "commute_new_atom")]),
    ("erlang", "list_to_atom", |p| vec![few(p, Eterm::NIL)]),
    ("erlang", "is_atom", |_| vec![Eterm::OK]),
    ("erlang", "is_atom", |_| vec![Eterm::small(1)]),
    ("erlang", "byte_size", |p| vec![heap::make_binary(p, &[7; 100])]),
    ("erlang", "byte_size", |_| vec![Eterm::OK]),
    ("erlang", "-", |p| vec![heap::make_int_i128(p, 1 << 100)]),
    ("erlang", "-", |_| vec![Eterm::OK]),
    ("erlang", "-", |p| vec![heap::make_int_i128(p, 1 << 100), Eterm::small(-1)]),
    ("erlang", "-", |_| vec![Eterm::small(1), Eterm::OK]),
    ("erlang", "float_to_list", |p| vec![heap::make_float(p, 1.5)]),
    ("erlang", "float_to_list", |_| vec![Eterm::small(1)]),
    ("erts_internal", "binary_to_integer", |p| vec![heap::make_binary(p, b"-12"), Eterm::small(10)]),
    ("erts_internal", "binary_to_integer", |p| vec![heap::make_binary(p, b"x"), Eterm::small(10)]),
    ("ets", "first", |p| vec![rows(p, crate::ets::TableType::Set)]),
    ("ets", "first", |p| vec![rows(p, crate::ets::TableType::OrderedSet)]),
    ("ets", "first", |_| vec![crate::atom!("commute_table")]),
    ("ets", "first", |_| vec![Eterm::OK]),
    ("ets", "first", |p| vec![anothers(p)]),
    ("ets", "next", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::OK]),
    // (The key need not be there: the one after it.)
    ("ets", "next", |p| vec![rows(p, crate::ets::TableType::OrderedSet), Eterm::small(1)]),
    ("ets", "next", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::TRUE]),
    ("ets", "next", |p| vec![anothers(p), Eterm::OK]),
    ("ets", "delete", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::OK]),
    ("ets", "delete", |p| vec![rows(p, crate::ets::TableType::Bag), Eterm::OK]),
    ("ets", "delete", |p| vec![rows(p, crate::ets::TableType::OrderedSet), Eterm::OK]),
    ("ets", "delete", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::TRUE]),
    ("ets", "delete", |p| vec![anothers(p), Eterm::OK]),
    // One of the two rows of a key.
    ("ets", "delete_object", |p| {
        let table = rows(p, crate::ets::TableType::Bag);
        vec![table, heap::make_tuple(p, &[Eterm::OK, Eterm::small(2)])]
    }),
    ("ets", "delete_object", |p| vec![rows(p, crate::ets::TableType::OrderedSet), heap::make_tuple(p, &[Eterm::OK, Eterm::small(2)])]),
    ("ets", "delete_object", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::OK]),
    ("ets", "delete_object", |p| vec![anothers(p), heap::make_tuple(p, &[Eterm::OK])]),
    ("ets", "new", |_| vec![crate::atom!("commute_unnamed"), Eterm::NIL]),
    ("ets", "new", |p| vec![crate::atom!("commute_named"), heap::make_list(p, &[crate::atom!("named_table"), crate::atom!("public")])]),
    ("ets", "new", |p| vec![crate::atom!("commute_table"), heap::make_list(p, &[crate::atom!("named_table")])]),
    ("ets", "new", |_| vec![crate::atom!("commute_unnamed"), Eterm::OK]),
    ("erlang", "make_ref", |_| vec![]),
    ("erlang", "monotonic_time", |_| vec![crate::atom!("second")]),
    ("erlang", "monotonic_time", |_| vec![Eterm::OK]),
    ("erlang", "monotonic_time", |_| vec![Eterm::small(0)]),
    ("ets", "whereis", |_| vec![crate::atom!("commute_table")]),
    ("ets", "whereis", |_| vec![Eterm::OK]),
    ("ets", "whereis", |_| vec![Eterm::small(1)]),
    ("ets", "safe_fixtable", |_| vec![crate::atom!("commute_table"), Eterm::TRUE]),
    ("ets", "safe_fixtable", |_| vec![Eterm::OK, Eterm::OK]),
    ("ets", "safe_fixtable", |_| vec![crate::atom!("commute_table"), Eterm::OK]),
    // (Returns: whose the table is it does not ask, `OTP29_CONFORMANCE.md`.)
    ("ets", "safe_fixtable", |p| vec![anothers(p), Eterm::TRUE]),
    ("erlang", "alias", |_| vec![Eterm::NIL]),
    ("erlang", "alias", |p| vec![heap::make_list(p, &[crate::atom!("reply")])]),
    ("erlang", "alias", |p| vec![heap::make_list(p, &[crate::atom!("priority")])]),
    ("erlang", "alias", |_| vec![Eterm::OK]),
    // A good option before one that is not, and before a tail that is no list.
    ("erlang", "alias", |p| vec![heap::make_list(p, &[crate::atom!("priority"), Eterm::OK])]),
    ("erlang", "alias", |p| vec![heap::make_cons(p, crate::atom!("priority"), Eterm::OK)]),
    ("os", "system_time", |_| vec![crate::atom!("second")]),
    ("os", "system_time", |_| vec![Eterm::OK]),
    ("os", "system_time", |_| vec![Eterm::small(0)]),
    ("maps", "remove", |p| {
        let m = crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1)), (Eterm::TRUE, Eterm::small(2))]);
        vec![Eterm::OK, m]
    }),
    ("maps", "remove", |p| {
        let pairs: Vec<_> = (0..100).map(|i| (Eterm::small(i), Eterm::small(i))).collect();
        vec![Eterm::small(50), crate::map::from_pairs(p, &pairs)]
    }),
    ("maps", "remove", |p| vec![Eterm::FALSE, crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("maps", "remove", |_| vec![Eterm::OK, Eterm::small(1)]),
    ("ets", "insert", |p| vec![crate::atom!("commute_table"), heap::make_tuple(p, &[Eterm::OK, Eterm::small(7)])]),
    ("ets", "insert", |_| vec![crate::atom!("commute_table"), Eterm::OK]),
    ("ets", "insert", |p| {
        let rows = [1, 2].map(|i| heap::make_tuple(p, &[Eterm::small(i), Eterm::OK]));
        vec![crate::atom!("commute_table"), heap::make_list(p, &rows)]
    }),
    // A row, then what is none.
    ("ets", "insert", |p| {
        let row = heap::make_tuple(p, &[Eterm::small(1), Eterm::OK]);
        vec![crate::atom!("commute_table"), heap::make_list(p, &[row, Eterm::OK])]
    }),
    ("ets", "insert", |p| {
        let row = heap::make_tuple(p, &[Eterm::small(1), Eterm::OK]);
        vec![crate::atom!("commute_table"), heap::make_cons(p, row, Eterm::OK)]
    }),
    // Their key is the second element: a row, then a tuple too short to have it.
    ("ets", "insert", |p| {
        let name = crate::atom!("commute_second");
        let opts = crate::ets::TableOpts { named_table: true, keypos: 2, ..Default::default() };
        crate::ets::new_table(name.0, opts, p.pid().0).unwrap();
        let row = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
        let short = heap::make_tuple(p, &[Eterm::OK]);
        vec![name, heap::make_list(p, &[row, short])]
    }),
    ("ets", "insert", |p| vec![Eterm::TRUE, heap::make_tuple(p, &[Eterm::OK])]),
    ("ets", "insert", |p| vec![anothers(p), heap::make_tuple(p, &[Eterm::OK])]),
    ("ets", "member", |_| vec![crate::atom!("commute_table"), Eterm::OK]),
    ("ets", "member", |_| vec![Eterm::OK, Eterm::OK]),
    ("ets", "member", |p| vec![anothers(p), Eterm::OK]),
    ("ets", "member", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::OK]),
    // A set, a table with several rows of a key, an ordered one; a key that is not there, no table.
    ("ets", "lookup", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::OK]),
    ("ets", "lookup", |p| vec![rows(p, crate::ets::TableType::Bag), Eterm::OK]),
    ("ets", "lookup", |p| vec![rows(p, crate::ets::TableType::OrderedSet), Eterm::OK]),
    ("ets", "lookup", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::TRUE]),
    ("ets", "lookup", |_| vec![Eterm::OK, Eterm::OK]),
    ("ets", "lookup", |p| vec![anothers(p), Eterm::OK]),
    ("ets", "lookup_element", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::OK, Eterm::small(2)]),
    ("ets", "lookup_element", |p| vec![rows(p, crate::ets::TableType::Bag), Eterm::OK, Eterm::small(2)]),
    ("ets", "lookup_element", |p| vec![rows(p, crate::ets::TableType::OrderedSet), Eterm::OK, Eterm::small(2)]),
    ("ets", "lookup_element", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::OK, Eterm::small(9)]),
    ("ets", "lookup_element", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::TRUE, Eterm::small(2)]),
    ("ets", "lookup_element", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::OK, Eterm::OK]),
    ("ets", "lookup_element", |_| vec![Eterm::OK, Eterm::OK, Eterm::small(2)]),
    ("ets", "lookup_element", |p| vec![anothers(p), Eterm::OK, Eterm::small(2)]),
    // The first row of the key has such an element, the second has not.
    ("ets", "lookup_element", |p| {
        let table = rows(p, crate::ets::TableType::Bag);
        let longer = heap::make_tuple(p, &[Eterm::OK, Eterm::small(3), Eterm::small(4)]);
        crate::ets::whereis(table.0).unwrap().insert(p.pid().0, &[longer.0]).unwrap();
        vec![table, Eterm::OK, Eterm::small(3)]
    }),
    // A value that lies in the term itself, one that is borrowed, one more once something is borrowed; none.
    ("persistent_term", "get", |_| vec![Eterm::OK]),
    ("persistent_term", "get", |p| vec![stored(p, 1)]),
    ("persistent_term", "get", |p| {
        let key = stored(p, 1);
        crate::ets::pterm::get_for_process(p, key).unwrap();
        vec![stored(p, 2)]
    }),
    // The value it has borrowed is replaced, and the request to give the old one back waits: the new value, another.
    ("persistent_term", "get", |p| vec![replaced(p)]),
    ("persistent_term", "get", |p| {
        replaced(p);
        vec![stored(p, 2)]
    }),
    ("persistent_term", "get", |_| vec![Eterm::TRUE]),
    ("persistent_term", "get", |p| vec![stored(p, 1), Eterm::FALSE]),
    ("persistent_term", "get", |_| vec![Eterm::TRUE, Eterm::FALSE]),
    ("persistent_term", "put", |p| vec![Eterm::OK, heap::make_tuple(p, &[Eterm::OK, Eterm::small(7)])]),
    // It replaces a value that no process has borrowed.
    ("persistent_term", "put", |p| {
        let old = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
        crate::ets::pterm::put_term(None, Eterm::OK, old, false);
        vec![Eterm::OK, heap::make_tuple(p, &[Eterm::OK, Eterm::small(2)])]
    }),
    // One that the caller itself has borrowed.
    ("persistent_term", "put", |p| {
        let old = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
        crate::ets::pterm::put_term(None, Eterm::OK, old, false);
        crate::ets::pterm::get_for_process(p, Eterm::OK).unwrap();
        assert!(p.literal_borrower);
        vec![Eterm::OK, heap::make_tuple(p, &[Eterm::OK, Eterm::small(3)])]
    }),
    // The caller's own name, another's, one that nobody has, what is no name.
    ("erlang", "whereis", |p| {
        assert!(scheduler::register_name(crate::atom!("commute_name"), p.pid()));
        vec![crate::atom!("commute_name")]
    }),
    ("erlang", "whereis", |_| {
        assert!(scheduler::register_name(crate::atom!("commute_name"), idle_process()));
        vec![crate::atom!("commute_name")]
    }),
    ("erlang", "whereis", |_| vec![Eterm::OK]),
    ("erlang", "whereis", |_| vec![Eterm::small(1)]),
    // A term on the heap, under a plain key and under one that is read; none.
    ("erlang", "get", |_| vec![Eterm::small(1)]),
    ("erlang", "get", |p| {
        let [key, same] = [0; 2].map(|_| crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))]));
        p.dict.put(key, Eterm::small(7));
        vec![same]
    }),
    ("erlang", "get", |_| vec![Eterm::FALSE]),
    ("erlang", "node", |_| vec![]),
    ("erlang", "nodes", |_| vec![]),
    ("erlang", "node", |p| vec![p.pid()]),
    ("erlang", "node", |p| vec![crate::term::make_ext_pid(p, crate::atom!("far@host"), 1, 0, 1)]),
    ("erlang", "node", |_| vec![Eterm::OK]),
    ("erlang", "band", |p| vec![heap::make_int_i128(p, 1 << 100), Eterm::small(-1)]),
    ("erlang", "band", |_| vec![Eterm::small(1), Eterm::OK]),
    ("erlang", "bor", |p| vec![heap::make_int_i128(p, 1 << 100), Eterm::small(1)]),
    ("erlang", "bor", |_| vec![Eterm::OK, Eterm::small(1)]),
    ("erlang", "bxor", |p| vec![heap::make_int_i128(p, 1 << 100), Eterm::small(-1)]),
    ("erlang", "bxor", |p| vec![heap::make_float(p, 1.0), Eterm::small(1)]),
    // A term on the heap; what is no list with a head.
    ("erlang", "hd", |p| {
        let head = heap::make_tuple(p, &[Eterm::OK, Eterm::small(3)]);
        vec![heap::make_list(p, &[head, Eterm::small(4)])]
    }),
    ("erlang", "hd", |_| vec![Eterm::NIL]),
    ("erlang", "self", |_| vec![]),
    ("erlang", "element", |p| vec![Eterm::small(1), heap::make_tuple(p, &[Eterm::OK, Eterm::small(3)])]),
    ("erlang", "element", |p| vec![Eterm::small(0), heap::make_tuple(p, &[Eterm::OK])]),
    ("erlang", "map_get", |p| vec![Eterm::OK, crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("erlang", "map_get", |_| vec![Eterm::OK, Eterm::NIL]),
    ("erlang", ">=", |_| vec![Eterm::small(2), Eterm::small(2)]),
    ("maps", "find", |p| vec![Eterm::OK, crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("maps", "find", |_| vec![Eterm::OK, Eterm::NIL]),
    ("erlang", "is_map_key", |p| vec![Eterm::OK, crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("erlang", "is_map_key", |_| vec![Eterm::OK, Eterm::NIL]),
    ("erlang", "map_size", |p| vec![crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("erlang", "map_size", |_| vec![Eterm::OK]),
    ("maps", "put", |p| vec![Eterm::OK, Eterm::small(2), crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("maps", "put", |_| vec![Eterm::OK, Eterm::small(2), Eterm::NIL]),
    ("erlang", "tuple_size", |p| vec![heap::make_tuple(p, &[Eterm::OK])]),
    ("erlang", "tuple_size", |_| vec![Eterm::OK]),
    ("erlang", "max", |_| vec![Eterm::small(2), Eterm::small(3)]),
    ("erlang", "min", |_| vec![Eterm::small(2), Eterm::small(3)]),
    ("maps", "take", |p| vec![Eterm::OK, crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("maps", "take", |_| vec![Eterm::OK, Eterm::NIL]),
    // `Send`, by destination and message: to others, while signals of every kind arrive.
    ("a send", "to a process", |p| vec![idle_process(), a_message(p)]),
    ("a send", "to a name", |p| {
        let name = crate::atom!("commute_name");
        assert!(scheduler::register_name(name, idle_process()));
        vec![name, a_message(p)]
    }),
    ("a send", "to a process that is gone", |p| vec![Eterm::from_pid(u64::MAX >> 10), a_message(p)]),
    ("a send", "to a name nobody has", |p| vec![Eterm::OK, a_message(p)]),
    // And to itself, or to a port that does not take the message and says so to its owner.
    ("a send to itself", "by pid", |p| vec![p.pid(), a_message(p)]),
    ("a send to itself", "by name", |p| {
        let name = crate::atom!("commute_name");
        assert!(scheduler::register_name(name, p.pid()));
        vec![name, a_message(p)]
    }),
    ("a send to itself", "by an alias gone with its first message", |p| {
        let id = p.aliases[0].0;
        vec![heap::make_ref(p, id, p.id), a_message(p)]
    }),
    ("a send to itself", "by a priority alias", |p| {
        let id = p.aliases[1].0;
        vec![heap::make_ref(p, id, p.id), a_message(p)]
    }),
    // The port answers its owner: a message that asks for nothing would have it send an exit signal instead (`badsig`).
    ("a send to itself", "through a port", |p| {
        let connect = heap::make_tuple(p, &[crate::atom!("connect"), p.pid()]);
        vec![Eterm::from_port(p.ports[0]), heap::make_tuple(p, &[p.pid(), connect])]
    }),
    ("erlang", "+", |_| vec![Eterm::small(2), Eterm::small(3)]),
    ("erlang", "+", |_| vec![Eterm::OK, Eterm::small(1)]),
    ("erlang", "*", |_| vec![Eterm::small(2), Eterm::small(3)]),
    ("erlang", "*", |_| vec![Eterm::OK, Eterm::small(2)]),
    ("erlang", "not", |_| vec![Eterm::TRUE]),
    ("erlang", "not", |_| vec![Eterm::small(1)]),
    ("erlang", "split_binary", |p| vec![heap::make_binary(p, b"abcd"), Eterm::small(2)]),
    ("erlang", "split_binary", |_| vec![Eterm::OK, Eterm::small(0)]),
    ("ets", "take", |_| vec![crate::atom!("not_a_table"), Eterm::OK]),
    ("erlang", "abs", |_| vec![Eterm::small(-3)]),
    ("erlang", "abs", |_| vec![Eterm::OK]),
    ("erlang", "monotonic_time", |_| vec![]),
    ("ets", "info", |_| vec![crate::atom!("not_a_table"), crate::atom!("size")]),
    ("ets", "info", |_| vec![Eterm::small(1), crate::atom!("size")]),
    ("erlang", "tl", |p| vec![heap::make_list(p, &[Eterm::small(1), Eterm::small(2)])]),
    ("erlang", "tl", |_| vec![Eterm::NIL]),
    ("erlang", "bit_size", |p| vec![heap::make_binary(p, b"ab")]),
    ("erlang", "bit_size", |_| vec![Eterm::OK]),
    ("erlang", "setelement", |p| vec![Eterm::small(2), heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)]), Eterm::small(9)]),
    ("erlang", "setelement", |_| vec![Eterm::small(0), Eterm::OK, Eterm::OK]),
    ("maps", "is_key", |_| vec![Eterm::OK, Eterm::NIL]),
    ("maps", "update", |_| vec![Eterm::OK, Eterm::small(1), Eterm::NIL]),
    ("erlang", "bnot", |_| vec![Eterm::small(5)]),
    ("erlang", "bnot", |_| vec![Eterm::OK]),
    ("erlang", "and", |_| vec![Eterm::TRUE, Eterm::FALSE]),
    ("erlang", "and", |_| vec![Eterm::small(1), Eterm::TRUE]),
    ("erlang", "or", |_| vec![Eterm::FALSE, Eterm::TRUE]),
    ("erlang", "or", |_| vec![Eterm::small(1), Eterm::FALSE]),
    ("erlang", "xor", |_| vec![Eterm::TRUE, Eterm::FALSE]),
    ("erlang", "xor", |_| vec![Eterm::small(1), Eterm::FALSE]),
    ("erlang", "float", |_| vec![Eterm::small(3)]),
    ("erlang", "float", |_| vec![Eterm::OK]),
    ("erlang", "trunc", |p| vec![heap::make_float(p, 3.7)]),
    ("erlang", "trunc", |_| vec![Eterm::OK]),
    ("erlang", "round", |p| vec![heap::make_float(p, 3.7)]),
    ("erlang", "round", |_| vec![Eterm::OK]),
    ("erlang", "ceil", |p| vec![heap::make_float(p, 3.2)]),
    ("erlang", "ceil", |_| vec![Eterm::OK]),
    ("erlang", "floor", |p| vec![heap::make_float(p, 3.7)]),
    ("erlang", "floor", |_| vec![Eterm::OK]),
    ("erlang", "size", |p| vec![heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])]),
    ("erlang", "size", |_| vec![Eterm::OK]),
    ("erlang", "==", |p| vec![Eterm::small(1), heap::make_float(p, 1.0)]),
    ("erlang", "/=", |_| vec![Eterm::small(1), Eterm::small(2)]),
    ("erlang", "<", |_| vec![Eterm::small(1), Eterm::small(2)]),
    ("erlang", "=<", |_| vec![Eterm::small(2), Eterm::small(1)]),
    ("erlang", ">", |_| vec![Eterm::small(2), Eterm::small(1)]),
    ("erlang", "is_binary", |p| vec![heap::make_binary(p, b"ab")]),
    ("erlang", "is_bitstring", |p| vec![heap::make_binary(p, b"ab")]),
    ("erlang", "is_boolean", |_| vec![Eterm::TRUE]),
    ("erlang", "is_float", |p| vec![heap::make_float(p, 1.5)]),
    ("erlang", "is_function", |_| vec![Eterm::OK]),
    ("erlang", "is_integer", |_| vec![Eterm::small(42)]),
    ("erlang", "is_list", |_| vec![Eterm::NIL]),
    ("erlang", "is_map", |p| vec![crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("erlang", "is_number", |p| vec![heap::make_float(p, 1.5)]),
    ("erlang", "is_pid", |p| vec![p.pid()]),
    ("erlang", "is_port", |_| vec![Eterm::OK]),
    ("erlang", "is_reference", |p| vec![heap::make_ref(p, 1, p.id)]),
    ("erlang", "is_tuple", |p| vec![heap::make_tuple(p, &[Eterm::OK])]),
    ("erlang", "is_function", |_| vec![Eterm::OK, Eterm::small(1)]),
    ("erlang", "is_function", |_| vec![Eterm::OK, Eterm::small(-1)]),
    ("erlang", "is_record", |p| vec![heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]), Eterm::OK]),
    ("erlang", "is_record", |p| vec![heap::make_tuple(p, &[Eterm::OK]), Eterm::small(1)]),
    ("erlang", "is_record", |p| vec![heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]), Eterm::OK, Eterm::small(2)]),
    ("erlang", "is_record", |p| vec![heap::make_tuple(p, &[Eterm::OK]), Eterm::small(1), Eterm::small(2)]),
    ("erlang", "is_integer", |_| vec![Eterm::small(5), Eterm::small(1), Eterm::small(10)]),
    ("erlang", "is_integer", |_| vec![Eterm::small(5), Eterm::OK, Eterm::small(10)]),
    ("erlang", "+", |_| vec![Eterm::small(7)]),
    ("erlang", "+", |_| vec![Eterm::OK]),
    ("erlang", "/", |_| vec![Eterm::small(6), Eterm::small(2)]),
    ("erlang", "/", |_| vec![Eterm::small(1), Eterm::small(0)]),
    ("erlang", "binary_part", |p| vec![heap::make_binary(p, b"abcd"), Eterm::small(1), Eterm::small(2)]),
    ("erlang", "binary_part", |p| vec![heap::make_binary(p, b"abcd"), Eterm::small(99), Eterm::small(1)]),
    ("erlang", "insert_element", |p| vec![Eterm::small(1), heap::make_tuple(p, &[Eterm::small(2)]), Eterm::small(1)]),
    ("erlang", "insert_element", |p| vec![Eterm::small(0), heap::make_tuple(p, &[Eterm::OK]), Eterm::small(1)]),
    ("erlang", "delete_element", |p| vec![Eterm::small(1), heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])]),
    ("erlang", "delete_element", |p| vec![Eterm::small(0), heap::make_tuple(p, &[Eterm::OK])]),
    ("maps", "get", |p| vec![Eterm::OK, crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("maps", "get", |p| vec![Eterm::small(99), crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("binary", "first", |p| vec![heap::make_binary(p, b"ab")]),
    ("binary", "first", |p| vec![heap::make_binary(p, b"")]),
    ("binary", "last", |p| vec![heap::make_binary(p, b"ab")]),
    ("binary", "last", |p| vec![heap::make_binary(p, b"")]),
    ("binary", "at", |p| vec![heap::make_binary(p, b"ab"), Eterm::small(1)]),
    ("binary", "at", |p| vec![heap::make_binary(p, b"ab"), Eterm::small(99)]),
    ("binary", "part", |p| vec![heap::make_binary(p, b"abcd"), heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])]),
    ("binary", "part", |p| vec![heap::make_binary(p, b"abcd"), heap::make_tuple(p, &[Eterm::small(99), Eterm::small(1)])]),
    ("binary", "part", |p| vec![heap::make_binary(p, b"abcd"), Eterm::small(1), Eterm::small(2)]),
    ("binary", "part", |p| vec![heap::make_binary(p, b"abcd"), Eterm::small(99), Eterm::small(1)]),
    ("erts_internal", "cmp_term", |_| vec![Eterm::small(1), Eterm::small(2)]),
    ("math", "sqrt", |_| vec![Eterm::small(4)]),
    ("math", "sqrt", |_| vec![Eterm::small(-1)]),
    ("math", "floor", |p| vec![heap::make_float(p, 3.7)]),
    ("math", "floor", |_| vec![Eterm::OK]),
    ("math", "ceil", |p| vec![heap::make_float(p, 3.2)]),
    ("math", "ceil", |_| vec![Eterm::OK]),
    ("math", "log", |_| vec![Eterm::small(1)]),
    ("math", "log", |_| vec![Eterm::small(0)]),
    ("math", "log2", |_| vec![Eterm::small(4)]),
    ("math", "log2", |_| vec![Eterm::small(0)]),
    ("math", "log10", |_| vec![Eterm::small(100)]),
    ("math", "log10", |_| vec![Eterm::small(0)]),
    ("math", "exp", |_| vec![Eterm::small(0)]),
    ("math", "exp", |_| vec![Eterm::OK]),
    ("math", "pow", |_| vec![Eterm::small(2), Eterm::small(3)]),
    ("math", "pow", |_| vec![Eterm::OK, Eterm::small(2)]),
    ("erlang", "binary_part", |p| vec![heap::make_binary(p, b"abcd"), heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])]),
    ("erlang", "binary_part", |p| vec![heap::make_binary(p, b"abcd"), heap::make_tuple(p, &[Eterm::small(99), Eterm::small(1)])]),
    ("erlang", "float_to_binary", |p| vec![heap::make_float(p, 1.5)]),
    ("erlang", "float_to_binary", |_| vec![Eterm::OK]),
    ("erlang", "float_to_binary", |p| { let d = heap::make_tuple(p, &[crate::atom!("decimals"), Eterm::small(1)]); vec![heap::make_float(p, 1.5), heap::make_list(p, &[d])] }),
    ("erlang", "float_to_binary", |_| vec![Eterm::OK, Eterm::NIL]),
    ("erlang", "float_to_list", |p| { let d = heap::make_tuple(p, &[crate::atom!("decimals"), Eterm::small(1)]); vec![heap::make_float(p, 1.5), heap::make_list(p, &[d])] }),
    ("erlang", "float_to_list", |_| vec![Eterm::OK, Eterm::NIL]),
    ("erlang", "binary_to_float", |p| vec![heap::make_binary(p, b"1.5")]),
    ("erlang", "binary_to_float", |_| vec![Eterm::OK]),
    ("erlang", "list_to_float", |p| vec![heap::make_charlist(p, "1.5")]),
    ("erlang", "list_to_float", |_| vec![Eterm::OK]),
    ("erts_internal", "time_unit", |_| vec![]),
    ("erts_internal", "perf_counter_unit", |_| vec![]),
    ("erlang", "integer_to_binary", |_| vec![Eterm::small(42)]),
    ("erlang", "integer_to_binary", |_| vec![Eterm::OK]),
    ("erlang", "integer_to_binary", |_| vec![Eterm::small(255), Eterm::small(16)]),
    ("erlang", "integer_to_binary", |_| vec![Eterm::small(255), Eterm::small(1)]),
    ("erlang", "atom_to_binary", |_| vec![Eterm::OK, crate::atom!("utf8")]),
    ("erlang", "atom_to_binary", |_| vec![Eterm::small(1), crate::atom!("utf8")]),
    ("binary", "encode_unsigned", |_| vec![Eterm::small(258)]),
    ("binary", "encode_unsigned", |_| vec![Eterm::small(-1)]),
    ("binary", "encode_unsigned", |_| vec![Eterm::small(258), crate::atom!("little")]),
    ("binary", "encode_unsigned", |_| vec![Eterm::small(258), Eterm::OK]),
    ("binary", "decode_unsigned", |p| vec![heap::make_binary(p, &[1, 2])]),
    ("binary", "decode_unsigned", |_| vec![Eterm::OK]),
    ("binary", "decode_unsigned", |p| vec![heap::make_binary(p, &[2, 1]), crate::atom!("little")]),
    ("binary", "decode_unsigned", |_| vec![Eterm::OK, crate::atom!("little")]),
    ("binary", "referenced_byte_size", |p| vec![heap::make_binary(p, b"abcd")]),
    ("binary", "referenced_byte_size", |_| vec![Eterm::OK]),
    ("unicode", "bin_is_7bit", |p| vec![heap::make_binary(p, b"abc")]),
    ("unicode", "bin_is_7bit", |_| vec![Eterm::OK]),
    ("erlang", "binary_to_atom", |p| vec![heap::make_binary(p, b"ok"), crate::atom!("utf8")]),
    ("erlang", "binary_to_atom", |_| vec![Eterm::OK, crate::atom!("utf8")]),
    ("erlang", "binary_to_existing_atom", |p| vec![heap::make_binary(p, b"ok"), crate::atom!("utf8")]),
    ("erlang", "binary_to_existing_atom", |_| vec![Eterm::OK, crate::atom!("utf8")]),
    ("erlang", "list_to_existing_atom", |p| vec![heap::make_charlist(p, "ok")]),
    ("erlang", "list_to_existing_atom", |_| vec![Eterm::OK]),
    ("erlang", "system_time", |_| vec![]),
    ("erlang", "system_time", |_| vec![crate::atom!("second")]),
    ("erlang", "system_time", |_| vec![Eterm::OK]),
    ("os", "system_time", |_| vec![]),
    ("erlang", "timestamp", |_| vec![]),
    ("erlang", "time_offset", |_| vec![]),
    ("erlang", "time_offset", |_| vec![crate::atom!("second")]),
    ("erlang", "time_offset", |_| vec![Eterm::OK]),
    ("os", "timestamp", |_| vec![]),
    ("os", "perf_counter", |_| vec![]),
    ("erlang", "iolist_size", |p| vec![heap::make_binary(p, b"abc")]),
    ("erlang", "iolist_size", |_| vec![Eterm::OK]),
    ("erlang", "iolist_to_iovec", |p| vec![heap::make_binary(p, b"abc")]),
    ("erlang", "iolist_to_iovec", |_| vec![Eterm::OK]),
    ("binary", "list_to_bin", |p| vec![heap::make_charlist(p, "abc")]),
    ("binary", "list_to_bin", |_| vec![Eterm::OK]),
    ("erlang", "binary_to_list", |p| vec![heap::make_binary(p, b"abcd"), Eterm::small(2), Eterm::small(3)]),
    ("erlang", "binary_to_list", |p| vec![heap::make_binary(p, b"abcd"), Eterm::small(3), Eterm::small(2)]),
    ("erlang", "bitstring_to_list", |p| vec![heap::make_binary(p, &[1, 2])]),
    ("erlang", "bitstring_to_list", |_| vec![Eterm::OK]),
    ("maps", "values", |p| vec![crate::map::from_pairs(p, &[(Eterm::OK, Eterm::small(1))])]),
    ("maps", "values", |_| vec![Eterm::OK]),
    ("erlang", "md5", |p| vec![heap::make_binary(p, b"abc")]),
    ("erlang", "md5", |_| vec![Eterm::OK]),
    ("erlang", "crc32", |p| vec![heap::make_binary(p, b"abc")]),
    ("erlang", "crc32", |_| vec![Eterm::OK]),
    ("erlang", "crc32", |p| vec![Eterm::small(0), heap::make_binary(p, b"abc")]),
    ("erlang", "crc32", |p| vec![Eterm::OK, heap::make_binary(p, b"abc")]),
    ("erlang", "adler32", |p| vec![heap::make_binary(p, b"abc")]),
    ("erlang", "adler32", |_| vec![Eterm::OK]),
    ("erlang", "adler32", |p| vec![Eterm::small(1), heap::make_binary(p, b"abc")]),
    ("erlang", "adler32", |p| vec![Eterm::OK, heap::make_binary(p, b"abc")]),
    ("erlang", "tuple_to_list", |p| vec![heap::make_tuple(p, &[Eterm::small(1), Eterm::small(2)])]),
    ("erlang", "tuple_to_list", |_| vec![Eterm::OK]),
    ("erlang", "unique_integer", |_| vec![]),
    ("erlang", "get", |_| vec![]),
    ("ets", "is_compiled_ms", |_| vec![Eterm::OK]),
    ("maps", "from_keys", |p| vec![heap::make_list(p, &[Eterm::OK]), Eterm::small(1)]),
    ("maps", "from_keys", |_| vec![Eterm::OK, Eterm::small(1)]),
    ("erlang", "make_tuple", |_| vec![Eterm::small(2), Eterm::OK]),
    ("erlang", "make_tuple", |_| vec![Eterm::OK, Eterm::OK]),
    ("erlang", "make_tuple", |p| { let pair = heap::make_tuple(p, &[Eterm::small(2), Eterm::small(9)]); vec![Eterm::small(3), Eterm::OK, heap::make_list(p, &[pair])] }),
    ("erlang", "make_tuple", |_| vec![Eterm::small(3), Eterm::OK, Eterm::OK]),
    ("binary", "copy", |p| vec![heap::make_binary(p, b"ab")]),
    ("binary", "copy", |_| vec![Eterm::OK]),
    ("binary", "copy", |p| vec![heap::make_binary(p, b"ab"), Eterm::small(3)]),
    ("binary", "copy", |_| vec![Eterm::OK, Eterm::small(3)]),
    ("erlang", "phash2", |_| vec![Eterm::small(1)]),
    ("erlang", "phash2", |_| vec![Eterm::small(1), Eterm::small(100)]),
    ("erlang", "phash2", |_| vec![Eterm::small(1), Eterm::OK]),
    ("erlang", "phash", |_| vec![Eterm::small(1), Eterm::small(100)]),
    ("erlang", "phash", |_| vec![Eterm::small(1), Eterm::OK]),
    ("erlang", "external_size", |_| vec![Eterm::OK]),
    ("erlang", "external_size", |_| vec![Eterm::OK, Eterm::NIL]),
    ("erlang", "external_size", |_| vec![Eterm::OK, Eterm::OK]),
    ("ets", "info", |_| vec![crate::atom!("commute_table")]),
    ("ets", "info", |_| vec![Eterm::small(1)]),
    ("ets", "last", |p| vec![rows(p, crate::ets::TableType::OrderedSet)]),
    ("ets", "last", |_| vec![Eterm::OK]),
    ("ets", "prev", |p| vec![rows(p, crate::ets::TableType::OrderedSet), Eterm::OK]),
    ("ets", "prev", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::TRUE]),
    ("ets", "first_lookup", |p| vec![rows(p, crate::ets::TableType::OrderedSet)]),
    ("ets", "first_lookup", |_| vec![Eterm::OK]),
    ("ets", "last_lookup", |p| vec![rows(p, crate::ets::TableType::OrderedSet)]),
    ("ets", "last_lookup", |_| vec![Eterm::OK]),
    ("ets", "next_lookup", |p| vec![rows(p, crate::ets::TableType::OrderedSet), Eterm::small(1)]),
    ("ets", "next_lookup", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::TRUE]),
    ("ets", "prev_lookup", |p| vec![rows(p, crate::ets::TableType::OrderedSet), Eterm::OK]),
    ("ets", "prev_lookup", |p| vec![rows(p, crate::ets::TableType::Set), Eterm::TRUE]),
    ("ets", "rename", |_| vec![Eterm::OK, crate::atom!("commute_rn_bad")]),
    ("ets", "setopts", |_| vec![Eterm::OK, Eterm::NIL]),
    ("atomics", "get", |_| vec![Eterm::OK, Eterm::small(1)]),
    ("atomics", "put", |_| vec![Eterm::OK, Eterm::small(1), Eterm::small(7)]),
    ("atomics", "add", |_| vec![Eterm::OK, Eterm::small(1), Eterm::small(3)]),
    ("atomics", "add_get", |_| vec![Eterm::OK, Eterm::small(1), Eterm::small(3)]),
    ("atomics", "exchange", |_| vec![Eterm::OK, Eterm::small(1), Eterm::small(9)]),
    ("erts_internal", "counters_get", |_| vec![Eterm::OK, Eterm::small(1)]),
    ("erts_internal", "counters_put", |_| vec![Eterm::OK, Eterm::small(1), Eterm::small(5)]),
    ("ets", "insert_new", |_| vec![Eterm::OK, Eterm::OK]),
    ("ets", "update_counter", |_| vec![Eterm::OK, Eterm::OK, Eterm::small(1)]),
    ("ets", "update_element", |_| vec![Eterm::OK, Eterm::OK, Eterm::NIL]),
    ("ets", "slot", |_| vec![Eterm::OK, Eterm::small(0)]),
    ("ets", "match_spec_compile", |_| vec![Eterm::NIL]),
    ("ets", "match_spec_compile", |_| vec![Eterm::OK]),
    ("erts_internal", "counters_add", |_| vec![Eterm::OK, Eterm::small(1), Eterm::small(2)]),
    ("erts_internal", "map_next", |_| vec![Eterm::small(0), Eterm::OK, crate::atom!("iterator")]),
    ("erlang", "unique_integer", |_| vec![Eterm::NIL]),
    ("erlang", "unique_integer", |_| vec![Eterm::OK]),
    ("erlang", "append_element", |p| vec![heap::make_tuple(p, &[Eterm::small(1)]), Eterm::small(2)]),
    ("erlang", "append_element", |_| vec![Eterm::OK, Eterm::small(2)]),
    ("erlang", "decode_packet", |p| vec![crate::atom!("raw"), heap::make_binary(p, b"a"), Eterm::NIL]),
    ("erlang", "decode_packet", |_| vec![crate::atom!("raw"), Eterm::OK, Eterm::NIL]),
    ("binary", "split", |p| vec![heap::make_binary(p, b"a,b"), heap::make_binary(p, b",")]),
    ("binary", "split", |_| vec![Eterm::OK, Eterm::OK]),
    ("binary", "split", |p| vec![heap::make_binary(p, b"a,b"), heap::make_binary(p, b","), Eterm::NIL]),
    ("binary", "split", |_| vec![Eterm::OK, Eterm::OK, Eterm::OK]),
    ("binary", "match", |p| vec![heap::make_binary(p, b"a,b"), heap::make_binary(p, b",")]),
    ("binary", "match", |_| vec![Eterm::OK, Eterm::OK]),
    ("binary", "match", |p| vec![heap::make_binary(p, b"a,b"), heap::make_binary(p, b","), Eterm::NIL]),
    ("binary", "match", |_| vec![Eterm::OK, Eterm::OK, Eterm::OK]),
    ("binary", "matches", |p| vec![heap::make_binary(p, b"a,b"), heap::make_binary(p, b",")]),
    ("binary", "matches", |_| vec![Eterm::OK, Eterm::OK]),
    ("binary", "matches", |p| vec![heap::make_binary(p, b"a,b"), heap::make_binary(p, b","), Eterm::NIL]),
    ("binary", "matches", |_| vec![Eterm::OK, Eterm::OK, Eterm::OK]),
    ("binary", "compile_pattern", |p| vec![heap::make_binary(p, b"a")]),
    ("binary", "compile_pattern", |_| vec![Eterm::small(123)]),
    ("ets", "match_spec_run_r", |p| { let b = heap::make_list(p, &[Eterm::TRUE]); let r = heap::make_tuple(p, &[crate::atom!("_"), Eterm::NIL, b]); let l = heap::make_list(p, &[r]); let ms = crate::bif_ext::ets_match_spec_compile(p, &[l]).unwrap(); let xs = heap::make_list(p, &[Eterm::small(1)]); vec![xs, ms, Eterm::NIL] }),
    ("ets", "match_spec_run_r", |_| vec![Eterm::small(123), Eterm::OK, Eterm::NIL]),
    ("erlang", "term_to_binary", |_| vec![Eterm::OK]),
    ("erlang", "term_to_binary", |_| vec![Eterm::OK, Eterm::NIL]),
    ("erlang", "term_to_binary", |_| vec![Eterm::OK, Eterm::OK]),
    ("erlang", "term_to_iovec", |_| vec![Eterm::OK]),
    ("erlang", "term_to_iovec", |_| vec![Eterm::OK, Eterm::NIL]),
    ("erlang", "term_to_iovec", |_| vec![Eterm::OK, Eterm::OK]),
    ("erlang", "system_info", |_| vec![crate::atom!("wordsize")]),
    ("erlang", "system_info", |_| vec![Eterm::small(123)]),
    ("os", "getenv", |p| vec![heap::make_charlist(p, "PATH")]),
    ("os", "getenv", |_| vec![Eterm::small(123)]),
    ("erlang", "module_loaded", |_| vec![crate::atom!("erlang")]),
    ("erlang", "module_loaded", |_| vec![Eterm::small(123)]),
    ("file", "native_name_encoding", |_| vec![]),
    ("erlang", "registered", |_| vec![]),
    ("erlang", "processes", |_| vec![]),
    ("erlang", "ports", |_| vec![]),
    ("erlang", "has_prepared_code_on_load", |_| vec![crate::atom!("erlang")]),
    ("erlang", "has_prepared_code_on_load", |_| vec![Eterm::small(123)]),
    ("erlang", "display_string", |p| vec![crate::atom!("stdout"), heap::make_charlist(p, "")]),
    ("erlang", "display_string", |_| vec![Eterm::small(123), Eterm::OK]),
    ("erlang", "list_to_tuple", |p| vec![heap::make_list(p, &[Eterm::small(1), Eterm::small(2)])]),
    ("erlang", "list_to_tuple", |_| vec![Eterm::OK]),
    ("unicode", "characters_to_list", |p| vec![heap::make_binary(p, b"hi"), crate::atom!("utf8")]),
    ("unicode", "characters_to_list", |_| vec![Eterm::OK, crate::atom!("utf8")]),
    ("erlang", "function_exported", |_| vec![crate::atom!("erlang"), crate::atom!("length"), Eterm::small(1)]),
    ("erlang", "function_exported", |_| vec![Eterm::small(123), crate::atom!("length"), Eterm::small(1)]),
    ("unicode", "characters_to_binary", |p| vec![heap::make_charlist(p, "hi"), crate::atom!("utf8")]),
    ("unicode", "characters_to_binary", |_| vec![Eterm::OK, crate::atom!("utf8")]),
    ("erlang", "pid_to_list", |p| vec![p.pid()]),
    ("erlang", "pid_to_list", |_| vec![Eterm::OK]),
    ("erlang", "port_to_list", |_| vec![Eterm::OK]),
    ("erlang", "is_builtin", |_| vec![crate::atom!("erlang"), crate::atom!("length"), Eterm::small(1)]),
    ("erlang", "is_builtin", |_| vec![Eterm::small(123), crate::atom!("length"), Eterm::small(1)]),
    ("erlang", "md5_update", |p| vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("md5_init"), 0).unwrap(), &[]).unwrap(), heap::make_binary(p, b"a")]),
    ("erlang", "md5_update", |p| vec![Eterm::OK, heap::make_binary(p, b"a")]),
    ("erlang", "nodes", |_| vec![crate::atom!("visible")]),
    ("erlang", "nodes", |_| vec![Eterm::small(123)]),
    ("erts_internal", "list_to_integer", |p| vec![heap::make_charlist(p, "42"), Eterm::small(10)]),
    ("erts_internal", "list_to_integer", |_| vec![Eterm::OK, Eterm::small(10)]),
    ("erlang", "loaded", |_| vec![]),
    ("erlang", "md5_final", |p| vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("md5_init"), 0).unwrap(), &[]).unwrap()]),
    ("erlang", "md5_final", |_| vec![Eterm::OK]),
    ("erlang", "md5_init", |_| vec![]),
    ("erlang", "nodes", |p| vec![crate::atom!("visible"), crate::map::from_pairs(p, &[])]),
    ("erlang", "nodes", |_| vec![Eterm::small(123), Eterm::OK]),
    ("erlang", "pre_loaded", |_| vec![]),
    ("erlang", "ref_to_list", |p| vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("make_ref"), 0).unwrap(), &[]).unwrap()]),
    ("erlang", "ref_to_list", |_| vec![Eterm::OK]),
    ("os", "getpid", |_| vec![]),
    ("net_kernel", "dflag_unicode_io", |p| vec![p.pid()]),
    ("io", "printable_range", |_| vec![]),
    ("error_logger", "warning_map", |_| vec![]),
    ("string", "list_to_float", |p| vec![heap::make_charlist(p, "1.5")]),
    ("string", "list_to_float", |_| vec![Eterm::OK]),
    ("re", "run", |p| vec![heap::make_binary(p, b"abc"), heap::make_binary(p, b"b"), Eterm::NIL]),
    ("re", "run", |p| vec![heap::make_binary(p, b"abc"), Eterm::small(123), Eterm::NIL]),
    ("re", "run", |p| vec![heap::make_binary(p, b"abc"), heap::make_binary(p, b"b")]),
    ("re", "run", |p| vec![heap::make_binary(p, b"abc"), Eterm::small(123)]),
    ("erlang", "cancel_timer", |p| vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("make_ref"), 0).unwrap(), &[]).unwrap()]),
    ("erlang", "cancel_timer", |_| vec![Eterm::OK]),
    ("erlang", "read_timer", |p| vec![crate::bif::call(p, bif::lookup(crate::atom!("erlang"), crate::atom!("make_ref"), 0).unwrap(), &[]).unwrap()]),
    ("erlang", "read_timer", |_| vec![Eterm::OK]),
    ("erlang", "fun_info", |_| vec![Eterm::OK, crate::atom!("arity")]),
    ("erlang", "fun_info_mfa", |_| vec![Eterm::OK]),
    // Controls: an answer that a queued request changes; a queued message, and a queued exit signal, that the
    // builtin has dealt with otherwise; a builtin that puts a message into its caller's own queue.
    ("control: answer", "group_leader", |_| vec![]),
    ("control: messages", "unalias", |p| {
        let id = p.aliases[0].0;
        vec![heap::make_ref(p, id, p.id)]
    }),
    ("control: messages, if it was on", "process_flag", |_| vec![crate::atom!("trap_exit"), Eterm::FALSE]),
    ("control: messages, if it was off", "process_flag", |_| vec![crate::atom!("trap_exit"), Eterm::TRUE]),
    ("control: own queue", "send", |p| vec![p.pid(), Eterm::small(8)]),
];
const ORDER: &str = "BEAMRT_COMMUTE";
/// The builtins, admitted or next to be, that raise for no argument: each other admitted one has a case that does.
const NEVER_RAISE: &[(&str, &str, &str)] =
    &[("erlang", "display", "1"), ("persistent_term", "put", "2"), ("persistent_term", "get", "2"),
      ("erlang", "get", "1"), ("erlang", "node", "0"), ("erlang", "nodes", "0"), ("erlang", "self", "0"),
      ("erlang", "=:=", "2"), ("erlang", "=/=", "2"), ("erlang", "is_atom", "1"), ("erts_internal", "binary_to_integer", "2"),
      ("erlang", "make_ref", "0"), ("erlang", ">=", "2"), ("erlang", "max", "2"), ("erlang", "min", "2"),
      ("erlang", "monotonic_time", "0"),
      ("erlang", "==", "2"), ("erlang", "/=", "2"), ("erlang", "<", "2"), ("erlang", "=<", "2"), ("erlang", ">", "2"),
      ("erlang", "is_binary", "1"), ("erlang", "is_bitstring", "1"), ("erlang", "is_boolean", "1"),
      ("erlang", "is_float", "1"), ("erlang", "is_function", "1"), ("erlang", "is_integer", "1"),
      ("erlang", "is_list", "1"), ("erlang", "is_map", "1"), ("erlang", "is_number", "1"),
      ("erlang", "is_pid", "1"), ("erlang", "is_port", "1"), ("erlang", "is_reference", "1"),
      ("erlang", "is_tuple", "1"), ("erts_internal", "cmp_term", "2"),
      ("erts_internal", "time_unit", "0"), ("erts_internal", "perf_counter_unit", "0"),
      ("unicode", "bin_is_7bit", "1"), ("erlang", "system_time", "0"),
      ("os", "system_time", "0"), ("erlang", "timestamp", "0"),
      ("erlang", "time_offset", "0"), ("os", "timestamp", "0"), ("os", "perf_counter", "0"),
      ("erlang", "unique_integer", "0"), ("erlang", "get", "0"), ("ets", "is_compiled_ms", "1"),
      ("erlang", "phash2", "1"), ("erlang", "external_size", "1"),
      ("erlang", "term_to_binary", "1"), ("erlang", "term_to_iovec", "1"),
      ("file", "native_name_encoding", "0"),
      ("erlang", "registered", "0"), ("erlang", "processes", "0"),
      ("erlang", "ports", "0"),
      ("erlang", "loaded", "0"), ("erlang", "md5_init", "0"),
      ("erlang", "pre_loaded", "0"), ("os", "getpid", "0"),
      ("net_kernel", "dflag_unicode_io", "1"),
      ("io", "printable_range", "0"), ("error_logger", "warning_map", "0"),
      ("erts_internal", "list_to_integer", "2"), ("string", "list_to_float", "1")];

/// `{sent, [Binary, 1]}`, the binary off the heap.
fn a_message(p: &mut Process) -> Eterm {
    let binary = heap::make_binary(p, &[9; 200]);
    let list = heap::make_list(p, &[binary, Eterm::small(1)]);
    heap::make_tuple(p, &[crate::atom!("sent"), list])
}

/// `[{ok, 1}, {ok, 2}, {ok, 3} | tail]`.
fn few(p: &mut Process, tail: Eterm) -> Eterm {
    (1..=3).rev().fold(tail, |list, i| {
        let row = heap::make_tuple(p, &[Eterm::OK, Eterm::small(i)]);
        heap::make_cons(p, row, list)
    })
}

/// `[{1, {ok, 1}}, .., {n, {ok, n}} | tail]`.
fn pairs(p: &mut Process, n: i64, tail: Eterm) -> Eterm {
    (1..=n).rev().fold(tail, |list, i| {
        let value = heap::make_tuple(p, &[Eterm::OK, Eterm::small(i)]);
        let pair = heap::make_tuple(p, &[Eterm::small(i), value]);
        heap::make_cons(p, pair, list)
    })
}

/// `#{I => {ok, I}}` for the integers of `range`.
fn numbers(p: &mut Process, range: std::ops::Range<i64>) -> Eterm {
    let pairs: Vec<_> = range.map(|i| (Eterm::small(i), heap::make_tuple(p, &[Eterm::OK, Eterm::small(i)]))).collect();
    crate::map::from_pairs(p, &pairs)
}

/// A module the program has, with attributes and an MD5 sum.
fn a_module() -> Eterm {
    let module = crate::atom!("commute_module");
    crate::program::install_module(module.atom_id());
    module
}

/// A table of the caller's with rows `{ok, {ok, 1}}` and (where a key may have several) `{ok, 2}`.
fn rows(p: &mut Process, ty: crate::ets::TableType) -> Eterm {
    let name = crate::atom!("commute_rows");
    let opts = crate::ets::TableOpts { named_table: true, ty, ..Default::default() };
    crate::ets::new_table(name.0, opts, p.pid().0).unwrap();
    let value = heap::make_tuple(p, &[Eterm::OK, Eterm::small(1)]);
    let rows = [Eterm::small(2), value].map(|v| heap::make_tuple(p, &[Eterm::OK, v]).0);
    crate::ets::whereis(name.0).unwrap().insert(p.pid().0, &rows).unwrap();
    name
}

/// A private table of another process, with a row `{ok}`.
fn anothers(_: &mut Process) -> Eterm {
    let name = crate::atom!("commute_anothers");
    let owner = Eterm::from_pid(990_009).0;
    let opts = crate::ets::TableOpts { named_table: true, access: crate::ets::Access::Private, ..Default::default() };
    crate::ets::new_table(name.0, opts, owner).unwrap();
    let mut frag = crate::heap::HeapFrag::new();
    let row = heap::make_tuple(&mut frag, &[Eterm::OK]);
    crate::ets::whereis(name.0).unwrap().insert(owner, &[row.0]).unwrap();
    name
}

/// A key of `persistent_term` whose value `{ok, i}` a process borrows.
fn stored(p: &mut Process, i: i64) -> Eterm {
    let value = heap::make_tuple(p, &[Eterm::OK, Eterm::small(i)]);
    crate::ets::pterm::put_term(None, Eterm::small(i), value, false);
    Eterm::small(i)
}

/// The key of a value that was replaced after `p` had borrowed it: `p` is told so by a signal.
fn replaced(p: &mut Process) -> Eterm {
    let key = stored(p, 1);
    crate::ets::pterm::get_for_process(p, key).unwrap();
    let waiting = p.shared().inbound.pending();
    let new = heap::make_tuple(p, &[Eterm::OK, Eterm::small(3)]);
    crate::ets::pterm::put_term(None, key, new, false);
    assert!(p.literal_borrower && p.shared().inbound.pending() == waiting + 1);
    key
}

/// A signal of every kind but those that end the process (`FETCH-LOCAL` speaks of fetches without an exit; with
/// `trap`, exit signals become messages, without it these are ignored), and every request another process makes of this
/// one, which are one kind of signal whatever they ask for: those of `group_leader/3`, `is_process_alive/1`,
/// `process_flag/3`, `process_info/2`, `process_display/2`, `suspend_process/2` and `resume_process/1` and, as system
/// tasks, which a fetch only queues, those of `garbage_collect/2` and `check_process_code/3`.
fn all_signals(p: &mut Process, other: Eterm, trap: bool) {
    let own = |i| OwnedTerm::immediate(Eterm::small(i));
    scheduler::alias(p, false, true); // aliases[0]: gone with its first message
    scheduler::alias(p, true, false);
    let (once, prio) = (p.aliases[0].0, p.aliases[1].0);
    p.add_link(Eterm::from_pid(990_001), None);
    p.add_link(Eterm::from_pid(990_002), None);
    let port = Eterm::from_port(990_007);
    p.add_link(port, None);
    // Of another node: linked, linked and about to unlink, not linked, two answers to a spawn request.
    let node = crate::atom!("far@away");
    let far = |i| OwnedTerm::build(|f| crate::term::make_ext_pid(f, node, i, 0, 1));
    for i in [1, 2] {
        let peer = crate::term::make_ext_pid(p, node, i, 0, 1);
        p.add_link(peer, None);
    }
    p.trap_exit = trap;
    p.monitors.push(MonEntry::Out { ref_id: 70, target: other, registered_name: None, tag: crate::atom!("DOWN"), priority: false });
    p.monitors.push(MonEntry::In { ref_id: 71, watcher: other, priority: false });
    let me = scheduler::lookup(p.id).unwrap();
    let push = |signal| scheduler::push_signal(&me, signal, false);
    scheduler::send(None, p.pid(), Eterm::small(1), false).ok().unwrap();
    // The two that go without a fragment: a small tuple, and a binary off the heap, by itself and in a pair.
    let pair = heap::make_tuple(p, &[Eterm::OK, Eterm::small(8)]);
    let binary = heap::make_binary(p, &[8; 200]);
    let tagged = heap::make_tuple(p, &[Eterm::OK, binary]);
    for msg in [pair, binary, tagged] {
        assert!(crate::mailbox::InlineMessage::from_term(msg).is_some());
        scheduler::send(None, p.pid(), msg, false).ok().unwrap();
    }
    push(Signal::AliasMsg { alias: once, msg: own(2) });
    push(Signal::AliasMsg { alias: once, msg: own(3) }); // dropped
    push(Signal::PrioMsg { alias: prio, msg: own(4) });
    push(Signal::Link { from: other });
    push(Signal::Unlink { from: Eterm::from_pid(990_001) });
    push(Signal::Monitor { from: other, ref_id: 72, priority: false });
    push(Signal::Demonitor { from: other, ref_id: 71 });
    push(Signal::MonitorDown { ref_id: 70, reason: OwnedTerm::immediate(Eterm::NORMAL) });
    let exit = |from, reason, kind| push(Signal::Exit { from: Eterm::from_pid(from), reason: OwnedTerm::immediate(reason), kind });
    let harmless = if trap { Eterm::OK } else { Eterm::NORMAL };
    let to_alias = |id| crate::mailbox::ExitKind::Alias { id, priority: true };
    exit(990_002, harmless, crate::mailbox::ExitKind::Link);
    exit(990_003, Eterm::OK, crate::mailbox::ExitKind::Link); // no such link
    exit(990_004, Eterm::NORMAL, crate::mailbox::ExitKind::Direct { kill_self_on_normal: false });
    exit(990_005, harmless, to_alias(prio));
    exit(990_006, Eterm::OK, to_alias(once)); // no such alias any more
    scheduler::send_port_closed(port, p.pid());
    push(Signal::RequestComplete);
    push(Signal::SystemTask(crate::process_request::Request::noop()));
    push(Signal::ProcessRequest(crate::process_request::Request::group_leader(other)));
    push(Signal::LiteralSweep);
    let mut frag = crate::heap::HeapFrag::new();
    let terms = vec![heap::make_tuple(&mut frag, &[Eterm::OK, Eterm::small(6)]), heap::make_binary(&mut frag, &[7; 70]), Eterm::small(7)];
    push(Signal::MsgBatch { frag, terms });
    let remote = |signal| push(Signal::Remote(Box::new(signal)));
    let reason = || OwnedTerm::immediate(harmless);
    remote(RemoteSignal::Exit { from: far(1), reason: reason(), link: true });
    remote(RemoteSignal::Unlink { from: far(2) });
    remote(RemoteSignal::Exit { from: far(2), reason: OwnedTerm::immediate(Eterm::OK), link: true }); // no more linked
    remote(RemoteSignal::Exit { from: far(3), reason: reason(), link: false });
    remote(RemoteSignal::Link { from: far(4) });
    let reply = |ref_id, result: OwnedTerm, made| RemoteSignal::SpawnReply {
        ref_id,
        result,
        link: made,
        monitor: made,
        monitor_requested: true,
        monitor_tag: None,
        priority: false,
        tag: Some(own(9)),
    };
    remote(reply(73, far(5), true));
    remote(reply(74, OwnedTerm::immediate(crate::atom!("system_limit")), false));
    let reference = heap::make_ref(p, 1, 0);
    let asker = scheduler::lookup(other.pid_id()).unwrap();
    // SAFETY: the only scheduler runs this process.
    let asker = unsafe { asker.proc_mut() };
    use crate::process_request as ask;
    // Whatever another process may ask this one for.
    ask::is_process_alive(asker, &[p.pid(), reference]).unwrap();
    ask::process_flag(asker, &[p.pid(), crate::atom!("save_calls"), Eterm::small(4)]).unwrap();
    push(Signal::ProcessRequest(ask::Request::process_info(other)));
    ask::process_display(asker, &[p.pid(), crate::atom!("backtrace")]).unwrap();
    ask::suspend_process(asker, &[p.pid(), Eterm::NIL]).unwrap();
    push(Signal::ProcessRequest(ask::Request::suspend(Eterm::from_pid(990_008))));
    ask::resume_process(asker, &[p.pid()]).unwrap();
    let id = heap::make_tuple(p, &[crate::atom!("async"), Eterm::small(1)]);
    let options = heap::make_list(p, &[id]);
    ask::garbage_collect(asker, &[p.pid(), options]).unwrap();
    let check = heap::make_tuple(p, &[crate::atom!("check_process_code"), Eterm::small(2), Eterm::OK]);
    ask::request_system_task(asker, &[p.pid(), crate::atom!("inherit"), check]).unwrap();
    scheduler::send(None, p.pid(), Eterm::small(5), false).ok().unwrap();
}

/// The kinds of signal `nth_signal` knows: every kind, and of the exits those that end nothing.
const KINDS: usize = 21;

/// The `i`th signal another thread sends, of kind `kind`. `alias` is a priority alias of the receiver, and `harmless`
/// a reason that does not end it.
fn nth_signal(kind: usize, i: u64, other: Eterm, alias: u64, harmless: Eterm) -> Signal {
    use crate::process_request::Request;
    let number = Eterm::small(i as i64);
    let msg = || OwnedTerm::build(|f| heap::make_tuple(f, &[crate::atom!("meanwhile"), number]));
    // `Unlink` and `Demonitor` undo the signal before them.
    let peer = |i: u64| Eterm::from_pid(991_000 + i);
    let far = |i: u64| OwnedTerm::build(|f| crate::term::make_ext_pid(f, crate::atom!("far@away"), 100 + i as u32, 0, 1));
    let remote = |signal| Signal::Remote(Box::new(signal));
    match kind {
        0 => Signal::Msg(OwnedTerm::immediate(number)),
        1 => Signal::InlineMsg(crate::mailbox::InlineMessage::from_term(msg().term()).unwrap()),
        2 => {
            let mut frag = crate::heap::HeapFrag::new();
            let terms = vec![heap::make_tuple(&mut frag, &[Eterm::OK, number]), number];
            Signal::MsgBatch { frag, terms }
        }
        3 => Signal::AliasMsg { alias, msg: msg() },
        4 => Signal::PrioMsg { alias, msg: msg() },
        5 => Signal::Link { from: peer(i) },
        6 => Signal::Unlink { from: peer(i.saturating_sub(1)) },
        7 => Signal::Monitor { from: other, ref_id: 9_000 + i, priority: false },
        8 => Signal::Demonitor { from: other, ref_id: 9_000 + i.saturating_sub(1) },
        9 => Signal::MonitorDown { ref_id: 8_000 + i, reason: OwnedTerm::immediate(Eterm::NORMAL) },
        10 => Signal::Exit {
            from: peer(i),
            reason: OwnedTerm::immediate(harmless),
            kind: crate::mailbox::ExitKind::Direct { kill_self_on_normal: false },
        },
        11 => remote(RemoteSignal::Link { from: far(i) }),
        12 => remote(RemoteSignal::Unlink { from: far(i.saturating_sub(1)) }),
        13 => remote(RemoteSignal::Exit { from: far(i), reason: OwnedTerm::immediate(harmless), link: false }),
        14 => remote(RemoteSignal::SpawnReply {
            ref_id: 7_000 + i,
            result: far(i),
            link: true,
            monitor: true,
            monitor_requested: true,
            monitor_tag: None,
            priority: false,
            tag: Some(OwnedTerm::immediate(number)),
        }),
        15 => Signal::ProcessRequest(Request::group_leader(peer(i))),
        16 => Signal::ProcessRequest(Request::process_info(other)),
        17 => Signal::SystemTask(Request::noop()),
        18 => Signal::LiteralSweep,
        19 => Signal::RequestComplete,
        20 => Signal::Foreign { alias: std::num::NonZeroU64::new(alias), priority: i.is_multiple_of(2), msg: msg(), node: crate::mailbox::UncountedNode::new() },
        _ => unreachable!(),
    }
}

/// Runs `run` while another thread sends `p` signals of every kind in turn, from the kind `first` on, the first
/// before `run` begins and the second not until it is about to; those not sent when it ends are sent then, so that
/// every run has the same ones. With what `run` gave: how many signals it put into `p`'s queue itself, and the kinds
/// that the other thread did meanwhile.
fn while_another_sends<R>(
    p: &mut Process,
    first: usize,
    other: Eterm,
    run: impl FnOnce(&mut Process) -> R,
) -> (R, usize, Vec<usize>) {
    const ALL: usize = 64;
    let me = scheduler::lookup(p.id).unwrap();
    let alias = p.aliases.iter().find(|alias| alias.1).unwrap().0;
    let harmless = if p.trap_exit { Eterm::OK } else { Eterm::NORMAL };
    let kind = |i: usize| (first + i) % KINDS;
    let send = |i: usize| scheduler::push_signal(&me, nth_signal(kind(i), i as u64, other, alias, harmless), false);
    let waiting = p.shared().inbound.pending();
    // Not on this stack, every word of which `call` compares.
    let shared = Box::new((AtomicBool::new(false), AtomicBool::new(false)));
    let (go, over) = &*shared;
    let [begun, sent, from, to, ..] = &MEANWHILE;
    let (result, meanwhile) = std::thread::scope(|threads| {
        threads.spawn(|| {
            for i in 0..ALL {
                // Or all would be sent while this thread waits for a processor.
                while i > 0 && !go.load(Ordering::SeqCst) {
                    std::hint::spin_loop();
                }
                if over.load(Ordering::SeqCst) {
                    break;
                }
                begun.store(i + 1, Ordering::SeqCst);
                send(i);
                sent.store(i + 1, Ordering::SeqCst);
                (0..50).for_each(|_| std::hint::spin_loop());
            }
        });
        while sent.load(Ordering::SeqCst) == 0 {
            std::thread::yield_now();
        }
        go.store(true, Ordering::SeqCst);
        let result = run(p);
        let meanwhile = (from.load(Ordering::SeqCst)..to.load(Ordering::SeqCst)).map(kind).collect();
        over.store(true, Ordering::SeqCst);
        (result, meanwhile)
    });
    let sent = sent.load(Ordering::SeqCst);
    let own = p.shared().inbound.pending() - waiting - sent;
    (sent..ALL).for_each(send);
    (result, own, meanwhile)
}

/// One case in one order, in a process of the operating system of its own: what came of it, item by item.
fn commute_body(p: &mut Process) {
    let order = std::env::var(ORDER).unwrap();
    let (case, fetch_first, trap) = (order[3..].parse::<usize>().unwrap(), order.starts_with('f'), &order[1..2] == "t");
    let over = &order[2..3] == "o";
    let (module, name, args) = COMMUTE[case];
    bif::link_all_bif_families();
    let other = furnish(p);
    let opts = crate::ets::TableOpts { named_table: true, ..Default::default() };
    crate::ets::new_table(crate::atom!("commute_table").0, opts, p.pid().0).unwrap();
    // The process is in a wait whose time runs, or has run out, and has a marker.
    clear_mailbox(p);
    let time = if over { 1 } else { 600_000 };
    assert_eq!(scheduler::recv_wait_body(p, time), BLOCK);
    let timer = p.recv_timer.unwrap();
    while over && p.shared().timed_out.load(Ordering::SeqCst) != timer {
        yield_slice(p);
    }
    p.mbox.marker_reserve();
    all_signals(p, other, trap);
    let args = args(p);
    for (i, arg) in args.iter().enumerate() {
        p.set_x(i, *arg);
    }
    if fetch_first {
        scheduler::fetch_signals(p);
    }
    let m = crate::atom::atom(if module.starts_with("control") { "erlang" } else { module });
    let f = crate::atom::atom(name);
    let receive = |p: &Process| -> Vec<_> {
        let of_a_receive = ["recv_timer", "timer_wheel", "mailbox", "mailbox_scan", "wait_generation"];
        let all = own_half(p).into_iter().chain(shared_half(p.shared())).chain(scheduler::world(p.id));
        let state: Vec<_> = all.filter(|(item, _)| of_a_receive.contains(item)).collect();
        assert_eq!(state.len(), of_a_receive.len());
        state
    };
    let before = receive(p);
    // One of the signals asks the process to suspend: once that is taken, a builtin that gave up the processor would not get it back.
    // So none has to here ([`YIELDING`] is about that).
    p.ctx.reds_left = i64::MAX / 2;
    // Nothing but the call itself: what is sent while its answer is made into text does not count.
    let send = |p: &mut Process| call(p, beamrt_send_thunk as *const (), [args[0].0, args[1].0, 0]);
    let first = case + usize::from(trap) * KINDS / 2;
    let (status, queued, meanwhile) = if module == "a send to itself" {
        // Whether what another thread sends comes before this message or after it is chance.
        let waiting = p.shared().inbound.pending();
        let status = send(p);
        (status, p.shared().inbound.pending() - waiting, vec![])
    } else {
        while_another_sends(p, first, other, |p| {
            if module == "a send" {
                return send(p);
            }
            if module == "a library" {
                return u64::from(crate::nif::load_nif(name, "", Eterm::NIL.0).is_ok());
            }
            call(p, beamrt_apply_mfa_thunk as *const (), [m.0, f.0, args.len() as u64])
        })
    };
    if !module.starts_with("control") {
        assert_eq!(receive(p), before, "{module}:{name}: the call moves the receive");
    }
    let answer = if module == "a library" {
        assert_eq!(status, 1, "{name}");
        "loaded".to_owned()
    } else if module.starts_with("a send") {
        let value = if status == abi::TERM_THE_NON_VALUE { "raised".to_owned() } else { show(Eterm(status)) };
        format!("{value} {:?}", raised(p))
    } else {
        let returned = status == exports::xret_addr() as u64;
        assert!(returned || status == 0, "{status:#x}");
        if args.first() == Some(&crate::atom!("commute_module")) {
            assert_eq!(returned, args.get(1) != Some(&crate::atom!("nothing")), "the program has the module");
        }
        let value = if !returned {
            "raised".to_owned()
        } else if name.ends_with("_time") || name == "time_offset" || name == "perf_counter" || name == "unique_integer" {
            format!("a number: {}", p.x(0).is_integer()) // two runs are two moments
        } else if name == "timestamp" {
            format!("a triple: {}", p.x(0).is_tuple()) // two runs are two moments
        } else if name == "getpid" {
            format!("a list: {}", p.x(0).is_list()) // two runs are two processes
        } else {
            show(p.x(0))
        };
        let trace = show(Eterm(p.ctx.exc_trace)); // `raised` takes it away
        format!("{value} {:?} {trace}", raised(p))
    };
    // Also where the signals that waited were taken before: what was sent meanwhile is another fetch's.
    scheduler::fetch_signals(p);
    // What others were answered, by its content (`World` tells how many messages wait, not which).
    // SAFETY: the only scheduler runs this process.
    scheduler::fetch_signals(unsafe { scheduler::lookup(other.pid_id()).unwrap().proc_mut() });
    println!("sent meanwhile: {}", meanwhile.iter().map(ToString::to_string).collect::<Vec<_>>().join(" "));
    println!("commute: arity = {}", args.len());
    println!("commute: answer = {answer}");
    println!("commute: put into its own queue = {queued}");
    let borrowed = p.shared().literal_generation.load(std::sync::atomic::Ordering::SeqCst);
    println!("commute: borrows from persistent_term = {} {borrowed}", p.literal_borrower);
    for (item, value) in World::now(p).0 {
        // (The numbers of this run's pipes, and the order itself.)
        if item == "recv_timer" {
            // (A request to suspend stops the clock: what is left differs from run to run.)
            println!("commute: recv_timer = {:?} {}", p.recv_timer, p.paused_recv_ms.is_some());
        } else if !["descriptors", "environment"].contains(&item) {
            println!("commute: {item} = {}", value.replace('\n', " "));
        }
    }
    if !module.starts_with("control") {
        // A time that is over ends this wait, else the messages do. The next has the same timer.
        assert_eq!(scheduler::recv_wait_body(p, time), u64::from(!over), "{module}:{name}: the wait");
        if !over {
            assert_eq!(scheduler::recv_wait_body(p, time), BLOCK, "{module}:{name}: the next wait");
            assert_ne!(p.shared().timed_out.load(Ordering::SeqCst), p.recv_timer.unwrap(), "{module}:{name}: its time");
            assert!(p.recv_timer_deadline > scheduler::runtime().now_ms_up(), "{module}:{name}: its time");
        }
    }
}

/// `FETCH-LOCAL` and its other half: whether the signals that wait are taken before an admitted builtin or
/// after it, the answer is the same, the messages come in the same order, all there is to tell is the same, what other
/// processes were answered included; and the builtin puts nothing into its caller's queue. So it is where the
/// builtin raises, too: every admitted one that can has such a case, and the exception is the same. In both orders another thread
/// sends the process signals of every kind while the builtin runs: they stay in the queue and come after those that waited. A table that admits a builtin for certain arguments only has to
/// be walked here as well: `process_flag(trap_exit, true)`, a control, is one that must not be in it.
///
/// So with a `Send`, to others and to itself: what it puts into the sender's own queue is then the same and comes after what
/// waits there. No signal here asks for an answer to be sent where the send goes: that would come before the message in one order
/// and after it in the other, and no admitted builtin makes such a request (`R-RT-FETCH-APART`).
///
/// Every case runs in a wait whose time runs and in one whose time is over: the call, whether it returns or raises,
/// moves neither the timer nor the mailbox and its scan, and the wait then answers as it would have without the call.
/// (Where the signals are taken first, one of them, a request to suspend, has stopped the timer before the call.)
#[test]
fn an_admitted_builtin_and_the_signals_that_wait_commute() {
    const TEST: &str = "rt_calls::tests::an_admitted_builtin_and_the_signals_that_wait_commute";
    if std::env::var_os(ORDER).is_some() {
        return in_a_process_alone(TEST, commute_body);
    }
    let admitted = beamc_core::mach_verify::linear::table::ADMITTED;
    let mut seen = std::collections::BTreeSet::new();
    let mut raise = std::collections::BTreeSet::new();
    // How often a signal of each kind came during a call.
    let mut kinds = [0usize; KINDS];
    let exe = std::env::current_exe().unwrap();
    let run = |first: &str, trap: &str, timer: &str, case: usize| -> (Vec<String>, Vec<usize>) {
        let out = std::process::Command::new(&exe)
            .args(["--exact", TEST, "--nocapture", "--test-threads=1"])
            .envs([("BEAMRT_RT_CALLS_CHILD", "1"), ("BEAMRT_SCHEDULERS", "1"), (ORDER, &format!("{first}{trap}{timer}{case}"))])
            .output()
            .unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success() && text.contains("body done"), "{}:{}\n{text}", COMMUTE[case].0, COMMUTE[case].1);
        let meanwhile = text.lines().find_map(|line| line.split_once("sent meanwhile: ")).unwrap().1;
        let seen_kinds: Vec<usize> = meanwhile.split_whitespace().map(|k| k.parse::<usize>().unwrap()).collect();
        let items = text.lines().filter_map(|line| line.split_once("commute: ").map(|(_, item)| item.to_owned())).collect();
        (items, seen_kinds)
    };
    let cases: Vec<_> = COMMUTE
        .iter()
        .enumerate()
        .flat_map(|(case, row)| [("t", "r"), ("t", "o"), ("n", "r"), ("n", "o")].map(|(trap, timer)| (case, row, trap, timer)))
        .filter(|(_, (module, _, _), trap, _)| !(module.ends_with("on") && *trap == "n" || module.ends_with("off") && *trap == "t"))
        .collect();
    // Each child runs in its own OS process with a single scheduler, so pairs are fully isolated.
    type CommutePair = (Vec<String>, Vec<String>, Vec<usize>);
    let workers = std::thread::available_parallelism().map_or(1, usize::from).min(4).min(cases.len().max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut results: Vec<Option<CommutePair>> = vec![None; cases.len()];
    let slots: Vec<std::sync::Mutex<Option<CommutePair>>> =
        (0..cases.len()).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers {
            let cases = &cases;
            let next = &next;
            let slots = &slots;
            scope.spawn(move || loop {
                let idx = next.fetch_add(1, Ordering::Relaxed);
                let Some(&(case, _, trap, timer)) = cases.get(idx) else { break };
                let (called, mut seen_kinds) = run("c", trap, timer, case);
                let (fetched, fetched_kinds) = run("f", trap, timer, case);
                seen_kinds.extend(fetched_kinds);
                *slots[idx].lock().unwrap() = Some((called, fetched, seen_kinds));
            });
        }
    });
    for (dst, slot) in results.iter_mut().zip(slots) {
        *dst = slot.into_inner().unwrap();
    }
    for (&(_, (module, name, _), trap, timer), entry) in cases.iter().zip(results) {
        let (called, fetched, seen_kinds) = entry.unwrap();
        for kind in seen_kinds {
            kinds[kind] += 1;
        }
        assert!(called.len() > 60 && called.len() == fetched.len(), "{}", called.len());
        let differ: Vec<_> = called.iter().zip(&fetched).filter(|(a, b)| a != b).collect();
        let item = |k: &str| called.iter().find_map(|line| line.strip_prefix(&format!("{k} = "))).unwrap();
        println!("{module}:{name} (trap_exit {trap}, timer {timer}): answer {}; own queue +{}; mailbox {}", item("answer"), item("put into its own queue"), item("mailbox"));
        match *module {
            "control: answer" => assert!(differ.iter().any(|(a, _)| a.starts_with("answer = ")), "{differ:#?}"),
            _ if module.starts_with("control: messages") => assert!(differ.iter().any(|(a, _)| a.starts_with("mailbox = ")), "{differ:#?}"),
            "control: own queue" => assert_eq!(item("put into its own queue"), "1"),
            _ => {
                assert!(differ.is_empty(), "{module}:{name}: {differ:#?}");
                let own = if *module == "a send to itself" { "1" } else { "0" };
                assert_eq!(item("put into its own queue"), own, "{module}:{name}");
                if module.starts_with("a send") {
                    assert_eq!(item("answer").starts_with("raised"), *name == "to a name nobody has", "{module}:{name}");
                }
                // What the caller gets of a stored term is the term itself, not a copy.
                assert!((*module, *name) != ("persistent_term", "get") || !item("answer").starts_with("{ok,") || item("borrows from persistent_term").starts_with("true"));
                seen.insert((*module, *name, item("arity").to_owned()));
                if let Some(exception) = item("answer").strip_prefix("raised ") {
                    assert!(!exception.contains("undef"), "{module}:{name} was not called: {exception}");
                    raise.insert((*module, *name, item("arity").to_owned()));
                }
            }
        }
    }
    for row in admitted.iter() {
        let key = (row.module, row.function, row.arity.to_string());
        assert!(seen.contains(&key), "{key:?} has no case");
        let never = NEVER_RAISE.contains(&(row.module, row.function, key.2.as_str()));
        assert_eq!(raise.contains(&key), !never, "{key:?}: a case in which it raises, or none that could");
    }
    // On a busy machine the other thread may not get to send anything while so short a call runs: again, then.
    // So many times, not so long: a busy machine is slow as well.
    let mut again = (0..COMMUTE.len()).cycle().take(10 * COMMUTE.len());
    while kinds.contains(&0) {
        let Some(case) = again.next() else { break };
        for kind in run("c", "t", "r", case).1 {
            kinds[kind] += 1;
        }
    }
    println!("came during a call, of each kind: {kinds:?}");
    let never: Vec<_> = (0..KINDS).filter(|&kind| kinds[kind] == 0).collect();
    assert!(never.is_empty(), "never came during a call: the kinds {never:?} of `nth_signal`; of each kind: {kinds:?}");
}

// ---------------------------------------------------------------------------------------------------
// Builtins that yield part-way (`Admitted::suspends`)
// ---------------------------------------------------------------------------------------------------

/// Elements of the long lists: four slices' worth.
const LONG: i64 = 4 * 16 * abi::CONTEXT_REDS;

/// `[1, 2, .., LONG | tail]`.
fn long(p: &mut Process, tail: Eterm) -> Eterm {
    (1..=LONG).rev().fold(tail, |list, i| heap::make_cons(p, Eterm::small(i), list))
}

/// `"77..7"` of [`LONG`] digits before `tail`.
fn sevens(p: &mut Process, tail: Eterm) -> Eterm {
    (0..LONG).fold(tail, |list, _| heap::make_cons(p, Eterm::small(i64::from(b'7')), list))
}

/// Every admitted builtin that may yield, by arguments that make it yield twice or more: where it returns, and, but for those that raise
/// at once or never (`integer_to_list/1,2`, the arithmetic, `maps:merge/2`, `maps:keys/1`, `binary_to_list/1`), where it raises after that.
const YIELDING: &[(&str, &str, Arguments)] = &[
    ("erlang", "++", |p| vec![long(p, Eterm::NIL), Eterm::OK]),
    ("erlang", "++", |p| vec![long(p, Eterm::NIL), Eterm::NIL]),
    ("erlang", "++", |p| vec![long(p, Eterm::OK), Eterm::OK]),
    ("lists", "member", |p| vec![Eterm::small(LONG), long(p, Eterm::NIL)]),
    ("lists", "member", |p| vec![Eterm::OK, long(p, Eterm::NIL)]),
    ("lists", "member", |p| vec![Eterm::OK, long(p, Eterm::OK)]),
    ("lists", "reverse", |p| vec![long(p, Eterm::NIL), Eterm::OK]),
    ("lists", "reverse", |p| vec![long(p, Eterm::OK), Eterm::OK]),
    ("lists", "keyfind", |p| {
        let row = heap::make_tuple(p, &[Eterm::OK, Eterm::small(7)]);
        let last = heap::make_cons(p, row, Eterm::NIL);
        vec![Eterm::small(7), Eterm::small(2), long(p, last)]
    }),
    ("lists", "keyfind", |p| vec![Eterm::small(7), Eterm::small(1), long(p, Eterm::NIL)]),
    ("lists", "keyfind", |p| vec![Eterm::small(7), Eterm::small(1), long(p, Eterm::OK)]),
    ("erlang", "length", |p| vec![long(p, Eterm::NIL)]),
    ("erlang", "length", |p| vec![long(p, Eterm::OK)]),
    ("erlang", "integer_to_list", |p| vec![heap::make_bignum(p, false, &[u64::MAX; 1000])]),
    ("erlang", "integer_to_list", |p| vec![heap::make_bignum(p, true, &[7; 1000])]),
    ("erlang", "--", |p| vec![long(p, Eterm::NIL), few(p, Eterm::NIL)]),
    ("erlang", "--", |p| vec![few(p, Eterm::NIL), long(p, Eterm::NIL)]),
    ("erlang", "--", |p| vec![long(p, Eterm::OK), few(p, Eterm::NIL)]),
    ("erlang", "bsl", |p| vec![heap::make_bignum(p, false, &[u64::MAX; 60_000]), Eterm::small(5_000 * 64 + 1)]),
    ("erlang", "bsl", |p| vec![heap::make_bignum(p, true, &[7; 65_000]), Eterm::small(-1)]),
    ("erlang", "bsr", |p| vec![heap::make_bignum(p, true, &[u64::MAX; 65_000]), Eterm::small(1)]),
    ("erlang", "bsr", |p| vec![heap::make_bignum(p, false, &[7; 60_000]), Eterm::small(-5_000 * 64)]),
    ("erlang", "div", |p| vec![heap::make_bignum(p, false, &[u64::MAX; 3_000]), heap::make_bignum(p, true, &[7; 1_000])]),
    ("maps", "merge", |p| [0, 10_000].map(|from| numbers(p, from..from + 20_000)).to_vec()),
    ("lists", "keymember", |p| {
        let row = heap::make_tuple(p, &[Eterm::OK, Eterm::small(7)]);
        let last = heap::make_cons(p, row, Eterm::NIL);
        vec![Eterm::small(7), Eterm::small(2), long(p, last)]
    }),
    ("lists", "keymember", |p| vec![Eterm::small(7), Eterm::small(1), long(p, Eterm::OK)]),
    ("erlang", "binary_to_list", |p| vec![heap::make_binary(p, &[7; 600_000])]),
    ("erlang", "list_to_binary", |p| vec![sevens(p, Eterm::NIL)]),
    ("erlang", "list_to_binary", |p| vec![sevens(p, Eterm::OK)]),
    ("erlang", "rem", |p| vec![heap::make_bignum(p, false, &[u64::MAX; 3_000]), heap::make_bignum(p, true, &[7; 1_000])]),
    ("erlang", "iolist_to_binary", |p| vec![sevens(p, Eterm::NIL)]),
    ("erlang", "iolist_to_binary", |p| vec![sevens(p, Eterm::OK)]),
    ("erlang", "integer_to_list", |p| vec![heap::make_bignum(p, true, &[u64::MAX; 1000]), Eterm::small(7)]),
    ("erlang", "integer_to_binary", |p| vec![heap::make_bignum(p, true, &[u64::MAX; 1000])]),
    ("erlang", "integer_to_binary", |p| vec![heap::make_bignum(p, true, &[u64::MAX; 1000]), Eterm::small(7)]),
    ("erlang", "iolist_size", |p| vec![sevens(p, Eterm::NIL)]),
    ("erlang", "iolist_to_iovec", |p| vec![sevens(p, Eterm::NIL)]),
    ("binary", "list_to_bin", |p| vec![sevens(p, Eterm::NIL)]),
    ("erlang", "binary_to_list", |p| vec![heap::make_binary(p, &[7; 600_000]), Eterm::small(1), Eterm::small(600_000)]),
    ("erlang", "bitstring_to_list", |p| vec![heap::make_binary(p, &[7; 600_000])]),
    ("maps", "values", |p| vec![numbers(p, 0..150_000)]),
    ("erlang", "md5", |p| vec![sevens(p, Eterm::NIL)]),
    ("erlang", "crc32", |p| vec![sevens(p, Eterm::NIL)]),
    ("erlang", "crc32", |p| vec![Eterm::small(0), sevens(p, Eterm::NIL)]),
    ("erlang", "adler32", |p| vec![sevens(p, Eterm::NIL)]),
    ("erlang", "adler32", |p| vec![Eterm::small(1), sevens(p, Eterm::NIL)]),
    ("erlang", "tuple_to_list", |p| { let elems = vec![Eterm::small(7); 150_000]; vec![heap::make_tuple(p, &elems)] }),
    ("maps", "from_keys", |p| {
        let ks = (1..=20_000).rev().fold(Eterm::NIL, |l, i| heap::make_cons(p, Eterm::small(i), l));
        vec![ks, Eterm::small(1)]
    }),
    ("erlang", "make_tuple", |_| vec![Eterm::small(150_000), Eterm::small(7)]),
    ("erlang", "make_tuple", |p| { let pair = heap::make_tuple(p, &[Eterm::small(1), Eterm::OK]); vec![Eterm::small(150_000), Eterm::small(7), heap::make_list(p, &[pair])] }),
    ("binary", "copy", |p| vec![heap::make_binary(p, &[7; 10_000_000])]),
    ("binary", "copy", |p| vec![heap::make_binary(p, b"abcdefg"), Eterm::small(1_500_000)]),
    ("erlang", "phash2", |p| vec![long(p, Eterm::NIL)]),
    ("erlang", "phash2", |p| vec![long(p, Eterm::NIL), Eterm::small(1024)]),
    ("erlang", "phash", |p| vec![long(p, Eterm::NIL), Eterm::small(1024)]),
    ("erlang", "external_size", |p| vec![long(p, Eterm::NIL)]),
    ("erlang", "external_size", |p| vec![long(p, Eterm::NIL), Eterm::NIL]),
    ("binary", "split", |p| { let z = heap::make_binary(p, b"zz"); let y = heap::make_binary(p, b"yy"); vec![heap::make_binary(p, &[b'a'; 10_000_000]), heap::make_list(p, &[z, y])] }),
    ("binary", "split", |p| { let z = heap::make_binary(p, b"zz"); let y = heap::make_binary(p, b"yy"); vec![heap::make_binary(p, &[b'a'; 10_000_000]), heap::make_list(p, &[z, y]), heap::make_list(p, &[crate::atom!("global")])] }),
    ("binary", "match", |p| { let z = heap::make_binary(p, b"zz"); let y = heap::make_binary(p, b"yy"); vec![heap::make_binary(p, &[b'a'; 10_000_000]), heap::make_list(p, &[z, y])] }),
    ("binary", "match", |p| { let z = heap::make_binary(p, b"zz"); let y = heap::make_binary(p, b"yy"); vec![heap::make_binary(p, &[b'a'; 10_000_000]), heap::make_list(p, &[z, y]), Eterm::NIL] }),
    ("binary", "matches", |p| { let z = heap::make_binary(p, b"zz"); let y = heap::make_binary(p, b"yy"); vec![heap::make_binary(p, &[b'a'; 10_000_000]), heap::make_list(p, &[z, y])] }),
    ("binary", "matches", |p| { let z = heap::make_binary(p, b"zz"); let y = heap::make_binary(p, b"yy"); vec![heap::make_binary(p, &[b'a'; 10_000_000]), heap::make_list(p, &[z, y]), Eterm::NIL] }),
    ("ets", "match_spec_run_r", |p| { let b = heap::make_list(p, &[Eterm::TRUE]); let r = heap::make_tuple(p, &[crate::atom!("_"), Eterm::NIL, b]); let l = heap::make_list(p, &[r]); let ms = crate::bif_ext::ets_match_spec_compile(p, &[l]).unwrap(); vec![long(p, Eterm::NIL), ms, Eterm::NIL] }),
    ("re", "run", |p| vec![heap::make_binary(p, &[b'a'; 10_000_000]), heap::make_binary(p, b"z")]),
    ("re", "run", |p| vec![heap::make_binary(p, &[b'a'; 10_000_000]), heap::make_binary(p, b"z"), Eterm::NIL]),
    ("erlang", "term_to_binary", |p| vec![long(p, Eterm::NIL)]),
    ("erlang", "term_to_binary", |p| vec![long(p, Eterm::NIL), Eterm::NIL]),
    ("erlang", "term_to_iovec", |p| vec![long(p, Eterm::NIL)]),
    ("erlang", "term_to_iovec", |p| vec![long(p, Eterm::NIL), Eterm::NIL]),
    ("maps", "keys", |p| vec![numbers(p, 0..150_000)]),
    ("maps", "from_list", |p| vec![pairs(p, 20_000, Eterm::NIL)]),
    ("maps", "from_list", |p| vec![pairs(p, 20_000, Eterm::OK)]),
    ("lists", "keysearch", |p| {
        let row = heap::make_tuple(p, &[Eterm::OK, Eterm::small(7)]);
        let last = heap::make_cons(p, row, Eterm::NIL);
        vec![Eterm::small(7), Eterm::small(2), long(p, last)]
    }),
    ("lists", "keysearch", |p| vec![Eterm::small(7), Eterm::small(1), long(p, Eterm::OK)]),
    ("erlang", "*", |p| vec![heap::make_bignum(p, false, &[u64::MAX; 3_000]), heap::make_bignum(p, true, &[7; 1_000])]),
];

/// The two thunks compiled code calls a builtin through.
#[derive(Debug, Clone, Copy)]
enum Through {
    Direct,
    Packed,
}

/// Calls `module:name(args)`, which returns its answer or the exception it raised, as text.
fn call_through(p: &mut Process, through: Through, (module, name): (&str, &str), args: &[Eterm]) -> String {
    let answer = match through {
        Through::Direct => {
            let word = |i: usize| args.get(i).map_or(0, |arg| arg.0);
            let key = direct_key(module, name, args.len()).unwrap();
            Eterm(call(p, beamrt_call_bif_direct as *const (), [key, word(0), word(1), word(2)]))
        }
        Through::Packed => {
            for (i, arg) in args.iter().enumerate() {
                p.set_x(i, *arg);
            }
            let id = |name| crate::atom::atom(name).atom_id() as u64;
            let key = id(module) | id(name) << 16 | (args.len() as u64) << 32;
            match call(p, beamrt_apply_mfa_packed_thunk as *const (), [key, 0, 0]) {
                0 => Eterm::THE_NON_VALUE,
                entry => {
                    assert_eq!(entry, exports::xret_addr() as u64);
                    p.x(0)
                }
            }
        }
    };
    let exception = raised(p);
    if answer == Eterm::THE_NON_VALUE {
        assert_ne!(exception.0, abi::EXC_NONE);
        return format!("{exception:?}");
    }
    assert_eq!(exception.0, abi::EXC_NONE);
    show(answer)
}

/// The builtin yields at its first look at the budget, and then as often as its arguments make it.
fn out_of_reductions(p: &mut Process) {
    p.ctx.reds_left = 1;
}

/// Room in the young heap for the arguments of one case and its answer; or, without `room`, none for the answer: a collection is
/// wanted then as soon as the arguments are there.
fn arguments(p: &mut Process, args: Arguments, room: bool) -> Vec<Eterm> {
    call(p, beamrt_gc_alloc_thunk as *const (), [6 * LONG as u64, 0, 0]);
    // A binary among the arguments is no reason to collect.
    p.heap.set_binary_heap_floor(usize::MAX);
    let args = args(p);
    if !room {
        p.ctx.set_heap_limit(p.ctx.heap_top());
    }
    assert_eq!(p.gc_wanted(), !room);
    args
}

/// The room above `top` is free again: the answer there is gone. One that refers to a binary outside the heap stays, for the process
/// lists it (`mso`, `off_heap` entries before the answer), and a collection reads what is listed.
fn forget_what_is_above(p: &mut Process, top: *mut u64, off_heap: usize) {
    if p.heap.mso.len() == off_heap {
        p.ctx.set_heap_top(top);
    }
}

/// Every row that may yield is in [`YIELDING`], and no other: `integer_to_list/1` and `/2` are two, so the arguments are made to count them.
fn yielding_rows_are_covered(p: &mut Process) {
    let mut rows: Vec<_> = beamc_core::mach_verify::linear::table::ADMITTED.iter().filter(|row| row.suspends).map(|row| (row.module, row.function, row.arity)).collect();
    let mut cases: Vec<_> = YIELDING.iter().map(|case| (case.0, case.1, arguments(p, case.2, true).len())).collect();
    rows.sort();
    cases.sort();
    cases.dedup();
    assert_eq!(cases, rows);
}

/// `bifDirect` and `applyMfa` of a builtin that yields part-way, with nothing to interfere: its answer, or its exception, is that of
/// a call that did not yield; it has no event but its own and the yields; the world is as it was, and its caller's stack and
/// callee-saved registers (`call`). So it is where a collection is wanted meanwhile: none runs before the builtin has answered.
#[test]
fn a_builtin_that_yields_part_way_does_nothing_else() {
    in_a_process_alone("rt_calls::tests::a_builtin_that_yields_part_way_does_nothing_else", |p| {
        bif::link_all_bif_families();
        crate::atom::atom("erl_stdlib_errors");
        crate::atom::atom("erl_kernel_errors"); // named in the error_info of an exception in `lists`
        furnish(p);
        yielding_rows_are_covered(p);
        for (case, (module, name, args)) in YIELDING.iter().enumerate() {
            for (through, room) in [(Through::Direct, true), (Through::Direct, false), (Through::Packed, true), (Through::Packed, false)] {
                let args = arguments(p, *args, room);
                if matches!(through, Through::Direct) && direct_key(module, name, args.len()).is_none() {
                    continue;
                }
                let given: Vec<_> = args.iter().map(|arg| show(*arg)).collect();
                let index = bif::lookup(crate::atom::atom(module), crate::atom::atom(name), args.len()).unwrap();
                let (top, off_heap) = (p.ctx.heap_top(), p.heap.mso.len());
                p.ctx.reds_left = i64::MAX / 2;
                let expected = loop {
                    match bif::call(p, index, &args) {
                        Ok(answer) => break show(answer),
                        Err(e) if e.is_trap() => {
                            p.ctx.reds_left = i64::MAX / 2;
                        }
                        Err(e) => break format!("{:?}", (e.class, show(e.reason))),
                    }
                };
                assert!(p.trap.is_none());
                if room {
                    forget_what_is_above(p, top, off_heap);
                }
                let young = p.heap.young.start();
                out_of_reductions(p);
                let (answer, seen) = observe_naming(p, |p| call_through(p, through, (module, name), &args));
                let what = format!("case {case}, {module}:{name}, {through:?}, room {room}");
                assert!(answer == expected, "{what}: {:.200} and not {:.200}", answer, expected);
                assert_eq!(seen.changed, [""; 0], "{what}");
                let yields = seen.events.iter().filter(|event| **event == Event::SwitchedOut(Y_YIELD)).count();
                let own = Event::Builtin(format!("{module}:{name}/{}", args.len()));
                let runs = seen.events.iter().filter(|event| **event == own).count();
                assert!(yields >= 2 && runs == yields + 1 && seen.events.len() == yields + runs, "{what}: {:?}", seen.events);
                // Nothing moved: the arguments, held here where no collection looks, are what they were.
                assert_eq!(p.heap.young.start(), young, "{what}: a collection ran in the call");
                assert!(args.iter().map(|arg| show(*arg)).eq(given), "{what}");
                println!("{what}: {yields} yields, answer {:.40}", answer);
            }
        }
    });
}

/// Signals of every kind that end nothing ([`nth_signal`]) wait when a builtin that yields part-way is called, and another process sends
/// as many again, one each time this one gives up the processor, and asks for a collection of it. The scheduler takes them at the
/// yields (`Runtime.Fetches`): the answer is that of a call that did not yield, the messages are there in the order in which they were
/// sent, and all else the signals say is done as if they had been taken before the call. The collection waits for the answer.
#[test]
fn signals_that_come_while_a_builtin_yields_change_nothing_in_its_answer() {
    in_a_process_alone("rt_calls::tests::signals_that_come_while_a_builtin_yields_change_nothing_in_its_answer", |p| {
        bif::link_all_bif_families();
        let other = furnish(p);
        yielding_rows_are_covered(p);
        p.trap_exit = true;
        scheduler::alias(p, true, false);
        let alias = p.aliases[0].0;
        let me = scheduler::lookup(p.id).unwrap();
        let send = move |me: &crate::process::ProcRef, i: usize| scheduler::push_signal(me, nth_signal(i % KINDS, i as u64, other, alias, Eterm::OK), false);
        // What the process is told by them, without a call.
        let told = |p: &mut Process, monitors: usize| {
            let state = [show(p.links.last().unwrap().peer), format!("{} links, {} monitors more", p.links.len(), p.monitors.len() - monitors)];
            let messages: Vec<_> = p.mbox.terms().map(show).collect();
            clear_mailbox(p);
            (messages, state)
        };
        let all = |p: &mut Process| {
            (0..2 * KINDS).for_each(|i| send(&me, i));
            scheduler::fetch_signals(p);
        };
        // (Twice: the links made by the first round are there in the second.)
        all(p);
        told(p, 0);
        let monitors = p.monitors.len();
        all(p);
        let expected = told(p, monitors);
        assert!(expected.0.len() > 10, "{expected:?}");
        for (case, (module, name, args)) in YIELDING.iter().enumerate() {
            for through in [Through::Direct, Through::Packed] {
                let args = arguments(p, *args, true);
                if matches!(through, Through::Direct) && direct_key(module, name, args.len()).is_none() {
                    continue;
                }
                let what = format!("case {case}, {module}:{name}, {through:?}");
                let index = bif::lookup(crate::atom::atom(module), crate::atom::atom(name), args.len()).unwrap();
                let (top, off_heap) = (p.ctx.heap_top(), p.heap.mso.len());
                p.ctx.reds_left = i64::MAX / 2;
                let quietly = loop {
                    match bif::call(p, index, &args) {
                        Ok(answer) => break show(answer),
                        Err(e) if e.is_trap() => {
                            p.ctx.reds_left = i64::MAX / 2;
                        }
                        Err(e) => break format!("{:?}", (e.class, show(e.reason))),
                    }
                };
                assert!(p.trap.is_none());
                forget_what_is_above(p, top, off_heap);
                while !p.system_tasks.is_empty() {
                    yield_slice(p);
                }
                let monitors = p.monitors.len();
                (0..KINDS).for_each(|i| send(&me, i));
                let pid = p.pid();
                let sender = scheduler::spawn_rust(
                    move |by| {
                        let me = scheduler::lookup(pid.pid_id()).unwrap();
                        let id = heap::make_tuple(by.process(), &[crate::atom!("async"), Eterm::small(1)]);
                        let options = heap::make_list(by.process(), &[id]);
                        crate::process_request::garbage_collect(by.process(), &[pid, options]).unwrap();
                        for i in KINDS..2 * KINDS {
                            send(&me, i);
                            by.yield_now();
                        }
                    },
                    SpawnOpts::default(),
                    None,
                );
                let young = p.heap.young.start();
                out_of_reductions(p);
                let answer = call_through(p, through, (module, name), &args);
                assert!(answer == quietly, "{what}: {:.200} and not {:.200}", answer, quietly);
                assert_eq!(p.heap.young.start(), young, "{what}: a collection ran in the call");
                // Taken at the yields: those that waited, and some sent meanwhile; the task they brought has not run.
                let (taken, tasks) = (p.mbox.len(), p.system_tasks.len());
                assert!(taken * 2 > expected.0.len(), "{what}: {taken} messages at the return");
                assert!(tasks > 0, "{what}: no collection was asked for in the call");
                while scheduler::lookup(sender.pid_id()).is_some() {
                    yield_slice(p);
                }
                scheduler::fetch_signals(p);
                assert_eq!(told(p, monitors), expected, "{what}");
                println!("{what}: {taken} messages of {} and {tasks} tasks came in the call", expected.0.len());
            }
        }
    });
}

/// The exit clause of `RowSat.17` for a builtin that yields part-way: an exit signal, there when the call is made or sent while the
/// builtin has given up the processor, ends the process inside the call (`Killed`); the caller never has the answer.
#[test]
fn an_exit_that_comes_while_a_builtin_yields_ends_the_process_there() {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    fn body(p: &mut Process) {
        bif::link_all_bif_families();
        let i = NEXT.fetch_add(1, Ordering::SeqCst);
        let (module, name, args) = YIELDING[i / 4];
        let through = [Through::Direct, Through::Packed][i % 2];
        let args = arguments(p, args, true);
        let me = scheduler::lookup(p.id).unwrap();
        if i % 4 < 2 {
            scheduler::push_signal(&me, killing(Eterm::from_pid(990_003)), false);
        } else {
            // Its first turn comes when this process gives up the processor.
            scheduler::spawn_rust(move |by| scheduler::push_signal(&me, killing(by.pid()), false), SpawnOpts::default(), None);
        }
        out_of_reductions(p);
        let answer = call_through(p, through, (module, name), &args);
        println!("{module}:{name}, {through:?}: returned {:.80}", answer);
    }
    let names: Vec<_> = (0..4 * YIELDING.len()).map(|i| format!("case {}, way {}", i / 4, i % 4)).collect();
    let cases: Vec<(&str, Body)> = names.iter().map(|name| (name.as_str(), body as Body)).collect();
    in_processes_that_are_killed("rt_calls::tests::an_exit_that_comes_while_a_builtin_yields_ends_the_process_there", &cases);
}

#[test]
fn bs_start_match_accepts_match_ctx() {
    in_a_process_alone("rt_calls::tests::bs_start_match_accepts_match_ctx", |p| {
        let root = heap::make_binary(p, b"abcdefgh");
        let sub = heap::make_sub_binary(p, root, 8, 48);
        let mc = heap::make_sub_binary(p, sub, 16, 24);
        unsafe {
            *mc.boxed_ptr().add(beamc_core::abi_names::term_layout::SUB_BIN_OFFSET) |=
                beamc_core::abi_names::term_layout::MATCH_CTX_FLAG;
        }
        assert!(mc.is_match_ctx());
        let mut ms = Box::new(crate::binary::BsMatchState {
            bin: 0,
            base: crate::abi_slot::pack(core::ptr::null()),
            offset: 0,
            end: 0,
        });
        let (ret, seen) = observe_naming(p, |p| {
            call(p, beamrt_bs_start_match_thunk as *const (), [(&mut *ms as *mut crate::binary::BsMatchState) as u64, mc.0, 0])
        });
        assert_eq!(ret, crate::atom!("true").0);
        assert_eq!(ms.bin, root.0);
        assert_eq!(ms.offset, 24);
        assert_eq!(ms.end, 48);
        assert!(seen.events.is_empty(), "{:?}", seen.events);
        assert!(seen.changed.is_empty(), "{:?}", seen.changed);
    });
}
