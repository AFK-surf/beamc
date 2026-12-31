//! Every builtin, called from a scope with arguments chosen to break it.
//!
//! What must hold whatever a builtin is called with: the instance goes on (a panic ends it), the
//! scope gives everything back, no answer holds a pid nobody gave the scope, no process outside is
//! harmed, and a call stops when its scope does.

use super::promises::{self, Promise};
use super::runner::tests::{body, owner, started, MB};
use super::{alone, ScopeRef};
#[cfg(target_env = "gnu")]
use super::alone_with;
use crate::bif::{self, BifEntry, BifResult};
use crate::heap;
use crate::mailbox::Signal;
use crate::process::Proc;
use crate::term::Eterm;
use beamc_core::abi_names::direct_bif;
use beamc_core::opt::facts::bifs::{Ret, Row};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// More calls of each builtin than what a test run has time for: `HOSTILE_CALLS=100000`.
fn calls() -> usize {
    std::env::var("HOSTILE_CALLS").ok().and_then(|n| n.parse().ok()).unwrap_or(100)
}

fn atom(name: &str) -> Eterm {
    Eterm::from_atom(crate::atom::try_intern(name).expect("room for an atom"))
}

/// Terms of every kind and of every awkward size, on the roots of `h`.
fn arguments(h: &mut Proc, parent: Eterm) {
    let me = h.pid();
    for n in [0, 1, -1, 2, 8, 255, 256, 1 << 20, 1 << 32, -(1 << 40), crate::term::MAX_SMALL, crate::term::MIN_SMALL] {
        h.push_root(Eterm::small(n));
    }
    for limbs in [1, 2, 300, crate::bignum::BIG_ARITY_MAX] {
        let number = heap::make_bignum(h.process(), limbs == 2, &vec![u64::MAX; limbs]);
        h.push_root(number);
    }
    for f in [0.0, -0.0, 1.5, f64::MAX, f64::MIN_POSITIVE] {
        let f = h.float(f);
        h.push_root(f);
    }
    let names = [
        "true", "false", "undefined", "infinity", "latin1", "unicode", "utf8", "all", "error", "process", "lists", "erlang", "reverse",
        "binary", "links", "monitored_by", "dictionary", "messages", "current_stacktrace", "trap_exit", "priority", "$1", "$_",
        "logger", "an atom of the scope's own",
    ];
    for name in names {
        h.push_root(atom(name));
    }
    h.push_root(Eterm::NIL);
    h.push_root(me);
    h.push_root(parent);
    let reference = h.make_ref();
    h.push_root(reference);
    let alias = h.alias(false);
    h.push_root(alias);

    let one = Eterm::small(1);
    let improper = h.cons(one, Eterm::small(2));
    h.push_root(improper);
    let text: Vec<_> = "(a+)+b|[^\\w]*\u{e9}\u{4e2d}~p".chars().map(|c| Eterm::small(c as i64)).collect();
    let text = h.list(&text);
    h.push_root(text);
    let digits = h.list(&[Eterm::small('4' as i64), Eterm::small('2' as i64)]);
    h.push_root(digits);
    let long: Vec<_> = (0..100_000).map(|i| Eterm::small(i % 300)).collect();
    let long = h.list(&long);
    h.push_root(long);
    let bytes: Vec<_> = (0..50_000).map(|i| Eterm::small(i % 128)).collect();
    let bytes = h.list(&bytes);
    h.push_root(bytes);
    // A few words each, 2^60 when unfolded: as a list, as chardata, as a tuple.
    let mut folded = [h.list(&[one]), h.binary(b"ab"), one];
    for _ in 0..60 {
        folded[0] = h.list(&[folded[0], folded[0]]);
        folded[1] = h.list(&[folded[1], folded[1]]);
        folded[2] = h.tuple(&[folded[2], folded[2]]);
    }
    for term in folded {
        h.push_root(term);
    }

    for binary in [&b""[..], b"a", b"42", b"(a*)*c", b"\xff\xfe\x80", &[7; 200], &vec![b'x'; 1 << 20]] {
        let binary = h.binary(binary);
        h.push_root(binary);
        // The same but for its first bits.
        let bits = 8 * crate::binary::byte_size(binary);
        let part = heap::make_sub_binary(h.process(), binary, 3.min(bits), bits - 3.min(bits));
        h.push_root(part);
        let part = heap::make_sub_binary(h.process(), binary, 3.min(bits), (bits - 3.min(bits)) & !7);
        h.push_root(part);
    }
    // External terms: one that says it is far larger than it is, a pid, compressed rubbish.
    for etf in [&[131, 108, 255, 255, 255, 255, 97, 1][..], &[131, 109, 127, 255, 255, 255], &[131, 88, 119, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], &[131, 80, 255, 255, 255, 255, 1, 2, 3], &[131, 104, 2, 97, 1, 97, 2]] {
        let etf = h.binary(etf);
        h.push_root(etf);
    }

    for n in [0, 1, 2, 3, 40, 5000] {
        let pairs: Vec<_> = (0..n).map(|i| (Eterm::small(i), Eterm::small(-i))).collect();
        let map = crate::map::from_pairs(h.process(), &pairs);
        h.push_root(map);
        let elems: Vec<_> = pairs.iter().map(|pair| pair.0).collect();
        let tuple = h.tuple(&elems);
        h.push_root(tuple);
        let pairs: Vec<_> = pairs.iter().map(|&(k, v)| h.tuple(&[k, v])).collect();
        let list = h.list(&pairs);
        h.push_root(list);
        // Iterators of that map, as `maps` makes them.
        let path = h.cons(Eterm::small(0), map);
        h.push_root(path);
    }
    let mut iterator = atom("none");
    for i in 0..2 {
        h.push_root(iterator);
        iterator = h.tuple(&[Eterm::small(i), Eterm::small(-i), iterator]);
    }
    h.push_root(iterator);
    let mfa = [atom("erlang"), atom("node"), Eterm::small(0)];
    let fun = heap::make_export(h.process(), mfa[0], mfa[1], 0);
    h.push_root(fun);
    let mfa = h.tuple(&mfa);
    h.push_root(mfa);
    // A match specification, options, a table's name and the table.
    let pattern = h.tuple(&["$1", "$2"].map(atom));
    let clause = h.list(&[atom("$_")]);
    let spec = h.tuple(&[pattern, Eterm::NIL, clause]);
    let spec = h.list(&[spec]);
    h.push_root(spec);
    let options = h.list(&[atom("global"), atom("unicode"), atom("monitor"), atom("public"), atom("named_table")]);
    h.push_root(options);
    let options = h.list(&[atom("ordered_set"), atom("public")]);
    for options in [Eterm::NIL, options] {
        let table = crate::bif_ext::ets_new(h.process(), &[atom("table"), options]).unwrap_or_else(|_| panic!("no table"));
        h.push_root(table);
        for i in 0..500 {
            let entry = h.tuple(&[Eterm::small(i), Eterm::small(-i)]);
            let _ = crate::bif_ext::ets_insert(h.process(), &[table, entry]);
        }
    }
    let counters = named(h, "atomics:new/2", &[Eterm::small(8), Eterm::NIL]);
    h.push_root(counters.unwrap_or(Eterm::NIL));
    let source = h.binary(b"(a|b)*c");
    let regex = named(h, "re:compile/1", &[source]);
    h.push_root(regex.unwrap_or(Eterm::NIL));
}

/// Arguments that `name` returns for, which chance does not come to; on the roots of `h`.
fn right(h: &mut Proc, name: &str) -> Vec<Eterm> {
    let small = Eterm::small;
    match name {
        "erlang:and/2" | "erlang:or/2" | "erlang:xor/2" => vec![atom("true"), atom("false")],
        // All of an integer is looked at beside a float.
        "erlang:==/2" | "erlang:/=/2" => vec![h.float(1.5), h.float(1.5)],
        "erlang:binary_to_integer/2" => vec![h.binary(b"42"), small(10)],
        "erlang:integer_to_list/2" | "erlang:integer_to_binary/2" => vec![small(42), small(10)],
        "erlang:list_to_integer/2" => vec![h.list(&[small(52), small(50)]), small(10)],
        "erlang:binary_to_list/3" => vec![h.binary(b"42"), small(1), small(2)],
        "erlang:map_get/2" | "maps:get/2" => vec![small(1), crate::map::from_pairs(h.process(), &[(small(1), small(2))])],
        "erts_internal:map_next/3" => {
            let map = crate::map::from_pairs(h.process(), &[(small(1), small(2)), (small(2), small(3))]);
            vec![small(0), map, atom("iterator")]
        }
        "maps:update/3" => vec![small(1), small(3), crate::map::from_pairs(h.process(), &[(small(1), small(2))])],
        "erlang:monitor/2" => vec![atom("process"), h.pid()],
        "erlang:setelement/3" | "erlang:insert_element/3" => vec![small(1), h.tuple(&[small(1), small(2)]), small(3)],
        "erlang:delete_element/2" => vec![small(1), h.tuple(&[small(1), small(2)])],
        "erlang:md5_update/2" => vec![named(h, "erlang:md5_init/0", &[]).expect("a context"), h.binary(b"42")],
        "erlang:raise/3" => vec![atom("error"), small(1), Eterm::NIL],
        "erts_internal:list_to_integer/2" => vec![h.list(&[small(52), small(50)]), small(10)],
        "erts_internal:binary_to_integer/2" => vec![h.binary(b"42"), small(10)],
        "binary:match/3" | "binary:matches/3" | "binary:split/3" => vec![h.binary(b"42"), h.binary(b"2"), Eterm::NIL],
        "binary:replace/3" => vec![h.binary(b"42"), h.binary(b"2"), h.binary(b"3")],
        "binary:replace/4" => vec![h.binary(b"42"), h.binary(b"2"), h.binary(b"3"), Eterm::NIL],
        "binary:bin_to_list/2" | "binary:part/2" => vec![h.binary(b"42"), h.tuple(&[small(0), small(1)])],
        "binary:bin_to_list/3" | "binary:part/3" => vec![h.binary(b"42"), small(0), small(1)],
        "binary:decode_unsigned/2" => vec![h.binary(b"42"), atom("little")],
        "binary:encode_unsigned/2" => vec![small(42), atom("little")],
        "ets:match_spec_run_r/3" => {
            let clause = h.list(&["$_"].map(atom));
            let clause = h.tuple(&[atom("_"), Eterm::NIL, clause]);
            let spec = h.list(&[clause]);
            let spec = named(h, "ets:match_spec_compile/1", &[spec]).expect("a specification");
            vec![h.list(&[small(1)]), spec, Eterm::NIL]
        }
        "records:create/4" => {
            let options = crate::map::from_pairs(h.process(), &[(atom("is_exported"), Eterm::TRUE)]);
            vec![atom("m"), atom("badrecord"), Eterm::NIL, options]
        }
        "re:internal_run/4" => vec![h.binary(b"a"), h.binary(b"a"), Eterm::NIL, Eterm::TRUE],
        "erlang:send/2" | "erlang:!/2" => vec![h.pid(), small(1)],
        "erlang:send/3" => vec![h.pid(), small(1), Eterm::NIL],
        "erlang:make_tuple/3" => vec![small(8), small(0), Eterm::NIL],
        "erlang:exit/2" | "erlang:exit_signal/2" => vec![h.pid(), atom("normal")],
        "erlang:exit/3" | "erlang:exit_signal/3" => vec![h.pid(), atom("normal"), Eterm::NIL],
        "erlang:is_integer/3" => vec![small(1), small(0), small(2)],
        "erlang:monitor/3" => vec![atom("process"), h.pid(), Eterm::NIL],
        "erlang:convert_time_unit/3" => vec![small(1), atom("second"), small(1000)],
        "erlang:binary_part/3" => vec![h.binary(b"42"), small(0), small(1)],
        "erlang:term_to_binary/2" => vec![small(1), Eterm::NIL],
        "erlang:spawn_opt/4" => vec![atom("erlang"), atom("node"), Eterm::NIL, Eterm::NIL],
        "erlang:spawn_request/2" => vec![heap::make_export(h.process(), atom("erlang"), atom("node"), 0), Eterm::NIL],
        "erlang:spawn_request/3" => vec![atom("erlang"), atom("node"), Eterm::NIL],
        "erlang:spawn_request/4" => vec![atom("erlang"), atom("node"), Eterm::NIL, Eterm::NIL],
        "erlang:spawn_request/5" => vec![atom("nonode@nohost"), atom("erlang"), atom("node"), Eterm::NIL, Eterm::NIL],
        "atomics:new/2" | "counters:new/2" | "persistent_term:put/2" | "persistent_term:put_new/2" => vec![small(8), Eterm::NIL],
        "erts_internal:atomics_new/2" => vec![small(8), small(0)],
        "erts_internal:counters_new/1" => vec![small(8)],
        "ets:new/2" => vec![atom("table"), Eterm::NIL],
        "ets:lookup_element/4" => {
            let table = named(h, "ets:new/2", &[atom("table"), Eterm::NIL]).expect("a table");
            let row = h.tuple(&[small(1), small(2)]);
            named(h, "ets:insert/2", &[table, row]).expect("a row");
            vec![table, small(1), small(2), small(3)]
        }
        "ets:match_spec_compile/1" => {
            let body = h.list(&[small(1)]);
            let clause = h.tuple(&[small(1), Eterm::NIL, body]);
            vec![h.list(&[clause; 20])]
        }
        "ets:select/3" | "ets:select_reverse/3" | "ets:match/3" | "ets:match_object/3" => {
            let table = named(h, "ets:new/2", &[atom("table"), Eterm::NIL]).expect("a table");
            let insert = builtin("ets:insert/2");
            for i in 0..1000 {
                let row = h.tuple(&[small(i)]);
                assert!(call(h, insert, &[table, row]).is_ok());
            }
            let row = h.tuple(&["$1"].map(atom));
            let body = h.list(&["$1"].map(atom));
            let clause = h.tuple(&[row, Eterm::NIL, body]);
            vec![table, if name.contains("select") { h.list(&[clause]) } else { row }, small(1)]
        }
        _ => Vec::new(),
    }
}

/// The pids in `answer` that are neither `scope`'s own nor `parent`.
fn not_given(scope: ScopeRef, answer: Eterm, parent: Eterm) -> Vec<Eterm> {
    let (mut found, mut stack, mut looked) = (Vec::new(), vec![answer], 0);
    while let Some(term) = stack.pop() {
        looked += 1;
        if looked > 100_000 {
            break;
        }
        if term.is_local_pid() && term != parent && scope.is_foreign(term.pid_id()) {
            found.push(term);
        } else if !term.is_immed() {
            heap::for_each_child(term, |child| stack.push(child));
        }
    }
    found
}

/// Calls `entry` and waits for its answer.
fn call(h: &mut Proc, entry: &BifEntry, args: &[Eterm]) -> BifResult {
    call_with(h, entry, args, None).0
}

/// The same, and how many turns it takes; each has `reds`, if that is given. Between two turns the
/// arguments are roots of the process. No collection runs there while the call is unfinished
/// (`gc::collect_at_suspend`), which is looked at here: so the caller may go on with the terms it has.
fn call_with(h: &mut Proc, entry: &BifEntry, args: &[Eterm], reds: Option<i64>) -> (BifResult, usize) {
    let (mut args, mut turns) = (args.to_vec(), 1);
    let (roots, heap) = (h.process().roots.len(), h.process().heap.young.start());
    loop {
        if let Some(reds) = reds {
            h.process().ctx.reds_left = reds;
        }
        let answer = bif::call_entry(h.process(), entry, &args);
        assert!(reds.is_none() || h.process().ctx.reds_left > -100, "{}:{}/{}", entry.module, entry.name, entry.arity);
        let waits = match answer {
            Err(e) if e.is_trap() => false,
            Err(e) if e.class == bif::EXC_WAIT => true,
            answer => {
                if reds.is_some() {
                    h.process().ctx.reds_left = 4000;
                }
                return (answer, turns);
            }
        };
        h.process().roots.append(&mut args);
        if waits {
            h.wait_bif();
        } else {
            h.yield_now();
        }
        args.extend(h.process().roots.drain(roots..));
        assert_eq!(h.process().heap.young.start(), heap, "{}:{}/{}", entry.module, entry.name, entry.arity);
        turns += 1;
    }
}

fn builtin(name: &str) -> &'static BifEntry {
    let is = |entry: &&'static BifEntry| format!("{}:{}/{}", entry.module, entry.name, entry.arity) == name;
    bif::every_entry().into_iter().find(is).unwrap_or_else(|| panic!("there is no {name}"))
}

fn named(h: &mut Proc, name: &str, args: &[Eterm]) -> Option<Eterm> {
    call(h, builtin(name), args).ok()
}

/// What the calls of one builtin have come to.
struct Calls {
    entry: &'static BifEntry,
    name: String,
    /// Calls begun.
    begun: AtomicUsize,
    /// All have been.
    over: AtomicBool,
    refused: AtomicUsize,
    /// Calls that returned.
    answered: AtomicUsize,
    /// The longest it kept its thread at once.
    slowest: Mutex<Duration>,
    /// Which arguments the last call had, of those of [`arguments`].
    last: Mutex<Vec<usize>>,
    wrong: Mutex<Vec<String>>,
}

/// At least as many as [`arguments`] and [`right`] make.
const POOL: usize = 160;

/// Calls the builtin until all calls are made or the scope or the process ends: `total` with any
/// arguments, and then, if the compiler knows its answers, one for each argument there is in each
/// place, with others that fit.
fn call_on(h: &mut Proc, calls: &Calls, total: usize) {
    let parent = h.x(0);
    arguments(h, parent);
    let right = right(h, &calls.name);
    let first = h.process().roots.len();
    for arg in &right {
        h.push_root(*arg);
    }
    let known = h.process().roots.len();
    assert!(known <= POOL);
    // Not `current()`: a call may give up its turn and go on on another thread, and a function that
    // does so may keep the address of what was the thread's own.
    let scope = h.process().scope;
    let entry = calls.entry;
    let arity = entry.arity as usize;
    let mut promise = Promise::of(entry.module, entry.name, entry.arity);
    // Which arguments it may return for, as far as the compiler knows.
    let fit: Vec<Vec<usize>> = (0..arity)
        .map(|k| match &mut promise {
            Some(promise) => (0..known).filter(|&i| promise.takes(k, h.root(i))).collect(),
            None => Vec::new(),
        })
        .collect();
    let all = known.checked_pow(arity as u32).unwrap_or(usize::MAX);
    loop {
        let n = calls.begun.fetch_add(1, Ordering::Relaxed);
        // The place that has its turn, and with what.
        let each = n.checked_sub(total.min(all)).map(|n| (n / POOL, n % POOL));
        if let Some((k, i)) = each {
            if promise.is_none() || k >= arity {
                calls.over.store(true, Ordering::Relaxed);
                return;
            }
            if i >= known {
                continue;
            }
        }
        // All of them where there are few enough, and otherwise any.
        let mut choice = if all <= total && each.is_none() { n } else { (n + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) };
        let mut last = calls.last.lock().unwrap();
        last.clear();
        let args: Vec<_> = (0..arity)
            .map(|k| {
                // Mostly those that fit, or few calls would get anywhere.
                let fit = if each.is_some() || all > total && !n.is_multiple_of(4) { &fit[k][..] } else { &[] };
                let index = if let Some((_, i)) = each.filter(|each| each.0 == k) {
                    i
                } else if (n == 0 || each.is_some()) && !right.is_empty() {
                    first + k
                } else if fit.is_empty() {
                    choice % known
                } else {
                    fit[choice % fit.len()]
                };
                let arg = h.root(index);
                last.push(index);
                choice /= known;
                if all > total || each.is_some() { choice = choice.wrapping_mul(0x5851_f42d_4c95_7f2d).rotate_left(31) }
                arg
            })
            .collect();
        drop(last);
        let given = promise.as_mut().map(|promise| promise.given(&args));
        let answer = call(h, entry, &args);
        if let Ok(term) = &answer {
            calls.answered.fetch_add(1, Ordering::Relaxed);
            // What ends early for want of room answers anything: nobody is left to read it.
            let broken = promise.as_mut().zip(given.as_ref()).and_then(|(promise, given)| promise.broken(given, *term));
            if let Some(broken) = broken.filter(|_| !scope.is_ending()) {
                let last = calls.last.lock().unwrap();
                calls.wrong.lock().unwrap().push(format!("{} (call {n}, of {last:?}) {broken}", calls.name));
            }
        }
        let term = match answer {
            Ok(term) => term,
            Err(e) if e.class == beamc_core::abi::EXC_ERROR && e.reason == crate::atom::atom("notsup") => {
                calls.refused.fetch_add(1, Ordering::Relaxed);
                Eterm::NIL
            }
            Err(e) if e.class <= beamc_core::abi::EXC_EXIT => e.reason,
            Err(_) => Eterm::NIL,
        };
        if !scope.is_ending() {
            for pid in not_given(scope, term, parent) {
                calls.wrong.lock().unwrap().push(format!("{} (call {n}) tells of {pid}", calls.name));
            }
        }
        h.process().roots.truncate(known);
        h.gc_if_needed();
        h.bump_reds(1);
    }
}

/// Makes all calls of `entry`, in as many scopes as they end; what came of it.
fn try_builtin(h: &mut Proc, entry: &'static BifEntry, name: &str, total: usize) -> Tried {
    let calls = Arc::new(Calls { entry, name: name.into(), begun: AtomicUsize::new(0), over: AtomicBool::new(false), refused: AtomicUsize::new(0), answered: AtomicUsize::new(0), slowest: Default::default(), last: Default::default(), wrong: Default::default() });
    let mut waits = false;
    let mut before = 0;
    // Making the arguments again takes longer than most calls, and some builtins end a scope with
    // nearly each.
    let each = if row(entry).is_some() { POOL * entry.arity as usize } else { 0 };
    for _ in 0..1 + (total + each) / 25 {
        let theirs = calls.clone();
        let me = h.pid();
        let (s, scope) = started(h, 32 * MB, body(move |h| call_on(h, &theirs, total)), me);
        let mut quiet = (usize::MAX, Instant::now());
        loop {
            // What it sends us is its own until we take it.
            let message = h.receive_any(Some(Duration::from_millis(10)));
            if let Some(message) = message {
                if message.is_tuple() && message.arity() == 5 && message.word_term(3) == s.runner {
                    break;
                }
                h.gc_if_needed();
                continue;
            }
            let begun = calls.begun.load(Ordering::Relaxed);
            let quietly = quiet.1.elapsed();
            if begun != quiet.0 {
                quiet = (begun, Instant::now());
            } else if scope.island().is_stopping() {
                if quietly > Duration::from_secs(20) {
                    calls.wrong.lock().unwrap().push(format!("{name}: call {begun} does not end with its scope"));
                    return (calls, waits);
                }
            } else if quietly > Duration::from_millis(200) && scope.island().queue.lock().unwrap().idle {
                // It waits for something that does not come.
                waits = true;
                scope.island().stop();
                quiet.1 = Instant::now();
            } else if quietly > Duration::from_secs(1) {
                // It has more to go through than there is time for, but gives up its turns.
                scope.island().stop();
                quiet.1 = Instant::now();
            }
        }
        let longest = Duration::from_nanos(scope.island().longest_turn.load(Ordering::Relaxed));
        let mut slowest = calls.slowest.lock().unwrap();
        *slowest = longest.max(*slowest);
        drop(slowest);
        while h.receive_any(Some(Duration::ZERO)).is_some() {}
        h.gc(true);
        if scope.account().used() != 0 {
            calls.wrong.lock().unwrap().push(format!("{name}: a scope ended with {} bytes after call {} of {:?}", scope.account().used(), calls.begun.load(Ordering::Relaxed), calls.last.lock().unwrap()));
        }
        let begun = calls.begun.load(Ordering::Relaxed);
        if calls.over.load(Ordering::Relaxed) || begun == before {
            break;
        }
        before = begun;
        h.process().roots.clear();
    }
    (calls, waits)
}

/// What came of the calls of one builtin, and whether it waited in any.
type Tried = (Arc<Calls>, bool);

/// What came of every builtin that is one of `chosen`, on four threads.
fn try_each(total: usize, chosen: fn(&BifEntry) -> bool) -> Vec<Tried> {
    let next = Arc::new(AtomicUsize::new(0));
    let all: Arc<Mutex<Vec<Tried>>> = Default::default();
    let only = std::env::var("HOSTILE_ONLY").ok();
    let threads: Vec<_> = (0..4)
        .map(|_| {
            let (next, all, only) = (next.clone(), all.clone(), only.clone());
            std::thread::spawn(move || {
                let entries = bif::every_entry();
                owner(move |h| loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&entry) = entries.get(index) else {
                        return;
                    };
                    let name = format!("{}:{}/{}", entry.module, entry.name, entry.arity);
                    if !chosen(entry) || only.as_ref().is_some_and(|only| !name.contains(only.as_str())) {
                        continue;
                    }
                    if only.is_some() || std::env::var("HOSTILE_CALLS").is_ok() {
                        eprintln!("{name}");
                    }
                    let tried = try_builtin(h, entry, &name, total);
                    all.lock().unwrap().push(tried);
                })
            })
        })
        .collect();
    threads.into_iter().for_each(|thread| thread.join().unwrap());
    let all = std::mem::take(&mut *all.lock().unwrap());
    all
}

fn row(entry: &BifEntry) -> Option<&'static Row> {
    promises::row(entry.module, entry.name, entry.arity)
}

/// Every builtin the compiler knows the answers of, with enough calls that each gives some.
#[test]
fn built_ins_return_what_the_compiler_was_promised() {
    let (mut wrong, mut silent) = (Vec::new(), Vec::new());
    for (calls, _) in try_each(calls(), |entry| row(entry).is_some()) {
        wrong.append(&mut calls.wrong.lock().unwrap());
        let answers = row(calls.entry).is_some_and(|row| !matches!(row.ret, Ret::Never | Ret::Raise));
        if answers && calls.answered.load(Ordering::Relaxed) == 0 {
            silent.push(calls.name.clone());
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(silent.is_empty(), "never answered: {silent:?}");
}

/// What reaches beyond the scope is refused before its arguments are looked at.
#[test]
fn what_is_the_programs_alone_is_refused() {
    let names = [
        "erlang:halt/0", "erlang:halt/1", "erlang:open_port/2", "erlang:ports/0", "erlang:list_to_pid/1", "erlang:list_to_ref/1",
        "erlang:list_to_port/1", "erlang:suspend_process/1", "erlang:display/1", "erlang:display_string/1", "erlang:system_flag/2",
        "erlang:statistics/1", "erlang:memory/0", "erlang:loaded/0", "os:getenv/0", "os:getenv/1", "os:putenv/2", "os:unsetenv/1",
        "os:set_signal/2", "erts_internal:erase_persistent_terms/0", "erts_internal:processes_next/1", "erl_debugger:register/1",
        "erl_ddll:try_load/3", "erts_debug:lcnt_control/1", "erlang:load_nif/2",
    ];
    owner(move |h| {
        let entry = body(move |h| {
            for name in names {
                let entry = builtin(name);
                let answer = call(h, entry, &vec![Eterm::NIL; entry.arity as usize]);
                assert!(answer.is_err_and(|e| e.reason == crate::atom::atom("notsup")), "{name}");
            }
            // Every file, socket and terminal.
            let modules = ["prim_file", "prim_inet", "prim_socket", "prim_tty", "prim_buffer", "zlib", "erl_debugger", "erl_ddll"];
            for entry in bif::every_entry().into_iter().filter(|entry| modules.contains(&entry.module)) {
                let answer = call(h, entry, &vec![Eterm::NIL; entry.arity as usize]);
                let allowed = answer.is_ok_and(|answer| answer.is_immed());
                assert!(answer.is_err_and(|e| e.reason == crate::atom::atom("notsup")) || allowed, "{}:{}", entry.module, entry.name);
            }
        });
        let (s, scope) = started(h, 32 * MB, entry, Eterm::NIL);
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// A pid or a reference is somebody's to give: a scope cannot make one from bytes, not even of what
/// is its own. And it reaches no other node.
#[test]
fn no_scope_makes_what_it_was_not_given() {
    owner(|h| {
        let entry = body(|h| {
            let me = h.pid();
            let reference = h.make_ref();
            let alias = h.alias(false);
            for given in [me, reference, alias] {
                let nested = h.list(&[Eterm::small(1), given]);
                let key = crate::map::from_pairs(h.process(), &[(given, Eterm::NIL)]);
                for term in [given, nested, key] {
                    let compressed = h.list(&[atom("compressed")]);
                    let options = h.list(&[atom("safe")]);
                    for bytes in [named(h, "erlang:term_to_binary/1", &[term]), named(h, "erlang:term_to_binary/2", &[term, compressed])] {
                        let bytes = bytes.expect("its bytes");
                        assert_eq!(named(h, "erlang:binary_to_term/1", &[bytes]), None, "{term}");
                        assert_eq!(named(h, "erlang:binary_to_term/2", &[bytes, options]), None, "{term}");
                    }
                }
            }
            let data = h.tuple(&[atom("data"), Eterm::small(1)]);
            let bytes = named(h, "erlang:term_to_binary/1", &[data]).expect("its bytes");
            assert!(named(h, "erlang:binary_to_term/1", &[bytes]).is_some_and(|term| crate::term::eq_exact(term, data)));

            let node = "other@host";
            let elsewhere = h.tuple(&[atom("logger"), atom(node)]);
            assert_eq!(named(h, "erlang:send/2", &[elsewhere, data]), Some(data));
            assert_eq!(named(h, "erlang:monitor_node/2", &[atom(node), Eterm::TRUE]), None);

            // A pattern whose compilation takes longer than a turn.
            let long = h.binary(&vec![b'a'; 1 << 16]);
            assert!(named(h, "re:compile/1", &[long]).is_some_and(|answer| answer.tuple_elems()[0] == atom("ok")));
        });
        let (s, scope) = started(h, 32 * MB, entry, Eterm::NIL);
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

#[test]
fn no_builtin_does_harm_whatever_it_is_called_with() {
    let (mut told, mut wrong) = (Vec::new(), Vec::new());
    for (calls, waits) in try_each(calls(), |_| true) {
        let refused = calls.refused.load(Ordering::Relaxed) != 0;
        wrong.append(&mut calls.wrong.lock().unwrap());
        told.push((*calls.slowest.lock().unwrap(), calls.name.clone(), refused, waits));
    }
    told.sort();
    for (slowest, name, _, _) in told.iter().rev().take(10) {
        println!("{slowest:?} {name}");
    }
    let waits: Vec<_> = told.iter().filter(|builtin| builtin.3).map(|builtin| builtin.1.as_str()).collect();
    println!("wait: {waits:?}");
    println!("refused: {}", told.iter().filter(|builtin| builtin.2).count());
    wrong.extend(told.iter().filter(|builtin| builtin.0 > Duration::from_secs(3)).map(|(longest, name, ..)| format!("{name} keeps its thread for {longest:?}")));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// So that [`allocated`] tells of all: there is one arena, and what a thread's own bins keep counts
/// as taken.
#[cfg(target_env = "gnu")]
const ALL_COUNTED: [(&str, &str); 2] = [("MALLOC_ARENA_MAX", "1"), ("GLIBC_TUNABLES", "glibc.malloc.tcache_count=0")];

/// Bytes this process has from the global allocator, if it is [`alone`]: what heap blocks and small
/// binaries are cut from is not.
#[cfg(target_env = "gnu")]
fn allocated() -> i64 {
    // SAFETY: it only reads the allocator's own counts.
    let info = unsafe { libc::mallinfo2() };
    (info.uordblks + info.hblkhd) as i64 + crate::fatal::fail_next::MAPPED.load(Ordering::Relaxed)
}

/// Arguments that `entry` answers for, each by its place on the roots of `h`.
#[cfg(target_env = "gnu")]
fn answered(h: &mut Proc, entry: &BifEntry, name: &str) -> Vec<Vec<usize>> {
    let known = h.process().roots.len();
    let arity = entry.arity as usize;
    let mut found = Vec::new();
    let right = right(h, name);
    if !right.is_empty() {
        for &arg in &right {
            h.push_root(arg);
        }
        return vec![(known..known + arity).collect()];
    }
    let mut promise = Promise::of(entry.module, entry.name, entry.arity);
    let fit: Vec<Vec<usize>> = (0..arity)
        .map(|k| (0..known).filter(|&i| promise.as_mut().is_none_or(|promise| promise.takes(k, h.root(i)))).collect())
        .collect();
    if fit.iter().any(Vec::is_empty) {
        return found;
    }
    let mut n = 0x9e37_79b9_7f4a_7c15u64;
    for _ in 0..300 {
        let places: Vec<_> = fit
            .iter()
            .map(|fit| {
                n = n.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f).rotate_left(29);
                fit[n as usize % fit.len()]
            })
            .collect();
        let args: Vec<_> = places.iter().map(|&at| h.root(at)).collect();
        h.process().ctx.reds_left = 4000;
        let answer = bif::call_entry(h.process(), entry, &args);
        if h.process().scope.is_ending() {
            break;
        }
        // One that takes longer than a turn is not gone on with.
        h.process().trap = None;
        if answer.is_ok() {
            found.push(places);
            if found.len() == 3 {
                break;
            }
        }
    }
    found
}

/// Calls `entry` again and again and keeps all it answers: what that takes, and what the scope is
/// charged for it, by call. The first argument, if it is a number, goes up from `from`.
#[cfg(target_env = "gnu")]
fn kept(h: &mut Proc, entry: &BifEntry, args: &[usize], from: i64) -> Option<(i64, i64)> {
    const CALLS: usize = 400;
    h.process().roots.reserve(CALLS);
    let settle = |h: &mut Proc| {
        // Signals are charged for when the process that runs the scope has had its turn.
        for _ in 0..8 {
            h.bump_reds(4000);
            h.yield_now();
        }
        (allocated(), h.process().scope.account().used())
    };
    let (taken, charged) = settle(h);
    let scope = h.process().scope;
    let limit = scope.limit() as i64;
    let mut calls = 0;
    while calls < CALLS as i64 && scope.account().used() < limit / 2 {
        let mut args: Vec<_> = args.iter().map(|&at| h.root(at)).collect();
        // The same number twice is often the same thing.
        if let Some(first) = args.first_mut().filter(|first| first.is_small()) {
            *first = Eterm::small(from + calls);
        }
        h.process().ctx.reds_left = 4000;
        let answer = bif::call_entry(h.process(), entry, &args);
        h.process().trap = None;
        h.push_root(answer.ok()?);
        calls += 1;
    }
    let (taken_then, charged_then) = settle(h);
    (calls > 50).then(|| ((taken_then - taken) / calls, (charged_then - charged) / calls))
}

/// A scope is charged for whatever its builtins have it keep, or its limit is none. Nothing else
/// may run meanwhile, so the test has a process to itself.
#[test]
#[cfg(target_env = "gnu")]
fn what_a_builtin_keeps_is_charged() {
    if !alone_with("scope::hostile::what_a_builtin_keeps_is_charged", &ALL_COUNTED) {
        return;
    }
    let free = Arc::new(Mutex::new(Vec::new()));
    let tried = Arc::new(Mutex::new(Vec::new()));
    let (told, counted) = (free.clone(), tried.clone());
    owner(move |h| {
        for entry in bif::every_entry() {
            let name = format!("{}:{}/{}", entry.module, entry.name, entry.arity);
            println!("{name}");
            let (told, counted) = (told.clone(), counted.clone());
            let entry = body(move |h| {
                // What it sends to others is theirs once they have it.
                let me = h.pid();
                arguments(h, me);
                for args in answered(h, entry, &name) {
                    let known = h.process().roots.len();
                    // The allocator rounds up, and lists double.
                    let free = |&(taken, charged): &(i64, i64)| taken > 2 * charged + 48;
                    let mut found = kept(h, entry, &args, 1);
                    if found.is_some() {
                        counted.lock().unwrap().push(name.clone());
                    }
                    if found.as_ref().is_some_and(free) {
                        // A table that has grown is there to be used again.
                        h.process().roots.truncate(known);
                        h.gc(true);
                        found = kept(h, entry, &args, 1000);
                    }
                    if let Some((taken, charged)) = found {
                        println!("{name} keeps {taken} bytes and is charged {charged}");
                        if free(&(taken, charged)) {
                            told.lock().unwrap().push(format!("{name} keeps {taken} bytes and is charged {charged}"));
                        }
                    }
                    h.process().roots.truncate(known);
                }
            });
            let (s, _scope) = started(h, 64 * MB, entry, Eterm::NIL);
            loop {
                let message = h.receive_any(Some(Duration::from_secs(60))).expect("the scope ends");
                if message.is_tuple() && message.arity() == 5 && message.word_term(3) == s.runner {
                    break;
                }
            }
            h.gc(true);
        }
    });
    let (free, mut tried) = (free.lock().unwrap(), tried.lock().unwrap());
    tried.dedup();
    println!("{} tried", tried.len());
    for name in ["atomics:new/2", "counters:new/2", "ets:match_spec_compile/1", "ets:new/2", "ets:select/3", "persistent_term:put/2"] {
        assert!(tried.iter().any(|tried| tried == name), "{name} was not tried");
    }
    assert!(free.is_empty(), "{}", free.join("\n"));
}

/// What becomes of a scope of `limit` bytes that runs `f`.
fn ends(limit: u64, f: impl FnOnce(&mut Proc) + Send + 'static) -> String {
    let told = Arc::new(Mutex::new(String::new()));
    let tell = told.clone();
    owner(move |h| {
        let entry = body(move |h| {
            f(h);
            h.yield_now();
        });
        let (s, scope) = started(h, limit, entry, Eterm::NIL);
        *tell.lock().unwrap() = super::runner::tests::outcome(h, &s, &scope);
    });
    let told = told.lock().unwrap().clone();
    told
}

/// Trap once with only private rows, then with published work (including
/// the hash index under construction). Scope exit must reclaim both.
#[test]
fn partial_ets_batches_go_with_the_scope() {
    for turns in [1, 9, 11] {
        owner(move |h| {
            let begun = Arc::new(AtomicBool::new(false));
            let tell = begun.clone();
            let entry = body(move |h| {
                let tab = named(h, "ets:new/2", &[Eterm::OK, Eterm::NIL]).unwrap();
                let objects: Vec<_> = (0..4096).map(|i| h.tuple(&[Eterm::small(i)])).collect();
                let list = h.list(&objects);
                let insert = builtin("ets:insert/2");
                for _ in 0..turns {
                    h.process().ctx.reds_left = 513;
                    assert!(bif::call_entry(h.process(), insert, &[tab, list]).is_err_and(|e| e.is_trap()));
                }
                tell.store(true, Ordering::Release);
                loop {
                    h.yield_now();
                }
            });
            let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
            while !begun.load(Ordering::Acquire) {
                h.yield_now();
            }
            scope.island().stop();
            assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{stopped,0}");
            assert_eq!(scope.account().used(), 0);
        });
    }
}

#[test]
fn a_helper_relinquishes_the_batch_to_teardown_after_the_limit() {
    let outcome = ends(32 * MB, |h| {
        let id = named(h, "ets:new/2", &[Eterm::OK, Eterm::NIL]).unwrap();
        let table = crate::ets::whereis(id.0).unwrap();
        let objects: Vec<_> = (0..16).map(|i| h.tuple(&[Eterm::small(i)])).collect();
        let mut batch = crate::ets::Batch::new(h.list(&objects));
        let mut budget = 17;
        assert_eq!(batch.step(id.0, table.owner(), false, &mut budget), Ok(None));
        assert!(!super::has_room(usize::MAX));
        let mut budget = 512;
        table.help(&mut budget);
        assert_eq!(table.read_size(), Err(crate::ets::EtsError::Busy));
        assert!(batch.exit(&mut budget));
    });
    assert_eq!(outcome, "memory_exceeded");
}

#[test]
fn ets_update_lists_validate_overwritten_positions_and_keep_every_counter_result() {
    owner(|h| {
        let tab = named(h, "ets:new/2", &[Eterm::OK, Eterm::NIL]).unwrap();
        let key = Eterm::OK;
        let obj = h.tuple(&[key, Eterm::small(0)]);
        assert_eq!(named(h, "ets:insert/2", &[tab, obj]), Some(Eterm::TRUE));
        let read = |h: &mut Proc| named(h, "ets:lookup_element/3", &[tab, key, Eterm::small(2)]).unwrap();
        let update = builtin("ets:update_element/3");
        let step = h.tuple(&[Eterm::small(2), Eterm::small(1)]);
        let last = h.tuple(&[Eterm::small(2), Eterm::small(7)]);
        for pos in [0, 1, 3] {
            let invalid = h.tuple(&[Eterm::small(pos), Eterm::OK]);
            let mut ops = vec![step; 2000];
            ops.extend([invalid, invalid, last]);
            let list = h.list(&ops);
            assert!(call(h, update, &[tab, key, list]).is_err());
            assert_eq!(read(h), Eterm::small(0));
        }
        let mut ops = vec![step; 2000];
        ops.push(last);
        let list = h.list(&ops);
        let mut turns = 0;
        loop {
            h.process().ctx.reds_left = 101;
            turns += 1;
            match bif::call_entry(h.process(), update, &[tab, key, list]) {
                Err(e) if e.is_trap() => assert_eq!(h.process().ctx.reds_left, 0),
                done => {
                    assert_eq!(done.unwrap(), Eterm::TRUE);
                    break;
                }
            }
        }
        // Both gathering and applying take eight immediate fields per
        // reduction. With 100 reductions after entry, 2001 fields in
        // each pass and the final replacement fit in six turns.
        assert_eq!(turns, 6);
        assert_eq!(read(h), Eterm::small(7));

        let counter = builtin("ets:update_counter/3");
        // OTP accepts an integer on its own but only tuples inside a list.
        for n in [1, 9] {
            let bad = h.list(&vec![Eterm::small(1); n]);
            assert!(call(h, counter, &[tab, key, bad]).is_err());
            assert_eq!(read(h), Eterm::small(7));
        }
        let mut ops = vec![step; 4096];
        ops.push(h.tuple(&[Eterm::small(3), Eterm::small(1)]));
        let bad = h.list(&ops);
        assert!(call(h, counter, &[tab, key, bad]).is_err());
        assert_eq!(read(h), Eterm::small(7));

        let list = h.list(&ops[..4096]);
        for _ in 0..9 {
            h.process().ctx.reds_left = 513;
            assert!(bif::call_entry(h.process(), counter, &[tab, key, list]).is_err_and(|e| e.is_trap()));
        }
        // The initiator is asleep. A later reader finishes the same
        // operation, so the first value it sees is the final value.
        use crate::process::{Entry, Process};
        let mut reader = Process::new(9_700_033, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let lookup = builtin("ets:lookup_element/3");
        let mut waits = 0;
        loop {
            reader.ctx.reds_left = 513;
            match bif::call_entry(&mut reader, lookup, &[tab, key, Eterm::small(2)]) {
                Err(e) if e.is_trap() => {
                    assert!((0..512).contains(&reader.ctx.reds_left));
                    waits += 1;
                    assert!(waits < 20);
                }
                done => {
                    assert_eq!(done.unwrap(), Eterm::small(4103));
                    break;
                }
            }
        }
        assert!(waits >= 7);
        let mut values = call(h, counter, &[tab, key, list]).unwrap();
        for i in 8..=4103 {
            assert_eq!(values.head(), Eterm::small(i));
            values = values.tail();
        }
        assert!(values.is_nil());
        assert_eq!(read(h), Eterm::small(4103));
    });
}

/// Tables take memory for places no object is in: for those of objects that are gone, for shards,
/// and for readers.
#[test]
#[cfg(target_env = "gnu")]
fn what_a_table_takes_is_charged() {
    if !alone_with("scope::hostile::what_a_table_takes_is_charged", &ALL_COUNTED) {
        return;
    }
    /// A table of `objects` objects `{I}`, or all `{1}`: its place on the roots.
    fn filled(h: &mut Proc, kind: &str, objects: i64) -> usize {
        let options = h.list(&[atom(kind)]);
        let table = named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
        let table = h.push_root(table);
        let insert = builtin("ets:insert/2");
        for i in 0..objects {
            let object = h.tuple(&[Eterm::small(if kind == "duplicate_bag" { 1 } else { i })]);
            assert!(call(h, insert, &[h.root(table), object]).is_ok());
            h.gc_if_needed();
        }
        table
    }
    type Way = (&'static str, usize, fn(&mut Proc));
    let ways: [Way; 6] = [
        ("empty", 40, |h| {
            let on = |h: &mut Proc, name| h.tuple(&[atom(name), Eterm::TRUE]);
            let options = [on(h, "write_concurrency"), on(h, "read_concurrency")];
            let options = h.list(&options);
            named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
        }),
        ("full", 1, |h| {
            filled(h, "set", 70_000);
        }),
        ("ordered", 1, |h| {
            filled(h, "ordered_set", 70_000);
        }),
        ("one key's", 1, |h| {
            filled(h, "duplicate_bag", 70_000);
        }),
        ("emptied", 3, |h| {
            let table = filled(h, "set", 70_000);
            let delete = builtin("ets:delete/2");
            for i in 0..70_000 {
                assert!(call(h, delete, &[h.root(table), Eterm::small(i)]).is_ok());
            }
            let object = h.tuple(&[Eterm::small(-1)]);
            named(h, "ets:insert/2", &[h.root(table), object]);
        }),
        ("all but one of one key's", 3, |h| {
            let table = filled(h, "duplicate_bag", 70_000);
            let kept = h.tuple(&[Eterm::small(1), Eterm::NIL]);
            named(h, "ets:insert/2", &[h.root(table), kept]);
            let gone = h.tuple(&[Eterm::small(1)]);
            named(h, "ets:delete_object/2", &[h.root(table), gone]);
        }),
    ];
    // A thread keeps memory to use again, for terms among others ([`crate::nif::heap::SPARE_WORDS`]).
    // A table of any of these ways takes many times that, all of them together if it is empty.
    const KEPT: i64 = 128 << 10;
    for (name, times, way) in ways {
        let outcome = ends(256 * MB, move |h| {
            let settle = |h: &mut Proc| {
                h.gc(true);
                for _ in 0..8 {
                    h.bump_reds(4000);
                    h.yield_now();
                }
                (allocated(), h.process().scope.account().other())
            };
            let (taken, charged) = settle(h);
            for _ in 0..times {
                way(h);
            }
            let (taken_then, charged_then) = settle(h);
            let (taken, charged) = (taken_then - taken, charged_then - charged);
            assert!(taken < charged + charged / 4 + KEPT, "{name} tables take {taken} bytes and are charged {charged}");
        });
        assert_eq!(outcome, "{returned,normal}", "{name}");
    }
}

/// What a builtin takes for itself while it runs counts, too.
#[test]
fn a_builtin_takes_no_more_than_there_is_room_for() {
    type Way = (&'static str, fn(&mut Proc));
    let ways: [Way; 3] = [
        ("a record's fields", |h| {
            // As many fields as the bytes could be of, which they are not.
            const FIELDS: usize = 340_000;
            let mut bytes = vec![131, crate::dist::etf::RECORD_EXT];
            bytes.extend_from_slice(&(FIELDS as u32).to_be_bytes());
            bytes.push(0);
            bytes.extend_from_slice(b"w\x01aw\x01a");
            bytes.extend_from_slice(&b"w\x01a".repeat(FIELDS));
            let bytes = h.binary(&bytes);
            named(h, "erlang:binary_to_term/1", &[bytes]);
        }),
        ("a match specification's terms", |h| {
            let vars: Vec<_> = (0..200).map(|i| atom(&format!("${i}"))).collect();
            let head = h.tuple(&vars);
            let all = atom("$$");
            let length = h.tuple(&[atom("length"), all]);
            let guard = h.tuple(&[atom(">"), length, Eterm::small(0)]);
            let guards = h.list(&vec![guard; 3000]);
            let result = h.list(&[Eterm::TRUE]);
            let clause = h.tuple(&[head, guards, result]);
            let spec = h.list(&[clause]);
            let object = h.tuple(&vec![Eterm::NIL; 200]);
            let options = h.list(&[atom("set")]);
            let table = named(h, "ets:new/2", &[atom("lists"), options]).expect("a table");
            named(h, "ets:insert/2", &[table, object]).expect("an object");
            named(h, "ets:select/2", &[table, spec]);
        }),
        ("bytes between bytes", |h| {
            let bytes = h.binary(&vec![b'0'; 5 << 20]);
            let bytes = heap::make_sub_binary(h.process(), bytes, 4, 8 * ((5 << 20) - 1));
            named(h, "erts_internal:binary_to_integer/2", &[bytes, Eterm::small(10)]);
        }),
    ];
    let ends: Vec<_> = ways.into_iter().map(|(name, way)| (name, ends(8 * MB, way))).collect();
    assert!(ends.iter().all(|(_, end)| end == "memory_exceeded"), "{ends:?}");
}

/// Text is read a part at a time, each of which counts as work.
#[test]
fn reading_a_long_number_is_work() {
    let outcome = ends(256 * MB, |h| {
        let text = h.list(&vec![Eterm::small(i64::from(b'0')); 1 << 20]);
        for (name, args) in [
            ("string:list_to_float/1", vec![text]),
            ("erts_internal:list_to_integer/2", vec![text, Eterm::small(10)]),
        ] {
            let mut paid = 0;
            loop {
                h.process().ctx.reds_left = 4000;
                let answer = bif::call_entry(h.process(), builtin(name), &args);
                paid += 4000 - h.process().ctx.reds_left;
                if !answer.is_err_and(|e| e.is_trap()) {
                    break;
                }
            }
            assert!(paid > (1 << 20) / 100, "{name}");
            h.process().ctx.reds_left = 4000;
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// How large the larger of two arguments of [`sized`] is.
const LARGE: usize = 1 << 16;

/// Arguments of size `n` of every kind that has one, on the roots of `h`: always as many, in the
/// same order.
fn sized(h: &mut Proc, n: usize) {
    let small = Eterm::small;
    // (One of the short lists as text: it exists already, whoever comes first.)
    atom(&"1".repeat(8));
    let options = [
        "global", "trim", "trim_all", "short", "compact", "priority", "flush", "info", "link", "monitor", "public", "set", "safe", "used",
        "unicode", "positive", "write_concurrency", "nosuspend", "noconnect", "explicit_unalias", "reply", "deterministic", "compressed", "registered_name",
    ];
    let scope = h.tuple(&[small(0), small(1)]);
    let one = h.binary(b"a");
    let line = h.list(&[small(i64::from(b'a'))]);
    let pair = h.tuple(&[small(1), small(1)]);
    let mut elems = vec![pair, small(i64::from(b'1')), small(i64::from(b'0')), small(0x4e2d), Eterm::NIL, one, line, scope];
    elems.extend(options.map(atom));
    for (key, value) in [("scope", scope), ("decimals", small(1)), ("scientific", small(1)), ("capture", atom("all")), ("async", atom("true")), ("min_heap_size", small(1)), ("tag", atom("tag")), ("signed", atom("true"))] {
        elems.push(h.tuple(&[atom(key), value]));
    }
    for elem in elems {
        let list = h.list(&vec![elem; n]);
        h.push_root(list);
    }
    let numbers: Vec<_> = (0..n as i64).map(small).collect();
    let tuple = h.tuple(&numbers);
    h.push_root(tuple);
    let list = h.list(&numbers);
    h.push_root(list);
    let pairs: Vec<_> = numbers.iter().map(|&k| h.tuple(&[k, k])).collect();
    let list = h.list(&pairs);
    h.push_root(list);
    let pairs: Vec<_> = numbers.iter().map(|&k| (k, k)).collect();
    let map = crate::map::from_pairs(h.process(), &pairs);
    h.push_root(map);
    let limbs = heap::make_bignum(h.process(), false, &vec![u64::MAX; n.min(crate::bignum::BIG_ARITY_MAX)]);
    h.push_root(limbs);
    // As much work as so many words (`BYTES_PER_WORD`).
    let terms = [&[131, 108][..], &(32 * n as u32).to_be_bytes(), &b"a\x01".repeat(32 * n), b"j"].concat();
    for bytes in [vec![b'a'; 64 * n], vec![b'1'; 64 * n], vec![b'0'; 64 * n], terms] {
        let binary = h.binary(&bytes);
        h.push_root(binary);
        let part = heap::make_sub_binary(h.process(), binary, 4, 8 * bytes.len() as u64 - 8);
        h.push_root(part);
    }
}

/// Whether there is little to go through in `term`.
fn is_little(term: Eterm) -> bool {
    let (mut stack, mut looked) = (vec![term], 0);
    while let Some(term) = stack.pop() {
        looked += 1;
        if looked > 200 || term.is_bitstring() && crate::binary::byte_size(term) > 1000 || term.is_bignum() && term.arity() > 10 {
            return false;
        }
        if !term.is_immed() {
            heap::for_each_child(term, |child| stack.push(child));
        }
    }
    true
}

/// The words that one call of `entry` counts as, up to where it gives up its turn, and whether it
/// has not failed by then.
fn counted(h: &mut Proc, entry: &BifEntry, args: &[Eterm]) -> (i64, bool) {
    let island = h.process().scope.island();
    let later = || (island.untold.load(Ordering::Relaxed) / crate::scope::WORD) as i64;
    let before = later();
    h.process().ctx.reds_left = 4000;
    let fails = bif::call_entry(h.process(), entry, args).is_err_and(|e| !e.is_trap());
    h.process().trap = None;
    let reds = 4000 - h.process().ctx.reds_left;
    h.process().ctx.reds_left = 4000;
    (64 * reds + later() - before, !fails)
}

/// Whether none of the larger of the `twins` of [`sized`] makes `entry` count as more work, as argument
/// `place`; `None` if it takes no such argument.
fn is_uncounted(h: &mut Proc, entry: &BifEntry, name: &str, place: usize, twins: [usize; 2]) -> Option<bool> {
    let kinds = twins[1] - twins[0];
    let arity = entry.arity as usize;
    if entry.module == "ets" {
        // The others may be deleted by now.
        let table = named(h, "ets:new/2", &[atom("table"), Eterm::NIL]).expect("a table");
        h.push_root(table);
        let row = h.tuple(&[Eterm::small(1), Eterm::small(1)]);
        named(h, "ets:insert/2", &[table, row]).expect("a row");
    }
    let first = h.process().roots.len();
    let right = right(h, name);
    for &arg in &right {
        h.push_root(arg);
    }
    let known = h.process().roots.len();
    let mut promise = Promise::of(entry.module, entry.name, entry.arity);
    let mut takes = |h: &Proc, k: usize, i: usize| promise.as_mut().is_none_or(|promise| promise.takes(k, h.root(i)));
    let little: Vec<_> = (twins[1] + kinds..first).filter(|&i| is_little(h.root(i))).chain(twins[0]..twins[0] + kinds).collect();
    let fit: Vec<Vec<usize>> = (0..arity).map(|k| little.iter().copied().filter(|&i| takes(h, k, i)).collect()).collect();
    let large: Vec<_> = (0..kinds).filter(|kind| takes(h, place, twins[1] + kind)).collect();
    let mut n = 0x9e37_79b9_7f4a_7c15u64;
    let mut any = |k: usize| {
        n = n.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(0x1405_7b7e_f767_814f).rotate_left(29);
        let from = if fit[k].is_empty() { &little } else { &fit[k] };
        from[n as usize % from.len()]
    };
    // Some that it returns for, all of them small.
    let mut right: Option<Vec<usize>> = (!right.is_empty()).then(|| (first..known).collect());
    for n in 0..3000 {
        if right.is_some() || h.process().scope.is_ending() {
            break;
        }
        if n % 16 == 15 {
            h.yield_now();
        }
        let choice: Vec<_> = (0..arity).map(&mut any).collect();
        let args: Vec<_> = choice.iter().map(|&i| h.root(i)).collect();
        right = counted(h, entry, &args).1.then_some(choice);
        h.process().roots.truncate(known);
        h.gc_if_needed();
    }
    let mut taken = None;
    // Few enough that all of them take no time, and that each kind meets others that fit.
    for (n, (turn, kind)) in (0..40).flat_map(|turn| large.iter().map(move |&kind| (turn, kind))).enumerate() {
        // Others wait for their turn, and the timers of the scheduler for theirs.
        if n % 16 == 15 {
            h.yield_now();
        }
        let choice = match &right {
            Some(right) if turn % 2 == 0 => right.clone(),
            _ => (0..arity).map(&mut any).collect(),
        };
        // The larger first, which may be there to stay. Only what it counts as every time is its own: a block
        // for the heap may be made for one call and be there for the next, and what other processes of the
        // scope do meanwhile counts here, too.
        let mut counts = true;
        for _ in 0..10 {
            let [(large, _), (small, takes)] = [twins[1], twins[0]].map(|twin| {
                const ROOM: usize = 32 * LARGE;
                let p = h.process();
                if (p.heap.young.end() as usize).saturating_sub(p.ctx.heap_top() as usize) < 8 * ROOM {
                    crate::gc::collect(p, 2 * ROOM, false);
                }
                let args: Vec<_> = (0..arity).map(|k| h.root(if k == place { twin + kind } else { choice[k] })).collect();
                let counted = counted(h, entry, &args);
                h.process().roots.truncate(known);
                counted
            });
            if h.process().scope.is_ending() {
                // What takes all the memory there is has its price, too.
                return Some(false);
            }
            if takes {
                taken = Some(true);
            }
            if large - small < LARGE as i64 / 16 {
                counts = false;
                break;
            }
        }
        if counts {
            return Some(false);
        }
    }
    taken
}

/// Whatever a builtin goes through counts as work: with a larger argument it counts as more. What
/// does not go through an argument is in [`UNREAD`], with the reason; that has to be so still.
#[test]
fn a_larger_argument_is_more_work() {
    let places: Vec<_> = bif::every_entry().into_iter().flat_map(|entry| (0..entry.arity as usize).map(move |place| (entry, place))).collect();
    let places = Arc::new(places);
    let next = Arc::new(AtomicUsize::new(0));
    let [found, never]: [Arc<Mutex<Vec<String>>>; 2] = Default::default();
    let threads: Vec<_> = (0..4)
        .map(|_| {
            let (places, next, found, never) = (places.clone(), next.clone(), found.clone(), never.clone());
            std::thread::spawn(move || {
                owner(move |h| {
                    // The place whose turn it is, unless it is done.
                    let turn = Arc::new(Mutex::new(None));
                    // A call may end the scope, and nothing counts any more then. So there is another one for the
                    // next place; or for the same, if there were others before it that had their part in that.
                    while turn.lock().unwrap().is_some() || next.load(Ordering::Relaxed) < places.len() {
                        let (list, next, theirs, all, never) = (places.clone(), next.clone(), turn.clone(), found.clone(), never.clone());
                        let run = body(move |h| {
                            h.process().trap_exit = true;
                            let parent = h.x(0);
                            let twins = [8, LARGE].map(|n| {
                                let at = h.process().roots.len();
                                sized(h, n);
                                at
                            });
                            arguments(h, parent);
                            // Where there is nothing, no key is looked for.
                            for i in 0..100 {
                                for name in ["erlang:put/2", "persistent_term:put/2"] {
                                    named(h, name, &[Eterm::small(-i), Eterm::NIL]).expect("is put");
                                }
                            }
                            let mut alone = true;
                            loop {
                                let begun = *theirs.lock().unwrap();
                                let at = begun.unwrap_or_else(|| next.fetch_add(1, Ordering::Relaxed));
                                let Some(&(entry, place)) = list.get(at) else {
                                    return;
                                };
                                *theirs.lock().unwrap() = Some(at);
                                let name = format!("{}:{}/{}", entry.module, entry.name, entry.arity);
                                let nothing = vec![Eterm::NIL; entry.arity as usize];
                                let runs = !call(h, entry, &nothing).is_err_and(|e| e.reason == atom("notsup"));
                                let kept = h.process().roots.len();
                                let uncounted = if runs { is_uncounted(h, entry, &name, place, twins) } else { Some(false) };
                                h.process().roots.truncate(kept);
                                if h.process().scope.is_ending() && !alone {
                                    return;
                                }
                                match uncounted {
                                    Some(false) => {}
                                    Some(true) => all.lock().unwrap().push(format!("{name} {}", place + 1)),
                                    None => never.lock().unwrap().push(format!("{name} {}", place + 1)),
                                }
                                *theirs.lock().unwrap() = None;
                                if h.process().scope.is_ending() {
                                    return;
                                }
                                alone = false;
                            }
                        });
                        let me = h.pid();
                        let before = *turn.lock().unwrap();
                        let (s, scope) = started(h, 512 * MB, run, me);
                        loop {
                            let message = h.receive_any(Some(Duration::from_secs(60)));
                            let ended = message.is_some_and(|m| m.is_tuple() && m.arity() == 5 && m.word_term(3) == s.runner);
                            if ended || message.is_none() {
                                break;
                            }
                        }
                        scope.island().stop();
                        let mut turn = turn.lock().unwrap();
                        if let Some(&(entry, place)) = turn.filter(|_| *turn == before).and_then(|at| places.get(at)) {
                            found.lock().unwrap().push(format!("{}:{}/{} {} ends before it is known", entry.module, entry.name, entry.arity, place + 1));
                            *turn = None;
                        }
                        drop(turn);
                        h.gc(true);
                    }
                })
            })
        })
        .collect();
    threads.into_iter().for_each(|thread| thread.join().unwrap());
    let [mut found, mut never] = [found, never].map(|names| std::mem::take(&mut *names.lock().unwrap()));
    found.sort();
    let unread: Vec<_> = UNREAD.iter().flat_map(|(_, names)| *names).collect();
    never.sort();
    println!(
        "of {} arguments {} count as they grow, {} need not be gone through, and there is none for {}: {never:#?}",
        places.len(), places.len() - found.len() - never.len(), found.len(), never.len(),
    );
    let new: Vec<_> = found.iter().filter(|name| !unread.iter().any(|&&unread| unread == name.as_str())).collect();
    let old: Vec<_> = unread.iter().filter(|&&&unread| !found.iter().any(|name| name == unread)).collect();
    assert!(new.is_empty() && old.is_empty(), "go through it and do not count: {new:#?}\ncount it, or are gone: {old:#?}");
}

/// The builtins that copy a tuple but for one element, with the arguments that put `[]` at `place`,
/// from 0 on, or leave out what is there.
type Arguments = fn(Eterm, usize) -> Vec<Eterm>;
const COPIES: [(&str, Arguments); 4] = [
    ("erlang:setelement/3", |tuple, place| vec![Eterm::small(place as i64 + 1), tuple, Eterm::NIL]),
    ("erlang:insert_element/3", |tuple, place| vec![Eterm::small(place as i64 + 1), tuple, Eterm::NIL]),
    ("erlang:delete_element/2", |tuple, place| vec![Eterm::small(place as i64 + 1), tuple]),
    ("erlang:append_element/2", |tuple, _| vec![tuple, Eterm::NIL]),
];

/// A wide tuple is copied in turns, each of them as long as the reductions that are left: the same
/// copy, for a price that goes with its size. A collection asked for meanwhile waits for the answer.
#[test]
fn a_wide_tuple_is_copied_in_turns() {
    owner(|h| {
        const WIDE: usize = crate::scope::WIDE;
        for (name, arguments) in COPIES {
            let mut prices = Vec::new();
            for arity in [1, 2, WIDE - 1, WIDE, WIDE + 1, LARGE, 4 * LARGE] {
                let elems: Vec<_> = (0..arity as i64).map(Eterm::small).collect();
                let kept = h.process().roots.len();
                for place in [0, arity / 2, arity - 1, arity] {
                    if place == arity && name != "erlang:insert_element/3" {
                        continue;
                    }
                    let mut expected = elems.clone();
                    match name {
                        "erlang:setelement/3" => expected[place] = Eterm::NIL,
                        "erlang:insert_element/3" => expected.insert(place, Eterm::NIL),
                        "erlang:delete_element/2" => drop(expected.remove(place)),
                        _ => expected.push(Eterm::NIL),
                    }
                    let tuple = h.tuple(&elems);
                    let args = arguments(tuple, place);
                    let (mut left, mut price, mut turns) = (1, 0, 1);
                    let copy = loop {
                        h.process().ctx.reds_left = left;
                        let answer = bif::call_entry(h.process(), builtin(name), &args);
                        price += left - h.process().ctx.reds_left;
                        match answer {
                            Err(e) if e.is_trap() => {
                                assert!(h.process().ctx.reds_left <= 0 && h.process().ctx.reds_left > -8);
                                assert_eq!(crate::gc::collect_at_suspend(h.process(), true), crate::gc::Collected::Later, "{name}");
                                (left, turns) = (1000, turns + 1);
                            }
                            answer => break answer.unwrap(),
                        }
                    };
                    assert_eq!(turns > 1, expected.len() > WIDE, "{name} of {arity} elements: {turns} turns");
                    if arity >= LARGE {
                        prices.push(price as usize);
                        assert!((arity / 16..arity / 16 + 4 * turns).contains(&(price as usize)), "{name} of {arity} elements for {price}");
                    }
                    assert!(copy.tuple_elems() == expected, "{name} of {arity} elements at {place}");
                    h.process().ctx.reds_left = 4000;
                    let copy = h.push_root(copy);
                    h.gc(true);
                    assert!(h.root(copy).tuple_elems() == expected, "{name} of {arity} elements at {place}");
                    h.process().roots.truncate(kept);
                }
            }
            assert!(prices.iter().max().unwrap() > &(3 * prices.iter().min().unwrap()), "{name}: {prices:?}");
        }
    });
}

/// What is copied so far goes with its scope, and there is no more of it than there is room for.
#[test]
fn a_tuple_copied_in_part_goes_with_its_scope() {
    for (name, arguments) in COPIES {
        for room in [true, false] {
            // What the first turn of the copy came to.
            let first = Arc::new(std::sync::OnceLock::new());
            let tell = first.clone();
            owner(move |h| {
                let entry = body(move |h| {
                    let tuple = h.tuple(&vec![Eterm::NIL; 32 * LARGE]);
                    let args = arguments(tuple, 0);
                    h.process().ctx.reds_left = 1;
                    let came_to = match bif::call_entry(h.process(), builtin(name), &args) {
                        Err(e) if e.is_trap() => "a part",
                        Err(_) => "an error",
                        Ok(_) => "all of it",
                    };
                    tell.set(came_to).unwrap();
                    loop {
                        h.yield_now();
                    }
                });
                // The tuple is of 16 MB.
                let (s, scope) = started(h, if room { 64 * MB } else { 24 * MB }, entry, Eterm::NIL);
                if room {
                    while first.get().is_none() {
                        h.yield_now();
                    }
                    scope.island().stop();
                }
                let outcome = super::runner::tests::outcome(h, &s, &scope);
                assert_eq!(outcome, if room { "{stopped,0}" } else { "memory_exceeded" }, "{name}");
                assert_eq!(first.get(), Some(&if room { "a part" } else { "an error" }), "{name}");
                assert_eq!(scope.account().used(), 0, "{name}");
            });
        }
    }
}

/// What `name` answers when it gets `reds` for each turn, and how many it takes.
fn in_turns(h: &mut Proc, name: &str, args: &[Eterm], reds: i64) -> (BifResult, usize) {
    call_with(h, builtin(name), args, Some(reds))
}

/// The text of `parts`, each so many times, as a list and as a binary.
fn texts(h: &mut Proc, parts: &[(&str, usize)]) -> [Eterm; 2] {
    let text: String = parts.iter().map(|(part, n)| part.repeat(*n)).collect();
    [heap::make_charlist(h.process(), &text), h.binary(text.as_bytes())]
}

/// `demonitor` with `flush` goes through all messages, of which there may be any number: it gives up the
/// turn between them, and what it answers is what it found when it began.
#[test]
fn a_long_mailbox_is_flushed_in_turns() {
    let outcome = ends(512 * MB, |h| {
        let small = Eterm::small;
        let put = |h: &mut Proc, message: Eterm, priority: bool| h.process().mbox.push(heap::OwnedTerm::copy_of(message), priority);
        let down = |h: &mut Proc, monitor: Eterm| {
            let me = h.pid();
            h.tuple(&[atom("DOWN"), monitor, atom("process"), me, atom("noproc")])
        };
        let options = h.list(&[atom("flush"), atom("info")]);
        let me = h.pid();
        // A process that is there until the end, monitored: there is no message for it.
        let other = crate::scheduler::spawn_rust(
            |by| {
                by.receive_any(None);
            },
            Default::default(),
            None,
        );
        for lane in [false, true] {
            for i in 0..LARGE as i64 {
                put(h, small(i), lane);
            }
        }
        let monitored = |h: &mut Proc, target: Eterm| named(h, "erlang:monitor/2", &[atom("process"), target]).expect("a monitor");
        let monitor = monitored(h, other);
        let (answer, turns) = in_turns(h, "erlang:demonitor/2", &[monitor, options], 1000);
        assert!(answer == Ok(Eterm::TRUE) && turns > 6, "{answer:?} in {turns} turns");
        assert_eq!(h.process().mbox.len(), 2 * LARGE);

        // Of one that is gone, the message is the last but one of either lane.
        let gone = monitored(h, me);
        named(h, "erlang:demonitor/1", &[gone]).expect("is gone");
        for (lane, least) in [(false, 6), (true, 2)] {
            let message = down(h, gone);
            put(h, message, lane);
            put(h, atom("ok"), lane);
            let (answer, turns) = in_turns(h, "erlang:demonitor/2", &[gone, options], 1000);
            assert!(answer == Ok(Eterm::FALSE) && turns > least, "{answer:?} in {turns} turns");
        }
        assert_eq!(h.process().mbox.len(), 2 * LARGE + 2);

        // What comes between two turns is not looked at, however much it is, and one that was there is taken though
        // others come before its lane all the time.
        for found in [false, true] {
            if found {
                let message = down(h, gone);
                put(h, message, false);
            }
            let (there, mut turns) = (h.process().mbox.len(), 0);
            let answer = loop {
                h.process().ctx.reds_left = 100;
                turns += 1;
                match bif::call_entry(h.process(), builtin("erlang:demonitor/2"), &[gone, options]) {
                    Err(e) if e.is_trap() => {}
                    answer => break answer,
                }
                for lane in [false, true] {
                    let message = down(h, gone);
                    put(h, message, lane);
                    (0..2000).for_each(|_| put(h, small(-1), lane));
                }
            };
            // (Each turn goes through 1,600, and 4,002 come.)
            assert!(answer == Ok(Eterm::FALSE) && turns > 2 && turns < there / 1600 + 3, "{answer:?} in {turns} turns");
            assert_eq!(h.process().mbox.len(), there - usize::from(found) + 4002 * (turns - 1));
            // The later ones are as they came.
            let later: Vec<_> = h.process().mbox.terms().filter(|m| m.is_tuple() || *m == small(-1)).collect();
            assert_eq!(later.len(), 4002 * (turns - 1));
            for (i, message) in later.iter().enumerate() {
                assert_eq!(message.is_tuple(), i % 2001 == 0);
            }
            h.process().mbox = Default::default();
            for lane in [true, false] {
                (0..LARGE as i64).map(small).chain([atom("ok")]).for_each(|message| put(h, message, lane));
            }
        }

        // All others are there, in their order.
        for _ in [true, false] {
            for i in (0..LARGE as i64).map(small).chain([atom("ok")]) {
                assert_eq!(h.receive_any(Some(Duration::ZERO)), Some(i));
            }
        }
        assert!(h.process().mbox.is_empty());
        named(h, "erlang:send/2", &[other, Eterm::OK]).expect("is sent");
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// A `'DOWN'` that was sent before the monitor went, and that the process has not taken yet, finds no monitor: it does
/// not get into the mailbox, neither while that is flushed nor after it.
#[test]
fn a_down_on_its_way_is_flushed_too() {
    owner(|h| {
        let small = Eterm::small;
        for i in 0..LARGE as i64 {
            h.process().mbox.push(heap::OwnedTerm::immediate(small(i)), false);
        }
        let other = crate::scheduler::spawn_rust(
            |by| {
                by.receive_any(None);
            },
            Default::default(),
            None,
        );
        let monitor = named(h, "erlang:monitor/2", &[atom("process"), other]).expect("a monitor");
        assert_eq!(h.process().shared().inbound.pending(), 0);
        // What the end of `other` sends.
        let me = crate::scheduler::lookup(h.pid().pid_id()).expect("is there");
        let gone = Signal::MonitorDown { ref_id: monitor.word(0), reason: heap::OwnedTerm::immediate(atom("normal")) };
        crate::scheduler::push_signal(&me, gone, false);
        assert_eq!(h.process().shared().inbound.pending(), 1);
        let options = h.list(&[atom("flush"), atom("info")]);
        let (answer, turns) = in_turns(h, "erlang:demonitor/2", &[monitor, options], 1000);
        assert!(answer == Ok(Eterm::TRUE) && turns > 2, "{answer:?} in {turns} turns");
        crate::scheduler::fetch_signals(h.process());
        assert_eq!(h.process().shared().inbound.pending(), 0);
        assert!(h.process().mbox.terms().eq((0..LARGE as i64).map(small)));
    });
}

/// Each lane of the mailbox is gone through as far as it went when the monitor was cancelled: what comes later in one
/// takes nothing of what is due to the other.
#[test]
fn what_comes_in_one_lane_takes_no_turn_of_the_other() {
    owner(|h| {
        let small = Eterm::small;
        let me = h.pid();
        let options = h.list(&[atom("flush"), atom("info")]);
        for empty in [true, false] {
            let put = |h: &mut Proc, message: Eterm, priority: bool| h.process().mbox.push(heap::OwnedTerm::copy_of(message), priority);
            h.process().mbox = Default::default();
            let gone = named(h, "erlang:monitor/2", &[atom("process"), me]).expect("a monitor");
            named(h, "erlang:demonitor/1", &[gone]).expect("is gone");
            let down = h.tuple(&[atom("DOWN"), gone, atom("process"), me, atom("noproc")]);
            // One lane has nothing, the other has the `'DOWN'` as its last.
            (0..LARGE as i64).for_each(|i| put(h, small(i), !empty));
            put(h, down, !empty);
            let mut turns = 0;
            let answer = loop {
                h.process().ctx.reds_left = 100;
                turns += 1;
                match bif::call_entry(h.process(), builtin("erlang:demonitor/2"), &[gone, options]) {
                    Err(e) if e.is_trap() => {}
                    answer => break answer,
                }
                put(h, down, empty);
                (0..2000).for_each(|_| put(h, small(-1), empty));
            };
            assert!(answer == Ok(Eterm::FALSE) && turns > 2, "{answer:?} in {turns} turns");
            let left: Vec<_> = h.process().mbox.terms().collect();
            let (old, new): (Vec<_>, Vec<_>) = left.into_iter().partition(|m| m.as_small().is_some_and(|i| i >= 0));
            assert!(old.into_iter().eq((0..LARGE as i64).map(small)));
            assert_eq!(new.len(), (turns - 1) * 2001);
            assert!(new.iter().enumerate().all(|(i, m)| m.is_tuple() == (i % 2001 == 0)));
        }
    });
}

/// However often a key comes, what is made of it is one entry: a scope with a limit ends for too many keys that hash to
/// the same, not for one that was given many times.
#[test]
fn a_key_that_is_given_many_times_is_one_key() {
    let small = Eterm::small;
    let outcome = ends(1024 * MB, move |h| {
        for others in [0, 1, 40] {
            for n in [1024, 1025, 5000, 2 * LARGE as i64] {
                for boxed in [false, true] {
                    let mut pairs: Vec<_> = (0..n).map(|i| (if boxed { h.tuple(&[atom("ok"), small(7)]) } else { atom("ok") }, small(i))).collect();
                    // (The others come in between.)
                    (0..others).for_each(|i| pairs.insert((i * 25) as usize, (small(i), small(i))));
                    let key = pairs[pairs.len() - 1].0;
                    let keys: Vec<_> = pairs.iter().map(|pair| pair.0).collect();
                    let list: Vec<_> = pairs.iter().map(|pair| h.tuple(&[pair.0, pair.1])).collect();
                    let (list, keys) = (h.list(&list), h.list(&keys));
                    for reds in [50, 4000] {
                        let map = in_turns(h, "maps:from_list/1", &[list], reds).0.expect("a map");
                        assert!(crate::map::size(map) as i64 == others + 1 && crate::map::get(map, key) == Some(small(n - 1)), "{n} times, {others} others");
                        let map = in_turns(h, "maps:from_keys/2", &[keys, small(-1)], reds).0.expect("a map");
                        assert!(crate::map::size(map) as i64 == others + 1 && crate::map::get(map, key) == Some(small(-1)), "{n} times, {others} others");
                    }
                }
            }
        }
        // A few keys that hash to the same, all of them often.
        let pairs: Vec<_> = (0..20_000).map(|i| (small(i % 1024), small(i))).collect();
        let map = crate::map::from_colliding(h.process(), &pairs);
        assert_eq!(crate::map::size(map), 1024);
    });
    assert_eq!(outcome, "{returned,normal}");
    let outcome = ends(1024 * MB, move |h| {
        let pairs: Vec<_> = (0..1025).map(|i| (small(i), small(i))).collect();
        crate::map::from_colliding(h.process(), &pairs);
        h.yield_now();
        unreachable!("the scope has ended");
    });
    assert_eq!(outcome, "memory_exceeded");
}

/// The iterator of a map that a program has made may have any number of links.
#[test]
fn a_long_iterator_is_looked_at_in_turns() {
    let outcome = ends(256 * MB, |h| {
        let key = Eterm::small(1);
        let keys = h.list(&[key]);
        let map = named(h, "maps:from_keys/2", &[keys, key]).expect("a map");
        let rest = heap::make_cons(h.process(), Eterm::small(0), map);
        for (end, valid) in [(atom("none"), true), (rest, true), (atom("ok"), false), (Eterm::NIL, false)] {
            let iterator = (0..LARGE).fold(end, |next, _| h.tuple(&[key, key, next]));
            let (answer, turns) = in_turns(h, "erts_internal:mc_iterator/1", &[iterator], 1000);
            assert_eq!(answer, Ok(if valid { iterator } else { Eterm::NIL }));
            assert!(turns > 2, "{turns} turns");
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// Of an ordered iterator that was used, all keys that are left are looked for, whatever is left of the turn, and
/// nothing is made.
#[test]
fn all_keys_of_an_iterator_are_looked_for() {
    let check = |h: &mut Proc| {
        let small = Eterm::small;
        for size in [1, 40] {
            let present: Vec<_> = (0..size).map(small).collect();
            let list = h.list(&present);
            let map = named(h, "maps:from_keys/2", &[list, small(0)]).expect("a map");
            let iterator = |h: &mut Proc, path: Eterm| {
                let rest = heap::make_cons(h.process(), path, map);
                h.tuple(&[small(0), small(0), rest])
            };
            let long: Vec<_> = present.iter().copied().cycle().take(LARGE).collect();
            let bad = [&long[..], &[atom("none")]].concat();
            let (long, bad, short) = (h.list(&long), h.list(&bad), h.list(&[small(0), atom("none")]));
            let improper = heap::make_list_with_tail(h.process(), &[small(0)], atom("x"));
            for (path, valid, least) in [
                (long, true, 2), (bad, false, 2), (short, false, 1), (improper, false, 1), (Eterm::NIL, true, 1),
                (small(0), true, 1), (small((1 << 40) - 1), false, 1), (small(-1), false, 1), (atom("x"), false, 1),
            ] {
                let iterator = iterator(h, path);
                for reds in [32, 64, 1000] {
                    let (answer, turns) = in_turns(h, "erts_internal:mc_iterator/1", &[iterator], reds);
                    assert_eq!(answer, Ok(if valid { iterator } else { Eterm::NIL }), "{size} keys, {reds} reductions");
                    assert!(turns >= least, "{turns} turns");
                }
            }
        }
    };
    owner(check);
    assert_eq!(ends(256 * MB, check), "{returned,normal}");
}

/// Whether an iterator is one does not depend on where a turn ends: with the least there is in each it is what it is in
/// one, after any number of links, for any key that is missing, and where the iterator goes on with a map at once.
#[test]
fn an_iterator_is_the_same_in_any_turns() {
    let check = |h: &mut Proc| {
        let small = Eterm::small;
        for size in [3, 40] {
            let keys: Vec<_> = (0..size).map(small).collect();
            let list = h.list(&keys);
            let map = named(h, "maps:from_keys/2", &[list, small(0)]).expect("a map");
            let ways = 1 + 2 * keys.len();
            for missing in (0..ways).map(|i| i.checked_sub(1)) {
                let mut path: Vec<_> = keys.iter().chain(&keys).copied().collect();
                if let Some(i) = missing {
                    path[i] = atom("none");
                }
                let path = h.list(&path);
                let rest = heap::make_cons(h.process(), path, map);
                let mut linked = rest;
                for links in 0..40 {
                    if links % 13 == 1 {
                        let (whole, turns) = in_turns(h, "erts_internal:mc_iterator/1", &[linked], 1 << 20);
                        assert_eq!((whole, turns), (Ok(if missing.is_none() { linked } else { Eterm::NIL }), 1));
                        let (parts, turns) = in_turns(h, "erts_internal:mc_iterator/1", &[linked], 1);
                        assert!(parts == whole && turns >= missing.unwrap_or(ways - 1), "{parts:?} in {turns} turns");
                    }
                    linked = h.tuple(&[small(0), small(0), linked]);
                }
                // Here the answer is the next entries.
                let next = in_turns(h, "erts_internal:mc_iterator/1", &[rest], 1);
                let entry = next.0.expect("an answer");
                assert_eq!((entry.is_nil(), next.1), (missing == Some(0), 1));
            }
        }
    };
    owner(check);
    assert_eq!(ends(64 * MB, check), "{returned,normal}");
}

/// The keys of an iterator may be of any size too: a look at one is charged, in a scope and in none, in a small map
/// (which compares them) and in a large one (which hashes them).
#[test]
fn a_look_at_a_long_key_of_an_iterator_is_work() {
    let check = |h: &mut Proc| {
        let key = h.list(&vec![Eterm::small(1); LARGE]);
        let same = h.list(&vec![Eterm::small(1); LARGE]);
        for others in [0, 40] {
            let keys: Vec<_> = (0..others).map(Eterm::small).chain([key]).collect();
            let list = h.list(&keys);
            let map = named(h, "maps:from_keys/2", &[list, key]).expect("a map");
            let path = h.list(&[same; 50]);
            let rest = heap::make_cons(h.process(), path, map);
            let iterator = h.tuple(&[key, key, rest]);
            let (mut turns, reds) = (0, 1000);
            let answer = loop {
                h.process().ctx.reds_left = reds;
                turns += 1;
                match bif::call_entry(h.process(), builtin("erts_internal:mc_iterator/1"), &[iterator]) {
                    Err(e) if e.is_trap() => {}
                    answer => break answer,
                }
            };
            assert!(answer == Ok(iterator) && turns > 25, "{answer:?} in {turns} turns, {others} others");
        }
    };
    owner(check);
    assert_eq!(ends(512 * MB, check), "{returned,normal}");
}

/// As many entries of an ordered iterator come at a time as the turn is worth: a long key may take all of it, short ones
/// come 64 at a time, and in the end each has come once.
#[test]
fn long_keys_of_an_iterator_come_few_at_a_time() {
    let check = |h: &mut Proc| {
        let small = Eterm::small;
        let long = h.list(&vec![small(1); LARGE]);
        for (others, wide) in [(6, true), (59, true), (99, false)] {
            let keys: Vec<_> = (0..others).map(|i| if wide { h.tuple(&[small(i), long]) } else { small(i) }).collect();
            let list = h.list(&keys);
            let map = named(h, "maps:from_keys/2", &[list, long]).expect("a map");
            // (Not the keys of the map, but others like them.)
            let same = h.list(&vec![small(1); LARGE]);
            let mut left: Vec<_> = (0..others).map(|i| if wide { h.tuple(&[small(i), same]) } else { small(i) }).collect();
            left.reverse();
            let (mut path, mut calls) = (h.list(&left), 0);
            while !path.is_nil() {
                h.process().ctx.reds_left = 4000;
                let mut chain = named(h, "erts_internal:map_next/3", &[path, map, atom("iterator")]).expect("entries");
                calls += 1;
                let mut came = 0;
                while chain.is_tuple() {
                    let &[key, value, rest] = chain.tuple_elems() else { panic!("no link") };
                    assert!(crate::term::eq_exact(key, left[0]) && value == long);
                    left.remove(0);
                    (chain, came) = (rest, came + 1);
                }
                assert!(if wide { came <= 14 } else { came == 64 || left.is_empty() }, "{came} at once, {others} others");
                path = if chain.is_cons() { chain.head() } else { Eterm::NIL };
            }
            assert!(left.is_empty() && calls >= if wide { others as usize / 14 } else { 2 }, "{} left after {calls} calls", left.len());
        }
    };
    owner(check);
    assert_eq!(ends(512 * MB, check), "{returned,normal}");
}

/// Options and digits, of which there may be any number, are gone through in turns, and none is lost
/// between them: neither the first, nor the last.
#[test]
fn a_long_argument_is_read_in_turns() {
    let outcome = ends(512 * MB, |h| {
        let small = Eterm::small;
        let me = h.pid();
        // `first`, very many of `elem`, and `last`.
        let list = |h: &mut Proc, first: &[Eterm], elem: Eterm, last: &[Eterm]| h.list(&[first, &vec![elem; LARGE], last].concat());
        let option = |h: &mut Proc, name: &str, value: Eterm| h.tuple(&[atom(name), value]);
        let mut cases: Vec<(&str, Vec<Eterm>, Option<Eterm>)> = Vec::new();

        let priority = list(h, &[], atom("priority"), &[]);
        cases.push(("erlang:link/2", vec![me, priority], Some(Eterm::TRUE)));
        cases.push(("erlang:exit_signal/3", vec![me, atom("normal"), priority], Some(Eterm::TRUE)));
        // Nobody is monitored any more: only with `info` is that told.
        let gone = named(h, "erlang:monitor/2", &[atom("process"), me]).expect("a monitor");
        named(h, "erlang:demonitor/1", &[gone]).expect("is gone");
        for (first, last) in [(&[atom("info")][..], &[][..]), (&[], &[atom("info")])] {
            let options = list(h, first, atom("flush"), last);
            cases.push(("erlang:demonitor/2", vec![gone, options], Some(Eterm::FALSE)));
        }
        let options = list(h, &[], atom("nosuspend"), &[]);
        cases.push(("erlang:send/3", vec![me, small(1), options], Some(Eterm::OK)));
        let (tag, alias) = (option(h, "tag", small(1)), option(h, "alias", atom("explicit_unalias")));
        let options = list(h, &[alias], tag, &[]);
        cases.push(("erlang:monitor/3", vec![atom("process"), me, options], None));
        let (sync, relative) = (option(h, "async", Eterm::FALSE), option(h, "abs", Eterm::FALSE));
        let (sync, relative) = (list(h, &[], sync, &[]), list(h, &[], relative, &[]));
        cases.push(("erlang:read_timer/2", vec![gone, sync], Some(Eterm::FALSE)));
        cases.push(("erlang:cancel_timer/2", vec![gone, sync], Some(Eterm::FALSE)));
        cases.push(("erlang:start_timer/4", vec![small(1 << 30), me, small(1), relative], None));
        cases.push(("erlang:send_after/4", vec![small(1 << 30), me, small(1), relative], None));
        let major = option(h, "type", atom("major"));
        let options = list(h, &[], major, &[]);
        cases.push(("erlang:garbage_collect/2", vec![me, options], Some(Eterm::TRUE)));
        let signed = option(h, "signed", Eterm::TRUE);
        let options = list(h, &[], signed, &[]);
        cases.push(("atomics:new/2", vec![small(1), options], None));

        let float = heap::make_float(h.process(), 0.5);
        let decimals = option(h, "decimals", small(1));
        let options = list(h, &[decimals], atom("compact"), &[]);
        let [text, bytes] = texts(h, &[("0.5", 1)]);
        cases.push(("erlang:float_to_list/2", vec![float, options], Some(text)));
        cases.push(("erlang:float_to_binary/2", vec![float, options], Some(bytes)));
        let minor = option(h, "minor_version", small(0));
        let few = h.list(&[minor]);
        let encoded = named(h, "erlang:term_to_binary/2", &[float, few]).expect("is encoded");
        let options = list(h, &[minor], atom("deterministic"), &[]);
        cases.push(("erlang:term_to_binary/2", vec![float, options], Some(encoded)));
        let options = list(h, &[atom("used")], atom("safe"), &[]);
        let size = crate::binary::byte_size(encoded) as i64;
        let decoded = h.tuple(&[float, small(size)]);
        cases.push(("erlang:binary_to_term/2", vec![encoded, options], Some(decoded)));

        let (one, line) = (h.binary(b"x"), h.binary(b"axbxc"));
        let parts = [b"a", b"b", b"c"].map(|part| h.binary(part));
        let parts = h.list(&parts);
        for (first, last) in [(&[atom("global")][..], &[][..]), (&[], &[atom("global")])] {
            let options = list(h, first, atom("trim"), last);
            cases.push(("binary:split/3", vec![line, one, options], Some(parts)));
        }
        // Both the options and the text take more than a turn.
        let long = [vec![b'x'], vec![b'b'; 64 * LARGE], b"xx".to_vec()].concat();
        let hay = h.binary(&long);
        let within = |h: &mut Proc, from: i64, len: i64| {
            let part = h.tuple(&[small(from), small(len)]);
            option(h, "scope", part)
        };
        let (all, some) = (within(h, 0, long.len() as i64), within(h, 1, long.len() as i64 - 2));
        let options = list(h, &[], all, &[some]);
        let found = h.tuple(&[small(long.len() as i64 - 2), small(1)]);
        let all_found = h.list(&[found]);
        cases.push(("binary:match/3", vec![hay, one, options], Some(found)));
        cases.push(("binary:matches/3", vec![hay, one, options], Some(all_found)));
        let patterns = list(h, &[], one, &[]);
        let compiled = h.tuple(&[atom("ac"), patterns]);
        cases.push(("binary:compile_pattern/1", vec![patterns], Some(compiled)));

        let digits = 16 * LARGE;
        let float = heap::make_float(h.process(), -1.25);
        let [text, bytes] = texts(h, &[("-12.5", 1), ("0", digits), ("e-1", 1)]);
        cases.push(("erlang:list_to_float/1", vec![text], Some(float)));
        cases.push(("erlang:binary_to_float/1", vec![bytes], Some(float)));
        for (end, value, rest) in [("e-1xy", -1.25, "xy"), ("e+xy", -12.5, "e+xy"), ("", -12.5, "")] {
            let [text, _] = texts(h, &[("-12,5", 1), ("0", digits), (end, 1)]);
            let [rest, _] = texts(h, &[(rest, 1)]);
            let value = heap::make_float(h.process(), value);
            let answer = h.tuple(&[value, rest]);
            cases.push(("string:list_to_float/1", vec![text], Some(answer)));
        }
        for (sign, value) in [("", 42), ("-", -42), ("+", 42)] {
            let [text, bytes] = texts(h, &[(sign, 1), ("0", digits), ("42", 1)]);
            let answer = h.tuple(&[small(value), Eterm::NIL]);
            cases.push(("erlang:binary_to_integer/1", vec![bytes], Some(small(value))));
            cases.push(("erlang:list_to_integer/1", vec![text], Some(small(value))));
            cases.push(("erts_internal:binary_to_integer/2", vec![bytes, small(10)], Some(small(value))));
            cases.push(("erts_internal:list_to_integer/2", vec![text, small(10)], Some(answer)));
        }
        let context = named(h, "erlang:md5_init/0", &[]).expect("a context");
        cases.push(("erlang:md5_update/2", vec![context, bytes], None));

        for (name, args, expected) in cases {
            let (answer, turns) = in_turns(h, name, &args, 1000);
            let answer = answer.unwrap_or_else(|e| panic!("{name}: {e:?}"));
            assert!(expected.is_none_or(|expected| crate::term::eq_exact(answer, expected)), "{name}");
            assert!(turns > 2, "{name}: {turns} turns");
        }

        // The options of what is made, seen by the answer: a reference beside the pid, or none.
        let words = option(h, "min_heap_size", small(1));
        let plain = list(h, &[], words, &[]);
        let monitored = list(h, &[atom("monitor")], words, &[]);
        let tags = list(h, &[], tag, &[]);
        let nested = option(h, "monitor", tags);
        let nested = h.list(&[words, nested, words]);
        for (options, answers) in [(plain, 0), (monitored, 2), (nested, 2)] {
            let (answer, turns) = in_turns(h, "erlang:spawn_opt/4", &[atom("erlang"), atom("node"), Eterm::NIL, options], 1000);
            let answer = answer.unwrap();
            assert_eq!(if answer.is_tuple() { answer.arity() } else { 0 }, answers);
            assert!(turns > 2, "{turns} turns");
        }
        let bad = h.list(&[tag, small(1)]);
        let bad = option(h, "monitor", bad);
        let improper = heap::make_cons(h.process(), tag, small(1));
        let improper = option(h, "monitor", improper);
        let (reply, no) = (option(h, "reply_tag", atom("reply_tag")), option(h, "reply", atom("no")));
        for (options, told) in [
            (list(h, &[reply], words, &[]), Some(false)),
            (list(h, &[reply, bad], words, &[]), Some(true)),
            (list(h, &[improper], words, &[reply]), Some(true)),
            (list(h, &[no, bad], words, &[]), None),
        ] {
            let (answer, turns) = in_turns(h, "erlang:spawn_request/4", &[atom("erlang"), atom("node"), Eterm::NIL, options], 1000);
            assert!(answer.unwrap().is_ref() && turns > 2, "{turns} turns");
            loop {
                // Those that are older.
                let message = h.receive_any(told.map(|_| Duration::from_secs(60)).or(Some(Duration::ZERO)));
                match message.filter(|m| m.is_tuple() && m.arity() == 4 && m.word_term(0) == atom("reply_tag")) {
                    Some(message) => {
                        assert_eq!(Some(message.word_term(3) == atom("badopt")), told);
                        break;
                    }
                    None if told.is_none() && message.is_none() => break,
                    None => assert!(message.is_some(), "no answer"),
                }
            }
        }

        // What is said of the caller, for the trace.
        let maps = [1, 2].map(|i| crate::map::from_pairs(h.process(), &[(small(1), small(i))]));
        let [info, last] = maps.map(|map| option(h, "error_info", map));
        let proper = list(h, &[], info, &[last]);
        let other = list(h, &[], info, &[last, small(1)]);
        let improper = (0..LARGE).fold(small(1), |rest, _| heap::make_cons(h.process(), info, rest));
        for (infos, found) in [(proper, Some(maps[1])), (other, None), (improper, None)] {
            let (answer, turns) = in_turns(h, "erlang:error/3", &[small(1), Eterm::NIL, infos], 1000);
            assert!(answer.is_err() && turns > 2, "{turns} turns");
            assert_eq!(h.process().failure.take(), found.map(crate::process::Failure::Info));
        }

        // A record of so many fields, and a map of so many keys.
        const FIELDS: usize = 4096;
        let names: Vec<_> = (0..FIELDS).map(|i| atom(&format!("field_{i}"))).collect();
        let fields: Vec<_> = names.iter().enumerate().map(|(i, &name)| h.tuple(&[name, small(i as i64)])).collect();
        let is_exported = crate::map::from_pairs(h.process(), &[(atom("is_exported"), Eterm::TRUE)]);
        let few = [atom("true"), atom("ok"), h.list(&fields), is_exported];
        let (record, turns) = in_turns(h, "records:create/4", &few, 100);
        let record = record.unwrap();
        assert!(turns > 4 && crate::record::exported(record), "{turns} turns");
        assert!((0..FIELDS).all(|i| crate::record::field(record, i) == names[i] && crate::record::value(record, i) == small(i as i64)));
        // Of its fields every second one gets a new value. Then there is one more that it has not, or several.
        let mut updates: Vec<_> = names.iter().step_by(2).map(|&name| (name, Eterm::NIL)).collect();
        let every_second = crate::map::from_pairs(h.process(), &updates);
        let args = |updates| [record, atom("true"), atom("ok"), updates];
        for reds in [1, 7, 100] {
            let (updated, turns) = in_turns(h, "records:update/4", &args(every_second), reds);
            let updated = updated.unwrap();
            assert!(turns as i64 > FIELDS as i64 / 32 / reds, "{turns} turns of {reds}");
            assert!((0..FIELDS).all(|i| crate::record::field(updated, i) == names[i]
                && crate::record::value(updated, i) == if i % 2 == 0 { Eterm::NIL } else { small(i as i64) }));
        }
        let long = (0..LARGE).fold(Eterm::NIL, |rest, _| heap::make_cons(h.process(), small(1), rest));
        let longer = heap::make_cons(h.process(), small(1), long);
        let [no_field, a_field] = ["no", "a"].map(|which| atom(&format!("{which}_field")));
        let of_none = [longer, long, no_field, a_field].map(|name| (name, Eterm::NIL));
        for (more, first) in [(&of_none[2..3], of_none[2].0), (&of_none[2..], of_none[3].0), (&of_none[..2], long)] {
            updates.truncate(FIELDS / 2);
            updates.extend(more);
            let updates = crate::map::from_pairs(h.process(), &updates);
            let (updated, turns) = in_turns(h, "records:update/4", &args(updates), 100);
            assert!(turns > 4, "{turns} turns");
            assert_eq!(updated.unwrap_err().reason.tuple_elems()[1].tuple_elems()[1], first);
        }
        let twice = [&fields[..], &fields[..1]].concat();
        let twice = h.list(&twice);
        assert!(in_turns(h, "records:create/4", &[atom("true"), atom("ok"), twice, is_exported], 100).0.is_err());
        let keys: Vec<_> = (0..LARGE as i64).map(small).collect();
        let keys = h.list(&keys);
        let (map, turns) = in_turns(h, "maps:from_keys/2", &[keys, small(1)], 1000);
        assert!(turns > 2 && crate::map::size(map.unwrap()) == LARGE as _, "{turns} turns");
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// A table and an alias are there when all their options have been read, not before: if the last one is
/// none, nothing is, and a name is free or taken as it is then.
#[test]
fn what_is_made_of_many_options_is_made_at_the_end() {
    let outcome = ends(256 * MB, |h| {
        let tables = || crate::ets::all_tables().len();
        let aliases = |h: &mut Proc| (h.process().aliases.len(), h.process().monitor_aliases.len());
        let table = |h: &mut Proc, name: &str, last: &[Eterm]| {
            let options = h.list(&[&vec![atom("public"); LARGE], last].concat());
            (builtin("ets:new/2"), [atom(name), options])
        };
        let begin = |h: &mut Proc, entry: &BifEntry, args: &[Eterm]| {
            h.process().ctx.reds_left = 1;
            assert!(bif::call_entry(h.process(), entry, args).is_err_and(|e| e.is_trap()));
        };
        // Others look at the name, and one takes it, while this one reads.
        for taken in [false, true] {
            let (entry, args) = table(h, "ok", &[atom("named_table")]);
            let there = tables();
            begin(h, entry, &args);
            assert!(tables() == there && crate::ets::whereis(args[0].0).is_none());
            if taken {
                let opts = crate::ets::TableOpts { named_table: true, ..Default::default() };
                crate::ets::new_table(args[0].0, opts, h.pid().0).unwrap();
            }
            let (answer, turns) = in_turns(h, "ets:new/2", &args, 1000);
            assert!(turns > 2 && answer.is_err() == taken && tables() == there + 1, "{turns} turns");
            // The one who came first has it, with the access it asked for.
            let access = named(h, "ets:info/2", &[args[0], atom("protection")]);
            assert_eq!(access, Some(atom(if taken { "protected" } else { "public" })));
            named(h, "ets:delete/1", &[args[0]]).expect("is deleted");
        }
        let (_, args) = table(h, "ok", &[atom("named_table"), Eterm::OK]);
        let there = tables();
        assert!(in_turns(h, "ets:new/2", &args, 1000).0.is_err());
        assert!(tables() == there && crate::ets::whereis(args[0].0).is_none());
        // `auto` is a value of one option alone, at the end of many as of few.
        for (option, taken) in [("read_concurrency", false), ("decentralized_counters", false), ("write_concurrency", true)] {
            let option = h.tuple(&[atom(option), atom("auto")]);
            let few = h.list(&[option]);
            let few = named(h, "ets:new/2", &[atom("ok"), few]);
            let (_, args) = table(h, "ok", &[option]);
            let there = tables();
            let (many, turns) = in_turns(h, "ets:new/2", &args, 1000);
            assert!(turns > 2 && few.is_some() == taken && many.is_ok() == taken, "{turns} turns");
            assert_eq!(tables(), there + usize::from(taken));
            for made in few.into_iter().chain(many) {
                assert_eq!(named(h, "ets:info/2", &[made, atom("write_concurrency")]), Some(atom("auto")));
                named(h, "ets:delete/1", &[made]).expect("is deleted");
            }
        }
        // The last of two heirs, whose data is the caller's until then.
        let me = h.pid();
        let data = h.list(&[Eterm::small(1), Eterm::small(2)]);
        let heirs = [h.tuple(&[atom("heir"), atom("none")]), h.tuple(&[atom("heir"), me, data])];
        let (_, args) = table(h, "ok", &heirs);
        let made = in_turns(h, "ets:new/2", &args, 1000).0.unwrap();
        assert_eq!(named(h, "ets:info/2", &[made, atom("heir")]), Some(me));

        for (last, made) in [("reply", Some(1)), ("explicit_unalias", Some(0)), ("ok", None)] {
            let options = h.list(&[&vec![atom("reply"); LARGE], &[atom(last)][..]].concat());
            let before = aliases(h);
            begin(h, builtin("erlang:alias/1"), &[options]);
            assert_eq!(aliases(h), before);
            let (answer, turns) = in_turns(h, "erlang:alias/1", &[options], 1000);
            assert!(turns > 2 && answer.is_ok() == made.is_some(), "{turns} turns");
            let expected = made.map_or(before, |reply| (before.0 + 1, before.1 + reply));
            assert_eq!(aliases(h), expected, "{last}");
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// Items of `process_info/2`, of which there may be any number, are answered in their order, those that come again
/// again, with what they are in a short list. What is no item is `badarg` of any process.
#[test]
fn many_items_are_told_of_in_their_order() {
    let outcome = ends(256 * MB, |h| {
        let furnish = |h: &mut Proc| {
            let keys = [Eterm::small(1), h.binary(b"key"), heap::make_float(h.process(), 1.0)];
            for (&key, value) in keys[..2].iter().zip([5, 6]) {
                named(h, "erlang:put/2", &[key, Eterm::small(value)]).expect("is put");
            }
            keys
        };
        let keys = furnish(h);
        let mut asked = ["trap_exit", "memory", "messages", "dictionary", "registered_name", "reductions", "links"].map(atom).to_vec();
        asked.extend(keys.map(|key| h.tuple(&[atom("dictionary"), key])));
        let short = h.list(&asked);
        let all: Vec<_> = (0..LARGE).map(|n| (n * n + n / 7) % asked.len()).collect();
        let items: Vec<_> = all.iter().map(|&i| asked[i]).collect();
        let (long, improper) = (h.list(&items), heap::make_list_with_tail(h.process(), &items, Eterm::OK));
        let wrong = h.list(&[&items[..], &[atom("undefined")]].concat());
        let me = h.pid();
        let other = h.spawn(move |h| {
            furnish(h);
            h.send(me, Eterm::OK);
            h.receive_any(None);
        });
        h.receive_any(None).expect("is furnished");
        let gone = h.spawn(|_| {});
        while crate::scheduler::is_alive(gone) {
            h.yield_now();
        }
        for target in [me, other] {
            let expected: Vec<_> = named(h, "erlang:process_info/2", &[target, short]).unwrap().list_iter().collect();
            assert!(expected.iter().zip(&asked).all(|(told, &item)| crate::term::eq_exact(told.tuple_elems()[0], item)));
            assert!(crate::term::eq_exact(expected[8].tuple_elems()[1], Eterm::small(6)) && expected[9].tuple_elems()[1] == Eterm::UNDEFINED);
            let answer = if target == me {
                let (answer, turns) = in_turns(h, "erlang:process_info/2", &[me, long], 10);
                assert!(turns > 10, "{turns} turns");
                answer.ok()
            } else {
                named(h, "erlang:process_info/2", &[target, long])
            };
            let told: Vec<_> = answer.unwrap().list_iter().collect();
            assert_eq!(told.len(), all.len());
            for (&told, &i) in told.iter().zip(&all) {
                // (Its memory and its reductions are other ones by now.)
                let same = told.tuple_elems()[0] == asked[i] && [1, 5].contains(&i);
                assert!(same || crate::term::eq_exact(told, expected[i]), "{told} and not {}", expected[i]);
            }
            for i in [1, 5] {
                let mut of_one = told.iter().zip(&all).filter(|(_, &at)| at == i).map(|(told, _)| told.tuple_elems()[1]);
                let first = of_one.next().unwrap();
                assert!(of_one.all(|value| crate::term::eq_exact(value, first)));
            }
        }
        assert_eq!(named(h, "erlang:process_info/2", &[gone, long]), Some(Eterm::UNDEFINED));
        let few = h.list(&[atom("links"), atom("undefined")]);
        for target in [me, other, gone] {
            for items in [wrong, improper, few] {
                assert_eq!(named(h, "erlang:process_info/2", &[target, items]), None);
            }
        }
        h.send(other, Eterm::OK);
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// `process_info` pays for its looks at the keys it is asked for, in a scope and in none: with those worth more than half
/// a turn, 50 items take 25 turns at least. (They are equal, but each is there by itself: a look at the very key it has
/// costs nothing.)
fn a_look_at_a_long_key_is_work(h: &mut Proc) {
    let me = h.pid();
    let items: Vec<_> = (0..50)
        .map(|_| {
            let key = h.list(&vec![Eterm::small(1); LARGE]);
            h.tuple(&[atom("dictionary"), key])
        })
        .collect();
    let items = h.list(&items);
    let mut turns = 0;
    let told = loop {
        h.process().ctx.reds_left = 1000;
        turns += 1;
        match bif::call_entry(h.process(), builtin("erlang:process_info/2"), &[me, items]) {
            Err(e) if e.is_trap() => {}
            answer => break answer.expect("is told"),
        }
    };
    assert!(told.list_iter().count() == 50 && turns > 25, "{turns} turns");
}

/// Of the dictionary, `process_info` copies what it is asked for, once, however often that is.
#[test]
fn only_the_entries_that_are_asked_for_are_copied() {
    let outcome = ends(512 * MB, |h| {
        // 16 MB, of the key `big`.
        let furnish = |h: &mut Proc| {
            let value = h.list(&vec![Eterm::small(1); 1 << 20]);
            named(h, "erlang:put/2", &[atom("big"), value]).expect("is put");
        };
        furnish(h);
        let me = h.pid();
        let other = h.spawn(move |h| {
            furnish(h);
            h.send(me, Eterm::OK);
            h.receive_any(None);
        });
        h.receive_any(None).expect("is furnished");
        let [none, big] = ["none", "big"].map(|key| h.tuple(&[atom("dictionary"), atom(key)]));
        for target in [me, other] {
            for n in [1, 64, 65, LARGE] {
                let items = h.list(&vec![none; n]);
                let before = h.process().scope.account().used();
                let told = named(h, "erlang:process_info/2", &[target, items]).expect("is told");
                let more = h.process().scope.account().used() - before;
                assert!(more < 8 * MB as i64, "{more} bytes for {n} items");
                assert_eq!(told.list_iter().count(), n);
                assert!(told.list_iter().all(|told| crate::term::eq_exact(told.tuple_elems()[0], none) && told.tuple_elems()[1] == Eterm::UNDEFINED));
            }
            for n in [2, 100] {
                let items = h.list(&vec![big; n]);
                let told: Vec<_> = named(h, "erlang:process_info/2", &[target, items]).expect("is told").list_iter().collect();
                let value = told[0].tuple_elems()[1];
                assert_eq!((told.len(), value.list_iter().count()), (n, 1 << 20));
                assert!(told.iter().all(|told| told.tuple_elems()[1].0 == value.0));
            }
        }
        h.send(other, Eterm::OK);
        a_look_at_a_long_key_is_work(h);
    });
    assert_eq!(outcome, "{returned,normal}");
    owner(a_look_at_a_long_key_is_work);
}

/// What a process tells of itself may be of any size. Asked by another or by itself, it tells it in turns, in which others
/// run, and it is all there. What it does itself with its dictionary goes in turns too.
#[test]
fn a_process_tells_much_of_itself_in_turns() {
    let check = |h: &mut Proc| {
        const MANY: usize = 200_000;
        let furnish = |h: &mut Proc| {
            for i in 0..MANY as i64 {
                h.process().dict.put(Eterm::small(i), Eterm::small(i / 2));
                h.process().mbox.push(heap::OwnedTerm::immediate(Eterm::small(-i)), false);
            }
        };
        furnish(h);
        let me = h.pid();
        let other = h.spawn(move |h| {
            furnish(h);
            h.send(me, Eterm::TRUE);
            let taken = h.receive(|message| message == Eterm::OK, None);
            assert_eq!(taken, Some(Eterm::OK));
        });
        assert_eq!(h.receive(|message| message == Eterm::TRUE, None), Some(Eterm::TRUE));
        for target in [me, other] {
            for (item, sum) in [("messages", -1), ("dictionary", 1)] {
                let told = named(h, "erlang:process_info/2", &[target, atom(item)]).expect("is told");
                let numbers = told.tuple_elems()[1].list_iter().map(|told| if told.is_tuple() { told.tuple_elems()[0] } else { told });
                let (count, all) = numbers.fold((0, 0), |(count, all), n| (count + 1, all + n.as_small().unwrap()));
                assert_eq!((count, all), (MANY, sum * (MANY as i64 * (MANY as i64 - 1) / 2)));
            }
            // As many keys as there are entries, and each a second time.
            let items: Vec<_> = (0..MANY as i64).chain(0..MANY as i64).map(|i| h.tuple(&[atom("dictionary"), Eterm::small(i)])).collect();
            let items = h.list(&items);
            let told = named(h, "erlang:process_info/2", &[target, items]).expect("is told");
            let mut count = 0;
            for (i, told) in told.list_iter().enumerate() {
                assert_eq!(told.tuple_elems()[1], Eterm::small((i % MANY) as i64 / 2));
                count += 1;
            }
            assert_eq!(count, 2 * MANY);
        }
        h.send(other, Eterm::OK);
        let (five, turns) = in_turns(h, "erlang:get_keys/1", &[Eterm::small(5)], 1000);
        let mut five: Vec<_> = five.unwrap().list_iter().map(|key| key.as_small().unwrap()).collect();
        five.sort();
        assert!(five == [10, 11] && turns > MANY / 16_000, "{five:?} in {turns} turns");
        for (name, left) in [("erlang:get/0", MANY), ("erlang:get_keys/0", MANY), ("erlang:erase/0", 0)] {
            let (told, turns) = in_turns(h, name, &[], 1000);
            assert!(told.unwrap().list_iter().count() == MANY && turns > MANY / 16_000, "{name} in {turns} turns");
            let there = (0..).map_while(|i| h.process().dict.slot(i)).flatten().count();
            assert_eq!(there, left);
        }
    };
    owner(check);
    assert_eq!(ends(512 * MB, check), "{returned,normal}");
}

/// A dictionary of any size grows and shrinks in turns, before the call does what it is for; its keys may move meanwhile,
/// and it goes with its scope at any of them.
#[test]
fn a_large_dictionary_is_replaced_in_turns() {
    const SLOTS: i64 = 1 << 18;
    const MANY: i64 = SLOTS / 4 * 3;
    fn small(i: i64) -> Eterm {
        Eterm::small(i)
    }
    let filled = |h: &mut Proc| {
        for i in 0..MANY {
            let key = if i % 64 == 0 { h.tuple(&[small(i)]) } else { small(i) };
            h.process().dict.put(key, small(-i));
        }
        assert!(!h.process().dict.has_room(false));
    };
    let step = |h: &mut Proc, name: &str, args: &[Eterm]| {
        h.process().ctx.reds_left = 1000;
        bif::call_entry(h.process(), builtin(name), args)
    };
    let check = move |h: &mut Proc| {
        filled(h);
        let put = [small(MANY), Eterm::OK];
        let mut turns = 1;
        let answer = loop {
            match step(h, "erlang:put/2", &put) {
                Err(e) if e.is_trap() => crate::gc::collect(h.process(), 0, turns % 2 == 0),
                answer => break answer,
            }
            turns += 1;
            assert!(h.process().dict.get(small(MANY)).is_none());
            h.yield_now();
        };
        assert!(answer == Ok(Eterm::UNDEFINED) && turns > SLOTS / 16_000, "{turns} turns");
        for i in 0..MANY {
            let key = if i % 64 == 0 { h.tuple(&[small(i)]) } else { small(i) };
            assert_eq!(h.process().dict.get(key), Some(small(-i)));
        }
        let mut last = MANY;
        while h.process().dict.has_room(true) {
            assert!(h.process().dict.erase(small(last)).is_some());
            last -= if last % 64 == 1 { 2 } else { 1 };
        }
        let (answer, turns) = in_turns(h, "erlang:erase/1", &[small(last)], 1000);
        assert!(answer == Ok(small(-last)) && turns as i64 > SLOTS / 16_000, "{turns} turns");
        assert!(h.process().dict.has_room(true) && h.process().dict.get(small(last)).is_none());
        assert_eq!(h.process().dict.get(small(1)), Some(small(-1)));
    };
    owner(check);
    assert_eq!(ends(512 * MB, check), "{returned,normal}");
    for turns in [1, 5, 15, 40] {
        owner(move |h| {
            let begun = Arc::new(AtomicBool::new(false));
            let tell = begun.clone();
            let entry = body(move |h| {
                filled(h);
                for _ in 0..turns {
                    let answer = step(h, "erlang:put/2", &[small(MANY), Eterm::OK]);
                    if !answer.is_err_and(|e| e.is_trap()) {
                        break;
                    }
                }
                tell.store(true, Ordering::Release);
                loop {
                    h.yield_now();
                }
            });
            let (s, scope) = started(h, 512 * MB, entry, Eterm::NIL);
            while !begun.load(Ordering::Acquire) {
                h.yield_now();
            }
            scope.island().stop();
            assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{stopped,0}");
            assert_eq!(scope.account().used(), 0);
        });
    }
}

/// A key of any size is looked for in turns, among few and among many: also when the few become many, for which each is
/// hashed, and when a table is replaced on the way.
#[test]
fn a_large_key_is_looked_for_in_turns() {
    const LONG: i64 = 60_000;
    // All alike but for the last word.
    fn key(h: &mut Proc, last: i64) -> Eterm {
        let end = h.list(&[Eterm::small(last)]);
        (0..LONG).fold(end, |list, _| h.cons(Eterm::OK, list))
    }
    fn long(h: &mut Proc, name: &str, args: &[Eterm]) -> Eterm {
        let (answer, turns) = in_turns(h, name, args, 100);
        assert!(turns > 5, "{name}: {turns} turns");
        answer.unwrap()
    }
    let check = |h: &mut Proc| {
        let small = Eterm::small;
        for others in [0, 5, 100, 767] {
            (0..others).for_each(|i| _ = h.process().dict.put(small(i), Eterm::NIL));
            for i in 0..10 {
                let new = key(h, i);
                // (The first one of all is not compared with anything.)
                let (answer, turns) = in_turns(h, "erlang:put/2", &[new, small(i)], 100);
                assert!(answer == Ok(Eterm::UNDEFINED) && (turns > 5 || others < 8 && i == 0), "{others}, {i}: {turns} turns");
            }
            for i in 0..10 {
                let other = key(h, i);
                assert_eq!(long(h, "erlang:get/1", &[other]), small(i));
                assert_eq!(long(h, "erlang:put/2", &[other, small(-i)]), small(i));
                let item = h.tuple(&[crate::atom!("dictionary"), other]);
                let pid = h.pid();
                let told = named(h, "erlang:process_info/2", &[pid, item]).expect("is told");
                assert_eq!(told.tuple_elems()[1], small(-i));
            }
            let none = key(h, -1);
            assert_eq!(long(h, "erlang:get/1", &[none]), Eterm::UNDEFINED);
            assert_eq!(long(h, "erlang:erase/1", &[none]), Eterm::UNDEFINED);
            // (The values are short.)
            assert_eq!(in_turns(h, "erlang:get_keys/1", &[none], 100).0, Ok(Eterm::NIL));
            for i in 0..10 {
                let other = key(h, i);
                assert_eq!(long(h, "erlang:erase/1", &[other]), small(-i));
            }
            assert_eq!(h.process().dict.get(small(others - 1)), (others > 0).then_some(Eterm::NIL));
            bif::call_entry(h.process(), builtin("erlang:erase/0"), &[]).unwrap();
        }
        // Whoever asks for the keys of a long value.
        let value = key(h, 1);
        for i in 0..20 {
            let value = key(h, i % 2);
            h.process().dict.put(small(i), value);
        }
        let keys = long(h, "erlang:get_keys/1", &[value]);
        let mut keys: Vec<_> = keys.list_iter().map(Eterm::small_value).collect();
        keys.sort();
        assert!(keys.into_iter().eq((0..10).map(|i| 2 * i + 1)));
    };
    owner(check);
    assert_eq!(ends(1024 * MB, check), "{returned,normal}");
    for turns in [1, 3, 10] {
        owner(move |h| {
            let entry = body(move |h| {
                for i in 0..9 {
                    let new = key(h, i);
                    h.process().dict.put(new, Eterm::NIL);
                }
                let wanted = key(h, 8);
                for _ in 0..turns {
                    h.process().ctx.reds_left = 100;
                    assert!(bif::call_entry(h.process(), builtin("erlang:get/1"), &[wanted]).is_err_and(|e| e.is_trap()));
                }
            });
            let (s, scope) = started(h, 512 * MB, entry, Eterm::NIL);
            super::runner::tests::outcome(h, &s, &scope);
            assert_eq!(scope.account().used(), 0);
        });
    }
}

/// The text of a term of any size is made in turns, is the same in any number of them, and goes with its scope.
#[test]
fn a_large_term_is_shown_in_turns() {
    const MANY: i64 = 5_000;
    fn made(h: &mut Proc, shape: usize) -> Eterm {
        let small = Eterm::small;
        let numbers: Vec<_> = (0..MANY).map(small).collect();
        match shape {
            0 => h.list(&numbers),
            1 => h.tuple(&numbers),
            2 => h.binary(&vec![7; MANY as usize]),
            3 => h.binary(&vec![b'x'; 4 * MANY as usize]),
            4 => heap::make_charlist(h.process(), &"x\n".repeat(MANY as usize)),
            5 => {
                let pairs: Vec<_> = (0..MANY / 4).map(|i| (small(i), small(-i))).collect();
                crate::map::from_pairs(h.process(), &pairs)
            }
            6 => (0..MANY).fold(Eterm::NIL, |deep, _| h.list(&[deep])),
            7 => (0..14).fold(Eterm::OK, |shared, _| h.tuple(&[shared, shared])),
            _ => heap::make_bignum(h.process(), true, &[u64::MAX; 200]),
        }
    }
    let check = |h: &mut Proc| {
        for shape in 0..9 {
            let term = made(h, shape);
            for limit in [Eterm::UNDEFINED, Eterm::small(1000)] {
                let args = [term, limit];
                // (What a scope goes through is charged by the 256 reductions, to whatever comes then.)
                let [(whole, once), (text, turns)] = [i64::MAX / 2, 1].map(|reds| {
                    let mut turns = 0;
                    loop {
                        turns += 1;
                        h.process().ctx.reds_left = reds;
                        match bif::call_entry(h.process(), builtin("erts_internal:term_to_string/2"), &args) {
                            Err(e) if e.is_trap() => {}
                            answer => break (answer.expect("a text"), turns),
                        }
                    }
                });
                assert!(crate::term::eq_exact(whole, text), "shape {shape}");
                assert!(once == 1 && turns > 10, "shape {shape}: {turns} turns");
            }
        }
    };
    owner(check);
    assert_eq!(ends(512 * MB, check), "{returned,normal}");
    // (Of a deep term no more than 200 levels are shown, which are soon done.)
    for shape in (0..9).filter(|shape| *shape != 6) {
        owner(move |h| {
            let begun = Arc::new(AtomicBool::new(false));
            let tell = begun.clone();
            let entry = body(move |h| {
                let args = [made(h, shape), Eterm::UNDEFINED];
                for _ in 0..10 {
                    h.process().ctx.reds_left = 1;
                    let answer = bif::call_entry(h.process(), builtin("erts_internal:term_to_string/2"), &args);
                    assert!(answer.is_err_and(|e| e.is_trap()), "shape {shape}");
                }
                tell.store(true, Ordering::Release);
                loop {
                    h.yield_now();
                }
            });
            let (s, scope) = started(h, 256 * MB, entry, Eterm::NIL);
            while !begun.load(Ordering::Acquire) {
                h.yield_now();
            }
            scope.island().stop();
            assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{stopped,0}", "shape {shape}");
            assert_eq!(scope.account().used(), 0, "shape {shape}");
        });
    }
    // What is shown is charged as it is made.
    let end = ends(16 * MB, |h| {
        let shared = (0..60).fold(Eterm::OK, |shared, _| h.tuple(&[shared, shared]));
        let _ = named(h, "erts_internal:term_to_string/2", &[shared, Eterm::UNDEFINED]);
    });
    assert_eq!(end, "memory_exceeded");
}

/// A scope that is stopped while one of its processes tells another of itself leaves nothing.
#[test]
fn what_is_being_told_goes_with_its_scope() {
    owner(|h| {
        let asks = Arc::new(AtomicBool::new(false));
        let tell = asks.clone();
        let entry = body(move |h| {
            let me = h.pid();
            let other = h.spawn(move |h| {
                (0..500_000).for_each(|i| h.process().mbox.push(heap::OwnedTerm::immediate(Eterm::small(i)), false));
                h.send(me, Eterm::TRUE);
                h.receive(|message| message == Eterm::OK, None);
            });
            h.receive_any(None);
            tell.store(true, Ordering::Release);
            loop {
                named(h, "erlang:process_info/2", &[other, atom("messages")]).expect("is told");
                crate::gc::collect(h.process(), 0, true);
            }
        });
        let (s, scope) = started(h, 256 * MB, entry, Eterm::NIL);
        while !asks.load(Ordering::Acquire) {
            h.yield_now();
        }
        (0..20).for_each(|_| h.yield_now());
        scope.island().stop();
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{stopped,0}");
        assert_eq!(scope.account().used(), 0);
    });
}

/// One that is stopped while it reads its options leaves nothing.
#[test]
fn what_is_not_made_yet_goes_with_its_scope() {
    owner(|h| {
        let begun = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let tell = begun.clone();
        let entry = body(move |h| {
            let options = h.list(&vec![atom("named_table"); LARGE]);
            h.process().ctx.reds_left = 1;
            assert!(bif::call_entry(h.process(), builtin("ets:new/2"), &[Eterm::OK, options]).is_err_and(|e| e.is_trap()));
            tell.store(true, Ordering::Release);
            loop {
                h.yield_now();
            }
        });
        let (s, scope) = started(h, 64 * MB, entry, Eterm::NIL);
        while !begun.load(Ordering::Acquire) {
            h.yield_now();
        }
        scope.island().stop();
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{stopped,0}");
        assert_eq!(scope.account().used(), 0);
    });
}

/// One that is stopped while it reads for which keys it asks, or answers them, leaves nothing either.
#[test]
fn the_keys_of_a_question_go_with_their_scope() {
    const KEYS: i64 = 40_000;
    for turns in [1, 10, 40, 160, 200, 240] {
        owner(move |h| {
            let begun = Arc::new(AtomicBool::new(false));
            let tell = begun.clone();
            let entry = body(move |h| {
                let items: Vec<_> = (0..KEYS).map(|i| h.tuple(&[atom("dictionary"), Eterm::small(i)])).collect();
                let args = [h.pid(), h.list(&items)];
                for turn in 0..turns {
                    h.process().ctx.reds_left = 100;
                    let answer = bif::call_entry(h.process(), builtin("erlang:process_info/2"), &args);
                    assert!(answer.is_err_and(|e| e.is_trap()), "{turn}");
                    // (It may be the process itself that tells.)
                    h.yield_now();
                }
                tell.store(true, Ordering::Release);
                loop {
                    h.yield_now();
                }
            });
            let (s, scope) = started(h, 256 * MB, entry, Eterm::NIL);
            while !begun.load(Ordering::Acquire) {
                h.yield_now();
            }
            scope.island().stop();
            assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{stopped,0}", "{turns}");
            assert_eq!(scope.account().used(), 0, "{turns}");
        });
    }
}

/// `erlang:memory` adds up what the tables take in turns, however many there are.
#[test]
fn the_memory_of_many_tables_is_added_up_in_turns() {
    owner(|h| {
        let row = h.tuple(&[Eterm::OK, Eterm::OK]);
        for _ in 0..2000 {
            let table = named(h, "ets:new/2", &[Eterm::OK, Eterm::NIL]).expect("a table");
            named(h, "ets:insert/2", &[table, row]).expect("a row");
        }
        // (Other tests have tables, too.)
        let (answer, turns) = in_turns(h, "erlang:memory/1", &[atom("ets")], 100);
        let bytes = answer.expect("a number").small_value();
        assert!(turns >= 80 && bytes >= 2000 * 8 * 7, "{bytes} bytes in {turns} turns");
    });
}

/// Of the tables that are deleted or made between its turns `erlang:memory` counts none twice, and all others once.
#[test]
fn the_memory_of_tables_that_come_and_go_is_added_up() {
    let entry = body(|h| {
        let row = h.tuple(&[Eterm::OK, Eterm::OK]);
        let made = |h: &mut Proc| {
            let table = named(h, "ets:new/2", &[Eterm::OK, Eterm::NIL]).expect("a table");
            named(h, "ets:insert/2", &[table, row]).expect("a row");
            table
        };
        let tables: Vec<_> = (0..200).map(|_| made(h)).collect();
        let of = |h: &mut Proc| (crate::bif::ets_bytes(h.process()), h.process().ctx.reds_left);
        h.process().ctx.reds_left = i64::MAX / 2;
        let one = of(h).0.expect("a number") / 200;
        let mut turn = 0;
        let bytes = loop {
            h.process().ctx.reds_left = 1;
            match of(h).0 {
                Ok(bytes) => break bytes,
                Err(e) => assert!(e.is_trap()),
            }
            // One that was counted goes, and one that was not; and there is another.
            if turn < 50 {
                h.process().ctx.reds_left = i64::MAX / 2;
                let trap = h.process().trap.take();
                for gone in [tables[turn], tables[199 - turn]] {
                    named(h, "ets:delete/1", &[gone]).expect("it was there");
                }
                made(h);
                h.process().trap = trap;
            }
            turn += 1;
        };
        assert!((150 * one..=200 * one).contains(&bytes), "{bytes} bytes, {one} each");
    });
    owner(move |h| {
        let (s, scope) = started(h, 256 * MB, entry, Eterm::NIL);
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// Of an option that is there twice `binary:replace` looks at the last one only, but that a scope is a pair;
/// the other searches look at each. All of this is what OTP 29.1.2 says.
#[test]
fn a_search_takes_the_last_of_its_options() {
    let outcome = ends(32 * MB, |h| {
        let small = Eterm::small;
        let bytes = |h: &mut Proc, bytes: &[u8]| h.binary(bytes);
        let option = |h: &mut Proc, name: &str, value: Eterm| h.tuple(&[atom(name), value]);
        let [found, text, replacement] = [&b"ab!"[..], b"ab", b"123"].map(|text| bytes(h, text));
        let mark = bytes(h, b"!");
        let [none, one, four, no_place] = [&[][..], &[small(1)], &[small(4)], &[atom("all")]].map(|places| h.list(places));
        let improper = heap::make_cons(h.process(), small(1), atom("x"));
        let wrong = [atom("all"), atom("undefined"), four, improper, no_place, small(4), small(-1)];
        let mut cases = vec![(vec![none], Some((&b"ab123"[..], &b"ab"[..]))), (vec![small(1)], Some((b"ab1!23", b"ab")))];
        for wrong in wrong {
            cases.push((vec![wrong], None));
            cases.push((vec![one, wrong], None));
            cases.push((vec![wrong, one], Some((b"ab1!23", b"ab"))));
        }
        for (i, (places, expected)) in cases.into_iter().enumerate() {
            let options: Vec<_> = places.into_iter().map(|places| option(h, "insert_replaced", places)).collect();
            let options = h.list(&options);
            for (text, expected) in [(found, expected.map(|both| both.0)), (text, expected.map(|both| both.1))] {
                let answer = call(h, builtin("binary:replace/4"), &[text, mark, replacement, options]);
                assert_eq!(answer.map(crate::binary::to_bytes), expected.map(<[u8]>::to_vec).ok_or(bif::Exc::badarg()), "{i}");
            }
        }

        let [text, pattern, replacement] = [&b"a!a"[..], b"a", b"b"].map(|text| bytes(h, text));
        let pair = |h: &mut Proc, from: i64, len: i64| h.tuple(&[small(from), small(len)]);
        let (good, beyond, negative) = (pair(h, 2, 1), pair(h, 3, 5), pair(h, -1, 1));
        let (no_numbers, triple) = (h.tuple(&[atom("all"), atom("ok")]), h.tuple(&[small(0), small(1), small(2)]));
        for (scopes, others, replaces) in [
            (vec![good], true, true),
            (vec![beyond, good], false, true),
            (vec![negative, good], false, true),
            (vec![no_numbers, good], false, true),
            (vec![atom("all"), good], false, false),
            (vec![triple, good], false, false),
            (vec![good, beyond], false, false),
            (vec![good, no_numbers], false, false),
            (vec![beyond], false, false),
        ] {
            let options: Vec<_> = scopes.iter().map(|&scope| option(h, "scope", scope)).collect();
            let options = h.list(&options);
            for name in ["binary:match/3", "binary:matches/3", "binary:split/3"] {
                let answer = call(h, builtin(name), &[text, pattern, options]);
                assert_eq!(answer.err(), (!others).then(bif::Exc::badarg), "{name} {options}");
            }
            let answer = call(h, builtin("binary:replace/4"), &[text, pattern, replacement, options]);
            assert_eq!(answer.map(crate::binary::to_bytes), if replaces { Ok(b"a!b".to_vec()) } else { Err(bif::Exc::badarg()) }, "{options}");
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// Where the replacement takes in what it replaces: at any number of places, in any order, one of them
/// as often as it is given. The answers are those of OTP 29.1.2.
#[test]
fn a_replacement_takes_in_at_many_places() {
    let outcome = ends(256 * MB, |h| {
        let small = Eterm::small;
        let [text, pattern, replacement] = [&b"ab!"[..], b"!", b"123"].map(|bytes| h.binary(bytes));
        let replaced = |h: &mut Proc, options: Eterm, reds: i64| {
            let (answer, turns) = in_turns(h, "binary:replace/4", &[text, pattern, replacement, options], reds);
            (answer.map(crate::binary::to_bytes), turns)
        };
        for (places, expected) in [
            (&[3, 0, 1, 1][..], &b"ab!1!!23!"[..]),
            (&[1, 1, 0, 3], b"ab!1!!23!"),
            (&[3, 1, 0], b"ab!1!23!"),
            (&[], b"ab123"),
        ] {
            let places: Vec<_> = places.iter().map(|&at| small(at)).collect();
            let places = h.list(&places);
            let option = h.tuple(&[atom("insert_replaced"), places]);
            let options = h.list(&[option]);
            for reds in [1, 4000] {
                assert_eq!(replaced(h, options, reds).0.unwrap(), expected);
            }
        }
        let places = h.list(&vec![small(1); LARGE]);
        let option = h.tuple(&[atom("insert_replaced"), places]);
        let options = h.list(&vec![option; LARGE]);
        let (long, turns) = replaced(h, options, 1000);
        let expected = [&b"ab1"[..], &vec![b'!'; LARGE], b"23"].concat();
        assert!(turns > LARGE / 1000 && long.unwrap() == expected, "{turns} turns");
        // The last is beyond the end, or no place, or the end of no list.
        let ends = [small(4), small(-1), atom("undefined")].map(|last| h.list(&[last]));
        for end in ends.into_iter().chain([small(1)]) {
            let places = heap::make_list_with_tail(h.process(), &vec![small(1); LARGE], end);
            let option = h.tuple(&[atom("insert_replaced"), places]);
            let options = h.list(&[option]);
            let (answer, turns) = replaced(h, options, 100);
            assert_eq!(answer, Err(bif::Exc::badarg()));
            assert!(turns > 10, "{turns} turns");
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// What takes out a part goes through that alone, and pays for as much.
#[test]
fn a_part_is_paid_by_its_size() {
    let outcome = ends(256 * MB, |h| {
        let binary = h.binary(&vec![b'a'; 64 * LARGE]);
        let paid = |h: &mut Proc, name: &str, len: usize| {
            let (from, len) = (Eterm::small(1), Eterm::small(len as i64));
            let args = if name.ends_with("/2") { vec![binary, h.tuple(&[from, len])] } else { vec![binary, from, len] };
            let (words, takes) = counted(h, builtin(name), &args);
            assert!(takes, "{name}");
            words as usize
        };
        for name in ["binary:bin_to_list/2", "binary:bin_to_list/3"] {
            let [little, much] = [1, LARGE].map(|len| paid(h, name, len));
            assert!(little < 200 && much > LARGE / 16, "{name}: {little} and {much}");
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// The arguments that a builtin does not go through, however large they are, by the reason.
const UNREAD: &[(&str, &[&str])] = &[
    (
        "only what kind of term it is, or the size it begins with, is asked",
        &[
            "erlang:is_atom/1 1", "erlang:is_binary/1 1", "erlang:is_bitstring/1 1", "erlang:is_boolean/1 1", "erlang:is_float/1 1",
            "erlang:is_function/1 1", "erlang:is_integer/1 1", "erlang:is_list/1 1", "erlang:is_map/1 1", "erlang:is_number/1 1",
            "erlang:is_pid/1 1", "erlang:is_port/1 1", "erlang:is_record/1 1", "erlang:is_reference/1 1", "erlang:is_tuple/1 1",
            "erlang:is_function/2 1", "erlang:is_function/2 2", "erlang:is_record/2 1", "erlang:is_record/3 1", "erlang:size/1 1",
            "erlang:bit_size/1 1", "erlang:byte_size/1 1", "erlang:map_size/1 1", "erlang:tuple_size/1 1", "maps:size/1 1",
            "binary:referenced_byte_size/1 1", "ets:is_compiled_ms/1 1", "erlang:function_exported/3 1", "erlang:function_exported/3 2",
            "ets:info/2 2",
        ],
    ),
    ("an integer is its own whole part", &["erlang:+/1 1", "erlang:ceil/1 1", "erlang:floor/1 1", "erlang:round/1 1", "erlang:trunc/1 1"]),
    (
        "one element or part is taken out, whose place is known",
        &[
            "erlang:hd/1 1", "erlang:tl/1 1", "erlang:element/2 2", "erlang:split_binary/2 1", "erlang:binary_part/2 1",
            "erlang:binary_part/3 1", "binary:part/2 1", "binary:part/3 1", "binary:at/2 1", "binary:first/1 1", "binary:last/1 1",
        ],
    ),
    (
        "the part that is asked for is read, and paid for by its size (`a_part_is_paid_by_its_size`); here it is one byte",
        &["binary:bin_to_list/2 1", "binary:bin_to_list/3 1"],
    ),
    (
        "a map is searched for one key, and shares the rest with the map that is made",
        &[
            "erlang:is_map_key/2 2", "erlang:map_get/2 2", "maps:is_key/2 2", "maps:find/2 2", "maps:get/2 2", "maps:get/3 2",
            "maps:take/2 2", "maps:remove/2 2", "maps:put/3 3", "maps:update/3 3",
        ],
    ),
    (
        "it becomes a part of the answer, or of what is kept, as it is",
        &[
            "erlang:++/2 2", "erlang:append/2 2", "lists:reverse/2 2", "erlang:append_element/2 2", "erlang:insert_element/3 3",
            "erlang:setelement/3 3", "erlang:put/2 2", "maps:from_keys/2 2", "erlang:make_tuple/2 2", "erlang:make_tuple/3 2",
            "maps:get/3 3", "maps:put/3 2", "maps:update/3 2", "persistent_term:get/2 2", "ets:lookup_element/4 4",
            "erts_internal:map_next/3 3", "ets:match_spec_run_r/3 3",
        ],
    ),
    (
        "it is compared with terms that are not as large, or not like it from the start, and then not gone through",
        &[
            "erlang:=:=/2 1", "erlang:=:=/2 2", "erlang:=/=/2 1", "erlang:=/=/2 2", "erlang:get_keys/1 1", "lists:member/2 1",
            "lists:keyfind/3 1", "lists:keymember/3 1", "lists:keysearch/3 1", "erlang:==/2 1", "erlang:==/2 2",
            "erlang:/=/2 1", "erlang:/=/2 2", "erlang:</2 1", "erlang:</2 2", "erlang:=</2 1", "erlang:=</2 2", "erlang:>/2 1",
            "erlang:>/2 2", "erlang:>=/2 1", "erlang:>=/2 2", "erlang:min/2 1", "erlang:min/2 2", "erlang:max/2 1", "erlang:max/2 2",
            "erlang:is_integer/3 1", "erlang:is_integer/3 2", "erlang:is_integer/3 3", "erts_internal:cmp_term/2 1",
            "erts_internal:cmp_term/2 2",
        ],
    ),
    (
        "an integer of that size is refused for it, or decides the answer by it",
        &[
            "erlang:bsl/2 2", "erlang:bsr/2 2", "erlang:div/2 2", "erlang:rem/2 2", "erts_internal:binary_to_integer/2 2",
            "erts_internal:list_to_integer/2 2",
        ],
    ),
    (
        "there is a limit to its length, and nothing is read beyond",
        &["erlang:list_to_atom/1 1", "erlang:list_to_existing_atom/1 1", "binary:decode_unsigned/1 1", "binary:decode_unsigned/2 1"],
    ),
    (
        "nothing but one or a few small terms is taken, and all others are refused or ignored for what they are",
        &[
            "erlang:unique_integer/1 1", "erts_internal:group_leader/2 1", "erts_internal:group_leader/2 2",
            "erts_internal:process_flag/3 1", "erts_internal:spawn_request/4 1", "erts_internal:spawn_request/4 2",
            "ets:internal_delete_all/2 2", "net_kernel:dflag_unicode_io/1 1",
        ],
    ),
];

/// Ports stay where they are, another node's too.
#[test]
fn no_port_crosses() {
    owner(|h| {
        let entry = body(|h| {
            h.receive_any(None);
        });
        let (s, scope) = started(h, 32 * MB, entry, Eterm::NIL);
        let node = "other@host";
        let port = crate::term::make_ext_port(h.process(), atom(node), 5, 1);
        assert_eq!(named(h, "erlang:send/2", &[s.entry, port]), None);
        assert!(named(h, "erlang:send/2", &[s.entry, Eterm::NIL]).is_some());
        assert_eq!(super::runner::tests::outcome(h, &s, &scope), "{returned,normal}");
    });
}

/// However a builtin is called by its name, its right is asked for: whoever answers a call without
/// having looked into the table makes this fail.
#[test]
fn no_call_by_name_goes_round_the_table() {
    // It tells the instance that there are hooks, and other tests export functions of these names.
    if !alone("scope::hostile::no_call_by_name_goes_round_the_table") {
        return;
    }
    use crate::exports::{resolve_fun_impl, resolve_mfa_by_name, resolve_mfa_impl};
    type Way = fn(&mut Proc, [Eterm; 2], u8) -> u64;
    fn give(h: &mut Proc, args: &[Eterm]) -> *mut crate::ProcessCtx {
        let p = h.process();
        for (i, &arg) in args.iter().enumerate() {
            p.set_x(i, arg);
        }
        &mut p.ctx
    }
    let ways: [(&str, Way); 7] = [
        ("a call", |h, [m, f], n| resolve_mfa_impl(give(h, &vec![Eterm::NIL; n.into()]), m.0, f.0, n.into())),
        ("a call by name", |h, [m, f], n| resolve_mfa_by_name(give(h, &vec![Eterm::NIL; n.into()]), m.0, f.0, n.into())),
        ("apply/3", |h, [m, f], n| {
            let args = h.list(&vec![Eterm::NIL; n.into()]);
            resolve_mfa_by_name(give(h, &[m, f, args]), atom("erlang").0, atom("apply").0, 3)
        }),
        ("apply/2", |h, [m, f], n| {
            let args = h.list(&vec![Eterm::NIL; n.into()]);
            let fun = heap::make_export(h.process(), m, f, n.into());
            resolve_mfa_by_name(give(h, &[fun, args]), atom("erlang").0, atom("apply").0, 2)
        }),
        ("a fun", |h, [m, f], n| {
            let fun = heap::make_export(h.process(), m, f, n.into());
            resolve_fun_impl(give(h, &vec![Eterm::NIL; n.into()]), fun.0, n.into())
        }),
        ("a call that waited", |h, [m, f], n| {
            let ctx = give(h, &vec![Eterm::NIL; n.into()]);
            h.process().apply_resume = Some((m, f, n.into()));
            resolve_mfa_by_name(ctx, m.0, f.0, n.into())
        }),
        ("a direct call", |h, [m, f], n| {
            let is = |&(module, name, arity): &(&str, &str, u8)| (atom(module), atom(name), arity) == (m, f, n);
            let Some(id) = direct_bif::MFAS.iter().position(is) else {
                h.process().ctx.exc_reason = atom("notsup").0;
                return 0;
            };
            let key = m.atom_id() | (id as u32) << direct_bif::MODULE_LIMIT.trailing_zeros();
            crate::bif_fast::call_direct(&mut h.process().ctx, key, Eterm::NIL.0, Eterm::NIL.0, Eterm::NIL.0)
        }),
    ];
    bif::link_all_bif_families();
    // As in a program whose modules have hooks: there the resolver has more to do.
    crate::on_load::world(true);
    let entries: Vec<_> = bif::every_entry().into_iter().filter(|entry| entry.root).collect();
    assert!(entries.len() > 100, "{}", entries.len());
    let outcome = ends(32 * MB, move |h| {
        for entry in entries {
            let (mf, n) = ([atom(entry.module), atom(entry.name)], entry.arity);
            let name = format!("{}:{}/{n}", entry.module, entry.name);
            for (what, way) in &ways {
                h.process().ctx.exc_reason = 0;
                let to = way(h, mf, n);
                assert!([0, beamc_core::abi::TERM_THE_NON_VALUE].contains(&to), "{name} by {what}: {to:#x}");
                assert_eq!(Eterm(h.process().ctx.exc_reason), atom("notsup"), "{name} by {what}");
            }
            h.process().ctx.exc_class = 0;
            let args = h.list(&vec![Eterm::NIL; n.into()]);
            let spawned = named(h, "erlang:spawn_monitor/3", &[mf[0], mf[1], args]).expect("a process");
            let down = h.receive_any(None).expect("a message");
            let (monitor, reason) = (down.tuple_elems()[1], down.tuple_elems()[4]);
            assert!(crate::term::eq(monitor, spawned.tuple_elems()[1]));
            assert_eq!(reason.tuple_elems()[0], atom("notsup"), "{name} by spawn/3");
            h.process().roots.clear();
            h.gc_if_needed();
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}

/// The names that a builtin has a right for each of.
#[test]
fn what_a_builtin_is_asked_for_is_in_its_table() {
    let outcome = ends(32 * MB, |h| {
        for &(name, args, items) in bif::ITEMS {
            for &(item, root) in items {
                let args = args(h, atom(item));
                let refused = call(h, builtin(name), &args).is_err_and(|e| e.reason == atom("notsup"));
                assert_eq!(refused, root, "{name}, {item}");
            }
        }
    });
    assert_eq!(outcome, "{returned,normal}");
}
