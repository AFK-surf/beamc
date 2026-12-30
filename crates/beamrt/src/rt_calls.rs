//! The runtime calls of compiled code interact with nobody (`U-RT-CALLS`: the `tr` and `w₁` items of
//! `MachEv.RowSem`).
//!
//! A row says `tr = []` and `w₁ = s.proc.world`: the call has no event and leaves the world alone. The
//! two are checked apart, on the real thunks, called on the stack of a real process of a real scheduler:
//!
//! * **`tr`**: [`Seen::events`], what the process did in the call: gave up its slice, took a message,
//!   sent one, ran a builtin, ended. Lean erases `evYield` before it compares traces
//!   (`eraseInternalEvents`), so the count of `SwitchedOut` is more than what is trusted.
//! * **`w₁`**: [`Seen::changed`]. `World` is any type at all, read by the oracles alone, and for a run
//!   one can always choose one that makes `w₁ = w` true, but for `nifLoaded`, which reads it without
//!   moving it (the NIF table is the same). What is checked is stronger and can be false: *when the call
//!   returns it has done nothing that another process, a port, the operating system or a later question
//!   of this process can tell*, but what its events say. [`World::now`] is everything there is to tell.
//!
//! Not told apart, and why that is right (META-RT's text):
//! * Resources and time: `erlang:memory`, `statistics(garbage_collection)`, reductions. The builtins that
//!   ask are not admitted.
//! * A collection ends off-heap objects that nothing refers to any more. In a certified image those are
//!   binaries only: no admitted function makes a NIF resource, whose destructor could close a socket or a
//!   pipe. A pull request that admits one has to judge this anew.
//! * Taking a message disarms the timer of the `receive`, the inside of the `wait` oracle.
//! * The first `make_fun` of a lambda records its identity; which was first cannot be told.
//! * Tracing and system monitors, off here: nothing admitted turns them on.
//!
//! Direct system calls are seen only as open descriptors and as bytes on descriptors 1 and 2.
//!
//! Nothing is left out by oversight: [`own_half`], [`shared_half`] and `scheduler::world` take `Process`,
//! `Shared`, `Runtime` and `Scheduler` apart without `..`, as `port::world` and `ets::world` do theirs, so a new field does not compile until it has a place, and
//! `every_static_is_classified` fails on a `static` or `thread_local!` that [`STATICS`] does not name.

use crate::process::{MonEntry, Process, Shared};
use crate::scheduler::{self, SpawnOpts};
use crate::term::Eterm;
use crate::ProcessCtx;
use crate::{bif, exports, heap};
use beamc_core::abi;
use std::collections::BTreeMap;
use std::io::Read;
use std::os::fd::FromRawFd;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;

// ---------------------------------------------------------------------------------------------------
// tr: what a process does
// ---------------------------------------------------------------------------------------------------

/// Lean's events, but those it erases as internal to the call path (`evApply`, `evFunCall`,
/// `evGcSafepoint`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Event {
    /// `evYield`: the process gave up its slice, for `Process::yield_reason`. With nothing else to run
    /// the scheduler lets it go on at once; it counts all the same.
    SwitchedOut(u64),
    /// `evRecv`, with the message.
    Received(String),
    /// `evSend`, with the destination as it was given and the message.
    Sent(String, String),
    /// `evBif`.
    Builtin(String),
    /// `evExit`, `evReturn`.
    Ended,
}

static LOG: Mutex<Option<Vec<(u64, Event)>>> = Mutex::new(None);

/// The places in the runtime where an event of process `pid` happens call this.
pub(crate) fn happened(pid: u64, event: impl FnOnce() -> Event) {
    if let Some(log) = LOG.lock().unwrap_or_else(|e| e.into_inner()).as_mut() {
        log.push((pid, event()));
    }
}

/// A term as text: a collection moves terms, so words are no way to compare them.
pub(crate) fn show(t: Eterm) -> String {
    // (The decimal digits of a very wide integer take a debug build seconds: its limbs.)
    if let Some(int) = t.is_bignum().then(|| crate::bignum::Int::from_term(t)).flatten().filter(|int| int.mag.len() > 2_000) {
        return format!("{}{:x?}", if int.neg { "-" } else { "" }, int.mag);
    }
    String::from_utf8_lossy(&crate::term::displayed(t)).into_owned()
}

// ---------------------------------------------------------------------------------------------------
// w₁: what there is to tell
// ---------------------------------------------------------------------------------------------------

type Items = Vec<(&'static str, String)>;

/// The half of a process that only its scheduler touches.
pub(crate) fn own_half(p: &Process) -> Items {
    let Process {
        // Lean's state, which the rows speak of themselves; the last two are compared all the same.
        ctx: _, switch_sp: _, yield_reason: _, ret_val: _, stack_lo: _, stack_hi: _, cs_regs: _, resume_fn: _,
        resume_args: _, scope: _, heap: _, stack: _, raw_trace: _, mbox, dict,
        // What a call that failed has for its trace, as `raw_trace` (a builtin called without its thunk: nothing takes it).
        failure: _,
        // The same for every process, or caches of what `STATICS` lists.
        nif_modules: _, fast_mfa_cache: _,
        #[cfg(not(target_arch = "wasm32"))]
        inet_cache: _,
        // `resume_fn` for a call that is resumed by way of `finish_call`.
        #[cfg(not(target_arch = "wasm32"))]
        finishing: _,
        // Of a collection or an exit in progress, and of the persistent terms borrowed.
        gc: _, roots: _, live_x: _, entry: _, exit_state: _, literal_borrower: _,
        // Resources and time.
        reductions: _, context_switches: _, call_history: _,
        id, max_heap, started, hibernating, links, suspensions, suspended_by, system_tasks, monitors, trap_exit,
        async_dist, sensitive, late_downs, error_handler, exit_reason, pending_exit, name, aliases,
        monitor_aliases, recv_timer, recv_timer_at: _, recv_timer_deadline, paused_recv_ms, ports, spawned_by,
        initial_call, seq_trace, long_message_queue, pending_work, apply_resume, trap, dirty,
        pending_bif, nif_call, copy_cleanup: _,
        // Answers under way: nothing of the process changes with them.
        tellings: _,
    } = p;
    let literal_sweep_requested = pending_work & crate::process::WORK_LITERAL_SWEEP != 0;
    let unfinished = [apply_resume.is_some(), trap.is_some(), dirty.is_some(), nif_call.is_some()];
    let links: Vec<_> = links.iter().map(|l| (show(l.peer), l.priority)).collect();
    // The process at the other end as text: one of another node is a term on the heap.
    let monitors: Vec<_> = monitors
        .iter()
        .map(|m| match *m {
            MonEntry::Out { ref_id, target, registered_name, tag, priority } => ("out", ref_id, show(target), registered_name, Some(show(monitors.tag(ref_id, tag))), priority),
            MonEntry::In { ref_id, watcher, priority } => ("in", ref_id, show(watcher), None, None, priority),
        })
        .collect();
    let messages: Vec<_> = mbox.terms().map(show).collect();
    let dictionary: Vec<_> = dict.sorted_entries().into_iter().map(|(k, v)| (show(k), show(v))).collect();
    vec![
        ("identity", format!("{id} {started} {hibernating} {spawned_by:?} {initial_call:?}")),
        ("links", format!("{links:?}")),
        ("monitors", format!("{monitors:?}")),
        ("late_downs", format!("{late_downs:?}")),
        ("aliases", format!("{aliases:?} {monitor_aliases:?}")),
        ("suspensions", format!("{suspensions:?} {suspended_by:?}")),
        ("system_tasks", format!("{} {literal_sweep_requested}", system_tasks.len())),
        ("flags", format!("{trap_exit} {async_dist} {sensitive} {error_handler:?} {max_heap:?} {:?}", mbox.data())),
        ("exit", format!("{} {}", exit_reason.is_some(), pending_exit.is_some())),
        ("name", format!("{name:?}")),
        ("ports", format!("{ports:?}")),
        ("seq_trace", format!("{} {long_message_queue:?}", seq_trace.is_some())),
        ("recv_timer", format!("{recv_timer:?} {paused_recv_ms:?} {}", recv_timer.map_or(0, |_| *recv_timer_deadline))),
        ("mailbox", format!("{messages:?}")),
        ("mailbox_scan", mbox.scan_position()),
        ("unfinished_call", format!("{unfinished:?} {pending_bif:?}")),
        ("dictionary", format!("{dictionary:?}")),
    ]
}

/// The half other threads reach.
pub(crate) fn shared_half(sh: &Shared) -> Items {
    let Shared {
        inbound, state: _, priority, alive, system, named, id: _, prio_hint, killed, group_leader, trace,
        timed_out, wait_gen,
        // The scheduler's bookkeeping; the sweep of persistent terms.
        idle_heap_deadline: _, home: _, literal_generation: _,
    } = sh;
    let get = Ordering::SeqCst;
    let leader = group_leader.lock().unwrap_or_else(|e| e.into_inner()).as_ref().map(|l| show(l.term));
    vec![
        ("signals", format!("{} {} {}", inbound.pending(), prio_hint.load(get), killed.load(get))),
        ("standing", format!("{} {} {} {}", priority.load(get), alive.load(get), system.load(get), named.load(get))),
        ("group_leader", format!("{leader:?}")),
        ("traced", format!("{}", trace.flags())),
        // A timer that fires for another generation than this ends no wait.
        ("wait_generation", format!("{} {}", wait_gen.load(get), timed_out.load(get))),
    ]
}

/// A word of shared state.
trait Word: Sync {
    fn read(&self) -> u64;
    /// Changes it, and back when called again.
    fn flip(&self);
}
macro_rules! words { ($($t:ident)*) => { $(impl Word for std::sync::atomic::$t {
    fn read(&self) -> u64 { self.load(Ordering::SeqCst) as u64 }
    fn flip(&self) { self.fetch_xor(1, Ordering::SeqCst); }
})* } }
words!(AtomicU64 AtomicUsize AtomicU8 AtomicI64 AtomicI32);
impl Word for std::sync::atomic::AtomicBool {
    fn read(&self) -> u64 {
        self.load(Ordering::SeqCst) as u64
    }
    fn flip(&self) {
        self.fetch_xor(true, Ordering::SeqCst);
    }
}
impl<T: Word> Word for crate::pad::CachePadded<T> {
    fn read(&self) -> u64 {
        (**self).read()
    }
    fn flip(&self) {
        (**self).flip()
    }
}

/// The visible statics that are one word, named `file:STATIC`.
macro_rules! visible_words { ($($file:literal $name:ident = $path:path;)*) => {
    const WORDS: &[(&str, &dyn Word)] = &[$((concat!($file, ":", stringify!($name)), &$path)),*];
} }
visible_words! {
    "bif_apps.rs" BACKTRACE_DEPTH = crate::bif_apps::BACKTRACE_DEPTH;
    "certified.rs" ENABLED = crate::certified::ENABLED;
    "dist.rs" IDENTITY = crate::dist::IDENTITY;
    "erts_debug.rs" INTERNAL_STATE = crate::erts_debug::INTERNAL_STATE;
    "erts_debug.rs" UNICODE_LOOP_LIMIT = crate::erts_debug::UNICODE_LOOP_LIMIT;
    "erts_debug.rs" RE_LOOP_LIMIT = crate::erts_debug::RE_LOOP_LIMIT;
    "ets.rs" SUPER_USER_COUNT = crate::ets::SUPER_USER_COUNT;
    "exports.rs" EXPORT_GENERATION = crate::exports::EXPORT_GENERATION;
    "exports.rs" FIRST_PROCESS = crate::exports::FIRST_PROCESS;
    "gc.rs" CODE_GEN = crate::gc::CODE_GEN;
    "io_poller.rs" PENDING_WORK = crate::io_poller::PENDING_WORK;
    "max_heap.rs" DEFAULT = crate::max_heap::DEFAULT;
    "net/inet_sendfile.rs" ACTIVE_JOBS = crate::net::inet_sendfile::ACTIVE_JOBS;
    "net/prim_inet.rs" NEXT_DRIVER_SERIAL = crate::net::prim_inet::NEXT_DRIVER_SERIAL;
    "net/prim_socket.rs" USE_REGISTRY = crate::net::prim_socket::USE_REGISTRY;
    "nif.rs" NIF_GEN = crate::nif::NIF_GEN;
    "nif/api.rs" REF_COUNTER = crate::nif::api::REF_COUNTER;
    "nif/api.rs" UNIQUE = crate::nif::api::UNIQUE;
    "nif/api.rs" MONITOR_COUNTER = crate::nif::api::MONITOR_COUNTER;
    "nif/api.rs" LAST_NOW = crate::nif::api::LAST_NOW;
    "nif/sync.rs" NEXT_KEY = crate::nif::sync::NEXT_KEY;
    "os_signals.rs" RELAY_FD = crate::os_signals::RELAY_FD;
    "os_signals.rs" PENDING = crate::os_signals::PENDING;
    "port.rs" FD_READERS = crate::port::FD_READERS;
    "scheduler.rs" NEXT_REF = crate::scheduler::NEXT_REF;
    "scheduler_diag.rs" WALL_TIME = crate::scheduler_diag::WALL_TIME;
    "stdio.rs" CURRENT_USER = crate::stdio::CURRENT_USER;
    "system_logger.rs" TARGET = crate::system_logger::TARGET;
    "trace.rs" SEQ_TRACER = crate::trace::SEQ_TRACER;
    "trace.rs" SEQ_GENERATION = crate::trace::SEQ_GENERATION;
    "trace.rs" TIMESTAMP_SEQUENCE = crate::trace::TIMESTAMP_SEQUENCE;
    "trace/calls.rs" ACTIVE = crate::trace::calls::ACTIVE;
    "trace/procs.rs" TIMESTAMP_SEQUENCE = crate::trace::procs::TIMESTAMP_SEQUENCE;
    "trace/system.rs" ACTIVE = crate::trace::system::ACTIVE;
    "trace/system.rs" LONG_GC = crate::trace::system::LONG_GC;
    "trace/system.rs" LARGE_HEAP = crate::trace::system::LARGE_HEAP;
    "trace/system.rs" LONG_SCHEDULE = crate::trace::system::LONG_SCHEDULE;
    "trace/system.rs" MQ_LOW = crate::trace::system::MQ_LOW;
    "trace/system.rs" MQ_HIGH = crate::trace::system::MQ_HIGH;
    "trace/system.rs" MQ_GEN = crate::trace::system::MQ_GEN;
}

/// The visible tables of modules that keep them private: `(item, the module's world, which also changes it)`.
type Table = fn(bool) -> String;
const TABLES: &[(&str, Table)] = &[
    ("connections", crate::dist::control::world),
    ("nif_libraries", crate::nif::world),
    ("nif_types", crate::nif::resource::world),
    ("on_load_hooks", crate::on_load::world),
    ("open_ports", crate::port::world),
    ("record_declarations", crate::record::world),
    ("sockets", crate::net::prim_socket::world),
    ("system_monitor", crate::trace::system::world),
    ("selected_descriptors", crate::nif::select::world),
    ("trace_sessions", crate::trace::world),
    ("trace_patterns", crate::trace::calls::world),
    ("trace_new", |change| {
        let new = crate::trace::procs::new_processes();
        if change {
            new.set(1, Eterm::NIL);
        }
        new.flags().to_string()
    }),
    ("atoms", |change| {
        if change {
            crate::atom::atom("rt_calls_control_atom");
        }
        crate::atom::count().to_string()
    }),
    ("arguments", |change| {
        let mut args = exports::PLAIN_ARGS.lock().unwrap();
        if change {
            args.push("control".into());
        }
        format!("{args:?}")
    }),
    ("environment", |change| {
        if change {
            // SAFETY: no other thread of the test reads it.
            unsafe { std::env::set_var("RT_CALLS_CONTROL", "1") };
        }
        let mut all: Vec<_> = std::env::vars_os().collect();
        all.sort();
        format!("{all:?}")
    }),
    ("current_directory", |change| {
        if change {
            std::env::set_current_dir("/").unwrap();
        }
        format!("{:?}", std::env::current_dir())
    }),
    ("ets", crate::ets::world),
    ("persistent_terms", |change| {
        if change {
            crate::ets::pterm::put(crate::atom!("error").0, Eterm::NIL.0);
        }
        let mut out = crate::nif::heap::Heap::new();
        let all = crate::ets::pterm::get_all(&mut out);
        let mut all: Vec<_> = all.into_iter().map(|(k, v)| (show(Eterm(k)), show(Eterm(v)))).collect();
        all.sort(); // their order is another in every run of the program
        format!("{all:?}")
    }),
];

/// Everything there is to tell, by item.
#[derive(Clone)]
pub(crate) struct World(BTreeMap<&'static str, String>);

impl World {
    pub(crate) fn now(p: &Process) -> Self {
        let mut items: Items = own_half(p);
        items.extend(shared_half(p.shared()));
        items.extend(scheduler::world(p.id));
        items.extend(WORDS.iter().map(|(name, word)| (*name, word.read().to_string())));
        items.extend(TABLES.iter().map(|(name, table)| (*name, table(false))));
        items.push(("descriptors", descriptors()));
        items.push(("stack", callers_frame().iter().map(|word| word.load(Ordering::SeqCst)).fold(0u64, |h, w| h.rotate_left(7) ^ w).to_string()));
        let n = items.len();
        let all: BTreeMap<_, _> = items.into_iter().collect();
        assert_eq!(all.len(), n, "two items of one name");
        World(all)
    }

    fn changed_since(&self, before: &World) -> Vec<&'static str> {
        assert!(self.0.keys().eq(before.0.keys()));
        self.0.iter().filter(|(k, v)| before.0[*k] != **v).map(|(k, _)| *k).collect()
    }
}

/// The words of a frame above every call, on the process's own stack: its caller's.
static CALLERS_FRAME: (AtomicUsize, AtomicUsize) = (AtomicUsize::new(0), AtomicUsize::new(0));

fn callers_frame() -> &'static [AtomicU64] {
    let (at, len) = (CALLERS_FRAME.0.load(Ordering::SeqCst), CALLERS_FRAME.1.load(Ordering::SeqCst));
    // SAFETY: `entry`'s array, alive while the body runs.
    unsafe { core::slice::from_raw_parts(at as *const AtomicU64, len) }
}

/// The open descriptors and what each is.
///
/// But one: glibc's `malloc` opens this file for a moment in a thread that allocates for the first time,
/// and the runtime's helper threads may only be starting.
fn descriptors() -> String {
    use std::os::unix::fs::MetadataExt;
    let malloc = std::fs::metadata("/sys/devices/system/cpu/online").map(|file| (file.dev(), file.ino())).ok();
    let mut open: Vec<String> = Vec::new();
    for fd in 0..1024 {
        let mut st: libc::stat = unsafe { core::mem::zeroed() };
        if unsafe { libc::fstat(fd, &mut st) } == 0 && malloc != Some((st.st_dev as u64, st.st_ino)) {
            open.push(format!("{fd}:{}:{}", st.st_dev, st.st_ino));
        }
    }
    open.join(" ")
}

// ---------------------------------------------------------------------------------------------------
// A call, seen
// ---------------------------------------------------------------------------------------------------

/// What a process did, and what of the world is not as it was.
pub(crate) struct Seen {
    pub(crate) events: Vec<Event>,
    /// Items of [`World`], and `output` for bytes written to descriptor 1 or 2.
    pub(crate) changed: Vec<&'static str>,
    pub(crate) before: World,
    pub(crate) after: World,
}

/// Runs `f` in process `p`, the running process of the only scheduler, and tells what came of it.
pub(crate) fn observe<R>(p: &mut Process, f: impl FnOnce(&mut Process) -> R) -> (R, Seen) {
    let mut pipe = [0; 2];
    let mut saved = [0; 2];
    unsafe {
        assert_eq!(libc::pipe(pipe.as_mut_ptr()), 0);
        libc::fcntl(pipe[0], libc::F_SETFL, libc::O_NONBLOCK);
        for fd in [1, 2] {
            saved[fd as usize - 1] = libc::dup(fd);
            libc::dup2(pipe[1], fd);
        }
    }
    let before = World::now(p);
    *LOG.lock().unwrap() = Some(Vec::new());
    let result = f(p);
    let log = LOG.lock().unwrap().take().unwrap();
    let after = World::now(p);
    let mut written = Vec::new();
    unsafe {
        for fd in [1, 2] {
            libc::dup2(saved[fd as usize - 1], fd);
            libc::close(saved[fd as usize - 1]);
        }
        libc::close(pipe[1]);
        let _ = std::fs::File::from_raw_fd(pipe[0]).read_to_end(&mut written);
    }
    let mut changed = after.changed_since(&before);
    if !written.is_empty() {
        changed.push("output");
    }
    let events = log.into_iter().filter(|(pid, _)| *pid == p.id).map(|(_, event)| event).collect();
    (result, Seen { events, changed, before, after })
}

/// Calls a thunk as compiled code does: on the process's stack, the pinned registers loaded from `ctx`
/// and stored back, `args` (at most four, 0 for the ones left out) in the argument registers after `ctx`. The
/// first argument is in the frame register of the grow thunk too.
pub(crate) fn call<const N: usize>(p: &mut Process, thunk: *const (), args: [u64; N]) -> u64 {
    let (result, broken) = call_and_compare(p, thunk, args);
    assert!(broken.is_empty(), "the call changed its caller's {broken:?}");
    result
}

/// How many things another thread has begun and ended (`rt_calls::tests::while_another_sends`), and which of them
/// it did while the last thunk ran: how many had begun when the call was made, how many had ended when it was back;
/// then how many had ended when it was made, and begun when it was back.
pub(crate) static MEANWHILE: [std::sync::atomic::AtomicUsize; 6] = [const { std::sync::atomic::AtomicUsize::new(0) }; 6];

/// [`call`], and what the caller did not get back as it was.
fn call_and_compare<const N: usize>(p: &mut Process, thunk: *const (), args: [u64; N]) -> (u64, Vec<String>) {
    let look = |from: usize, to: usize| {
        use std::sync::atomic::Ordering::SeqCst;
        MEANWHILE[to].store(MEANWHILE[from].load(SeqCst), SeqCst);
    };
    const { assert!(N <= 4) };
    let arg = |i: usize| args.get(i).copied().unwrap_or(0);
    look(0, 2);
    look(1, 4);
    let result = unsafe { call_thunk(p.ctx_ptr(), thunk, arg(0), arg(1), arg(2), arg(3)) };
    look(1, 3);
    look(0, 5);
    let mut broken = std::mem::take(&mut *BROKEN.lock().unwrap());
    broken.extend(HeapParts::now(p).overlaps(p));
    (result, broken)
}

// ---------------------------------------------------------------------------------------------------
// The heap outside the young generation
// ---------------------------------------------------------------------------------------------------

/// Where a process keeps terms but for the young heap (`proc.off`, `proc.bins`), with what is there: the old
/// block, the fragments of its heap and of the messages in its queue, the slabs of `persistent_term` it may have
/// borrowed from; the binaries that these refer to.
pub(crate) struct HeapParts {
    /// What it is, where it starts, its words.
    words: Vec<(&'static str, usize, Vec<u64>)>,
    /// Where the `RcBinary` and its bytes are, and the bytes.
    binaries: Vec<(usize, usize, Vec<u8>)>,
}

impl HeapParts {
    pub(crate) fn now(p: &Process) -> Self {
        let heap = &p.heap;
        let mut words = Vec::new();
        // SAFETY (here and below): the running process's own heap, in use up to these ends.
        let mut add = |what, start: usize, end: usize| {
            words.push((what, start, unsafe { core::slice::from_raw_parts(start as *const u64, (end - start) / 8) }.to_vec()));
        };
        if let Some(old) = &heap.old {
            add("the old heap", old.start() as usize, heap.old_top);
        }
        for aside in &heap.aside {
            add("a young block set aside", aside.block.start() as usize, aside.top);
        }
        let queued = p.mbox.fragments();
        let own = [("a heap fragment", &heap.frags), ("an overflow fragment", &heap.overflow)];
        let survivors = heap.survivors.iter().map(|frag| ("a fragment of survivors", frag));
        let fragments: Vec<_> = own.into_iter().chain(survivors).chain(queued.map(|frag| ("a queued message", frag))).collect();
        let mut objects = [&heap.mso[..], &heap.old_mso[..]].concat();
        for (what, frag) in fragments {
            frag.ranges().for_each(|(start, end)| add(what, start, end));
            objects.extend(frag.offheap());
        }
        // SAFETY: a slab stays until the process that may have borrowed from it has collected.
        for ((start, end), mso) in crate::ets::pterm::borrowable(p) {
            add("a persistent term", start, end);
            objects.extend(mso);
        }
        let mut binaries: Vec<_> = objects
            .into_iter()
            .filter_map(|object| crate::binary::root_rc_binary(Eterm::make_boxed(object)))
            .map(|rc| unsafe {
                let (data, len) = ((*rc).data(), (*rc).published());
                (rc as usize, data as usize, core::slice::from_raw_parts(data, len).to_vec())
            })
            .collect();
        binaries.sort();
        binaries.dedup();
        HeapParts { words, binaries }
    }

    pub(crate) fn kinds(&self) -> Vec<&'static str> {
        let mut kinds: Vec<_> = self.words.iter().filter(|(_, _, words)| !words.is_empty()).map(|(what, ..)| *what).collect();
        kinds.extend(self.binaries.first().map(|_| "a binary"));
        kinds.sort();
        kinds.dedup();
        kinds
    }

    /// A word of each part, with the name `lost_since` calls the part by. (An immediate term, not a word that
    /// says where something else is.)
    #[cfg(test)]
    pub(crate) fn places(&self) -> Vec<(&'static str, usize)> {
        let immediate = |words: &[u64]| words.iter().rposition(|&word| Eterm(word).is_immed());
        let words = self.words.iter().filter_map(|(what, start, words)| Some((*what, start + 8 * immediate(words)?)));
        words.chain(self.binaries.iter().map(|(_, data, _)| ("a binary", data.next_multiple_of(8)))).collect()
    }

    /// What was there `before` and is not there any more, or other than it was.
    pub(crate) fn lost_since(&self, before: &Self) -> Vec<String> {
        let mut lost = Vec::new();
        for (what, at, words) in &before.words {
            let kept = self.words.iter().any(|(_, start, now)| start == at && now.starts_with(words));
            lost.extend((!kept).then(|| format!("{what} at {at:#x}")));
        }
        for binary in &before.binaries {
            let kept = self.binaries.contains(binary);
            lost.extend((!kept).then(|| format!("a binary at {:#x}", binary.0)));
        }
        lost
    }

    /// `Separated`, `OffSeparated`, `BinsSeparated`: the young heap up to its limit, the stack with the
    /// overflow registers below it, `ctx`, the literal areas and all of these lie apart; and the heap top is
    /// where it can be.
    fn overlaps(&self, p: &Process) -> Vec<String> {
        let (young, top, limit) = (p.heap.young.start() as usize, p.ctx.heap_top as usize, p.ctx.heap_limit() as usize);
        let ctx = &p.ctx as *const ProcessCtx as usize;
        let mut ranges = vec![
            ("the young heap", young, limit.max(top)),
            ("the stack", p.stack_lo().min(p.ctx.x_extra() as usize), p.stack_hi()),
            ("ctx", ctx, ctx + core::mem::size_of::<ProcessCtx>()),
        ];
        ranges.extend(self.words.iter().map(|(what, start, words)| (*what, *start, start + 8 * words.len())));
        ranges.extend(heap::literal_areas().into_iter().map(|(start, end)| ("a literal area", start, end)));
        for (rc, data, bytes) in &self.binaries {
            ranges.push(("the header of a binary", *rc, rc + 40));
            ranges.push(("the bytes of a binary", *data, data + bytes.len()));
        }
        ranges.retain(|(_, start, end)| start != end);
        ranges.sort_by_key(|range| range.1);
        let apart = |pair: &&[(&str, usize, usize)]| pair[0].2 > pair[1].1;
        let mut wrong: Vec<_> = ranges.windows(2).filter(apart).map(|pair| format!("{} over {}", pair[0].0, pair[1].0)).collect();
        wrong.extend((top < young || top > limit || top % 8 != 0).then(|| "heap top".to_owned()));
        wrong
    }
}

/// What the callee-saved registers hold in a call (`Arch.csrs`: rbx, rbp, r12; x19 to x25): terms, since
/// a compiled caller keeps terms there.
pub(crate) const KEPT: [u64; 7] = [0x111f, 0x222f, 0x333f, 0x444f, 0x555f, 0x666f, 0x777f];
pub(crate) const N_KEPT: usize = if cfg!(target_arch = "x86_64") { 3 } else { 7 };

/// The process's stack from the frame of `call_thunk` up, as a call found it.
static STACK: Mutex<Vec<u64>> = Mutex::new(Vec::new());
/// What the last call did not leave to its caller as it was.
static BROKEN: Mutex<Vec<String>> = Mutex::new(Vec::new());

/// The words from `sp` to the top of the stack `ctx`'s process runs on.
unsafe fn stack_above(ctx: *mut ProcessCtx, sp: *const u64) -> &'static [u64] {
    let top = unsafe { crate::process::from_ctx(ctx) }.stack_hi();
    unsafe { core::slice::from_raw_parts(sp, (top - sp as usize) / 8) }
}

unsafe extern "C" fn before_call(ctx: *mut ProcessCtx, sp: *const u64) {
    *STACK.lock().unwrap() = unsafe { stack_above(ctx, sp) }.to_vec();
}

/// `RowSat.1` (`.next`), `.13` and `.14.else` for a caller that no stack map speaks of: the call comes back to
/// where it was made, with the stack pointer it was made with; and no call, collecting or not, may
/// change a word of its stack or one of its callee-saved registers.
unsafe extern "C" fn after_call(ctx: *mut ProcessCtx, sp: *const u64, regs: *const [u64; N_KEPT]) {
    let (regs, after) = unsafe { (*regs, stack_above(ctx, sp)) };
    let before = std::mem::take(&mut *STACK.lock().unwrap());
    let mut broken = Vec::new();
    broken.extend((before.len() != after.len()).then(|| "stack pointer".to_owned()));
    broken.extend((0..N_KEPT).filter(|&i| regs[i] != KEPT[i]).map(|i| format!("callee-saved register {i}")));
    broken.extend((0..after.len()).filter(|&i| before.get(i) != Some(&after[i])).map(|i| format!("stack word {:p}", &after[i])));
    *BROKEN.lock().unwrap() = broken;
}

#[cfg(target_arch = "x86_64")]
#[unsafe(naked)]
unsafe extern "C" fn call_thunk(ctx: *mut ProcessCtx, thunk: *const (), a: u64, b: u64, c: u64, d: u64) -> u64 {
    core::arch::naked_asm!(
        "push rbx", "push rbp", "push r12", "push r13", "push r14", "push r15",
        "push rdi", "push rsi", "push rdx", "push rcx", "push r8", "push r9", "push r9",
        "lea rsi, [rsp + 56]",
        "call {before}",
        "pop r9", "pop r9", "pop r8", "pop rcx", "pop rdx", "pop rsi", "pop rdi",
        "mov ebx, {k0}", "mov ebp, {k1}", "mov r12d, {k2}",
        "mov r15, rdi",
        "mov r13, [r15 + {heap}]",
        "mov r14, [r15 + {reds}]",
        "mov rax, rsi",
        "mov rsi, rdx", "mov rdx, rcx", "mov rcx, r8", "mov r8, r9",
        "mov r10, rsi",
        "call rax",
        "mov [r15 + {heap}], r13",
        "mov [r15 + {reds}], r14",
        "push rax", "push rax", "push r12", "push rbp", "push rbx",
        "mov rdi, r15", "lea rsi, [rsp + 40]", "mov rdx, rsp",
        "call {after}",
        "add rsp, 32", "pop rax",
        "pop r15", "pop r14", "pop r13", "pop r12", "pop rbp", "pop rbx",
        "ret",
        heap = const abi::CTX_OFF_HEAP_TOP,
        reds = const abi::CTX_OFF_REDS_LEFT,
        before = sym before_call,
        after = sym after_call,
        k0 = const KEPT[0],
        k1 = const KEPT[1],
        k2 = const KEPT[2],
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(naked)]
unsafe extern "C" fn call_thunk(ctx: *mut ProcessCtx, thunk: *const (), a: u64, b: u64, c: u64, d: u64) -> u64 {
    core::arch::naked_asm!(
        // (Compiled code keeps nothing in these over a call, so another process may leave its own there.)
        "stp d8, d9, [sp, #-64]!", "stp d10, d11, [sp, #16]", "stp d12, d13, [sp, #32]", "stp d14, d15, [sp, #48]",
        "stp x19, x20, [sp, #-96]!", "stp x21, x22, [sp, #16]", "stp x23, x24, [sp, #32]",
        "stp x25, x26, [sp, #48]", "stp x27, x28, [sp, #64]", "stp x29, x30, [sp, #80]",
        "stp x0, x1, [sp, #-48]!", "stp x2, x3, [sp, #16]", "stp x4, x5, [sp, #32]",
        "add x1, sp, #48",
        "bl {before}",
        "ldp x4, x5, [sp, #32]", "ldp x2, x3, [sp, #16]", "ldp x0, x1, [sp], #48",
        "mov x19, #{k0}", "mov x20, #{k1}", "mov x21, #{k2}", "mov x22, #{k3}", "mov x23, #{k4}",
        "mov x24, #{k5}", "mov x25, #{k6}",
        "mov x28, x0",
        "ldr x26, [x28, #{heap}]",
        "ldr x27, [x28, #{reds}]",
        "mov x16, x1",
        "mov x1, x2", "mov x2, x3", "mov x3, x4", "mov x4, x5",
        "mov x9, x1",
        "blr x16",
        "str x26, [x28, #{heap}]",
        "str x27, [x28, #{reds}]",
        "stp x19, x20, [sp, #-64]!", "stp x21, x22, [sp, #16]", "stp x23, x24, [sp, #32]",
        "stp x25, x0, [sp, #48]",
        "mov x0, x28", "add x1, sp, #64", "mov x2, sp",
        "bl {after}",
        "ldr x0, [sp, #56]", "add sp, sp, #64",
        "ldp x21, x22, [sp, #16]", "ldp x23, x24, [sp, #32]", "ldp x25, x26, [sp, #48]",
        "ldp x27, x28, [sp, #64]", "ldp x29, x30, [sp, #80]", "ldp x19, x20, [sp], #96",
        "ldp d10, d11, [sp, #16]", "ldp d12, d13, [sp, #32]", "ldp d14, d15, [sp, #48]", "ldp d8, d9, [sp], #64",
        "ret",
        heap = const abi::CTX_OFF_HEAP_TOP,
        reds = const abi::CTX_OFF_REDS_LEFT,
        before = sym before_call,
        after = sym after_call,
        k0 = const KEPT[0],
        k1 = const KEPT[1],
        k2 = const KEPT[2],
        k3 = const KEPT[3],
        k4 = const KEPT[4],
        k5 = const KEPT[5],
        k6 = const KEPT[6],
    )
}

// ---------------------------------------------------------------------------------------------------
// A process to call from
// ---------------------------------------------------------------------------------------------------

static BODY: Mutex<Option<fn(&mut Process)>> = Mutex::new(None);

/// Runs `body` in a compiled process of a runtime with one scheduler, in an operating-system process of
/// its own: nothing else runs, so whatever changes, the call changed. `test` is the calling test's name.
pub(crate) fn in_a_process_alone(test: &str, body: fn(&mut Process)) {
    in_the_child(test, || assert_eq!(exit_reason_of(body).term, Eterm::NORMAL));
}

pub(crate) type Body = fn(&mut Process);

/// Runs each body as [`in_a_process_alone`] does, one after the other: the process has to be killed in it.
pub(crate) fn in_processes_that_are_killed(test: &str, cases: &[(&str, Body)]) {
    in_the_child(test, || {
        for (name, body) in cases {
            assert_eq!(show(exit_reason_of(*body).term), "killed", "{name}");
            println!("{name}: ended");
        }
    });
}

/// Runs `run` in an operating-system process of its own, the same test executable with this test alone.
fn in_the_child(test: &str, run: impl FnOnce()) {
    const CHILD: &str = "BEAMRT_RT_CALLS_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .envs([(CHILD, "1"), ("BEAMRT_SCHEDULERS", "1")])
            .output()
            .unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success() && text.contains("body done"), "{}\n{text}", out.status);
        print!("{text}");
        return;
    }
    // `observe` takes descriptor 2 away.
    let stderr = unsafe { libc::dup(2) };
    std::panic::set_hook(Box::new(move |why| {
        let why = format!("{why}\n");
        unsafe { libc::write(stderr, why.as_ptr().cast(), why.len()) };
    }));
    run();
    println!("body done");
}

/// The exit reason of a compiled process that runs `body`: `normal` if the body returns.
pub(crate) fn exit_reason_of(body: fn(&mut Process)) -> crate::heap::OwnedTerm {
    extern "C" fn entry(ctx: *mut ProcessCtx) -> u64 {
        let body = BODY.lock().unwrap().take().unwrap();
        let frame: [AtomicU64; 512] = core::array::from_fn(|i| AtomicU64::new(0x5aa5_0000 | i as u64));
        CALLERS_FRAME.0.store(frame.as_ptr() as usize, Ordering::SeqCst);
        CALLERS_FRAME.1.store(frame.len(), Ordering::SeqCst);
        body(unsafe { crate::process::from_ctx(ctx) });
        // Signals left waiting are not to end the process otherwise than by returning.
        let p = unsafe { crate::process::from_ctx(ctx) };
        scheduler::fetch_signals(p);
        p.pending_exit.take();
        Eterm::OK.0
    }
    *BODY.lock().unwrap() = Some(body);
    let opts = SpawnOpts { stack_reserve: 8 << 20, ..Default::default() };
    scheduler::spawn_compiled_and_wait(entry as *const () as usize, &[], opts)
}

/// A process that waits for ever.
fn idle_process() -> Eterm {
    scheduler::spawn_rust(|p| assert!(p.receive(|_| false, None).is_none()), SpawnOpts::default(), None)
}

#[cfg(test)]
pub(crate) mod tests;
