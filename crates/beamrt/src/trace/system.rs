//! Legacy system monitor registration and notifications from runtime events.

use crate::atom;
use crate::bif::{BifResult, Exc};
use crate::heap::{self, HeapFrag};
use crate::process::Process;
use crate::{gc, scheduler, Eterm};
use std::sync::atomic::{fence, AtomicU64, AtomicU8, Ordering};
use std::sync::Mutex;
use crate::sys::clock::Instant;

const GC: u8 = 1;
const MESSAGE_QUEUE: u8 = 2;
const PORT: u8 = 4;
const REGISTERED: u8 = 8;

pub(crate) static ACTIVE: AtomicU8 = AtomicU8::new(0);
pub(crate) static LONG_GC: AtomicU64 = AtomicU64::new(0);
pub(crate) static LARGE_HEAP: AtomicU64 = AtomicU64::new(0);
pub(crate) static LONG_SCHEDULE: AtomicU64 = AtomicU64::new(0);
pub(crate) static MQ_LOW: AtomicU64 = AtomicU64::new(0);
pub(crate) static MQ_HIGH: AtomicU64 = AtomicU64::new(0);
pub(crate) static MQ_GEN: AtomicU64 = AtomicU64::new(0);
static MONITOR: Mutex<Registration> = Mutex::new(Registration {
    current: None,
    generation: 0,
});

struct Registration {
    current: Option<Monitor>,
    generation: u64,
}

impl Registration {
    fn replace(&mut self, monitor: Option<(Eterm, Options)>) {
        self.generation = self.generation.wrapping_add(2);
        self.current = monitor.map(|(pid, options)| Monitor {
            pid,
            generation: self.generation,
            options,
        });
        let options = self
            .current
            .map_or_else(Options::default, |monitor| monitor.options);
        LONG_GC.store(options.long_gc, Ordering::Relaxed);
        LARGE_HEAP.store(options.large_heap, Ordering::Relaxed);
        LONG_SCHEDULE.store(options.long_schedule, Ordering::Release);

        // An odd generation marks a threshold update. Readers can skip racing
        // snapshots without blocking a scheduler on the registration lock.
        let (low, high) = options.long_message_queue.unwrap_or((0, 0));
        MQ_GEN.store(self.generation | 1, Ordering::Relaxed);
        fence(Ordering::Release);
        MQ_LOW.store(low, Ordering::Relaxed);
        MQ_HIGH.store(high, Ordering::Relaxed);
        MQ_GEN.store(self.generation, Ordering::Release);
    }
}

#[derive(Clone, Copy)]
struct Monitor {
    pid: Eterm,
    generation: u64,
    options: Options,
}

#[derive(Clone, Copy, Default)]
struct Options {
    long_gc: u64,
    long_schedule: u64,
    large_heap: u64,
    long_message_queue: Option<(u64, u64)>,
    busy_port: bool,
    busy_dist_port: bool,
}

impl Options {
    fn parse(list: Eterm) -> Result<Self, Exc> {
        let mut options = Self::default();
        for flag in list.list_iter() {
            if flag == atom!("busy_port") {
                options.busy_port = true;
            } else if flag == atom!("busy_dist_port") {
                options.busy_dist_port = true;
            } else if !flag.is_tuple() {
                return Err(Exc::badarg());
            } else {
                let [key, value] = flag.tuple_elems() else {
                    return Err(Exc::badarg());
                };
                match super::atom_name(*key) {
                    "long_gc" => options.long_gc = uint(*value)?.max(1),
                    "long_schedule" => options.long_schedule = uint(*value)?.max(1),
                    "large_heap" => options.large_heap = uint(*value)?.max(16_384),
                    "long_message_queue" if value.is_tuple() => {
                        let [low, high] = value.tuple_elems() else {
                            return Err(Exc::badarg());
                        };
                        let (low, high) = (signed_uint(*low)?, signed_uint(*high)?);
                        if low >= high {
                            return Err(Exc::badarg());
                        }
                        options.long_message_queue = Some((low, high));
                    }
                    _ => return Err(Exc::badarg()),
                }
            }
        }
        Ok(options)
    }

    fn flags(self) -> u8 {
        let mut flags = REGISTERED;
        if self.long_gc != 0 || self.large_heap != 0 {
            flags |= GC;
        }
        if self.long_message_queue.is_some() {
            flags |= MESSAGE_QUEUE;
        }
        if self.busy_port {
            flags |= PORT;
        }
        flags
    }
}

fn uint(value: Eterm) -> Result<u64, Exc> {
    value.unsigned_u64().ok_or_else(Exc::badarg)
}

fn signed_uint(value: Eterm) -> Result<u64, Exc> {
    let value = uint(value)?;
    i64::try_from(value).map_err(|_| Exc::badarg())?;
    Ok(value)
}

impl Monitor {
    fn to_term(self, p: &mut Process) -> Eterm {
        let opts = self.options;
        let mut list = Vec::with_capacity(6);
        if opts.busy_dist_port {
            list.push(atom!("busy_dist_port"));
        }
        if opts.busy_port {
            list.push(atom!("busy_port"));
        }
        for (key, value) in [
            (atom!("large_heap"), opts.large_heap),
            (atom!("long_schedule"), opts.long_schedule),
            (atom!("long_gc"), opts.long_gc),
        ] {
            if value != 0 {
                let value = heap::make_uint(p, value);
                list.push(heap::make_tuple(p, &[key, value]));
            }
        }
        if let Some((low, high)) = opts.long_message_queue {
            let low = heap::make_uint(p, low);
            let high = heap::make_uint(p, high);
            let bounds = heap::make_tuple(p, &[low, high]);
            list.push(heap::make_tuple(p, &[atom!("long_message_queue"), bounds]));
        }
        let list = heap::make_list(p, &list);
        heap::make_tuple(p, &[self.pid, list])
    }

    fn notify(self, target: Eterm, event: Eterm, body: impl FnOnce(&mut HeapFrag) -> Eterm) {
        scheduler::send_external(self.pid, |frag| {
            let info = body(frag);
            heap::make_tuple(frag, &[atom!("monitor"), target, event, info])
        });
    }
}

fn registration() -> std::sync::MutexGuard<'static, Registration> {
    MONITOR.lock().unwrap_or_else(|error| error.into_inner())
}

pub(super) fn legacy(p: &mut Process, args: &[Eterm]) -> BifResult {
    let mut reg = registration();
    let previous = reg.current;
    if let [pid, options] = *args {
        if options.proper_list_len().is_none() {
            return Err(Exc::badarg());
        }
        if pid == Eterm::UNDEFINED || options.is_nil() {
            reg.replace(None);
            ACTIVE.store(0, Ordering::Release);
        } else {
            let options = Options::parse(options)?;
            let proc_ref = pid
                .is_local_pid()
                .then(|| scheduler::lookup(pid.pid_id()))
                .flatten()
                .ok_or_else(Exc::badarg)?;
            let previous_flags = ACTIVE.fetch_or(REGISTERED, Ordering::SeqCst);
            // Publish the fast-path hint before reading alive. The exiting process
            // either sees this hint and clears the registration or fails this check.
            if !proc_ref.sh.alive.load(Ordering::SeqCst) {
                ACTIVE.store(previous_flags, Ordering::Release);
                return Err(Exc::badarg());
            }
            reg.replace(Some((pid, options)));
            ACTIVE.store(options.flags(), Ordering::Release);
        }
    }
    drop(reg);
    Ok(previous.map_or(Eterm::UNDEFINED, |old| old.to_term(p)))
}

pub(crate) fn process_exited(pid: Eterm) {
    if ACTIVE.load(Ordering::SeqCst) & REGISTERED == 0 {
        return;
    }
    let mut reg = registration();
    if reg.current.is_some_and(|monitor| monitor.pid == pid) {
        reg.replace(None);
        ACTIVE.store(0, Ordering::Release);
    }
}

#[inline]
fn interested(flag: u8) -> bool {
    ACTIVE.load(Ordering::Acquire) & flag != 0
}

fn monitor(target: Eterm) -> Option<Monitor> {
    registration()
        .current
        .filter(|monitor| monitor.pid != target)
}

/// Runs `collect`, which says whether it did.
pub(crate) fn collect(p: &mut Process, collect: impl FnOnce(&mut Process) -> bool) -> bool {
    let started = Instant::now();
    let did = collect(p);
    if did {
        collected(p, elapsed_ms(started));
    }
    did
}

/// Tells of a collection that took `ms`, all its steps together.
pub(crate) fn collected(p: &mut Process, ms: u64) {
    let gc_threshold = LONG_GC.load(Ordering::Relaxed);
    let heap_threshold = LARGE_HEAP.load(Ordering::Relaxed);
    let long = Some(ms).filter(|&ms| gc_threshold != 0 && ms > gc_threshold);
    let blocks = p.heap.young.words() + p.heap.old.as_ref().map_or(0, |old| old.words());
    let large = heap_threshold != 0 && blocks as u64 >= heap_threshold;
    if long.is_none() && !large {
        return;
    }
    // Recheck configuration only for events about to be sent.
    let Some(monitor) = monitor(p.pid()) else {
        return;
    };
    let opts = monitor.options;
    if let Some(ms) = long.filter(|&ms| opts.long_gc != 0 && ms > opts.long_gc) {
        monitor.notify(p.pid(), atom!("long_gc"), |frag| gc_info(frag, p, Some(ms)));
    }
    if large && opts.large_heap != 0 && blocks as u64 >= opts.large_heap {
        monitor.notify(p.pid(), atom!("large_heap"), |frag| gc_info(frag, p, None));
    }
}

#[inline]
pub(crate) fn gc_enabled() -> bool {
    interested(GC)
}

fn elapsed_ms(started: Instant) -> u64 {
    started.elapsed().as_millis() as u64
}

fn gc_info(frag: &mut HeapFrag, p: &Process, timeout: Option<u64>) -> Eterm {
    let young_top = p.ctx.heap_top() as usize;
    let young_start = p.heap.young.start() as usize;
    let old = p.heap.old.as_ref();
    #[cfg(not(target_arch = "wasm32"))]
    let stack_words = p.stack.as_ref().map_or(0, |stack| {
        if (stack.lo..stack.hi).contains(&p.ctx.saved_sp()) {
            (stack.hi - p.ctx.saved_sp()) / 8
        } else {
            0
        }
    });
    #[cfg(target_arch = "wasm32")]
    let stack_words = p
        .stack
        .as_ref()
        .map_or(0, |stack| stack.live_bytes(p.ctx.saved_sp()) / 8);
    let mut info = Vec::with_capacity(7);
    for (key, value) in [
        (
            atom!("heap_size"),
            young_top.saturating_sub(young_start) / 8,
        ),
        (atom!("heap_block_size"), p.heap.young.words()),
        (atom!("stack_size"), stack_words),
        (atom!("mbuf_size"), p.heap.frag_words),
        (
            atom!("old_heap_size"),
            old.map_or(0, |block| {
                p.heap.old_top.saturating_sub(block.start() as usize) / 8
            }),
        ),
        (
            atom!("old_heap_block_size"),
            old.map_or(0, |block| block.words()),
        ),
    ] {
        info.push(info_pair(frag, key, value as u64));
    }
    if let Some(ms) = timeout {
        info.push(info_pair(frag, atom!("timeout"), ms));
    }
    heap::make_list(frag, &info)
}

fn info_pair(frag: &mut HeapFrag, key: Eterm, value: u64) -> Eterm {
    let value = heap::make_uint(frag, value);
    heap::make_tuple(frag, &[key, value])
}

pub(crate) struct Schedule {
    started: Instant,
    entry: usize,
    threshold: u64,
}

#[inline]
pub(crate) fn schedule_in(p: &Process) -> Option<Schedule> {
    let threshold = LONG_SCHEDULE.load(Ordering::Acquire);
    if threshold == 0 {
        return None;
    }
    Some(Schedule {
        started: Instant::now(),
        entry: p.ctx.saved_pc(),
        threshold,
    })
}

impl Schedule {
    pub(crate) fn complete(self, p: &Process) {
        let ms = elapsed_ms(self.started);
        if ms < self.threshold {
            return;
        }
        let Some(monitor) = monitor(p.pid()).filter(|monitor| {
            let threshold = monitor.options.long_schedule;
            threshold != 0 && ms >= threshold
        }) else {
            return;
        };
        monitor.notify(p.pid(), atom!("long_schedule"), |frag| {
            let time = info_pair(frag, atom!("timeout"), ms);
            let entry = location(frag, self.entry);
            let entry = heap::make_tuple(frag, &[atom!("in"), entry]);
            let exit = location(frag, p.ctx.saved_pc());
            let exit = heap::make_tuple(frag, &[atom!("out"), exit]);
            heap::make_list(frag, &[time, entry, exit])
        });
    }
}

fn location(frag: &mut HeapFrag, pc: usize) -> Eterm {
    gc::symbolize(&[pc])
        .first()
        .map_or(Eterm::UNDEFINED, |frame| {
            let module = Eterm::from_atom(frame.module);
            let function = Eterm::from_atom(frame.function);
            heap::make_tuple(
                frag,
                &[module, function, Eterm::small(i64::from(frame.arity))],
            )
        })
}

fn queue_transition(long: bool, length: u64, low: u64, high: u64) -> Option<bool> {
    if !long && high != 0 && length >= high {
        Some(true)
    } else if long && length <= low {
        Some(false)
    } else {
        None
    }
}

#[inline]
pub(crate) fn message_queue_changed(p: &mut Process) {
    if !interested(MESSAGE_QUEUE) {
        return;
    }
    let generation = MQ_GEN.load(Ordering::Acquire);
    if generation & 1 != 0 {
        return;
    }
    let length = p.mbox.len() as u64;
    let long = p.long_message_queue == Some(generation);
    let low = MQ_LOW.load(Ordering::Relaxed);
    let high = MQ_HIGH.load(Ordering::Relaxed);
    if queue_transition(long, length, low, high).is_none() {
        return;
    }
    // Pairs with the release fence before the bounds are replaced.
    fence(Ordering::Acquire);
    if MQ_GEN.load(Ordering::Relaxed) != generation {
        return;
    }
    let Some(monitor) = monitor(p.pid()) else {
        return;
    };
    let Some((low, high)) = monitor.options.long_message_queue else {
        return;
    };
    let long = p.long_message_queue == Some(monitor.generation);
    let Some(change) = queue_transition(long, length, low, high) else {
        return;
    };
    p.long_message_queue = change.then_some(monitor.generation);
    monitor.notify(p.pid(), atom!("long_message_queue"), |_| {
        Eterm::from_bool(change)
    });
}

#[inline]
#[cfg(not(target_os = "wasi"))]
pub(crate) fn port_enabled() -> bool {
    interested(PORT)
}

#[cfg(not(target_os = "wasi"))]
pub(crate) fn port_backpressure(pid: Eterm, port: Eterm) {
    if let Some(monitor) = monitor(pid).filter(|monitor| monitor.options.busy_port) {
        monitor.notify(pid, atom!("busy_port"), |_| port);
    }
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let mut m = MONITOR.lock().unwrap_or_else(|e| e.into_inner());
    if change {
        m.generation += 2;
    }
    format!("{} {:?}", m.generation, m.current.as_ref().map(|c| c.pid))
}
