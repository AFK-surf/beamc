//! The collection of a large heap, in steps.
//!
//! A collection is as much work as there is live data, so one of a large heap does not run where
//! it is asked for. The scheduler has the process take a turn for each step of it
//! (`ST_COLLECTING`), between those of other processes, and nothing else happens to the process
//! until it is done. [`Collection`] is where it has come to. It uses the same collector as
//! [`super::collect_inner`], with a [`Budget`] that stops.
//!
//! A process can be switched out for it when it yields or waits. In the middle of a slice it
//! goes on allocating in a young block of its own ([`make_room`]), with no reductions left.
//!
//! A process that is ended does not finish its collection: [`Collection::abandon`] makes what
//! the process owns whole again, in both the old spaces and the new, for its exit to release.

use super::*;
use crate::heap::{OffheapTaker, FragCursor, FragmentCleanup, Returned};
use crate::mailbox::{MessageQueueData, RootsAt};
use crate::process::{YoungAside, WORK_COLLECT, WORK_COPY_CLEANUP};
use std::time::{Duration, Instant};

/// A heap no quantity of which reaches `1 << GLANCE` is small without a closer look.
pub(super) const GLANCE: u32 = 13;
/// What a collection may weigh ([`is_large`]) and still be made at once, in words to copy.
const LINE: usize = 1 << 17;
/// Words copied for a reduction, as copying a message has it.
const WORDS_PER_RED: usize = 16;
/// Memory given back to the system for a word, as for a process that exits.
const BYTES_PER_WORD: usize = 64;
/// What an off-heap object, the chunk of a fragment and a part of dead memory weigh.
pub(super) const OFFHEAP: usize = 6;
const CHUNK: usize = 24;
const PART: usize = 16;
/// The least a young block set aside is replaced with.
const ROOM: usize = 4096;

/// Whether collecting `p` is more than may be done at once.
#[cold]
#[inline(never)]
pub(super) fn is_large(p: &Process, major: bool) -> bool {
    let heap = &p.heap;
    let mut weight = (p.ctx.heap_top() as usize - heap.young.start() as usize) / 8
        + heap.frag_words
        + heap.overflow.used_words()
        + heap.survivors.iter().map(HeapFrag::used_words).sum::<usize>()
        + heap.frag_chunks * CHUNK
        + (heap.mso.len() + heap.frag_offheap) * OFFHEAP
        + p.mbox.len() * 2
        + (p.dict.allocated_bytes() + p.saved_stack()) / 8
        + p.links.len() * 2
        + p.monitors.len() * 3
        + p.roots.len();
    if major {
        weight += heap.old_used_words() + heap.old_mso.len() * OFFHEAP;
    }
    weight > LINE || !heap.aside.is_empty()
}

/// Lists the slabs of `sweep` at once, unless they are many or large; whether it did.
#[cold]
#[inline(never)]
pub(super) fn list_few_retired(scope: crate::scope::ScopeRef, sweep: &mut pterm::Sweep) -> bool {
    if sweep.unlisted() > Sort::RUN {
        return false;
    }
    sweep.list(scope, Sort::RUN);
    sweep.ranges().sort_unstable_by_key(|range| range.0);
    sweep.place(Sort::RUN) && sweep.words() <= LINE
}

/// Asks for a collection at the next yield, which the process now comes to at once.
pub(super) fn request(p: &mut Process) {
    p.pending_work |= WORK_COLLECT;
    p.ctx.reds_left = p.ctx.reds_left.min(0);
}

/// Has `p` go on without the collection it needs: `need` words are free in its young block then,
/// if necessary in another one. The full one is collected with the rest at the next yield.
#[cold]
#[inline(never)]
pub(super) fn make_room(p: &mut Process, need: usize) {
    request(p);
    let (top, end) = (p.ctx.heap_top(), p.heap.young.end());
    if (end as usize - top as usize) / 8 >= need {
        p.ctx.set_heap_limit(end);
        return;
    }
    let size = next_heap_size(need.max(ROOM).max(p.heap.min_heap));
    if p.max_heap.size() != 0 && !p.max_heap.allow_collection(p, size) {
        return;
    }
    let Some(block) = try_exact_block(size) else {
        crate::fatal::out_of_memory(size.saturating_mul(8));
    };
    let high_water = p.heap.high_water.clamp(p.heap.young.start() as usize, top as usize);
    p.ctx.set_heap_top(block.start());
    p.ctx.set_heap_limit(block.end());
    p.heap.high_water = block.start() as usize;
    let full = core::mem::replace(&mut p.heap.young, block);
    p.heap.aside.push(YoungAside { block: full, high_water, top: top as usize });
}

/// Begins a collection of `p`, which is switched out: `Process::gc` is what is to be done.
#[cold]
#[inline(never)]
pub(super) fn begin(p: &mut Process, force_major: bool) {
    debug_assert!(p.gc.is_none());
    p.pending_work &= !WORK_COLLECT;
    let pass = Pass { need: 0, force_major, retries: 0, repack_minor: false };
    p.gc = Some(Box::new(Collection::new(pass, p.live_x)));
}

/// Has the young block that the collection leaves be no larger than an idle process needs.
pub(super) fn shrink_after(p: &mut Process) {
    p.gc.as_mut().expect("a collection has begun").idle = true;
}

/// All steps, one after the other.
#[cold]
#[inline(never)]
pub(super) fn collect_whole(p: &mut Process, need: usize, force_major: bool) {
    begin(p, force_major);
    let mut gc = p.gc.take().expect("a collection has begun");
    gc.pass.need = need;
    while !gc.step(p, &mut Turn::new(abi::CONTEXT_REDS as u64)) {}
}

/// The work of one step.
pub(crate) struct Turn {
    words: usize,
    left: isize,
    /// What the collector had copied when `left` was last brought up to date.
    copied: usize,
}

impl Turn {
    pub(crate) fn new(reds: u64) -> Self {
        Self::of_words((reds as usize).saturating_mul(WORDS_PER_RED))
    }

    fn of_words(words: usize) -> Self {
        let words = words.clamp(1, isize::MAX as usize);
        Turn { words, left: words as isize, copied: 0 }
    }

    /// The reductions it came to, at least one. What a step does past its end, as the last thing
    /// it began, is not much and not counted.
    pub(crate) fn used(&self) -> u64 {
        ((self.words - self.left.max(0) as usize) / WORDS_PER_RED).max(1) as u64
    }

    /// Notes work that is not the collector's; whether to go on.
    fn pay(&mut self, words: usize) -> bool {
        self.left = self.left.saturating_sub_unsigned(words);
        self.left > 0
    }

    fn left(&self) -> usize {
        self.left.max(1) as usize
    }

    fn pay_returned(&mut self, returned: &Returned) -> bool {
        self.pay(PART + returned.bytes / BYTES_PER_WORD)
    }
}

impl Budget for Turn {
    const STEPS: bool = true;
    #[inline]
    fn spend(&mut self, copied: usize, words: usize) -> bool {
        let new = copied - core::mem::replace(&mut self.copied, copied);
        self.pay(new.saturating_add(words))
    }
    #[inline]
    fn reach(&self, from: *mut u64, to: *mut u64) -> *mut u64 {
        let words = (to as usize - from as usize) / 8;
        from.wrapping_add(words.min(self.left()))
    }
}

/// Sorts ranges by their starts, in turns: runs first, which are then merged pass after pass.
#[derive(Default)]
struct Sort {
    /// Length of the runs that are in order; 0 before the first are.
    width: usize,
    /// Start of the two runs being merged, and how far each has been.
    start: usize,
    left: usize,
    right: usize,
    merged: Vec<(usize, usize, bool)>,
}

impl Sort {
    const RUN: usize = 256;

    fn step(&mut self, ranges: &mut Vec<(usize, usize, bool)>, turn: &mut Turn) -> bool {
        let count = ranges.len();
        if self.width == 0 {
            while self.start < count {
                let end = count.min(self.start + Self::RUN);
                ranges[self.start..end].sort_unstable_by_key(|range| range.0);
                self.start = end;
                if !turn.pay(Self::RUN) {
                    return false;
                }
            }
            self.merge_runs_of(Self::RUN, count);
            if count > Self::RUN {
                self.merged.reserve_exact(count);
            }
        }
        while self.width < count {
            while self.merged.len() < count {
                let middle = count.min(self.start + self.width);
                let end = count.min(middle + self.width);
                let first = self.right == end
                    || self.left < middle && ranges[self.left].0 <= ranges[self.right].0;
                let next = if first { &mut self.left } else { &mut self.right };
                self.merged.push(ranges[*next]);
                *next += 1;
                if self.left == middle && self.right == end {
                    (self.start, self.left, self.right) = (end, end, count.min(end + self.width));
                }
                if !turn.pay(1) {
                    return false;
                }
            }
            core::mem::swap(ranges, &mut self.merged);
            self.merged.clear();
            self.merge_runs_of(2 * self.width, count);
        }
        self.width = 0;
        self.start = 0;
        true
    }

    fn merge_runs_of(&mut self, width: usize, count: usize) {
        self.width = width;
        (self.start, self.left, self.right) = (0, 0, width.min(count));
    }
}

/// The memory a pass moves the live objects out of, apart from the young block:
/// what [`Collector::index_from_space`] finds is kept up to date as they are listed.
struct FromSpace {
    /// `[start, end)` and whether what lives there is promoted, in order.
    ranges: Vec<(usize, usize, bool)>,
    /// From the lowest to the highest of them.
    start: usize,
    bytes: usize,
    /// The two largest: start, bytes, promoted.
    largest: (usize, usize, bool),
    second: (usize, usize, bool),
}

impl FromSpace {
    fn new(mut ranges: Vec<(usize, usize, bool)>) -> Self {
        ranges.clear();
        FromSpace { ranges, start: 0, bytes: 0, largest: (0, 0, false), second: (0, 0, false) }
    }

    /// Adds a range; its words.
    fn add(&mut self, start: usize, end: usize, promote: bool) -> usize {
        if end <= start {
            return 0;
        }
        let bytes = end - start;
        let (first, last) = if self.ranges.is_empty() { (start, end) } else { (self.start, self.start + self.bytes) };
        self.start = first.min(start);
        self.bytes = last.max(end) - self.start;
        if bytes > self.largest.1 {
            self.second = core::mem::replace(&mut self.largest, (start, bytes, promote));
        } else if bytes > self.second.1 {
            self.second = (start, bytes, promote);
        }
        self.ranges.push((start, end, promote));
        bytes / 8
    }

    /// Hands the ranges, in order now, to the collector.
    fn give(self, c: &mut Collector) {
        c.from = self.ranges;
        (c.from_start, c.from_bytes) = (self.start, self.bytes);
        (c.last_from_start, c.last_from_bytes, c.last_from_promote) = self.largest;
        (c.last_from2_start, c.last_from2_bytes, c.last_from2_promote) = self.second;
    }
}

/// What a collection does next. Each is done in as many turns as it takes, and leaves `at` 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Phase {
    /// Taking over the fragments of messages that came since the last collection.
    Adopt,
    /// Taking over the off-heap references of what was received.
    TakeOffheap,
    /// Listing the retired literals the process may still hold terms of.
    ListRetired,
    SortRetired,
    PlaceRetired,
    /// Sizing the new spaces; `max_heap_size` ends the process here.
    Size,
    /// Listing the chunks of all fragments; `at` counts these.
    ListChunks,
    SortChunks,
    /// Making the new young block and moving what few registers refer to.
    Open,
    Roots,
    Messages,
    Dictionary,
    Links,
    Monitors,
    Frames,
    Scan,
    Rebase,
    Offheap,
    OldOffheap,
    CopiedOffheap,
    Install,
    /// Giving back the old spaces.
    Release,
    Done,
    /// Given up, with the objects in two spaces.
    Abandoned,
}

pub(crate) struct Collection {
    pass: Pass,
    /// `Process::live_x` once it is done.
    pub(super) live_x: usize,
    idle: bool,
    phase: Phase,
    /// How far a phase has come that goes through a table.
    at: usize,
    /// `ProcHeap::frags`, while the heap takes over its off-heap references.
    adopting: Option<OffheapTaker>,
    /// Before the collector has it, and after.
    retired: Option<Box<pterm::Sweep>>,
    chunks: FragCursor,
    sort: Sort,
    from: FromSpace,
    before_words: usize,
    reach: Reach,
    size: usize,
    c: Option<Collector>,
    messages: RootsAt,
    frames: Option<FramesAt>,
    scan: Option<ScanAt>,
    binary_words: usize,
    dead: Vec<FragmentCleanup>,
    next: Option<Pass>,
    took: Duration,
}

impl Collection {
    fn new(pass: Pass, live_x: usize) -> Self {
        Collection {
            pass,
            live_x,
            idle: false,
            phase: Phase::Adopt,
            at: 0,
            adopting: None,
            retired: None,
            chunks: FragCursor::START,
            sort: Sort::default(),
            from: FromSpace::new(Vec::new()),
            before_words: 0,
            reach: Reach { major: false, promote_bound: 0, alloc_old: false, young_live: 0, young_start: 0, htop: 0, high_water: 0 },
            size: 0,
            c: None,
            messages: RootsAt::default(),
            frames: None,
            scan: None,
            binary_words: 0,
            dead: Vec::new(),
            next: None,
            took: Duration::ZERO,
        }
    }

    /// A turn of the collection; whether it is done. `max_heap_size` may have ended the process.
    pub(crate) fn step(&mut self, p: &mut Process, turn: &mut Turn) -> bool {
        let started = crate::trace::system::gc_enabled().then(Instant::now);
        turn.copied = self.c.as_ref().map_or(0, |c| c.copied);
        while self.phase != Phase::Done && self.advance(p, turn) {}
        if let Some(started) = started {
            self.took += started.elapsed();
        }
        if self.phase != Phase::Done {
            return false;
        }
        p.live_x = self.live_x;
        if self.idle && p.pending_exit.is_none() {
            shrink_idle_heap(p);
        }
        if started.is_some() {
            crate::trace::system::collected(p, self.took.as_millis() as u64);
        }
        true
    }

    fn enter(&mut self, phase: Phase) {
        self.phase = phase;
        self.at = 0;
    }

    /// Goes on with the phase; whether anything of the turn is left.
    fn advance(&mut self, p: &mut Process, turn: &mut Turn) -> bool {
        match self.phase {
            Phase::Adopt => {
                if p.mbox.data() == MessageQueueData::OnHeap {
                    let heap = &mut p.heap;
                    let all = p.mbox.take_pending_fragments(|frag| {
                        heap.attach_frag(frag);
                        turn.pay(CHUNK)
                    });
                    if !all {
                        return false;
                    }
                }
                self.enter(Phase::TakeOffheap);
            }
            Phase::TakeOffheap => {
                if !self.take_offheap(p, turn) {
                    return false;
                }
                self.enter(Phase::ListRetired);
            }
            Phase::ListRetired => {
                if self.retired.is_none() {
                    self.retired = pending_sweep(p);
                }
                let Some(sweep) = &mut self.retired else {
                    self.enter(Phase::Size);
                    return true;
                };
                while sweep.unlisted() != 0 {
                    sweep.list(p.scope, Sort::RUN);
                    if !turn.pay(Sort::RUN * 4) {
                        return false;
                    }
                }
                self.enter(Phase::SortRetired);
            }
            Phase::SortRetired => {
                let sweep = self.retired.as_mut().expect("retired literals");
                if !self.sort.step(sweep.ranges(), turn) {
                    return false;
                }
                self.enter(Phase::PlaceRetired);
            }
            Phase::PlaceRetired => {
                let sweep = self.retired.as_mut().expect("retired literals");
                while !sweep.place(Sort::RUN) {
                    if !turn.pay(Sort::RUN) {
                        return false;
                    }
                }
                self.enter(Phase::Size);
            }
            Phase::Size => {
                self.reach = reach(p, &self.pass, self.retired.is_some());
                let retired_words = self.retired.as_ref().map_or(0, |sweep| sweep.words());
                let Some(size) = size_spaces(p, &self.pass, &self.reach, retired_words) else {
                    self.enter(Phase::Release);
                    return true;
                };
                self.size = size;
                self.list_blocks(p);
                self.enter(Phase::ListChunks);
            }
            Phase::ListChunks => {
                let heap = &p.heap;
                while let Some(frag) = [&heap.frags, &heap.overflow].into_iter().chain(&heap.survivors).nth(self.at) {
                    let promote = self.at >= 2 && !self.reach.major && !self.pass.repack_minor;
                    // SAFETY: the cursor starts anew with each fragment, and nothing is added.
                    while let Some((start, end)) = unsafe { frag.take_new(&mut self.chunks) } {
                        self.before_words += self.from.add(start as usize, end as usize, promote);
                        if !turn.pay(CHUNK / 4) {
                            return false;
                        }
                    }
                    self.at += 1;
                    self.chunks = FragCursor::START;
                }
                self.enter(Phase::SortChunks);
            }
            Phase::SortChunks => {
                if !self.sort.step(&mut self.from.ranges, turn) {
                    return false;
                }
                self.enter(Phase::Open);
            }
            Phase::Open => {
                let from = core::mem::replace(&mut self.from, FromSpace::new(Vec::new()));
                let retired = self.retired.take();
                let mut c = open(p, &self.pass, &self.reach, Vec::new(), self.size, self.before_words, retired);
                from.give(&mut c);
                c.steps = true;
                turn.copied = 0;
                self.scan = Some(c.scan_start());
                evacuate_registers(p, &mut c);
                self.c = Some(c);
                if self.reach.major {
                    p.mbox.reset_old_prefix();
                }
                self.messages = RootsAt::default();
                self.frames = Some(FramesAt::top(p));
                self.binary_words = 0;
                self.enter(Phase::Roots);
            }
            Phase::Install => self.install(p),
            Phase::Release => {
                if !self.release(p, turn) {
                    return false;
                }
                match self.next.take() {
                    None => self.enter(Phase::Done),
                    Some(pass) => {
                        self.pass = pass;
                        self.enter(Phase::ListRetired);
                    }
                }
            }
            Phase::Done => {}
            _ => return self.collect(p, turn),
        }
        true
    }

    /// The phases with a collector.
    fn collect(&mut self, p: &mut Process, turn: &mut Turn) -> bool {
        let Self { c, at, reach, .. } = self;
        let c = c.as_mut().expect("an open collection");
        let (done, next) = match self.phase {
            Phase::Roots => (visit_from(c, &mut p.roots, at, turn, |c, root| c.evacuate(&mut root.0)), Phase::Messages),
            Phase::Messages => {
                let done = p.mbox.data() != MessageQueueData::OnHeap
                    || p.mbox.visit_roots_from(&mut self.messages, |term| {
                        c.evacuate(&mut term.0);
                        (c.stable_root(*term), turn.go_on(c.copied))
                    });
                (done, Phase::Dictionary)
            }
            Phase::Dictionary => {
                let done = p.dict.visit_roots_from(at, |key, value| {
                    c.evacuate(&mut key.0);
                    c.evacuate(&mut value.0);
                    turn.go_on(c.copied)
                });
                (done, Phase::Links)
            }
            Phase::Links => (visit_from(c, &mut p.links, at, turn, |c, link| c.evacuate(&mut link.peer.0)), Phase::Monitors),
            Phase::Monitors => (visit_from(c, &mut p.monitors, at, turn, evacuate_monitor), Phase::Frames),
            Phase::Frames => {
                let mut rebase = core::mem::take(&mut p.heap.gc_rebase);
                let frames = self.frames.as_mut().expect("a place among the frames");
                #[cfg(not(target_arch = "wasm32"))]
                let done = scan_stack_roots(p, c, &mut rebase, frames, turn);
                #[cfg(target_arch = "wasm32")]
                let done = scan_stack_roots(p, c, &mut rebase, frames, reach.major, turn);
                p.heap.gc_rebase = rebase;
                (done, Phase::Scan)
            }
            Phase::Scan => {
                let place = self.scan.as_mut().expect("a place of the scan");
                loop {
                    if !copy_wide(c, turn) {
                        return false;
                    }
                    if c.scan(place, turn) {
                        break;
                    }
                    if turn.left <= 0 {
                        return false;
                    }
                }
                (true, Phase::Rebase)
            }
            Phase::Rebase => (rebase_match_states(&mut p.heap.gc_rebase, c.copied, turn), Phase::Offheap),
            Phase::Offheap => {
                let next = if reach.major { Phase::OldOffheap } else { Phase::CopiedOffheap };
                (sweep_young_mso(p, c, at, &mut self.binary_words, turn), next)
            }
            Phase::OldOffheap => (sweep_old_mso(p, c, &mut self.binary_words, turn), Phase::CopiedOffheap),
            Phase::CopiedOffheap => (take_copied_mso(p, c, &mut self.binary_words, turn), Phase::Install),
            phase => unreachable!("{phase:?} has no collector"),
        };
        if done {
            self.enter(next);
        }
        done
    }

    /// Has the heap take over the off-heap references of the messages it received; whether all.
    fn take_offheap(&mut self, p: &mut Process, turn: &mut Turn) -> bool {
        if p.heap.frag_offheap == 0 && self.adopting.is_none() {
            return true;
        }
        let frags = self.adopting.get_or_insert_with(|| OffheapTaker::new(core::mem::take(&mut p.heap.frags)));
        while !frags.is_done() {
            if let Some(obj) = frags.next() {
                p.heap.frag_offheap -= 1;
                p.heap.mso.push(obj);
            }
            if !turn.pay(OFFHEAP) {
                return false;
            }
        }
        p.heap.frags = self.adopting.take().expect("just seen").into_frag();
        true
    }

    /// Lists the few whole blocks that are moved from.
    fn list_blocks(&mut self, p: &mut Process) {
        let Reach { major, young_start, htop, .. } = self.reach;
        self.before_words = (htop - young_start) / 8;
        let mut from = FromSpace::new(core::mem::take(&mut p.heap.gc_from));
        from.ranges.reserve(p.heap.frag_chunks);
        let mut add = |start, end, promote| self.before_words += from.add(start, end, promote);
        let promote = !major && !self.pass.repack_minor;
        for aside in &p.heap.aside {
            add(aside.block.start() as usize, aside.high_water, promote);
            add(aside.high_water, aside.top, false);
        }
        if let (true, Some(old)) = (major, &p.heap.old) {
            add(old.start() as usize, p.heap.old_top, false);
        }
        self.from = from;
        self.chunks = FragCursor::START;
    }

    fn install(&mut self, p: &mut Process) {
        let mut c = self.c.take().expect("an open collection");
        let major = self.reach.major;
        if major {
            p.heap.old_bin_vheap_words = 0;
        }
        p.heap.resize_binary_heap(self.binary_words, major);
        let rescan = super::install(p, &self.pass, major, &mut c, self.before_words, Some(&mut self.dead));
        self.retired = c.retired.take();
        self.next = next_pass(p, &self.pass, major, rescan);
        self.enter(Phase::Release);
    }

    /// Gives back the memory that is no longer needed; whether all of it.
    fn release(&mut self, p: &mut Process, turn: &mut Turn) -> bool {
        while let Some(dead) = self.dead.last_mut() {
            let returned = dead.step(turn.left().saturating_mul(BYTES_PER_WORD));
            if returned.done {
                self.dead.pop();
            }
            if !turn.pay_returned(&returned) {
                return false;
            }
        }
        self.release_tables(p, turn)
    }

    /// The tables of the collection itself.
    fn release_tables(&mut self, p: &mut Process, turn: &mut Turn) -> bool {
        while let Some(sweep) = &mut self.retired {
            if sweep.release(PART) {
                self.retired = None;
            }
            if !turn.pay(PART * PART) {
                return false;
            }
        }
        p.heap.gc_from.clear();
        let old_mso = if p.heap.old_mso.is_empty() { &mut p.heap.old_mso } else { &mut Vec::new() };
        release_table(&mut p.heap.gc_from, turn)
            && release_table(&mut p.heap.gc_rebase, turn)
            && release_table(&mut self.sort.merged, turn)
            && release_table(old_mso, turn)
    }

    pub(crate) fn is_given_up(&self) -> bool {
        self.phase == Phase::Abandoned
    }

    /// A turn of giving up the collection of a process that is ended; whether that is done. All
    /// that the process owns is then in its heap, where its exit finds it, and what the exit reads,
    /// who is linked to it or monitored, is whole.
    pub(crate) fn abandon(&mut self, p: &mut Process, turn: &mut Turn) -> bool {
        if self.phase < Phase::Abandoned {
            self.enter(Phase::Abandoned);
        }
        if let Some(c) = &mut self.c {
            // `at` counts through the four tables one after the other.
            let monitors = p.links.len();
            let young = monitors + p.monitors.len();
            let old = young + p.heap.mso.len();
            let end = old + p.heap.old_mso.len();
            while self.at < end {
                let at = self.at;
                if at < monitors {
                    settle_peer(&mut p.links[at].peer);
                } else if at < young {
                    match &mut p.monitors[at - monitors] {
                        crate::process::MonEntry::Out { target, .. } => settle_peer(target),
                        crate::process::MonEntry::In { watcher, .. } => settle_peer(watcher),
                    }
                } else if at < old {
                    settle_offheap(&mut p.heap.mso[at - young]);
                } else {
                    settle_offheap(&mut p.heap.old_mso[at - old]);
                }
                self.at += 1;
                if !turn.pay(OFFHEAP) {
                    return false;
                }
            }
            // These are where they were copied to.
            while let Some(obj) = c.to.mso.pop() {
                p.heap.mso.push(obj);
                // Behind them all, so that none is looked at again.
                self.at += 1;
                if !turn.pay(OFFHEAP) {
                    return false;
                }
            }
            let c = self.c.take().expect("just seen");
            let start = c.to.block.start() as usize;
            p.heap.aside.push(YoungAside { block: c.to.block, high_water: start, top: c.to.top as usize });
            p.heap.survivors.push(c.to.spill);
            p.heap.gc_from = c.from;
            self.retired = c.retired;
        }
        if let Some(adopting) = self.adopting.take() {
            p.heap.frags = adopting.into_frag();
        }
        if !self.dead.is_empty() {
            p.copy_cleanup.append(&mut self.dead);
            p.pending_work |= WORK_COPY_CLEANUP;
        }
        self.release_tables(p, turn)
    }
}

/// Gives back a table that is empty, unless it is small enough to stay.
fn release_table<T>(table: &mut Vec<T>, turn: &mut Turn) -> bool {
    const KEPT: usize = 16 * 1024;
    while table.capacity() * size_of::<T>() > KEPT {
        let returned = heap::release_vec_step(table, turn.left().saturating_mul(BYTES_PER_WORD));
        if !turn.pay_returned(&returned) {
            return false;
        }
    }
    true
}

/// Copies what was left of wide objects; whether all of it.
fn copy_wide(c: &mut Collector, turn: &mut Turn) -> bool {
    while let Some((src, dst, words)) = c.wide.last_mut() {
        let part = turn.left().min(*words);
        // SAFETY: the object was given its place in the new space whole, and what is behind its
        // header is as it was in the old one: only the header says that it has moved.
        unsafe { core::ptr::copy_nonoverlapping(*src, *dst, part) };
        (*src, *dst, *words) = (src.wrapping_add(part), dst.wrapping_add(part), *words - part);
        if *words == 0 {
            c.wide.pop();
        }
        if !turn.pay(part) {
            return false;
        }
    }
    true
}

/// Where the object of `word` is by now, in a heap whose collection was given up.
fn settled(word: u64) -> u64 {
    let term = Eterm(word);
    // SAFETY: both spaces are still there, and what has moved says where to.
    unsafe {
        if term.is_boxed() {
            let header = *term.boxed_ptr();
            if header & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_BOXED {
                return header;
            }
        } else if term.is_cons() {
            let cell = term.cons_ptr();
            if *cell == abi::TERM_THE_NON_VALUE {
                return *cell.add(1);
            }
        }
    }
    word
}

/// Makes a link's or a monitor's other end whole: an immediate, or the pid or port of another
/// node, whose parts have no parts of their own.
fn settle_peer(peer: &mut Eterm) {
    peer.0 = settled(peer.0);
    if peer.is_boxed() {
        let object = peer.boxed_ptr();
        // SAFETY: a whole object. A literal has no part that has moved, and is not written to.
        unsafe {
            heap::scan_range_with(object, object.add(1), |part| {
                let now = settled(*part);
                if now != *part {
                    *part = now;
                }
            })
        };
    }
}

fn settle_offheap(obj: &mut *mut u64) {
    *obj = Eterm(settled(Eterm::make_boxed(*obj).0)).boxed_ptr();
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::binary::{root_rc_binary, RcBinary};
    use crate::heap::OwnedTerm;
    use crate::process::{Link, MonEntry, Proc};
    use crate::scheduler::{self, spawn_and_wait, SpawnOpts};
    use crate::scope::testing::{body, outcome, owner, started, MB};
    use std::sync::atomic::{AtomicBool, AtomicUsize};
    use std::sync::mpsc::channel;

    /// A binary off the heap, and its counter.
    fn binary(byte: u8) -> (OwnedTerm, usize) {
        let held = OwnedTerm::build(|f| heap::make_binary(f, &[byte; 100]));
        let rc = root_rc_binary(held.term).expect("off the heap");
        (held, rc as usize)
    }

    fn held(rc: usize) -> usize {
        // SAFETY: the caller holds it.
        unsafe { RcBinary::refcount(rc as *const RcBinary) }
    }

    fn show(term: Eterm) -> String {
        String::from_utf8_lossy(&crate::bif::display_bytes(term)).into_owned()
    }

    /// Everything the collector takes for a root.
    fn everything(p: &mut Process) -> Vec<String> {
        let mut all: Vec<_> = p.roots.iter().map(|term| show(*term)).collect();
        all.extend(p.mbox.terms().map(show));
        all.extend(p.dict.sorted_entries().into_iter().flat_map(|(key, value)| [show(key), show(value)]));
        all.extend(watched(p));
        all
    }

    /// What the end of a process reads after its collection is given up.
    fn watched(p: &Process) -> Vec<String> {
        let monitors = p.monitors.iter().map(|monitor| match *monitor {
            MonEntry::Out { target, .. } => show(target),
            MonEntry::In { watcher, .. } => show(watcher),
        });
        p.links.iter().map(|link| show(link.peer)).chain(monitors).collect()
    }

    /// Fills `p` with some of all there is: in three generations, in blocks set aside, in messages
    /// and in a retired literal, with `bytes` in each of them.
    fn fill(p: &mut Process, name: i64, bytes: Eterm, literal: Eterm, wide: usize) {
        let node = crate::atom!("nonode@nohost");
        let part = |p: &mut Process, number: i64| {
            let copy = heap::copy_term(bytes, p);
            let whole = heap::make_int(p, i64::MAX - number);
            let real = heap::make_float(p, number as f64);
            let sub = heap::make_list(p, &[copy, whole, real]);
            let last = heap::make_tuple(p, &[Eterm::small(number), sub, copy]);
            heap::make_list(p, &[last, sub, Eterm::NIL])
        };
        for number in 0..3 {
            let term = part(p, number);
            p.roots.push(term);
            collect(p, 0, false);
        }
        assert!(p.heap.old.is_some() && !p.heap.old_mso.is_empty());
        for (number, scope) in (3..).zip(["dictionary", "link", "monitor"]) {
            let (key, value) = (part(p, number), part(p, number + 10));
            let far = crate::term::make_ext_pid(p, node, number as u32, 1, 2);
            match scope {
                "dictionary" => drop(p.dict.put(key, value)),
                "link" => p.links.push(Link { peer: far, priority: false }),
                _ => p.monitors.push(MonEntry::Out { ref_id: 7, target: far, registered_name: None, tag: key, priority: false }),
            }
        }
        for number in 20..23 {
            let message = OwnedTerm::build(|f| {
                let refs: Vec<_> = (0..number * 4).map(|_| heap::copy_term(bytes, f)).collect();
                heap::make_list(f, &refs)
            });
            p.mbox.push(message, number == 21);
        }
        let garbage = part(p, 30);
        assert!(garbage.is_cons());
        // As one that runs compiled code has it, without a copy.
        p.shared().literal_generation.store(p.scope.terms.generation(), Ordering::SeqCst);
        p.literal_borrower = true;
        let key = Eterm::small(name);
        assert!(pterm::put_term(None, key, literal, false));
        let value = pterm::get_for_process(p, key).expect("just put");
        p.roots.extend([value, value]);
        assert!(pterm::erase_term(None, key));
        for number in 40..42 {
            make_room(p, p.heap_free() + 1);
            let term = part(p, number);
            p.roots.push(term);
        }
        assert_eq!(p.heap.aside.len(), 2);
        if wide != 0 {
            let term = part(p, 50);
            let term = heap::make_tuple(p, &vec![term; wide]);
            p.roots.push(term);
        }
        p.ctx.set_saved_pc(0);
    }

    /// Collects a process in turns of `words` words and gives up after `stop` of them, if it is
    /// not done before; how many it took if it was.
    fn run(name: i64, words: usize, stop: usize, wide: usize) -> Option<usize> {
        let (bytes, counter) = binary(1);
        let (literal, literal_counter) = binary(2);
        let (bytes_term, literal_term) = (bytes.term.0, literal.term.0);
        let (tell, told) = channel();
        let (tell_held, held_before) = channel();
        let body = move |h: &mut Proc| {
            let p = h.process();
            let shared = OwnedTerm::build(|f| {
                let copy = heap::copy_term(Eterm(literal_term), f);
                let inner = heap::make_list(f, &[copy, Eterm::NIL]);
                heap::make_tuple(f, &[inner, copy, inner])
            });
            fill(p, name, Eterm(bytes_term), shared.term, wide);
            drop(shared);
            tell_held.send(held(literal_counter)).unwrap();
            let before = everything(p);
            let ends = watched(p);
            begin(p, stop.is_multiple_of(2));
            shrink_after(p);
            let mut gc = p.gc.take().expect("just begun");
            let mut turns = 0;
            let mut done = false;
            while !done && turns < stop {
                let mut turn = Turn::of_words(words);
                done = gc.step(p, &mut turn);
                turns += 1;
            }
            if done {
                assert!(p.heap.aside.is_empty() && p.heap.frags.is_empty(), "all is in the new spaces");
                assert!(p.heap.young.words() <= next_heap_size((2 * p.heap.last_live).max(16 * 1024)), "no more than an idle one needs");
                assert_eq!(everything(p), before);
                // Nothing is left that a next one could stumble over.
                collect(p, 0, true);
                assert_eq!(everything(p), before);
            } else {
                while !gc.abandon(p, &mut Turn::of_words(words)) {}
                assert_eq!(watched(p), ends, "after {turns}");
                // Their terms may be in two pieces.
                p.roots.clear();
            }
            drop(gc);
            tell.send(done.then_some(turns)).unwrap();
            // Nobody is at the other ends.
            p.links.clear();
            p.monitors.retain(|_| false);
        };
        assert_eq!(spawn_and_wait(body, SpawnOpts::default()).term, Eterm::NORMAL);
        assert_eq!(held(counter), 1, "stopped at {stop}: each reference is given back once");
        let left = held(literal_counter);
        assert!(left <= held_before.recv().unwrap(), "stopped at {stop}: {left}, the literal itself may still be there");
        told.recv().unwrap()
    }

    /// Gives a collection up after every `step`th turn there is of it. (How many there are varies: each
    /// looks through the literals that other tests have retired by then.)
    fn given_up(name: i64, words: usize, wide: usize, step: usize, least: usize) {
        let done = (0..).step_by(step).find_map(|stop| run(name, words, stop, wide)).expect("it comes to an end");
        assert!(done > least, "{done}");
    }

    #[test]
    fn a_collection_can_be_given_up_or_go_on_after_every_word() {
        given_up(-1, 1, 0, 1, 500);
    }

    #[test]
    fn a_wide_object_is_copied_in_parts() {
        let (words, wide) = (50, WIDE + 100);
        // It is copied and looked through.
        given_up(-2, words, wide, 11, 2 * wide / words);
    }

    #[test]
    fn a_sort_in_turns_sorts() {
        for count in [0, 1, Sort::RUN, Sort::RUN + 1, 5 * Sort::RUN - 7, 8 * Sort::RUN] {
            let mut ranges: Vec<_> = (0..count).map(|i| (i * 7919 % 10_007, i, i % 3 == 0)).collect();
            let mut want = ranges.clone();
            want.sort_by_key(|range| range.0);
            let mut sort = Sort::default();
            // For a second pass of the same collection, too.
            for _ in 0..2 {
                while !sort.step(&mut ranges, &mut Turn::of_words(3)) {}
                assert_eq!(ranges, want, "{count}");
            }
        }
    }

    /// Of a list that takes many turns to collect. (No more: the tests share their schedulers, and it
    /// is made and handed over in one turn.)
    const MANY: usize = 1 << 18;

    fn numbers(h: &mut Proc) -> Eterm {
        h.list(&vec![Eterm::small(7); MANY])
    }

    extern "C" fn first_argument(ctx: *mut crate::process::ProcessCtx) -> u64 {
        // SAFETY: the process runs.
        let p = unsafe { crate::process::from_ctx(ctx) };
        assert_eq!(p.x(0).proper_list_len(), Some(MANY));
        p.x(0).0
    }

    #[test]
    fn the_neighbours_of_a_large_collection_have_their_turns() {
        owner(|h| {
            let entry = body(|h| {
                let turns = Arc::new(AtomicUsize::new(0));
                let list = numbers(h);
                h.push_root(list);
                let counted = turns.clone();
                h.spawn(move |h| loop {
                    counted.fetch_add(1, Ordering::Relaxed);
                    h.yield_now();
                });
                h.yield_now();
                let (before, reds) = (turns.load(Ordering::Relaxed), h.process().reductions);
                h.gc(true);
                let (turns, reds) = (turns.load(Ordering::Relaxed) - before, h.process().reductions - reds);
                let least = 2 * MANY / WORDS_PER_RED;
                assert!(reds as usize >= least, "{reds} reductions for {least}");
                // A turn of an island is a thousand reductions.
                assert!(turns >= least / 1000, "{turns} turns of the neighbour in {reds} reductions");
                assert_eq!(h.root(0).proper_list_len(), Some(MANY));
            });
            let (s, scope) = started(h, 512 * MB, entry, Eterm::NIL);
            assert_eq!(outcome(h, &s, &scope), "{returned,normal}");
            assert_eq!(scope.account().used(), 0);
        });
    }

    static OUTRUN: AtomicUsize = AtomicUsize::new(0);

    /// Only of a process that was collected before the signal to end it came.
    extern "C" fn outrun(ctx: *mut crate::process::ProcessCtx) -> u64 {
        OUTRUN.fetch_add(1, Ordering::Relaxed);
        loop {
            // SAFETY: the process runs, and no reference to it is held across the switch.
            unsafe {
                crate::process::from_ctx(ctx).yield_reason = crate::process::Y_YIELD;
                crate::asm_ctx::beamrt_ctx_switch_out(ctx);
            }
        }
    }

    /// Who sent it signals before that one sees them done first.
    #[test]
    fn a_process_is_killed_in_its_collection() {
        const TIMES: usize = 5;
        owner(|h| {
            let list = numbers(h);
            for _ in 0..TIMES {
                let entry = outrun as *const () as usize;
                let child = scheduler::spawn_compiled_remote(entry, &[list], SpawnOpts::default(), Eterm::NIL, request).expect("a stack");
                let reference = h.monitor(child);
                h.send(child, Eterm::OK);
                h.link(child);
                h.unlink(child);
                h.exit_signal(child, Eterm::KILL);
                let down = h.receive_any(None).expect("no limit");
                let elems = down.tuple_elems();
                assert_eq!((elems[0], elems[3], elems[4]), (crate::atom!("DOWN"), child, Eterm::KILLED));
                assert_eq!(elems[1].word(0), reference.word(0));
            }
        });
        assert!(OUTRUN.load(Ordering::Relaxed) < TIMES, "none was killed in its collection");
    }

    /// The process is compiled, so it can be ended at any time, and is collected before it runs.
    #[test]
    fn a_scope_that_ends_takes_a_collecting_process_with_it() {
        // Of a scope whose process was seen to collect: the test may have looked away meanwhile.
        fn seen(h: &mut Proc, goes_on: bool) -> bool {
            let through = Arc::new(AtomicBool::new(false));
            let tell = through.clone();
            let entry = body(move |h| {
                let list = numbers(h);
                let entry = first_argument as *const () as usize;
                let child = scheduler::spawn_compiled_remote(entry, &[list], SpawnOpts::default(), Eterm::NIL, request);
                h.monitor(child.expect("a stack"));
                h.receive_any(None);
                tell.store(true, Ordering::SeqCst);
            });
            let (s, scope) = started(h, 512 * MB, entry, Eterm::NIL);
            let collecting = || {
                let shards = scope.shards().iter();
                shards.flat_map(|shard| shard.read().unwrap().values().cloned().collect::<Vec<_>>())
                    .any(|pr| pr.sh.state.load(Ordering::SeqCst) == crate::process::ST_COLLECTING)
            };
            let seen = loop {
                if collecting() {
                    break true;
                }
                if through.load(Ordering::SeqCst) {
                    break false;
                }
                h.yield_now();
            };
            if seen && !goes_on {
                scope.island().stop();
            }
            let reason = outcome(h, &s, &scope);
            assert!(reason.starts_with(if goes_on || !seen { "{returned," } else { "{stopped," }), "{reason}");
            assert_eq!(scope.account().used(), 0);
            seen
        }
        for goes_on in [true, false] {
            owner(move |h| while !seen(h, goes_on) {});
        }
    }
}
