//! A large insertion is visible at publication. All that remains, including
//! discovering the answer of insert_new, is determined by the frozen table.
//!
//! Lock order: registry, then all shard write locks in increasing order (or
//! the tree write lock). Never go back to the registry from a shard. Helpers
//! drop every data lock before trying the work mutex. They take at most one
//! shard at a time under that mutex. Only a Live publisher installs work,
//! so the preceding helper has finished with the data locks by then.
//! The caller's ticket keeps the answer even across deletion and name reuse.

use super::*;
use std::collections::{LinkedList, VecDeque};

pub(super) const LIVE: u8 = 0;
pub(super) const BUSY: u8 = 1;
pub(super) const DELETED: u8 = 2;
// Match the drain and scan slice. At least one credit per row, including
// rejects, and one per cell filled, moved or probed during a rebuild.
pub(crate) const SLICE: usize = 512;
const BLOCK: usize = 128;

// A BIF spends reductions, a dying process spends exit work units.
pub(crate) const BYTES_PER_RED: usize = 1024;

pub(super) fn release<T>(vec: &mut Vec<T>, budget: &mut usize, bytes_per_credit: usize) -> bool {
    while vec.capacity() != 0 {
        if *budget == 0 {
            return false;
        }
        let returned = rt_heap::release_vec_step(vec, *budget * bytes_per_credit);
        *budget = budget.saturating_sub(returned.bytes.div_ceil(bytes_per_credit).max(1));
        if returned.done {
            return true;
        }
    }
    true
}

// An empty deque owns a contiguous allocation. Neither conversion moves elements.
pub(super) fn release_queue<T>(
    queue: &mut VecDeque<T>, budget: &mut usize, bytes_per_credit: usize,
) -> bool {
    debug_assert!(queue.is_empty());
    let mut vec = Vec::from(core::mem::take(queue));
    let done = release(&mut vec, budget, bytes_per_credit);
    *queue = vec.into();
    done
}

// One owner can be partway through returning at most one fragment. Keep
// this off the stack of ordinary ETS calls, including the common case of
// removing a single small row. No borrowed row survives the hand-off.
#[derive(Default)]
pub(super) struct Cleanup(Option<Box<rt_heap::FragmentCleanup>>);

impl Cleanup {
    pub(super) fn row(&mut self, row: OwnedTerm) {
        let Some(row) = row.retire() else { return };
        let Ok((fragment, _)) = row.into_frag() else {
            unreachable!("ETS owns fragments, never NIF arenas")
        };
        self.fragment(fragment);
    }

    fn fragment(&mut self, fragment: rt_heap::HeapFrag) {
        debug_assert!(self.0.is_none());
        if !fragment.small_drop() {
            self.0 = Some(Box::new(rt_heap::FragmentCleanup::new(fragment)));
        }
    }

    // A reference or a chunk may have been returned even when bytes is
    // zero. In particular, never traverse a whole MSO list for one credit.
    pub(super) fn finish(&mut self, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if let Some(cleanup) = &mut self.0 {
            if !cleanup.run(budget, bytes_per_credit) {
                return false;
            }
            self.0 = None;
        }
        true
    }

    pub(super) fn rows(
        &mut self, budget: &mut usize, bytes_per_credit: usize, mut next: impl FnMut() -> Option<OwnedTerm>,
    ) -> bool {
        while self.finish(budget, bytes_per_credit) && *budget != 0 {
            let Some(row) = next() else { return true };
            *budget -= 1;
            self.row(row);
        }
        false
    }
}

// A growing Vec may move every earlier element in a single turn.
struct Blocks<T>(LinkedList<VecDeque<T>>);
type Rows = Blocks<OwnedTerm>;

impl<T> Default for Blocks<T> {
    fn default() -> Self {
        Self(LinkedList::new())
    }
}

impl<T> Blocks<T> {
    fn push(&mut self, row: T) {
        if self.0.back().is_none_or(|b| b.len() == BLOCK) {
            self.0.push_back(VecDeque::with_capacity(BLOCK));
        }
        self.0.back_mut().unwrap().push_back(row);
    }

    fn first(&self) -> Option<&T> {
        self.0.front()?.front()
    }

    // The last row can be taken under a shard lock. Release the
    // empty block on the next iteration, outside that lock.
    fn retire(&mut self) {
        if self.0.front().is_some_and(VecDeque::is_empty) {
            self.0.pop_front();
        }
    }

    fn take_front(&mut self) -> Option<T> {
        self.0.front_mut()?.pop_front()
    }

    fn pop(&mut self) -> Option<T> {
        self.retire();
        self.take_front()
    }

    fn drain(&mut self, budget: &mut usize) -> bool {
        while *budget > 0 && self.pop().is_some() {
            *budget -= 1;
        }
        self.retire();
        self.0.is_empty()
    }
}

// The process owns the input until publication. A published update or
// read instead borrows the data frozen by that very work item. In both
// cases drop the cursor before giving up ownership of the source.
#[derive(Default)]
pub(super) struct Copying(Option<Box<rt_heap::copy::TermCopy>>);

impl Copying {
    // One ordinary reduction pays for sixteen visits or copied words,
    // the same unit as a scheduler copy. Always finish or exhaust the
    // budget before accepting another source.
    pub(super) fn step(&mut self, source: Eterm, mutable_tuple: bool, budget: &mut usize) -> Result<Option<rt_heap::OwnedTerm>, EtsError> {
        if *budget == 0 {
            return Ok(None);
        }
        if source.is_immed() {
            *budget -= 1;
            return Ok(Some(rt_heap::OwnedTerm::immediate(source)));
        }
        let cursor = self.0.get_or_insert_with(|| {
            // SAFETY: process arguments are rooted and GC is suppressed
            // while the BIF is trapped. A work item keeps table storage
            // fixed and owns every other fragment used as a source.
            Box::new(unsafe { rt_heap::copy::TermCopy::new(source, mutable_tuple) })
        });
        let initial = *budget * 16;
        let mut left = initial;
        let result = cursor.step(&mut left);
        *budget -= (initial - left).div_ceil(16).max(1);
        match result {
            rt_heap::copy::CopyStep::Ready => Ok(Some(self.0.take().unwrap().finish())),
            rt_heap::copy::CopyStep::Pending => Ok(None),
            rt_heap::copy::CopyStep::Refused => Err(EtsError::SystemLimit),
        }
    }

    pub(super) fn abort(&mut self, budget: &mut usize, unit: usize) -> bool {
        if let Some(cursor) = &mut self.0 {
            if !cursor.abort_step(budget, unit) {
                return false;
            }
            self.0 = None;
        }
        true
    }
}

pub(crate) struct Batch {
    copying: Copying,
    args: [Option<Eterm>; 2],
    tail: Eterm,
    minimum: usize,
    rows: Rows,
    error: Option<EtsError>,
    ticket: Option<Ticket>,
    update: Option<Box<Update>>,
    group: Option<Box<Group>>,
    cleanup: Cleanup,
}

struct Ticket {
    table: Arc<Table>,
    answer: Arc<Completion>,
}

#[derive(Default)]
struct Completion {
    done: OnceLock<Result<bool, EtsError>>,
    reply: Mutex<Option<Box<Reply>>>,
}

impl Batch {
    pub(crate) fn new(tail: Eterm) -> Self {
        Self { copying: Copying::default(), args: [None; 2], tail, minimum: usize::MAX, rows: Rows::default(), error: None, ticket: None, update: None, group: None, cleanup: Cleanup::default() }
    }

    pub(crate) fn group(tid: u64, arg: Eterm, op: GroupOp) -> Self {
        let group = Group { tid, arg: None, op, reply: Reply::default(), frozen: None, walk: None, selected: None,
            search: search::Search::default(), find: hashed::Find::default(), live: hashed::LiveRead::default(), finished: false, dead: None, matching: Matching::default(), reading: Reading::Try };
        Self { group: Some(Box::new(group)), args: [Some(arg), None], ..Self::new(Eterm::NIL) }
    }

    pub(crate) fn removed(&self) -> Option<TableDrain> {
        let answer = &self.ticket.as_ref().unwrap().answer;
        let mut reply = answer.reply.lock().unwrap_or_else(|e| e.into_inner());
        reply.as_mut().unwrap().removed.take().map(|drain| *drain)
    }

    pub(crate) fn deliver(&mut self, p: &mut crate::process::Process, budget: &mut usize) -> Option<Option<Eterm>> {
        if self.ticket.is_none() {
            let reply = &mut self.group.as_mut().unwrap().reply;
            return reply.consume(budget, |fragment| p.attach_frag(fragment)).then_some(reply.result);
        }
        let answer = &self.ticket.as_ref().unwrap().answer;
        let mut reply = answer.reply.lock().unwrap_or_else(|e| e.into_inner());
        let reply = reply.as_mut().unwrap();
        reply.consume(budget, |fragment| p.attach_frag(fragment)).then_some(reply.result)
    }

    pub(crate) fn counters(tail: Eterm, key: Eterm, default: Option<Eterm>) -> Self {
        let single = !tail.is_cons() && !tail.is_nil();
        let mut update = Update::new(UpdateKind::Counter { single });
        let mut batch = Self::new(if single { Eterm::NIL } else { tail });
        if single {
            if let Some(incr) = heap::int_value(tail.0) {
                update.ops.push(Change::Increment(incr));
            } else {
                batch.error = (!update.push(tail)).then_some(EtsError::Badarg);
            }
        }
        batch.args = [Some(key), default];
        batch.update = Some(Box::new(update));
        batch
    }

    pub(crate) fn elements(key: Eterm, default: Option<Eterm>, changes: Eterm) -> Self {
        let update = Update::new(UpdateKind::Fields { valid: true });
        Self { update: Some(Box::new(update)), args: [Some(key), default], ..Self::new(changes) }
    }

    fn prepare(&mut self, budget: &mut usize) -> Result<bool, EtsError> {
        for (i, slot) in self.args.iter_mut().enumerate() {
            let Some(arg) = *slot else { continue };
            // The two fixed arguments are part of admission. Immediate
            // words need neither a copy cursor nor their own turn.
            let item = if arg.is_immed() {
                rt_heap::OwnedTerm::immediate(arg)
            } else {
                let Some(item) = self.copying.step(arg, false, budget)? else { return Ok(false) };
                item
            };
            *slot = None;
            let owned = OwnedTerm::from_fragment(item.frag, item.term);
            if let Some(group) = &mut self.group {
                group.arg = Some(owned);
            } else {
                let update = self.update.as_mut().unwrap();
                if i == 0 {
                    update.key = Some(owned);
                } else {
                    update.default = Some(owned);
                }
            }
        }
        while *budget > 0 && !self.tail.is_nil() {
            if let Some(update) = &mut self.update {
                if matches!(update.kind, UpdateKind::Fields { .. }) {
                    update.collect_fields(&mut self.tail, &mut self.copying, budget)?;
                    continue;
                }
                if !self.tail.is_cons() || !update.push(self.tail.head()) {
                    return Err(EtsError::Badarg);
                }
                self.tail = self.tail.tail();
                *budget -= 1;
                continue;
            }
            let row = if self.tail.is_cons() {
                self.tail.head()
            } else if self.rows.first().is_none() && self.tail.is_tuple() {
                // One tuple whose insertion would grow a large shard.
                self.tail
            } else {
                return Err(EtsError::Badarg);
            };
            if !row.is_tuple() {
                return Err(EtsError::Badarg);
            }
            self.minimum = self.minimum.min(row.tuple_elems().len());
            let owned = if immediate_row(row.0) {
                *budget -= 1;
                OwnedTerm::copy_row(row.0)
            } else {
                let Some(item) = self.copying.step(row, true, budget)? else { return Ok(false) };
                OwnedTerm::from_fragment(item.frag, item.term)
            };
            self.rows.push(owned);
            self.tail = if self.tail.is_cons() { self.tail.tail() } else { Eterm::NIL };
            if crate::scope::current().is_ending() {
                return Ok(false);
            }
        }
        Ok(*budget != 0 && !crate::scope::current().is_ending())
    }

    pub(crate) fn updated(&self) -> bool {
        let answer = &self.ticket.as_ref().unwrap().answer;
        let reply = answer.reply.lock().unwrap_or_else(|e| e.into_inner());
        reply.as_ref().unwrap().result == Some(Eterm::TRUE)
    }

    fn finish(&mut self, budget: &mut usize, bytes_per_credit: usize) -> Option<Result<bool, EtsError>> {
        let ticket = self.ticket.as_ref()?;
        if ticket.answer.done.get().is_none() {
            ticket.table.help_with(budget, bytes_per_credit);
        }
        ticket.answer.done.get().copied()
    }

    // Only the initiating process has a ticket. A helper can die after
    // any slice: the table itself owns the updated cursor and all rows.
    pub(crate) fn exit(&mut self, budget: &mut usize) -> bool {
        if self.ticket.is_some() {
            let unit = crate::scheduler::EXIT_BYTES_PER_WORK;
            if !crate::scope::current().is_ending() && self.finish(budget, unit).is_none() {
                return false;
            }
            if !self.cleanup.finish(budget, unit) {
                return false;
            }
            let answer = &self.ticket.as_ref().unwrap().answer;
            let mut reply = answer.reply.lock().unwrap_or_else(|e| e.into_inner());
            reply.as_mut().is_none_or(|r| r.discard(&mut self.cleanup, budget, unit))
        } else {
            self.discard(budget, crate::scheduler::EXIT_BYTES_PER_WORK)
        }
    }

    fn discard(&mut self, budget: &mut usize, bytes_per_credit: usize) -> bool {
        self.copying.abort(budget, bytes_per_credit)
            && self.cleanup.rows(budget, bytes_per_credit, || self.rows.pop())
            && self.group.as_mut().is_none_or(|g| g.discard(&mut self.cleanup, budget, bytes_per_credit))
            && self.update.as_mut().is_none_or(|c| c.discard(&mut self.cleanup, budget, bytes_per_credit))
    }

    pub(crate) fn step(
        &mut self, id: Term, caller: Term, only_new: bool, budget: &mut usize,
    ) -> Result<Option<bool>, EtsError> {
        if self.ticket.is_some() {
            return self.finish(budget, BYTES_PER_RED).transpose();
        }
        if self.error.is_none() {
            match self.prepare(budget) {
                Ok(false) => return Ok(None),
                Err(error) => self.error = Some(error),
                Ok(true) => match self.start(id, caller, only_new, budget) {
                    Ok(Some(done)) => return Ok(done.then_some(true)),
                    Ok(None) => return self.finish(budget, BYTES_PER_RED).transpose(),
                    // A group chosen before name reuse must be selected
                    // again by the BIF after the private copy is gone.
                    Err(EtsError::Busy) if self.group.is_none() => return Ok(None),
                    Err(EtsError::Busy) => self.error = Some(EtsError::Busy),
                    Err(EtsError::SystemLimit) => self.error = Some(EtsError::SystemLimit),
                    Err(_) => self.error = Some(EtsError::Badarg),
                },
            }
        }
        if self.discard(budget, BYTES_PER_RED) {
            Err(self.error.unwrap())
        } else {
            Ok(None)
        }
    }

    fn start(&mut self, id: Term, caller: Term, only_new: bool, budget: &mut usize) -> Result<Option<bool>, EtsError> {
        if let Some(group) = &mut self.group {
            if let Some(done) = group.read_live(id, caller, &mut self.cleanup, budget)? {
                return Ok(Some(done));
            }
        }
        self.publish(id, caller, only_new, budget)?;
        Ok(None)
    }

    fn publish(&mut self, id: Term, caller: Term, only_new: bool, budget: &mut usize) -> Result<(), EtsError> {
        let scope = crate::scope::current();
        let registry = scope.tables.read().unwrap_or_else(|e| e.into_inner());
        let table = registry.resolve(id)?;
        let install = |count, words| {
            if table.state.load(AO::Acquire) != LIVE {
                return Err(EtsError::Busy);
            }
            if self.group.as_ref().is_some_and(|g| table.tid != g.tid) {
                return Err(EtsError::Busy);
            }
            table.check(caller, self.group.as_ref().is_none_or(|g| matches!(g.op, GroupOp::Delete | GroupOp::Remove)))?;
            if self.minimum < table.opts.keypos || self.update.as_ref().is_some_and(|update|
                !matches!(table.opts.ty, TableType::Set | TableType::OrderedSet)
                    || update.default.as_ref().is_some_and(|d| !is_object(d.term(), table.opts.keypos))
            ) {
                return Err(EtsError::Badarg);
            }
            let answer = Arc::new(Completion::default());
            let single = self.rows.0.len() == 1 && self.rows.0.front().unwrap().len() == 1;
            self.ticket = Some(Ticket { table: table.clone(), answer: answer.clone() });
            *table.pending.lock().unwrap_or_else(|e| e.into_inner()) = Some(Box::new(Work {
                answer,
                rows: core::mem::take(&mut self.rows),
                update: self.update.take(),
                group: self.group.take(),
                cleanup: Cleanup::default(),
                checking: only_new.then(Checking::default),
                search: search::Search::default(), find: hashed::Find::default(),
                result: Ok(true),
                rebuild: None,
                moving: None,
                bag: (table.opts.ty == TableType::Bag).then(|| Bag { single, ..Bag::default() }),
            }));
            table.previous_size.store(count, AO::Relaxed);
            table.previous_words.store(words, AO::Relaxed);
            table.state.store(BUSY, AO::Release);
            Ok(())
        };
        let result = table.exclusive(install);
        if result == Err(EtsError::Busy) {
            let table = Arc::clone(table);
            drop(registry);
            table.help(budget);
            return Err(EtsError::Busy);
        }
        result
    }
}

impl Table {
    fn exclusive<R>(&self, f: impl FnOnce(usize, usize) -> R) -> R {
        match &self.store {
            Store::Hashed { shards, .. } => {
                let all: Vec<_> = shards.iter()
                    .map(|s| s.write().unwrap_or_else(|e| e.into_inner()))
                    .collect();
                f(self.size.get(), all.iter().map(|g| g.words).sum())
            }
            Store::Ordered(tree) => {
                let guard = tree.write().unwrap_or_else(|e| e.into_inner());
                f(guard.len(), guard.words)
            }
        }
    }

    #[inline]
    pub(super) fn live<G>(&self, guard: G) -> Result<G, EtsError> {
        let state = self.state.load(AO::Acquire);
        if state == LIVE {
            Ok(guard)
        } else {
            drop(guard);
            Err(match state {
                BUSY => EtsError::Busy,
                _ => EtsError::NoTable,
            })
        }
    }

    pub(crate) fn help(&self, budget: &mut usize) {
        self.help_with(budget, BYTES_PER_RED);
    }

    pub(crate) fn help_with(&self, budget: &mut usize, bytes_per_credit: usize) {
        // No charge for losing a race to another helper. The BIF
        // still yields, regardless of how much of its slice is left.
        let Ok(mut pending) = self.pending.try_lock() else { return };
        // Check after acquiring the work mutex. The preceding helper may
        // have hit the scope limit between indexing a bag value and
        // reserving space for it. Only TableDrain may use that work now.
        if crate::scope::current().is_ending() {
            return;
        }
        self.advance(&mut pending, budget, bytes_per_credit);
    }

    // Rust callers outside a scheduler can block on the work mutex
    // instead of retrying a failed try_lock in a tight loop.
    pub(super) fn finish_synchronously(&self) {
        let mut pending = self.pending.lock().unwrap_or_else(|e| e.into_inner());
        while pending.is_some() && !crate::scope::current().is_ending() {
            let mut budget = SLICE;
            self.advance(&mut pending, &mut budget, BYTES_PER_RED);
        }
    }

    fn advance(
        &self, pending: &mut Option<Box<Work>>, budget: &mut usize, bytes_per_credit: usize,
    ) {
        if let Some(work) = pending {
            let slice = (*budget).min(SLICE);
            let mut left = slice;
            let complete = work.step(self, &mut left, bytes_per_credit);
            *budget -= slice - left;
            if complete {
                let _ = work.answer.done.set(work.result);
                *pending = None;
                // Scope teardown can already have removed the table.
                let _ = self.state.compare_exchange(BUSY, LIVE, AO::Release, AO::Relaxed);
            }
        }
    }

    pub(crate) fn read_size(&self) -> Result<usize, EtsError> {
        match &self.store {
            Store::Hashed { shards, .. } => {
                let _guard = self.live(shards[0].read().unwrap_or_else(|e| e.into_inner()))?;
                Ok(self.size.get())
            }
            Store::Ordered(tree) => {
                let guard = self.live(tree.read().unwrap_or_else(|e| e.into_inner()))?;
                Ok(guard.len())
            }
        }
    }
}

#[derive(Default)]
struct Checking {
    done: Rows,
    offset: usize,
}

pub(super) struct Work {
    answer: Arc<Completion>,
    rows: Rows,
    checking: Option<Checking>,
    search: search::Search,
    find: hashed::Find,
    update: Option<Box<Update>>,
    result: Result<bool, EtsError>,
    rebuild: Option<(usize, hashed::Rebuild)>,
    moving: Option<VecDeque<OwnedTerm>>,
    bag: Option<Bag>,
    group: Option<Box<Group>>,
    cleanup: Cleanup,
}

impl Work {
    pub(super) fn discard(&mut self, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if !self.cleanup.finish(budget, bytes_per_credit)
            || !drain_moving(&mut self.moving, &mut self.cleanup, budget, bytes_per_credit)
            || self.group.as_mut().is_some_and(|g| !g.discard(&mut self.cleanup, budget, bytes_per_credit))
        {
            return false;
        }
        self.cleanup.rows(budget, bytes_per_credit, || self.rows.pop())
            && self.update.as_mut().is_none_or(|c| c.discard(&mut self.cleanup, budget, bytes_per_credit))
            && self.checking.as_mut().is_none_or(|check| self.cleanup.rows(budget, bytes_per_credit, || check.done.pop()))
            && self.bag.as_mut().is_none_or(|bag| bag.drain(budget))
            && self.rebuild.as_mut().is_none_or(|(_, rebuild)| rebuild.discard(&mut self.cleanup, budget, bytes_per_credit))
    }

    fn step(&mut self, table: &Table, budget: &mut usize, bytes_per_credit: usize) -> bool {
        let keypos = table.opts.keypos;
        while *budget != 0 {
            if !self.cleanup.finish(budget, bytes_per_credit) || *budget == 0 {
                return false;
            }
            if self.result != Ok(true) {
                return self.discard(budget, bytes_per_credit);
            }
            if let Some(group) = &mut self.group {
                if !group.finished {
                    match group.step(table, &mut self.cleanup, budget, bytes_per_credit) {
                        Ok(true) => group.finished = true,
                        Ok(false) => return false,
                        Err(e) => {
                            self.result = Err(e);
                            continue;
                        }
                    }
                }
                if !self.cleanup.finish(budget, bytes_per_credit) {
                    return false;
                }
                if let Some(dead) = group.dead.take() {
                    self.cleanup.row(dead);
                    continue;
                }
                let reply = Box::new(core::mem::take(&mut group.reply));
                *self.answer.reply.lock().unwrap_or_else(|e| e.into_inner()) = Some(reply);
                if let Some(arg) = self.group.take().unwrap().arg {
                    self.cleanup.row(arg);
                }
                return self.cleanup.finish(budget, bytes_per_credit);
            }
            if let Some(old) = &mut self.moving {
                if old.is_empty() {
                    if !release_queue(old, budget, bytes_per_credit) {
                        return false;
                    }
                    self.moving = None;
                    continue;
                }
            }
            if let Some((index, rebuild)) = &mut self.rebuild {
                let Store::Hashed { shards, .. } = &table.store else { unreachable!() };
                if !rebuild.release_index(budget, bytes_per_credit) {
                    return false;
                }
                let mut shard = shards[*index].write().unwrap_or_else(|e| e.into_inner());
                if !rebuild.step(&mut shard, budget, Some(&mut self.cleanup)) {
                    return false;
                }
                drop(shard);
                if !rebuild.release_slots(budget, bytes_per_credit) {
                    return false;
                }
                self.rebuild = None;
                continue;
            }
            if let Some(update) = &mut self.update {
                if update.complete {
                    if !update.discard(&mut self.cleanup, budget, bytes_per_credit) {
                        return false;
                    }
                    self.update = None;
                    continue;
                }
                match update.step(table, budget) {
                    Ok(Some((row, result))) => {
                        if let Some(row) = row {
                            // The replacement has an equivalent key. The work
                            // mutex still protects the very same tree/index.
                            self.search = core::mem::take(&mut update.search);
                            self.find = core::mem::take(&mut update.find);
                            self.rows.push(row);
                        }
                        update.reply.result = Some(result);
                        let reply = Box::new(core::mem::take(&mut update.reply));
                        *self.answer.reply.lock().unwrap_or_else(|e| e.into_inner()) = Some(reply);
                        update.complete = true;
                    }
                    Ok(None) => return false,
                    Err(e) => self.result = Err(e),
                }
                continue;
            }
            self.rows.retire();
            let offset = self.checking.as_ref().map_or(0, |check| check.offset);
            let Some(obj) = self.rows.0.front().map(|block| &block[offset]) else {
                if let Some(checked) = self.checking.take() {
                    self.rows = checked.done;
                    continue;
                }
                return self.bag.as_mut().is_none_or(|bag| bag.drain(budget));
            };
            let key = obj.tuple_elem(keypos - 1).unwrap();
            if !self.search.advance(budget) {
                return false;
            }
            match &table.store {
                Store::Ordered(tree) => {
                    *budget = budget.saturating_sub(1 + obj.heap_words() / 16);
                    let mut tree = tree.write().unwrap_or_else(|e| e.into_inner());
                    let OrderedStore { entries, words, .. } = &mut *tree;
                    let Some(at) = self.search.frozen(key, budget, || entries.entry(OrderedKey::new(key))) else {
                        return false;
                    };
                    if self.checking.is_some() {
                        let exists = matches!(at, Entry::Occupied(_));
                        drop(tree);
                        self.checked(exists);
                        continue;
                    }
                    let obj = self.rows.take_front().unwrap();
                    let old = OrderedStore::install::<false>(at, obj, key, words).unwrap();
                    drop(tree);
                    if let Some(old) = old {
                        self.cleanup.row(old);
                    }
                }
                Store::Hashed { shards, bag, .. } => {
                    let Some(found) = self.find.step(shards, key, budget) else { return false };
                    let index = found.shard;
                    if let Some(bag) = &mut self.bag {
                        if !bag.matching.advance(budget) {
                            return false;
                        }
                    }
                    *budget = budget.saturating_sub(1 + obj.heap_words() / 16);
                    let mut shard = shards[index].write().unwrap_or_else(|e| e.into_inner());
                    if self.checking.is_some() {
                        let exists = found.rows(&shard).is_some();
                        self.find = hashed::Find::default();
                        drop(shard);
                        self.checked(exists);
                        continue;
                    }
                    if shard.needs_space(1) && found.at.is_err() {
                        self.find.rebuilt();
                        let Some(rebuild) = shard.start_rebuild() else { return false };
                        self.rebuild = Some((index, rebuild));
                        continue;
                    }
                    if self.moving.is_none() {
                        if let Some(seen) = &mut self.bag {
                            match seen.unique(&shard, found, key, keypos, obj.term(), budget) {
                                None => return false,
                                Some(false) => {
                                    self.find = hashed::Find::default();
                                    drop(shard);
                                    self.cleanup.row(self.rows.take_front().unwrap());
                                    continue;
                                }
                                Some(true) => {}
                            }
                        }
                    }
                    if *bag && !grow_values(&mut self.moving, &mut shard, found.at, budget) {
                        return false;
                    }
                    let word = obj.term();
                    self.find = hashed::Find::default();
                    let (added, old) = shard.put_prepared(found, word, || self.rows.take_front().unwrap(), *bag);
                    drop(shard);
                    if let Some(old) = old {
                        self.cleanup.row(old);
                    }
                    // A bag append can be refused only when the entire
                    // scope is ending. Never compare a discarded object.
                    if *bag && !added {
                        return false;
                    }
                    if added {
                        table.size.add(1);
                    }
                }
            }
        }
        false
    }

    fn checked(&mut self, exists: bool) {
        if exists {
            self.result = Ok(false);
            return;
        }
        // Move one linked-list node, preserving its buffer, only when
        // the last row in it has passed. No second set of allocations.
        let check = self.checking.as_mut().unwrap();
        check.offset += 1;
        if check.offset == self.rows.0.front().unwrap().len() {
            let rest = self.rows.0.split_off(1);
            check.done.0.append(&mut self.rows.0);
            self.rows.0 = rest;
            check.offset = 0;
        }
    }
}

// Do not let Vec::push move a whole bag on a single turn. Keep the
// first value in the slot so that the next turn can find it by key.
// During the move the old values still belong to the table's work.
fn grow_values(
    moving: &mut Option<VecDeque<OwnedTerm>>, shard: &mut HashShard,
    at: hashed::Location, budget: &mut usize,
) -> bool {
    let Some(mut values) = shard.edit_slot(at) else { return true };
    let Objs::Many(items, _) = &mut *values else { return true };
    if moving.is_none() {
        if items.len() < SLICE || items.len() < items.capacity() {
            return true;
        }
        let size = 2 * items.len();
        if !crate::scope::has_room(size * size_of::<OwnedTerm>()) {
            return false;
        }
        *moving = Some(core::mem::replace(items, Vec::with_capacity(size)).into());
    }
    let old = moving.as_mut().unwrap();
    let n = (*budget).max(1).min(old.len());
    items.extend(old.drain(..n));
    *budget = budget.saturating_sub(n);
    old.is_empty()
}

#[derive(Clone, Copy)]
pub(crate) enum GroupOp {
    Lookup,
    Member,
    Field(usize),
    Delete,
    Remove,
    Slot(usize),
    Neighbor { after: bool, reverse: bool, lookup: bool },
}

// Only the initiating process attaches these fragments. Queue them from
// tail to head so every cross-fragment reference points at storage
// which the process already owns.
#[derive(Default)]
struct Reply {
    removed: Option<Box<TableDrain>>,
    copying: Copying,
    result: Option<Eterm>,
    fragments: LinkedList<rt_heap::HeapFrag>,
    filled: usize,
}

impl Reply {
    fn discard(&mut self, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if self.removed.as_mut().is_some_and(|drain| !drain.step(budget, bytes_per_credit)) {
            return false;
        }
        if !self.copying.abort(budget, bytes_per_credit) {
            return false;
        }
        while cleanup.finish(budget, bytes_per_credit) && *budget > 0 {
            let Some(fragment) = self.fragments.pop_front() else { return true };
            *budget -= 1;
            cleanup.fragment(fragment);
        }
        self.fragments.is_empty() && cleanup.finish(budget, bytes_per_credit)
    }

    fn consume(&mut self, budget: &mut usize, mut consume: impl FnMut(rt_heap::HeapFrag)) -> bool {
        while *budget != 0 {
            let Some(fragment) = self.fragments.pop_front() else { break };
            *budget -= 1;
            consume(fragment);
        }
        self.fragments.is_empty()
    }
}

enum Reading { Try, Selected, Done, Freeze }

struct Group {
    tid: u64,
    arg: Option<OwnedTerm>,
    op: GroupOp,
    reply: Reply,
    frozen: Option<Frozen>,
    walk: Option<Walk>,
    selected: Option<Selected>,
    search: search::Search,
    find: hashed::Find,
    live: hashed::LiveRead,
    finished: bool,
    dead: Option<OwnedTerm>,
    matching: Matching,
    reading: Reading,
}

// Only Busy readers have these cursors. Their work mutex protects the
// storage even after a table has been detached for scope teardown.
enum Walk {
    Hashed { shard: usize, slot: usize, object: usize },
    Ordered { last_key: Option<Term> },
}

// A scalar, a single row or the key to combine with an assembled list.
// No comparison or reselection is needed while the term is in flight.
enum Selected {
    Scalar(Eterm),
    Row(Eterm),
    Key(Eterm),
    Pair(Eterm, usize),
}

// The placeholder stays in the index. Neither this shard nor its slots
// can move while the table is Busy. No guard or borrowed row is saved.
struct Frozen {
    shard: usize,
    at: (usize, usize),
    rows: Vec<OwnedTerm>,
    words: usize,
    cursor: usize,
    kept: usize,
    old: Option<VecDeque<OwnedTerm>>,
}

// Both arguments stay owned by the pending work or its frozen table.
// A positive answer for delete_object survives the final entry lookup.
#[derive(Default)]
struct Matching {
    open: Option<Box<crate::term::Comparison>>,
    answer: Option<bool>,
}

impl Matching {
    fn start(&mut self, a: Term, b: Term, look: Option<&mut crate::term::Glance>) -> Option<bool> {
        if let Some(answer) = self.answer.take() {
            return Some(answer);
        }
        let equal = match look {
            Some(look) => look.equal(Eterm(a), Eterm(b), true),
            None => crate::term::equal_at_a_look(Eterm(a), Eterm(b), true),
        };
        if let Some(equal) = equal {
            return Some(equal);
        }
        self.open = Some(Box::new(crate::term::Comparison::whether_equal(Eterm(a), Eterm(b), true)));
        None
    }

    fn advance(&mut self, budget: &mut usize) -> bool {
        let Some(compare) = &mut self.open else { return true };
        let Some(order) = search::spend(budget, |walk| compare.go_on(walk)) else { return false };
        self.answer = Some(order.is_eq());
        self.open = None;
        *budget != 0
    }
}

impl Group {
    // Once the key and (for delete_object) the entire row match, remove
    // directly at that entry. No live reference escapes the guard.
    fn remove(&mut self, table: &Table, key: Term, budget: &mut usize) -> Option<Option<Objs>> {
        if !self.matching.advance(budget) {
            return None;
        }
        let check = matches!(self.op, GroupOp::Delete);
        let arg = self.arg.as_ref().unwrap().term();
        match &table.store {
            Store::Ordered(tree) => {
                let mut tree = tree.write().unwrap_or_else(|e| e.into_inner());
                *budget -= 1;
                let at = self.search.probe(key, check, budget, || tree.entries.entry(OrderedKey::new(key)))?;
                let Entry::Occupied(at) = at else { return Some(None) };
                if check && !self.matching.start(at.get().term(), arg, None)? {
                    return Some(None);
                }
                let mut row = at.remove();
                row.unbind();
                tree.words -= row_words(&row);
                Some(Some(Objs::one(row)))
            }
            Store::Hashed { shards, .. } => {
                let found = self.find.step(shards, key, budget)?;
                let mut shard = shards[found.shard].write().unwrap_or_else(|e| e.into_inner());
                *budget -= 1;
                if check {
                    let Some(rows) = found.rows(&shard) else { return Some(None) };
                    if !self.matching.start(rows.as_slice()[0].term(), arg, None)? {
                        return Some(None);
                    }
                }
                let copy = if check { &mut self.dead } else { &mut self.arg };
                let removed = shard.remove_known(found.at, key, copy);
                if let Some(rows) = &removed {
                    table.size.add(-(rows.len() as isize));
                }
                Some(removed)
            }
        }
    }

    // Private ordered reads keep the table available while comparing.
    // A change of identity invalidates the search; freeze for the next
    // attempt so that repeated deletes cannot keep a reader spinning.
    fn read_live(&mut self, id: Term, caller: Term, cleanup: &mut Cleanup, budget: &mut usize) -> Result<Option<bool>, EtsError> {
        if !matches!(self.op, GroupOp::Lookup | GroupOp::Field(_) | GroupOp::Member) {
            return Ok(None);
        }
        if matches!(self.reading, Reading::Try) {
            let key = self.arg.as_ref().unwrap().term();
            if Eterm(key).is_immed() {
                return Ok(None);
            }
            if !self.search.advance(budget) {
                return Ok(Some(false));
            }
            let table = whereis_ref(id).ok_or(EtsError::NoTable)?;
            if table.tid != self.tid {
                return Err(EtsError::Busy);
            }
            table.check(caller, false)?;
            let row = match &table.store {
                Store::Ordered(tree) => table.live(tree.write().unwrap_or_else(|e| e.into_inner()))
                    .and_then(|mut guard| self.search.live(&mut guard, key, budget)),
                Store::Hashed { shards, bag: false, .. } => {
                    self.live.read(&table, shards, &mut self.find, key, budget, cleanup)
                }
                Store::Hashed { .. } => return Ok(None),
            };
            match row {
                Err(EtsError::Busy) => {
                    table.help(budget);
                    return Ok(Some(false));
                }
                Err(EtsError::Rebuild) => {
                    self.find.invalidate();
                    self.reading = Reading::Freeze;
                }
                Err(e) => return Err(e),
                Ok(None) => {
                    *budget = budget.saturating_sub(1);
                    return Ok(Some(false));
                }
                Ok(Some(row)) => {
                    self.select(row)?;
                    self.reading = Reading::Selected;
                }
            }
        }
        if matches!(self.reading, Reading::Selected) {
            if self.selected.is_some() && !self.selected(budget)? {
                return Ok(Some(false));
            }
            self.reading = Reading::Done;
        }
        if !cleanup.finish(budget, BYTES_PER_RED) {
            return Ok(Some(false));
        }
        self.live.discard(cleanup);
        if !self.search.discard(cleanup, budget, BYTES_PER_RED) {
            return Ok(Some(false));
        }
        if matches!(self.reading, Reading::Freeze) {
            return Ok(None);
        }
        if let Some(arg) = self.arg.take() {
            cleanup.row(arg);
        }
        Ok(Some(cleanup.finish(budget, BYTES_PER_RED)))
    }

    fn select(&mut self, row: Option<Term>) -> Result<(), EtsError> {
        match (self.op, row) {
            (GroupOp::Member, _) => self.reply.result = Some(Eterm::from_bool(row.is_some())),
            (GroupOp::Lookup, None) => self.reply.result = Some(Eterm::NIL),
            (GroupOp::Field(_), None) => {}
            (GroupOp::Lookup, Some(row)) => self.selected = Some(Selected::Row(Eterm(row))),
            (GroupOp::Field(i), Some(row)) => {
                let value = Eterm(row).tuple_elems().get(i).copied().ok_or(EtsError::Badarg)?;
                self.selected = Some(Selected::Scalar(value));
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    fn selected(&mut self, budget: &mut usize) -> Result<bool, EtsError> {
        let source = match *self.selected.as_ref().unwrap() {
            Selected::Scalar(v) | Selected::Row(v) | Selected::Key(v) | Selected::Pair(v, _) => v,
        };
        let Some(mut item) = self.reply.copying.step(source, false, budget)? else { return Ok(false) };
        // A completed copy can fill its chunk exactly. A new cons or
        // pair belongs in a small chunk of its own, never in the next
        // geometrically grown chunk of the copied value.
        let mut wrapper = rt_heap::HeapFrag::new();
        self.reply.result = Some(match self.selected.take().unwrap() {
            Selected::Pair(_, pos) => {
                let key = item.term.tuple_elems()[pos];
                let list = rt_heap::make_cons(&mut wrapper, item.term, Eterm::NIL);
                rt_heap::make_tuple(&mut wrapper, &[key, list])
            }
            Selected::Scalar(_) => item.term,
            Selected::Row(_) => rt_heap::make_cons(&mut wrapper, item.term, Eterm::NIL),
            Selected::Key(_) => rt_heap::make_tuple(&mut wrapper, &[item.term, self.reply.result.unwrap()]),
        });
        item.frag.absorb(wrapper);
        self.reply.fragments.push_back(item.frag);
        Ok(true)
    }

    fn single(&mut self, table: &Table, key: Term, budget: &mut usize) -> Result<bool, EtsError> {
        let row = match &table.store {
            Store::Hashed { shards, .. } => {
                let Some(found) = self.find.step(shards, key, budget) else { return Ok(false) };
                let guard = shards[found.shard].read().unwrap_or_else(|e| e.into_inner());
                found.rows(&guard).map(|objs| objs.as_slice()[0].term())
            }
            Store::Ordered(tree) => {
                let tree = tree.read().unwrap_or_else(|e| e.into_inner());
                let Some(row) = self.search.frozen(key, budget, || tree.get(&OrderedKey::new(key))) else { return Ok(false) };
                row.map(OwnedTerm::term)
            }
        };
        self.select(row)?;
        if self.selected.is_some() {
            return self.selected(budget);
        }
        *budget = budget.saturating_sub(1);
        Ok(true)
    }

    fn walk(&mut self, table: &Table, budget: &mut usize) -> Result<bool, EtsError> {
        let end = || crate::atom::atom("$end_of_table");
        if self.walk.is_none() {
            self.reply.result = Some(Eterm::NIL);
            self.walk = Some(match (&table.store, self.op) {
                (Store::Hashed { shards, .. }, GroupOp::Slot(shard)) => {
                    let s = shards[shard].read().unwrap_or_else(|e| e.into_inner());
                    Walk::Hashed { shard, slot: s.slot_count(), object: 0 }
                }
                (Store::Ordered(_), GroupOp::Slot(_) | GroupOp::Neighbor { .. }) => Walk::Ordered { last_key: None },
                (Store::Hashed { shards, .. }, GroupOp::Neighbor { after, .. }) => {
                    let (shard, slot) = if after {
                        let key = self.arg.as_ref().unwrap().term();
                        let Some(found) = self.find.step(shards, key, budget) else { return Ok(false) };
                        (found.shard, found.at.map_err(|_| EtsError::Badarg)?.1 + 1)
                    } else {
                        (0, 0)
                    };
                    Walk::Hashed { shard, slot, object: 0 }
                }
                _ => unreachable!(),
            });
        }
        match (&table.store, self.walk.as_mut().unwrap(), &mut self.op) {
            (Store::Hashed { shards, .. }, Walk::Hashed { shard, slot, object }, GroupOp::Slot(_)) => {
                // Walk backwards so prepending preserves both slot order
                // and insertion order within a bag. Charge dead slots too.
                let s = shards[*shard].read().unwrap_or_else(|e| e.into_inner());
                while *budget != 0 && (*slot != 0 || *object != 0) {
                    if *object == 0 {
                        *slot -= 1;
                        *budget -= 1;
                        let Some(rows) = s.live_at(*slot) else { continue };
                        *object = rows.len();
                    }
                    let rows = s.live_at(*slot).unwrap().as_slice();
                    self.reply.read(rows, object, None, budget)?;
                }
                Ok(*slot == 0 && *object == 0)
            }
            (Store::Hashed { shards, .. }, Walk::Hashed { shard, slot, object }, GroupOp::Neighbor { lookup, .. }) => {
                while *shard < shards.len() {
                    let s = shards[*shard].read().unwrap_or_else(|e| e.into_inner());
                    let rows = match s.seek(slot, budget) {
                        Ok(Some(rows)) => rows,
                        Ok(None) => {
                            *shard += 1;
                            *slot = 0;
                            continue;
                        }
                        Err(EtsError::Rebuild) => return Ok(false),
                        Err(e) => return Err(e),
                    };
                    if *lookup {
                        if *object == 0 {
                            *object = rows.len();
                        }
                        if !self.reply.read(rows, object, None, budget)? {
                            return Ok(false);
                        }
                    }
                    let key = Eterm(table.key_of(rows[0].term())?);
                    self.selected = Some(if *lookup { Selected::Key(key) } else { Selected::Scalar(key) });
                    drop(s);
                    return self.selected(budget);
                }
                self.reply.result = Some(end());
                Ok(true)
            }
            (Store::Ordered(tree), Walk::Ordered { last_key }, GroupOp::Slot(left)) => {
                let tree = tree.read().unwrap_or_else(|e| e.into_inner());
                if last_key.is_none() && *left >= tree.len() {
                    if *left > tree.len() {
                        return Err(EtsError::Badarg);
                    }
                    self.reply.result = Some(end());
                    return Ok(true);
                }
                let bound = last_key.as_ref().map_or(Bound::Unbounded, |key| Bound::Excluded(OrderedKey::new(*key)));
                let Some(mut entries) = self.search.frozen(last_key.unwrap_or(Eterm::NIL.0), budget, || tree.range((bound, Bound::Unbounded))) else {
                    return Ok(false);
                };
                let count = (*left + 1).min((*budget).max(1));
                *budget = budget.saturating_sub(count);
                crate::scope::pass_wide(count);
                let (found, entry) = entries.nth(count - 1).unwrap();
                if *left >= count {
                    *left -= count;
                    *last_key = Some(found.term());
                    return Ok(false);
                }
                self.selected = Some(Selected::Row(Eterm(entry.term())));
                drop(tree);
                self.selected(budget)
            }
            (Store::Ordered(tree), Walk::Ordered { .. }, GroupOp::Neighbor { after, reverse, lookup }) => {
                let tree = tree.read().unwrap_or_else(|e| e.into_inner());
                let key = self.arg.as_ref().unwrap().term();
                let Some(found) = self.search.frozen(key, budget, || tree.neighbor(after.then_some(key), *reverse)) else {
                    return Ok(false);
                };
                let found = found?;
                let Some((key, row)) = found else {
                    self.reply.result = Some(end());
                    return Ok(true);
                };
                // Both results come from the same row. There is no
                // second copy of the key, even for first_lookup.
                self.selected = Some(if *lookup {
                    Selected::Pair(Eterm(row.term()), table.opts.keypos - 1)
                } else {
                    Selected::Scalar(Eterm(key.term()))
                });
                drop(tree);
                self.selected(budget)
            }
            _ => unreachable!(),
        }
    }

    fn step(&mut self, table: &Table, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> Result<bool, EtsError> {
        if !self.search.advance(budget) {
            return Ok(false);
        }
        if self.selected.is_some() {
            return self.selected(budget);
        }
        if matches!(self.op, GroupOp::Neighbor { .. } | GroupOp::Slot(_)) {
            return self.walk(table, budget);
        }
        let key = match self.op {
            GroupOp::Delete => table.key_of(self.arg.as_ref().unwrap().term())?,
            _ => self.arg.as_ref().unwrap().term(),
        };
        if matches!(self.op, GroupOp::Delete) && matches!(table.store, Store::Hashed { .. })
            && !Eterm(key).is_immed() && self.dead.is_none()
        {
            // A tombstone retains just the key, never the deleted value.
            let Some(item) = self.reply.copying.step(Eterm(key), false, budget)? else { return Ok(false) };
            self.dead = Some(OwnedTerm::from_fragment(item.frag, item.term));
            if *budget == 0 {
                return Ok(false);
            }
        }
        if matches!(self.op, GroupOp::Remove)
            || matches!(self.op, GroupOp::Delete) && !matches!(table.store, Store::Hashed { bag: true, .. })
        {
            let Some(rows) = self.remove(table, key, budget) else { return Ok(false) };
            self.reply.result = Some(Eterm::TRUE);
            if matches!(self.op, GroupOp::Remove) {
                self.reply.removed = rows.map(|rows| Box::new(TableDrain::rows(rows.into_vec())));
            } else if let Some(Objs::One(row, _)) = rows {
                cleanup.row(row);
            }
            return Ok(true);
        }
        if matches!(self.op, GroupOp::Member) {
            return self.single(table, key, budget);
        }
        let Store::Hashed { shards, bag: true, .. } = &table.store else {
            return self.single(table, key, budget);
        };
        if self.frozen.is_none() {
            let Some(position) = self.find.step(shards, key, budget) else { return Ok(false) };
            let shard = position.shard;
            let found = shards[shard].write().unwrap_or_else(|e| e.into_inner()).detach_group(position.at);
            *budget -= 1;
            // The group may have changed since the fast call released its guard.
            let Some((at, objs)) = found else {
                self.reply.result = match self.op {
                    GroupOp::Lookup => Some(Eterm::NIL),
                    GroupOp::Field(_) => None,
                    GroupOp::Delete => Some(Eterm::TRUE),
                    _ => unreachable!(),
                };
                return Ok(true);
            };
            let words = objs.words();
            let rows = objs.into_vec();
            let deleting = matches!(self.op, GroupOp::Delete);
            let cursor = if deleting { 0 } else { rows.len() };
            self.frozen = Some(Frozen { shard, at, rows, words, cursor, kept: 0, old: None });
            self.reply.result = Some(if deleting { Eterm::TRUE } else { Eterm::NIL });
        }
        let group = self.frozen.as_mut().unwrap();
        let result = match self.op {
            GroupOp::Delete => Ok(group.filter(self.arg.as_ref().unwrap().term(), &mut self.matching, table, cleanup, budget, bytes_per_credit)),
            GroupOp::Lookup => self.reply.read(&group.rows, &mut group.cursor, None, budget),
            GroupOp::Field(i) => self.reply.read(&group.rows, &mut group.cursor, Some(i), budget),
            _ => unreachable!(),
        };
        if result != Ok(false) {
            // Even a late bad field must put the entire original group back.
            let group = self.frozen.take().unwrap();
            shards[group.shard].write().unwrap_or_else(|e| e.into_inner())
                .restore_group(group.at, Objs::Many(group.rows, group.words), key, &mut self.dead);
        }
        result
    }

    fn discard(&mut self, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> bool {
        self.find.invalidate();
        if !self.reply.copying.abort(budget, bytes_per_credit) || !cleanup.finish(budget, bytes_per_credit) {
            return false;
        }
        self.live.discard(cleanup);
        if !self.search.discard(cleanup, budget, bytes_per_credit)
        {
            return false;
        }
        if let Some(group) = &mut self.frozen {
            if !hashed::drain_rows(&mut group.rows, cleanup, budget, bytes_per_credit)
                || !drain_moving(&mut group.old, cleanup, budget, bytes_per_credit)
            {
                return false;
            }
        }
        if let Some(dead) = self.dead.take() {
            cleanup.row(dead);
            if !cleanup.finish(budget, bytes_per_credit) {
                return false;
            }
        }
        if let Some(arg) = self.arg.take() {
            cleanup.row(arg);
        }
        self.reply.discard(cleanup, budget, bytes_per_credit)
    }
}

impl Reply {
    fn read(
        &mut self, rows: &[OwnedTerm], cursor: &mut usize, field: Option<usize>, budget: &mut usize,
    ) -> Result<bool, EtsError> {
        // Build the list in blocks. The local array never survives
        // this call. A pending copy resumes before taking another row.
        let mut values = [Eterm::NIL; BLOCK];
        while *cursor != 0 && *budget != 0 {
            let n = (*cursor).min(BLOCK - self.filled).min(*budget);
            if self.filled == 0 && self.copying.0.is_none() {
                // A block of small tuples can use a single chunk for
                // both tuples and cells. Large copies own their chunks.
                let first = &rows[*cursor - 1];
                let width = if field.is_none() && first.small_drop() {
                    1 + Eterm(first.term()).tuple_elems().len().min(8)
                } else {
                    0
                };
                self.fragments.push_back(rt_heap::HeapFrag::with_capacity((2 + width) * BLOCK));
            }
            let fragment = self.fragments.back_mut().unwrap();
            // Each immediate field needs just one list cell. Write it
            // in the same pass that checks the index and the value.
            if let Some(index) = field {
                let (tail, count) = fragment.prepend(&rows[*cursor - n..*cursor], self.result.unwrap(), |row| {
                    Eterm(row.term()).tuple_elems().get(index).copied().filter(|v| v.is_immed())
                });
                if count != 0 {
                    self.result = Some(tail);
                    *cursor -= count;
                    *budget -= count;
                    self.filled = (self.filled + count) % BLOCK;
                    continue;
                }
            }
            let mut start = n;
            for row in rows[*cursor - n..*cursor].iter().rev() {
                let source = Eterm(match field {
                    None => row.term(),
                    Some(index) => row.tuple_elem(index).ok_or_else(|| {
                        *budget -= 1;
                        EtsError::Badarg
                    })?,
                });
                let value = if source.is_immed() {
                    *budget -= 1;
                    source
                } else if row.small_drop() {
                    *budget -= 1;
                    if field.is_none() {
                        copy_row(source, fragment)
                    } else {
                        rt_heap::copy_term(source, fragment)
                    }
                } else {
                    let Some(mut item) = self.copying.step(source, false, budget)? else { break };
                    item.frag.absorb(core::mem::take(fragment));
                    *fragment = item.frag;
                    item.term
                };
                start -= 1;
                values[start] = value;
                if *budget == 0 {
                    break;
                }
            }
            if start < n {
                self.result = Some(rt_heap::make_list_with_tail(fragment, &values[start..n], self.result.unwrap()));
                self.filled = (self.filled + n - start) % BLOCK;
                *cursor -= n - start;
            }
            if start != 0 {
                return Ok(false);
            }
        }
        Ok(*cursor == 0)
    }
}

impl Frozen {
    // A stable partition, with the rejects in the suffix. No memmove
    // of the remaining rows on each match. Compact a sparse buffer in
    // slices just as for a growing bag, and return the old pages separately.
    fn filter(&mut self, obj: Term, matching: &mut Matching, table: &Table, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> bool {
        // When no object has been rejected yet the prefix is already
        // in place. A tuple of immediate fields can decide each row
        // after a bounded number of scalar comparisons.
        if self.cursor == self.kept && self.cursor < self.rows.len() && immediate_row(obj) {
            let n = (self.rows.len() - self.cursor).min(*budget);
            let found = self.rows[self.cursor..self.cursor + n].iter().position(|row| same_row(obj, row.term()));
            let keep = found.unwrap_or(n);
            self.kept += keep;
            let examined = keep + usize::from(found.is_some());
            self.cursor += examined;
            *budget -= examined;
        }
        if !matching.advance(budget) {
            return false;
        }
        let mut look = crate::term::Glance::new();
        while self.cursor < self.rows.len() && *budget != 0 {
            *budget -= 1;
            let Some(equal) = matching.start(self.rows[self.cursor].term(), obj, Some(&mut look)) else { break };
            if !equal {
                if self.cursor != self.kept {
                    self.rows.swap(self.cursor, self.kept);
                }
                self.kept += 1;
            }
            self.cursor += 1;
        }
        search::charge(&look, budget);
        if self.cursor < self.rows.len() {
            return false;
        }
        while self.rows.len() > self.kept && *budget != 0 {
            *budget -= 1;
            let row = self.rows.pop().unwrap();
            self.words -= row_words(&row);
            cleanup.row(row);
            if !cleanup.finish(budget, bytes_per_credit) {
                return false;
            }
        }
        if self.rows.len() > self.kept {
            return false;
        }
        if self.old.is_none() && self.kept < self.rows.capacity() / 4 {
            let smaller = Vec::with_capacity(2 * self.kept);
            self.old = Some(core::mem::replace(&mut self.rows, smaller).into());
        }
        if let Some(old) = &mut self.old {
            let count = old.len().min(*budget);
            *budget -= count;
            self.rows.extend(old.drain(..count));
            if !old.is_empty() || !release_queue(old, budget, bytes_per_credit) {
                return false;
            }
        }
        table.size.add(-((self.cursor - self.kept) as isize));
        true
    }
}

fn drain_moving(old: &mut Option<VecDeque<OwnedTerm>>, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> bool {
    let Some(old) = old else { return true };
    cleanup.rows(budget, bytes_per_credit, || old.pop_front()) && release_queue(old, budget, bytes_per_credit)
}

// Inputs of a published update must outlive the initiating process.
// Element values belong to the private fragment. Counter operands have
// been decoded to integers before publication.
enum Change {
    Count(CounterOp),
    Increment(i128),
}

#[derive(Clone, Copy)]
enum UpdateKind {
    Fields { valid: bool },
    Counter { single: bool },
}

struct Update {
    kind: UpdateKind,
    key: Option<OwnedTerm>,
    default: Option<OwnedTerm>,
    ops: Blocks<Change>,
    changes: Blocks<(usize, Term)>,
    fields: Vec<Term>,
    original: Option<Term>,
    search: search::Search,
    find: hashed::Find,
    arity: usize,
    input: rt_heap::HeapFrag,
    output: rt_heap::HeapFrag,
    builder: Option<rt_heap::TupleBuilder>,
    nested: bool,
    source: Option<Eterm>,
    copying: Copying,
    reply: Reply,
    results: rt_heap::ListBuilder,
    complete: bool,
}

// One slice handles at most 4096 simple assignments. The copy of
// any non-immediate value has its own budget, including on retries.
const FIELDS_PER_RED: usize = 8;

#[inline]
pub(crate) fn field_change(pair: Eterm) -> Option<(usize, Term)> {
    if !pair.is_tuple() {
        return None;
    }
    let &[pos, value] = pair.tuple_elems() else { return None };
    let pos = usize::try_from(pos.as_small()?).ok()?;
    (pos != 0).then_some((pos, value.0))
}

impl Update {
    // Keep the input order. Even an overwritten position must be valid,
    // and the last value wins. The shared row is untouched until all
    // positions have been checked against the private copy.
    fn collect_fields(&mut self, tail: &mut Eterm, copy: &mut Copying, budget: &mut usize) -> Result<(), EtsError> {
        let mut rest = *tail;
        let mut left = *budget * FIELDS_PER_RED;
        let start = left;
        while left != 0 && !rest.is_nil() {
            let list = rest.is_cons();
            let pair = if list { rest.head() } else { rest };
            let change = if list || self.changes.first().is_none() { field_change(pair) } else { None };
            let Some((pos, word)) = change else {
                self.kind = UpdateKind::Fields { valid: false };
                rest = Eterm::NIL;
                break;
            };
            if !Eterm(word).is_immed() {
                *budget -= (start - left).div_ceil(FIELDS_PER_RED);
                *tail = rest;
                if *budget != 0 {
                    if let Some(item) = copy.step(Eterm(word), false, budget)? {
                        self.input.absorb(item.frag);
                        self.changes.push((pos, item.term.0));
                        *tail = if list { rest.tail() } else { Eterm::NIL };
                    }
                }
                return Ok(());
            }
            self.changes.push((pos, word));
            rest = if list { rest.tail() } else { Eterm::NIL };
            left -= 1;
        }
        *tail = rest;
        *budget -= (start - left).div_ceil(FIELDS_PER_RED);
        Ok(())
    }

    fn apply_fields(&mut self, keypos: usize, budget: &mut usize) -> Result<(), EtsError> {
        let mut left = *budget * FIELDS_PER_RED;
        let start = left;
        while left != 0 {
            self.changes.retire();
            let Some(block) = self.changes.0.front_mut() else { break };
            let count = left.min(block.len());
            for (pos, value) in block.drain(..count) {
                if pos == keypos || pos > self.fields.len() {
                    *budget -= (start - left + count).div_ceil(FIELDS_PER_RED);
                    return Err(EtsError::Badarg);
                }
                self.fields[pos - 1] = value;
            }
            left -= count;
        }
        *budget -= (start - left).div_ceil(FIELDS_PER_RED);
        Ok(())
    }

    fn new(kind: UpdateKind) -> Self {
        Self {
            kind, key: None, default: None,
            ops: Blocks::default(), changes: Blocks::default(), fields: Vec::new(), original: None, search: search::Search::default(), find: hashed::Find::default(), arity: 0,
            input: rt_heap::HeapFrag::new(), output: rt_heap::HeapFrag::new(), builder: None,
            nested: false, source: None, copying: Copying::default(),
            reply: Reply::default(), results: rt_heap::ListBuilder::new(), complete: false,
        }
    }

    fn discard(&mut self, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if !self.copying.abort(budget, bytes_per_credit) {
            return false;
        }
        self.fields.clear();
        if !self.ops.drain(budget) || !self.changes.drain(budget) || !release(&mut self.fields, budget, bytes_per_credit)
            || !cleanup.rows(budget, bytes_per_credit, || self.key.take().or_else(|| self.default.take()))
        {
            return false;
        }
        for heap in [&mut self.input, &mut self.output] {
            cleanup.fragment(core::mem::take(heap));
            if !cleanup.finish(budget, bytes_per_credit) {
                return false;
            }
        }
        self.reply.discard(cleanup, budget, bytes_per_credit)
    }

    fn push(&mut self, term: Eterm) -> bool {
        let Ok(op) = counter_tuple(term.0) else { return false };
        self.ops.push(Change::Count(op));
        true
    }

    // Resolve only a word under the read guard. The work mutex excludes
    // other helpers and table teardown. BUSY excludes writes until this
    // operation has consumed all borrowed fields and installed a new row.
    fn read(&mut self, table: &Table, budget: &mut usize) -> Result<bool, EtsError> {
        let key = self.key.as_ref().unwrap().term();
        if self.arity == 0 {
            self.original = match &table.store {
                Store::Hashed { shards, .. } => {
                    let Some(found) = self.find.step(shards, key, budget) else { return Ok(true) };
                    let shard = shards[found.shard].read().unwrap_or_else(|e| e.into_inner());
                    found.rows(&shard).map(|o| o.as_slice()[0].term())
                }
                Store::Ordered(set) => {
                    let tree = set.read().unwrap_or_else(|e| e.into_inner());
                    let Some(row) = self.search.probe(key, true, budget, || tree.get(&OrderedKey::new(key))) else {
                        return Ok(true);
                    };
                    row.map(OwnedTerm::term)
                }
            };
        }
        let Some(source) = self.original.or_else(|| self.default.as_ref().map(OwnedTerm::term)) else {
            return match self.kind {
                UpdateKind::Fields { .. } => Ok(false),
                UpdateKind::Counter { .. } => Err(EtsError::Badarg),
            };
        };
        if matches!(self.kind, UpdateKind::Fields { valid: false }) {
            return Err(EtsError::Badarg);
        }
        let row = heap::tuple_elems(source).ok_or(EtsError::Badarg)?;
        if self.arity == 0 {
            self.arity = row.len();
            self.fields.reserve_exact(self.arity);
        }
        let start = self.fields.len();
        let n = (self.arity - start).min(*budget * FIELDS_PER_RED);
        self.fields.extend_from_slice(&row[start..start + n]);
        *budget -= n.div_ceil(FIELDS_PER_RED);
        if self.fields.len() == self.arity && self.original.is_none() {
            self.fields[table.opts.keypos - 1] = key;
        }
        Ok(true)
    }

    fn change(&mut self, change: Change, keypos: usize) -> Result<(), EtsError> {
        let (pos, incr, limit) = match change {
            Change::Count(op) => op,
            Change::Increment(incr) => (keypos + 1, incr, None),
        };
        if pos == keypos {
            return Err(EtsError::Badarg);
        }
        let field = self.fields.get_mut(pos - 1).ok_or(EtsError::Badarg)?;
        let old = heap::int_value(*field).ok_or(EtsError::Badarg)?;
        // ListBuilder links earlier cells to later ones. Attach the
        // newest block first so every cross-block tail is already live.
        if self.reply.filled == 0 {
            self.reply.fragments.push_front(rt_heap::HeapFrag::with_capacity(2 * BLOCK));
        }
        let heap = self.reply.fragments.front_mut().unwrap();
        let new = rt_heap::make_int_i128(heap, counter_step(old, incr, limit)?);
        *field = new.0;
        self.results.push(heap, new);
        self.reply.filled = (self.reply.filled + 1) % BLOCK;
        Ok(())
    }

    fn step(&mut self, table: &Table, budget: &mut usize) -> Result<Option<(Option<OwnedTerm>, Eterm)>, EtsError> {
        if self.arity == 0 || self.fields.len() < self.arity {
            if !self.search.advance(budget) {
                return Ok(None);
            }
            if !self.read(table, budget)? {
                return Ok(Some((None, Eterm::FALSE)));
            }
            if *budget == 0 || self.arity == 0 {
                return Ok(None);
            }
        }
        if matches!(self.kind, UpdateKind::Fields { .. }) {
            self.apply_fields(table.opts.keypos, budget)?;
        }
        while *budget != 0 {
            let Some(change) = self.ops.pop() else { break };
            *budget -= 1;
            self.change(change, table.opts.keypos)?;
        }
        if *budget == 0 {
            return Ok(None);
        }
        // Build a private tuple. If all fields are immediate it already
        // owns all its data. Otherwise unfold it once, so even a million
        // nested fields produce just one block to charge and to attach.
        let root = if let Some(source) = self.source {
            source
        } else {
            let builder = self.builder.get_or_insert_with(|| {
                self.output = rt_heap::HeapFrag::with_capacity(self.arity + 1);
                rt_heap::TupleBuilder::new(&mut self.output, self.arity)
            });
            let count = builder.remaining().min(*budget * FIELDS_PER_RED);
            *budget -= count.div_ceil(FIELDS_PER_RED);
            for &word in &self.fields[builder.filled()..][..count] {
                let value = Eterm(word);
                self.nested |= !value.is_immed();
                builder.push(value);
            }
            if builder.remaining() != 0 {
                return Ok(None);
            }
            let source = self.builder.take().unwrap().finish();
            self.source = Some(source);
            source
        };
        let row = if self.nested {
            let Some(item) = self.copying.step(root, true, budget)? else { return Ok(None) };
            OwnedTerm::from_fragment(item.frag, item.term)
        } else {
            OwnedTerm::from_fragment(core::mem::take(&mut self.output), root)
        };
        let result = match self.kind {
            UpdateKind::Fields { .. } => Eterm::TRUE,
            UpdateKind::Counter { single } => {
                let list = core::mem::take(&mut self.results).finish(Eterm::NIL);
                if single { list.head() } else { list }
            }
        };
        Ok(Some((Some(row), result)))
    }
}

// The tuple fragments never move, even during compaction. A bag only appends
// while Busy. These words borrow live table objects and are discarded before
// Live is restored. Ordering equal hashes by exact term bounds collisions.
#[derive(Eq)]
struct Seen(u64, Term);

impl PartialEq for Seen {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0 && heap::eq_exact(self.1, other.1)
    }
}
impl PartialOrd for Seen {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Seen {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.cmp(&other.0).then_with(|| {
            if heap::eq_exact(self.1, other.1) { Ordering::Equal }
            else { heap::compare_exact(self.1, other.1) }
        })
    }
}

#[derive(Default)]
struct Bag {
    single: bool,
    matching: Matching,
    keys: BTreeSet<Seen>,
    objects: BTreeSet<Seen>,
    offset: usize,
}

impl Bag {
    // A lone object needs only a cursor over the existing values.
    // For a batch, index those values once per key.
    fn unique(
        &mut self, shard: &HashShard, found: hashed::Found, key: Term, keypos: usize,
        word: Term, budget: &mut usize,
    ) -> Option<bool> {
        if self.single {
            let Some(old) = found.rows(shard) else { return Some(true) };
            let mut rows = old.as_slice()[self.offset..].iter();
            let count = rows.len().min((*budget).max(1));
            let short = super::immediate_row(word);
            let mut look = crate::term::Glance::new();
            for obj in rows.by_ref().take(count) {
                *budget = budget.saturating_sub(1);
                let equal = if short {
                    super::same_row(word, obj.term())
                } else {
                    let Some(equal) = self.matching.start(word, obj.term(), Some(&mut look)) else {
                        search::charge(&look, budget);
                        return None;
                    };
                    equal
                };
                if equal {
                    search::charge(&look, budget);
                    return Some(false);
                }
                self.offset += 1;
            }
            search::charge(&look, budget);
            return rows.as_slice().is_empty().then_some(true);
        }
        let hash = found.hash;
        if !self.keys.contains(&Seen(hash, key)) {
            if let Some(old) = found.rows(shard) {
                let start = self.offset;
                for obj in &old.as_slice()[start..] {
                    if *budget == 0 && self.offset != start {
                        return None;
                    }
                    *budget = budget.saturating_sub(1 + obj.heap_words() / 16);
                    self.offset += 1;
                    self.objects.insert(Seen(key_hash(obj.term()), obj.term()));
                }
                self.keys.insert(Seen(hash, old.as_slice()[0].tuple_elem(keypos - 1).unwrap()));
                self.offset = 0;
            }
        }
        if !self.objects.insert(Seen(key_hash(word), word)) {
            return Some(false);
        }
        self.keys.insert(Seen(hash, key));
        Some(true)
    }

    fn drain(&mut self, budget: &mut usize) -> bool {
        while *budget != 0 && self.objects.pop_first().or_else(|| self.keys.pop_first()).is_some() {
            *budget -= 1;
        }
        self.objects.is_empty() && self.keys.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::{make_cons, make_list, make_tuple, HeapFrag};

    fn table(ty: TableType, pid: u64, name: Option<Term>) -> Arc<Table> {
        let opts = TableOpts {
            ty,
            access: Access::Public,
            named_table: name.is_some(),
            keypos: 2,
            ..Default::default()
        };
        new_table(name.unwrap_or(Eterm::OK.0), opts, Eterm::from_pid(pid).0).unwrap()
    }

    fn rows(f: &mut HeapFrag, count: i64, mut tail: Eterm) -> Eterm {
        for i in (0..count).rev() {
            let t = make_tuple(f, &[Eterm::OK, Eterm::small(i)]);
            tail = make_cons(f, t, tail);
        }
        tail
    }

    fn run(op: &mut Batch, tab: &Table, id: Term, new: bool, credits: usize) -> (bool, usize) {
        for turn in 1..100_000 {
            let mut budget = credits;
            match op.step(id, tab.owner(), new, &mut budget).unwrap() {
                Some(result) => return (result, turn),
                None => assert_eq!(budget, 0),
            }
        }
        panic!("insertion made no progress")
    }

    #[test]
    fn sliced_lists_keep_the_original_batch_order_and_key_semantics() {
        let mut f = HeapFrag::new();
        let key = Eterm::small(1);
        for ty in [TableType::Set, TableType::OrderedSet, TableType::Bag, TableType::DuplicateBag] {
            let tab = table(ty, 9_700_001, None);
            let id = tid_term(&tab, &mut f).0;
            let objects = [1, 2, 1, 3].map(|n| make_tuple(&mut f, &[Eterm::small(n), key]));
            let list = make_list(&mut f, &objects);
            let (ok, turns) = run(&mut Batch::new(list), &tab, id, true, 1);
            assert!(ok && turns > 4);
            let mut h = Heap::new();
            let got: Vec<_> = tab.lookup(tab.owner(), key.0, &mut h).unwrap().iter()
                .map(|&t| Eterm(t).tuple_elems()[0].as_small().unwrap()).collect();
            assert_eq!(got, match ty {
                TableType::Bag => vec![1, 2, 3],
                TableType::DuplicateBag => vec![1, 2, 1, 3],
                _ => vec![3],
            });
            assert!(!run(&mut Batch::new(list), &tab, id, true, 2).0);
            let float = rt_heap::make_float(&mut f, 1.0);
            let obj = make_tuple(&mut f, &[Eterm::OK, float]);
            let list = make_list(&mut f, &[obj]);
            assert!(run(&mut Batch::new(list), &tab, id, false, 1).0);
            let got = tab.lookup(tab.owner(), key.0, &mut h).unwrap();
            assert_eq!(Eterm(got[0]).tuple_elems()[1].is_float(), ty == TableType::OrderedSet);
            delete_table(&tab, tab.owner()).unwrap();
        }
    }

    #[test]
    fn a_single_credit_advances_growth_compaction_and_detached_cleanup() {
        let tab = table(TableType::Set, 9_700_028, None);
        let mut f = HeapFrag::new();
        let id = tid_term(&tab, &mut f).0;
        let list = rows(&mut f, 4097, Eterm::NIL);
        assert!(run(&mut Batch::new(list), &tab, id, false, 1).0);
        for i in 0..4000 {
            tab.delete(tab.owner(), Eterm::small(i).0).unwrap();
        }
        let extra = make_tuple(&mut f, &[Eterm::OK, Eterm::small(5000)]);
        assert!(run(&mut Batch::new(extra), &tab, id, true, 1).0);
        assert_eq!(tab.read_size(), Ok(98));
        let mut detached = begin_delete_table(&tab, tab.owner()).unwrap().unwrap();
        for _ in 0..128 {
            let mut budget = 1;
            if detached.step(&mut budget, BYTES_PER_RED) {
                return;
            }
            assert_eq!(budget, 0);
        }
        panic!("detached table stopped draining")
    }

    #[test]
    fn duplicate_bags_only_defer_an_append_that_moves_a_large_buffer() {
        let tab = table(TableType::DuplicateBag, 9_700_029, None);
        let mut f = HeapFrag::new();
        let a = make_tuple(&mut f, &[Eterm::OK, Eterm::small(1)]).0;
        let b = make_tuple(&mut f, &[Eterm::OK, Eterm::small(2)]).0;
        let who = tab.owner();
        // Start with one free slot. Two occurrences of the key would
        // grow the buffer: the attempt must not publish the first row.
        tab.insert(who, &vec![a; 2 * SLICE - 1]).unwrap();
        assert_eq!(tab.insert_impl::<true>(who, &[a, a], false), Err(EtsError::Rebuild));
        assert_eq!(tab.size(), 2 * SLICE - 1);
        assert_eq!(tab.insert_impl::<true>(who, &[a, b], false), Ok(true));
        assert_eq!(tab.insert_one::<true>(who, a, true), Ok(false));
        assert_eq!(tab.insert_one::<true>(who, a, false), Err(EtsError::Rebuild));
        let id = tid_term(&tab, &mut f).0;
        assert!(run(&mut Batch::new(Eterm(a)), &tab, id, false, 1).0);
        assert_eq!(tab.insert_one::<true>(who, a, false), Ok(true));
        assert_eq!(tab.size(), 2 * SLICE + 3);
        delete_table(&tab, who).unwrap();
    }

    #[test]
    fn growing_a_bag_keeps_old_and_new_values_in_order() {
        let mut f = HeapFrag::new();
        let key = Eterm::small(7);
        for ty in [TableType::Bag, TableType::DuplicateBag] {
            let tab = table(ty, 9_700_021, None);
            let id = tid_term(&tab, &mut f).0;
            let objects: Vec<_> = (0..2049)
                .map(|i| make_tuple(&mut f, &[Eterm::small(i), key])).collect();
            let first = make_list(&mut f, &objects[..1024]);
            assert!(run(&mut Batch::new(first), &tab, id, false, 7).0);
            let (ok, turns) = run(&mut Batch::new(objects[1024]), &tab, id, false, 1);
            assert!(ok && turns >= 1024);
            let rest = make_list(&mut f, &objects);
            assert!(run(&mut Batch::new(rest), &tab, id, false, 7).0);
            let mut h = Heap::new();
            let got = tab.lookup(tab.owner(), key.0, &mut h).unwrap();
            let expected = if ty == TableType::Bag { 0 } else { 1025 };
            assert_eq!(got.len(), expected + objects.len());
            for (i, &obj) in got[expected..].iter().enumerate() {
                assert!(heap::eq_exact(obj, objects[i].0));
            }
            delete_table(&tab, tab.owner()).unwrap();
        }
    }

    #[test]
    fn diagnostics_keep_the_last_complete_size_for_each_publication() {
        let tab = table(TableType::Set, 9_700_030, None);
        let who = tab.owner();
        let mut f = HeapFrag::new();
        let id = tid_term(&tab, &mut f).0;
        for n in [1024, 2048] {
            let previous = tab.statistics().unwrap();
            let mut op = Batch::new(rows(&mut f, n, Eterm::NIL));
            assert_eq!(op.step(id, who, false, &mut (n as usize + 10)), Ok(None));
            assert_eq!(tab.statistics(), Err(EtsError::Busy));
            assert_eq!((tab.size(), tab.memory_words()), previous);
            assert!(run(&mut op, &tab, id, false, 47).0);
            assert_eq!(tab.size(), n as usize);
            assert!(tab.memory_words() > previous.1);
        }
        delete_table(&tab, who).unwrap();
    }

    #[test]
    fn removing_a_group_detaches_once_and_uses_the_readers_budget() {
        use crate::bif_ext::{ets_delete, ets_take};
        use crate::process::{Entry, Process};
        let name = crate::atom::atom("ets_detached_group");
        let key = Eterm::small(7);
        for take in [false, true] {
            let mut p = Process::new(9_700_034, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
            let mut f = HeapFrag::new();
            let tab = table(TableType::DuplicateBag, 9_700_035, Some(name.0));
            let rows: Vec<_> = (0..1025)
                .map(|i| make_tuple(&mut f, &[Eterm::small(i % 101), key]).0).collect();
            tab.insert(tab.owner(), &rows).unwrap();
            let step = |p: &mut Process| {
                p.ctx.reds_left = 1;
                if take { ets_take(p, &[name, key]) } else { ets_delete(p, &[name, key]) }
            };
            assert!(step(&mut p).is_err_and(|e| e.is_trap()));
            assert_eq!(p.ctx.reds_left, 0);
            assert_eq!(tab.read_size(), Ok(0));
            assert_eq!(crate::gc::collect_at_suspend(&mut p, true), crate::gc::Collected::Later);
            delete_table(&tab, tab.owner()).unwrap();
            let other = table(TableType::Set, 9_700_036, Some(name.0));
            other.insert(other.owner(), &rows[..1]).unwrap();
            let mut turns = 1;
            let result = loop {
                turns += 1;
                match step(&mut p) {
                    Err(e) if e.is_trap() => {
                        assert_eq!(p.ctx.reds_left, 0);
                        assert!(turns < 1100);
                    }
                    done => break done.unwrap(),
                }
            };
            assert!(turns > rows.len()); // Returning the empty buffer also costs work.
            assert!(other.member(other.owner(), key.0).unwrap());
            if take {
                p.ctx.x_regs[0] = result.0;
                p.live_x = 1;
                crate::gc::collect(&mut p, 0, true);
                let mut list = Eterm(p.ctx.x_regs[0]);
                for row in rows {
                    assert!(list.is_cons() && heap::eq_exact(list.head().0, row));
                    list = list.tail();
                }
                assert!(list.is_nil());
            } else {
                assert_eq!(result, Eterm::TRUE);
            }
            delete_table(&other, other.owner()).unwrap();
        }
    }

    #[test]
    fn a_frozen_group_can_be_read_filtered_or_rejected_one_credit_at_a_time() {
        use crate::bif_ext::{ets_delete_object, ets_lookup, ets_lookup_element};
        use crate::process::{Entry, Process};
        let mut p = Process::new(9_700_038, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let mut f = HeapFrag::new();
        let key = Eterm::small(9);
        let tab = table(TableType::DuplicateBag, 9_700_039, None);
        let id = tid_term(&tab, &mut f);
        let repeated = make_tuple(&mut f, &[Eterm::small(-1), key, key]);
        let mut rows = vec![make_tuple(&mut f, &[Eterm::OK, key]).0];
        for i in 1..1100 {
            rows.push(if i % 10 == 0 {
                make_tuple(&mut f, &[Eterm::small(i), key, key]).0
            } else {
                repeated.0
            });
        }
        tab.insert(tab.owner(), &rows).unwrap();
        let before = tab.statistics().unwrap();
        let mut run = |call: fn(&mut Process, &[Eterm]) -> crate::bif::BifResult, args: &[Eterm]| {
            for turn in 0..8000 {
                p.ctx.reds_left = 1;
                match call(&mut p, args) {
                    Err(e) if e.is_trap() => {
                        assert_eq!(p.ctx.reds_left, 0);
                        assert_eq!((tab.size(), tab.memory_words()), before);
                        assert_eq!(crate::gc::collect_at_suspend(&mut p, true), crate::gc::Collected::Later);
                    }
                    result => {
                        assert!(turn >= rows.len());
                        return result;
                    }
                }
            }
            panic!("no progress on a frozen group")
        };
        assert!(run(ets_lookup_element, &[id, key, Eterm::small(3), Eterm::FALSE]).is_err());
        assert_eq!(tab.statistics(), Ok(before));
        let values = run(ets_lookup_element, &[id, key, Eterm::small(1)]).unwrap();
        assert!(values.list_iter().eq(rows.iter().map(|r| Eterm(*r).tuple_elems()[0])));
        let all = run(ets_lookup, &[id, key]).unwrap();
        assert_eq!(all.list_iter().count(), rows.len());
        assert!(all.list_iter().zip(&rows).all(|(item, &r)| heap::eq_exact(item.0, r)));
        assert_eq!(run(ets_delete_object, &[id, repeated]).unwrap(), Eterm::TRUE);
        let kept: Vec<_> = rows.iter().copied().filter(|&r| r != repeated.0).collect();
        assert_eq!(tab.size(), kept.len());
        assert_eq!(tab.memory_words(), kept.iter().map(|&r| row_words(&OwnedTerm::copy_row(r))).sum());
        let mut out = Heap::new();
        let actual = tab.lookup(tab.owner(), key.0, &mut out).unwrap();
        assert_eq!(actual.len(), kept.len());
        assert!(actual.iter().zip(kept).all(|(&a, b)| heap::eq_exact(a, b)));
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn helpers_finish_a_group_before_name_reuse_and_exit_discards_the_reply_in_turns() {
        let name = crate::atom::atom("ets_frozen_read");
        let mut f = HeapFrag::new();
        let key = Eterm::small(13);
        let row = make_tuple(&mut f, &[Eterm::OK, key]);
        let tab = table(TableType::DuplicateBag, 9_700_041, Some(name.0));
        tab.insert(tab.owner(), &vec![row.0; 1025]).unwrap();
        let mut reader = Batch::group(tab.tid, key, GroupOp::Lookup);
        assert_eq!(reader.step(name.0, tab.owner(), false, &mut 1), Ok(None));
        assert_eq!(tab.read_size(), Err(EtsError::Busy));
        for _ in 0..1025 {
            tab.help(&mut 1);
        }
        assert_eq!(tab.read_size(), Ok(1025));
        let mut remove = Batch::group(tab.tid, row, GroupOp::Delete);
        assert!(run(&mut remove, &tab, name.0, false, 1).0);
        assert_eq!(tab.statistics(), Ok((0, 0)));
        delete_table(&tab, tab.owner()).unwrap();
        let other = table(TableType::Set, 9_700_042, Some(name.0));
        assert!(!reader.exit(&mut 1));
        assert!(reader.exit(&mut 1024));
        assert_eq!(other.read_size(), Ok(0));
        delete_table(&other, other.owner()).unwrap();
    }

    #[test]
    fn slot_and_successors_pause_on_tombstones_as_well_as_on_many_values() {
        use crate::bif_ext::{ets_first, ets_last_lookup, ets_next_lookup, ets_prev, ets_slot};
        use crate::process::{Entry, Process};
        let mut p = Process::new(9_700_044, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let mut f = HeapFrag::new();
        let mut run = |call: fn(&mut Process, &[Eterm]) -> crate::bif::BifResult, args: &[Eterm]| {
            for turn in 0..12000 {
                p.ctx.reds_left = 1;
                match call(&mut p, args) {
                    Err(e) if e.is_trap() => assert_eq!(p.ctx.reds_left, 0),
                    result => {
                        assert!(turn >= SLICE);
                        return result.unwrap();
                    }
                }
            }
            panic!("walk failed to finish")
        };
        let tab = table(TableType::DuplicateBag, 9_700_045, None);
        let id = tid_term(&tab, &mut f);
        let mut rows: Vec<_> = (0..4800).map(|n| make_tuple(&mut f, &[Eterm::TRUE, Eterm::small(n)]).0).collect();
        let key = Eterm::small(4800);
        rows.extend((0..600).map(|n| make_tuple(&mut f, &[Eterm::small(n), key]).0));
        rows.push(make_tuple(&mut f, &[Eterm::OK, Eterm::small(4801)]).0);
        tab.insert(tab.owner(), &rows).unwrap();
        for n in 0..4800 {
            tab.remove_objects(tab.owner(), Eterm::small(n).0).unwrap();
        }
        assert_eq!(run(ets_first, &[id]), key);
        assert_eq!(run(ets_prev, &[id, Eterm::small(0)]), key);
        for pair in [run(ets_last_lookup, &[id]), run(ets_next_lookup, &[id, Eterm::small(0)])] {
            assert_eq!(pair.tuple_elems()[0], key);
            let values = pair.tuple_elems()[1];
            assert_eq!(values.list_iter().count(), 600);
            assert!(values.list_iter().zip(&rows[4800..]).all(|(a, &b)| heap::eq_exact(a.0, b)));
        }
        let values = run(ets_slot, &[id, Eterm::small(0)]);
        assert_eq!(values.list_iter().count(), 601);
        assert!(values.list_iter().zip(&rows[4800..]).all(|(a, &b)| heap::eq_exact(a.0, b)));
        delete_table(&tab, tab.owner()).unwrap();
        let tab = table(TableType::OrderedSet, 9_700_046, None);
        let id = tid_term(&tab, &mut f);
        tab.insert(tab.owner(), &rows[..800]).unwrap();
        let list = run(ets_slot, &[id, Eterm::small(799)]);
        assert!(heap::eq_exact(list.head().0, rows[799]));
        assert!(list.tail().is_nil());
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn single_nested_rows_pause_on_input_output_and_replacement() {
        use crate::bif_ext::{ets_first_lookup, ets_insert, ets_last_lookup, ets_lookup, ets_lookup_element,
            ets_next_lookup, ets_prev_lookup, ets_slot, ets_update_element};
        use crate::process::{Entry, Process};
        let mut f = HeapFrag::new();
        let key = Eterm::small(9);
        let values = make_list(&mut f, &vec![Eterm::OK; 4096]);
        let row = make_tuple(&mut f, &[values, key]);
        for ty in [TableType::Set, TableType::OrderedSet, TableType::Bag, TableType::DuplicateBag] {
            let mut p = Process::new(9_700_058, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
            let tab = table(ty, 9_700_059, None);
            let id = tid_term(&tab, &mut f);
            let mut invoke = |call: fn(&mut Process, &[Eterm]) -> crate::bif::BifResult, args: &[Eterm]| {
                for turn in 0..10_000 {
                    p.ctx.reds_left = 1;
                    match call(&mut p, args) {
                        Err(e) if e.is_trap() => assert_eq!(p.ctx.reds_left, 0, "{ty:?}, turn {turn}, arity {}", args.len()),
                        result => {
                            assert!(turn >= 128, "{ty:?} finished after {turn} turns");
                            return result.unwrap();
                        }
                    }
                }
                panic!("copy made no progress")
            };
            assert_eq!(invoke(ets_insert, &[id, row]), Eterm::TRUE);
            let rows = invoke(ets_lookup, &[id, key]);
            assert!(rows.tail().is_nil() && heap::eq_exact(rows.head().0, row.0));
            let field = invoke(ets_lookup_element, &[id, key, Eterm::small(1)]);
            let field = if matches!(ty, TableType::Set | TableType::OrderedSet) { field } else { field.head() };
            assert!(heap::eq_exact(field.0, values.0));
            let slot = invoke(ets_slot, &[id, Eterm::small(0)]);
            assert!(slot.tail().is_nil() && heap::eq_exact(slot.head().0, row.0));
            let check = |pair: Eterm| {
                let [k, l] = pair.tuple_elems() else { panic!("expected key and row list") };
                assert_eq!(*k, key);
                assert!(l.tail().is_nil() && heap::eq_exact(l.head().0, row.0));
            };
            check(invoke(ets_first_lookup, &[id]));
            check(invoke(ets_last_lookup, &[id]));
            if ty == TableType::OrderedSet {
                check(invoke(ets_prev_lookup, &[id, Eterm::small(10)]));
                check(invoke(ets_next_lookup, &[id, Eterm::small(8)]));
            }
            if matches!(ty, TableType::Set | TableType::OrderedSet) {
                let next = make_cons(&mut f, key, values);
                let change = make_tuple(&mut f, &[Eterm::small(1), next]);
                assert_eq!(invoke(ets_update_element, &[id, key, change]), Eterm::TRUE);
                let read = invoke(ets_lookup_element, &[id, key, Eterm::small(1)]);
                assert!(heap::eq_exact(read.0, next.0));
            }
            delete_table(&tab, tab.owner()).unwrap();
            assert!(heap::eq_exact(rows.head().0, row.0));
        }
    }

    #[test]
    fn helpers_abort_a_refused_read_before_releasing_the_group() {
        let mut f = HeapFrag::new();
        let mut value = Eterm::NIL;
        for _ in 0..1024 {
            value = make_tuple(&mut f, &[value, Eterm::TRUE]);
        }
        let key = Eterm::small(8);
        let row = make_tuple(&mut f, &[value, key]);
        let tab = table(TableType::DuplicateBag, 9_700_061, None);
        let id = tid_term(&tab, &mut f);
        tab.insert(tab.owner(), &[row.0, row.0]).unwrap();
        let mut reader = Batch::group(tab.tid, key, GroupOp::Lookup);
        assert_eq!(reader.step(id.0, tab.owner(), false, &mut 2), Ok(None));
        {
            let mut work = tab.pending.lock().unwrap();
            let group = work.as_mut().unwrap().group.as_mut().unwrap();
            group.reply.copying.0.as_mut().unwrap().set_test_word_limit(1536);
        }
        let mut aborts = 0;
        for _ in 0..2048 {
            tab.help(&mut 1);
            let work = tab.pending.lock().unwrap();
            let Some(work) = work.as_ref() else { break };
            if work.result == Err(EtsError::SystemLimit) {
                aborts += 1;
            }
        }
        assert!(aborts > 1);
        assert_eq!(reader.step(id.0, tab.owner(), false, &mut 1), Err(EtsError::SystemLimit));
        assert_eq!(tab.read_size(), Ok(2));
        let mut out = Heap::new();
        let found = tab.lookup(tab.owner(), key.0, &mut out).unwrap();
        assert_eq!(found.len(), 2);
        assert!(found.iter().all(|&r| heap::eq_exact(r, row.0)));
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn a_refused_private_copy_drains_once_and_leaves_the_table_alone() {
        let mut f = HeapFrag::new();
        let tab = table(TableType::Set, 9_700_060, None);
        let id = tid_term(&tab, &mut f);
        let values = make_list(&mut f, &vec![Eterm::TRUE; 1024]);
        let row = make_tuple(&mut f, &[values, Eterm::small(7)]);
        let mut op = Batch::new(row);
        // SAFETY: the source is kept in f until the operation is gone.
        let mut cursor = unsafe { rt_heap::copy::TermCopy::new(row, true) };
        cursor.set_test_word_limit(64);
        op.copying.0 = Some(Box::new(cursor));
        let mut turns = 0;
        loop {
            turns += 1;
            assert!(turns < 100);
            match op.step(id.0, tab.owner(), false, &mut 1) {
                Ok(None) => {}
                Err(EtsError::SystemLimit) => break,
                other => panic!("unexpected result {other:?}"),
            }
        }
        assert!(turns > 1 && op.copying.0.is_none());
        assert_eq!(tab.read_size(), Ok(0));
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn a_single_row_can_require_many_turns_to_retire() {
        use crate::bif_ext::{ets_delete, ets_delete_object, ets_insert, ets_insert_new};
        use crate::process::{Entry, Process};
        let mut f = HeapFrag::new();
        // Independent MSO entries force work even when an allocator can
        // put the entire backing block back in a pool at once.
        let mut fields = vec![Eterm::OK, Eterm::small(42)];
        for i in 0..128 {
            fields.push(rt_heap::make_binary(&mut f, &[i; 200]));
        }
        let large = make_tuple(&mut f, &fields);
        let small = make_tuple(&mut f, &fields[..2]);
        // Short lists are validated before copying. Force private copies
        // before either a malformed tail or a conflict is discovered.
        let invalid = make_list(&mut f, &[large, small, small, small, small, small, small, small, Eterm::OK]);
        let conflict = make_list(&mut f, &[large, small, small, small, small, small, small, small, small]);
        for ty in [TableType::Set, TableType::OrderedSet, TableType::Bag, TableType::DuplicateBag] {
            let mut p = Process::new(9_700_042, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
            let tab = table(ty, 9_700_043, None);
            let id = tid_term(&tab, &mut f);
            let owner = tab.owner();
            let mut invoke = |name: &str, fun: fn(&mut Process, &[Eterm]) -> crate::bif::BifResult, arg| {
                for turns in 1..1024 {
                    p.ctx.reds_left = 1;
                    let result = fun(&mut p, &[id, arg]);
                    if !result.as_ref().is_err_and(|e| e.is_trap()) {
                        assert!(turns > 100, "{ty:?} {name} returned at {turns}");
                        return result;
                    }
                    assert!(p.ctx.reds_left <= 0);
                }
                panic!("no progress")
            };
            assert!(invoke("ets_insert", ets_insert, invalid).is_err());
            assert_eq!(tab.size(), 0);
            tab.insert(owner, &[large.0]).unwrap();
            assert_eq!(invoke("ets_insert_new", ets_insert_new, conflict).unwrap(), Eterm::FALSE);
            assert_eq!(tab.size(), 1);
            assert_eq!(invoke("ets_delete_object", ets_delete_object, large).unwrap(), Eterm::TRUE);
            assert_eq!(tab.size(), 0);
            tab.insert(owner, &[large.0]).unwrap();
            assert_eq!(invoke("ets_delete", ets_delete, fields[1]).unwrap(), Eterm::TRUE);
            assert_eq!(tab.size(), 0);
            if matches!(ty, TableType::Set | TableType::OrderedSet) {
                tab.insert(owner, &[large.0]).unwrap();
                assert_eq!(invoke("ets_insert", ets_insert, small).unwrap(), Eterm::TRUE);
                assert_eq!(tab.size(), 1);
            }
            tab.insert(owner, &[large.0]).unwrap();
            let mut drain = delete_by_id(id.0, owner).unwrap();
            let mut turns = 0;
            while !drain.step(&mut 1, crate::scheduler::EXIT_BYTES_PER_WORK) {
                turns += 1;
                assert!(turns < 1024);
            }
            assert!(turns > 100);
        }
    }

    #[test]
    fn repeated_positions_follow_input_order_and_late_bad_positions_never_publish() {
        use crate::bif_ext::ets_update_element;
        use crate::process::{Entry, Process};
        let mut p = Process::new(9_700_066, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let mut f = HeapFrag::new();
        let tab = table(TableType::Set, 9_700_067, None);
        let id = tid_term(&tab, &mut f);
        let key = Eterm::small(1);
        let row = make_tuple(&mut f, &[Eterm::FALSE, key]);
        tab.insert(tab.owner(), &[row.0]).unwrap();
        let mut updates = vec![make_tuple(&mut f, &[key, Eterm::OK]); 4096];
        updates.push(make_tuple(&mut f, &[key, Eterm::TRUE]));
        let valid = make_list(&mut f, &updates);
        updates.push(make_tuple(&mut f, &[Eterm::small(3), Eterm::OK]));
        let invalid = make_list(&mut f, &updates);
        for (ops, expected) in [(invalid, Eterm::FALSE), (valid, Eterm::TRUE)] {
            let mut calls = 0;
            loop {
                p.ctx.reds_left = 1;
                calls += 1;
                assert!(calls < 10000);
                match ets_update_element(&mut p, &[id, key, ops]) {
                    Err(e) if e.is_trap() => continue,
                    result => {
                        assert_eq!(result.is_ok(), ops == valid);
                        break;
                    }
                }
            }
            assert!(calls > 512);
            assert_eq!(tab.lookup_element(tab.owner(), key.0, 1, &mut Heap::new()).unwrap(), expected.0);
        }
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn one_credit_handles_independent_equal_keys_and_large_object_comparisons() {
        use crate::bif_ext::{ets_delete, ets_delete_object, ets_insert, ets_insert_new, ets_lookup_element, ets_member, ets_take, ets_update_element};
        use crate::process::{Entry, Process};
        let mut p = Process::new(9_700_070, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let mut f = HeapFrag::new();
        let words = vec![Eterm::OK; 5000];
        let key = make_tuple(&mut f, &words);
        let other = make_tuple(&mut f, &words);
        assert_ne!(key.0, other.0);
        let row = make_tuple(&mut f, &[key, key]);
        let equal = make_tuple(&mut f, &[other, other]);
        let different = make_tuple(&mut f, &[Eterm::TRUE, other]);
        let change = make_tuple(&mut f, &[Eterm::small(1), Eterm::TRUE]);
        let mut call = |op: fn(&mut Process, &[Eterm]) -> crate::bif::BifResult, args: &[Eterm]| {
            for turn in 1..50_000 {
                p.ctx.reds_left = 1;
                match op(&mut p, args) {
                    Err(e) if e.is_trap() => continue,
                    result => {
                        assert!(turn > 1);
                        return result.unwrap();
                    }
                }
            }
            panic!("no progress with one credit");
        };
        for ty in [TableType::Set, TableType::OrderedSet, TableType::Bag, TableType::DuplicateBag] {
            let tab = table(ty, 9_700_071, None);
            let id = tid_term(&tab, &mut f);
            assert_eq!(call(ets_insert, &[id, row]), Eterm::TRUE);
            assert_eq!(call(ets_insert_new, &[id, equal]), Eterm::FALSE);
            assert_eq!(call(ets_member, &[id, other]), Eterm::TRUE);
            assert_eq!(call(ets_delete_object, &[id, different]), Eterm::TRUE);
            assert_eq!(tab.size(), 1);
            if ty == TableType::Bag {
                assert_eq!(call(ets_insert, &[id, equal]), Eterm::TRUE);
                assert_eq!(tab.size(), 1);
            }
            assert_eq!(call(ets_delete_object, &[id, equal]), Eterm::TRUE);
            assert_eq!(tab.size(), 0);
            assert_eq!(call(ets_insert_new, &[id, row]), Eterm::TRUE);
            let expected = if matches!(ty, TableType::Set | TableType::OrderedSet) {
                assert_eq!(call(ets_update_element, &[id, other, change]), Eterm::TRUE);
                assert_eq!(call(ets_lookup_element, &[id, key, Eterm::small(1)]), Eterm::TRUE);
                different
            } else {
                row
            };
            let list = call(ets_take, &[id, other]);
            assert!(list.tail().is_nil() && heap::eq_exact(list.head().0, expected.0));
            assert_eq!(tab.size(), 0);
            assert_eq!(call(ets_insert, &[id, equal]), Eterm::TRUE);
            assert_eq!(call(ets_delete, &[id, key]), Eterm::TRUE);
            assert_eq!(tab.size(), 0);
            delete_table(&tab, tab.owner()).unwrap();
        }
    }

    #[test]
    fn ordered_key_equality_does_not_replace_exact_row_equality() {
        let mut f = HeapFrag::new();
        let mut fields = vec![Eterm::OK; 5000];
        fields[4999] = Eterm::small(1);
        let integer = make_tuple(&mut f, &fields);
        fields[4999] = rt_heap::make_float(&mut f, 1.0);
        let float = make_tuple(&mut f, &fields);
        let first = make_tuple(&mut f, &[Eterm::TRUE, integer]);
        let second = make_tuple(&mut f, &[Eterm::TRUE, float]);
        for ty in [TableType::Set, TableType::OrderedSet] {
            let tab = table(ty, 9_700_072, None);
            let id = tid_term(&tab, &mut f).0;
            tab.insert(tab.owner(), &[first.0]).unwrap();
            let mut delete = Batch::group(tab.tid, second, GroupOp::Delete);
            assert!(run(&mut delete, &tab, id, false, 1).0);
            assert_eq!(tab.size(), 1);
            let mut add = Batch::new(second);
            assert_eq!(run(&mut add, &tab, id, true, 1).0, ty == TableType::Set);
            delete_table(&tab, tab.owner()).unwrap();
        }
    }

    #[test]
    fn immediate_queries_resume_inside_a_long_cluster() {
        use crate::bif_ext::{
            ets_delete_object, ets_insert, ets_insert_new, ets_lookup, ets_lookup_element,
            ets_member, ets_next, ets_take, ets_update_counter, ets_update_element,
        };
        use crate::process::{Entry, Process};
        let mut p = Process::new(9_700_080, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let mut f = HeapFrag::new();
        let tab = table(TableType::Set, 9_700_081, None);
        let id = tid_term(&tab, &mut f);
        let key = Eterm::small(-1);
        let hash = key_hash(key.0);
        let row = make_tuple(&mut f, &[Eterm::OK, key]);
        let Store::Hashed { shards, .. } = &tab.store else { unreachable!() };
        {
            // Supply the same hash explicitly so the length of the run
            // does not depend on finding any particular pair of terms.
            let mut shard = shards[0].write().unwrap_or_else(|e| e.into_inner());
            for i in 0..=crate::scope::CROWD {
                let other = Eterm::small(i as i64);
                let object = make_tuple(&mut f, &[Eterm::OK, other]);
                assert!(shard.put(hash, other.0, object.0, false, false));
                tab.size.add(1);
            }
        }
        let mut call = |op: fn(&mut Process, &[Eterm]) -> crate::bif::BifResult, args: &[Eterm]| {
            for turn in 0..4 * crate::scope::CROWD {
                p.ctx.reds_left = 1;
                match op(&mut p, args) {
                    Err(e) if e.is_trap() => continue,
                    result => {
                        assert!(turn >= crate::scope::CROWD);
                        return result.unwrap();
                    }
                }
            }
            panic!("cluster scan did not advance");
        };
        assert_eq!(call(ets_member, &[id, key]), Eterm::FALSE);
        assert_eq!(call(ets_insert, &[id, row]), Eterm::TRUE);
        assert_eq!(call(ets_member, &[id, key]), Eterm::TRUE);
        assert!(heap::eq_exact(call(ets_lookup, &[id, key]).head().0, row.0));
        assert!(heap::eq_exact(call(ets_take, &[id, key]).head().0, row.0));
        assert_eq!(call(ets_member, &[id, key]), Eterm::FALSE);
        assert_eq!(call(ets_insert_new, &[id, row]), Eterm::TRUE);
        assert_eq!(call(ets_insert_new, &[id, row]), Eterm::FALSE);
        let one = Eterm::small(1);
        let delta = make_tuple(&mut f, &[one, one]);
        assert_eq!(call(ets_update_element, &[id, key, delta]), Eterm::TRUE);
        assert_eq!(call(ets_update_counter, &[id, key, delta]), Eterm::small(2));
        assert_eq!(call(ets_lookup_element, &[id, key, one]), Eterm::small(2));
        assert_eq!(call(ets_next, &[id, key]), crate::atom::atom("$end_of_table"));
        let updated = make_tuple(&mut f, &[Eterm::small(2), key]);
        assert_eq!(call(ets_delete_object, &[id, updated]), Eterm::TRUE);
        assert_eq!(call(ets_member, &[id, key]), Eterm::FALSE);
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn hash_read_checks_both_index_generation_and_row_identity() {
        let mut f = HeapFrag::new();
        let tab = table(TableType::Set, 9_700_073, None);
        let id = tid_term(&tab, &mut f).0;
        let words = vec![Eterm::OK; 8192];
        let key = make_tuple(&mut f, &words);
        let query = make_tuple(&mut f, &words);
        let old = make_tuple(&mut f, &[Eterm::FALSE, key]);
        let new = make_tuple(&mut f, &[Eterm::TRUE, query]);
        for change in 0..4 {
            tab.insert(tab.owner(), &[old.0]).unwrap();
            let mut batch = Batch::group(tab.tid, query, GroupOp::Field(0));
            for _ in 0..10_000 {
                assert_eq!(batch.step(id, tab.owner(), false, &mut 1), Ok(None));
                if batch.group.as_ref().unwrap().live.is_pinned() {
                    break;
                }
            }
            assert!(batch.group.as_ref().unwrap().live.is_pinned());
            assert_eq!(tab.read_size(), Ok(1));
            match change {
                0 => {}
                1 => tab.delete(tab.owner(), key.0).unwrap(),
                2 => tab.delete_all_objects(tab.owner()).unwrap(),
                _ => {
                    tab.delete(tab.owner(), key.0).unwrap();
                    while !batch.exit(&mut 1) {}
                    break;
                }
            }
            tab.insert(tab.owner(), &[new.0]).unwrap();
            assert!(run(&mut batch, &tab, id, false, 1).0);
            let value = if let Some(ticket) = batch.ticket {
                assert_ne!(change, 0);
                let reply = ticket.answer.reply.lock().unwrap();
                reply.as_ref().unwrap().result
            } else {
                assert_eq!(change, 0);
                batch.group.unwrap().reply.result
            };
            assert_eq!(value, Some(Eterm::TRUE));
        }
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn a_long_ordered_probe_can_pause_and_survive_equal_replacements() {
        use crate::bif_ext::ets_lookup_element;
        use crate::process::{Entry, Process};
        let mut p = Process::new(9_700_064, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let mut f = HeapFrag::new();
        let tab = table(TableType::OrderedSet, 9_700_065, None);
        let id = tid_term(&tab, &mut f);
        let owner = tab.owner();
        let mut words = vec![Eterm::OK; 6000];
        let mut key = Eterm::NIL;
        for i in 0..48 {
            words[5999] = Eterm::small(i);
            let term = make_tuple(&mut f, &words);
            let row = make_tuple(&mut f, &[Eterm::FALSE, term]);
            tab.insert(owner, &[row.0]).unwrap();
            if i == 30 {
                key = make_tuple(&mut f, &words);
            }
        }
        let row = make_tuple(&mut f, &[Eterm::TRUE, key]);
        let args = [id, key, Eterm::small(1)];
        let mut paused = 0usize;
        loop {
            p.ctx.reds_left = 1;
            match ets_lookup_element(&mut p, &args) {
                Err(e) if e.is_trap() => {
                    paused += 1;
                    assert!(paused < 50000);
                    assert_eq!(tab.read_size(), Ok(48));
                    if paused.is_multiple_of(32) {
                        tab.insert(owner, &[row.0]).unwrap();
                    }
                }
                result => {
                    assert_eq!(result.unwrap(), Eterm::TRUE);
                    break;
                }
            }
        }
        assert!(paused > 32);
        let Store::Ordered(lock) = &tab.store else { unreachable!() };
        let mut search = search::Search::default();
        assert_eq!(search.live(&mut lock.write().unwrap_or_else(|e| e.into_inner()), key.0, &mut 1), Ok(None));
        let lost = search.pinned_for_test();
        let removed = tab.remove_objects(owner, lost).unwrap().unwrap();
        tab.insert(owner, &[removed.as_slice()[0].term()]).unwrap();
        while !search.advance(&mut 1) {}
        assert_eq!(search.live(&mut lock.write().unwrap_or_else(|e| e.into_inner()), key.0, &mut 1), Err(EtsError::Rebuild));
        assert!(search.discard(&mut Cleanup::default(), &mut 2, BYTES_PER_RED));
        delete_table(&tab, owner).unwrap();
    }

    #[test]
    fn small_rows_count_each_release_even_at_the_end_of_a_slice() {
        use crate::account::{blocks, switch, Account, Totals};
        let mut f = HeapFrag::new();
        let short = make_tuple(&mut f, &[Eterm::OK]);
        let longer = make_tuple(&mut f, &[Eterm::OK; 8]);
        let account = Account::limited(1 << 20);
        let _inside = switch(Some(&account));
        let mut rows: Vec<_> = (0..137).map(|n| {
            OwnedTerm::copy_row(if n % 2 == 0 { short.0 } else { longer.0 })
        }).collect();
        let mut cleanup = Cleanup::default();
        let mut budget = 131;
        assert!(!hashed::drain_rows(&mut rows, &mut cleanup, &mut budget, BYTES_PER_RED));
        assert_eq!((rows.len(), budget), (6, 0));
        let bytes = rows.iter().map(|row| row.heap_words() as u64 * 8).sum();
        assert_eq!(blocks(account.lines()), Totals { bytes, count: 6, calls: 137, frees: 131 });
        assert!(hashed::drain_rows(&mut rows, &mut cleanup, &mut 32, BYTES_PER_RED));
        assert_eq!(blocks(account.lines()), Totals { bytes: 0, count: 0, calls: 137, frees: 137 });
    }

    #[test]
    fn a_single_probe_can_insert_and_count_without_publishing_work() {
        use crate::bif_ext::{ets_insert, ets_update_counter};
        use crate::process::{Entry, Process};
        let mut p = Process::new(9_700_094, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let mut f = HeapFrag::new();
        let tab = new_table(Eterm::OK.0, TableOpts::default(), p.pid().0).unwrap();
        let id = tid_term(&tab, &mut f);
        let bytes = rt_heap::make_binary(&mut f, &[7; 256]);
        let key = rt_heap::make_sub_binary(&mut f, bytes, 8, 144);
        let equal = rt_heap::make_binary(&mut f, &[7; 18]);
        let tuple = make_tuple(&mut f, &[equal, Eterm::TRUE]);
        for (a, b) in [(key, equal), (tuple, make_tuple(&mut f, &[key, Eterm::TRUE]))] {
            let row = make_tuple(&mut f, &[a, Eterm::small(1)]);
            let args = [id, b, Eterm::small(1)];
            let error = ets_update_counter(&mut p, &args).unwrap_err();
            assert!(!error.is_trap() && error.reason == Eterm::BADARG);
            assert_eq!(ets_insert(&mut p, &[id, row]).unwrap(), Eterm::TRUE);
            assert_eq!(ets_update_counter(&mut p, &args).unwrap(), Eterm::small(2));
            assert!(p.trap.is_none());
        }
        let large = rt_heap::make_binary(&mut f, &vec![9; crate::scope::WIDE_BYTES + 1]);
        let row = make_tuple(&mut f, &[large, Eterm::TRUE]);
        assert_eq!(tab.insert_one::<true>(tab.owner(), row.0, false), Err(EtsError::Rebuild));
        assert_eq!(tab.size(), 2);
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn missing_field_charges_the_examined_rows_including_the_bad_one() {
        let mut f = HeapFrag::new();
        let short = make_tuple(&mut f, &[Eterm::OK]);
        let full = make_tuple(&mut f, &[Eterm::OK, Eterm::TRUE]);
        let rows = [full, short, full, full].map(|row| OwnedTerm::copy_row(row.0));
        let mut reply = Reply { result: Some(Eterm::NIL), ..Reply::default() };
        let mut left = rows.len();
        let mut budget = 4;
        assert_eq!(reply.read(&rows, &mut left, Some(1), &mut budget), Err(EtsError::Badarg));
        assert_eq!(budget, 1);
    }

    #[test]
    fn full_row_chunks_do_not_grow_to_hold_list_cells() {
        let mut f = HeapFrag::new();
        let tuple = make_tuple(&mut f, &vec![Eterm::OK; 8192]);
        let rows: Vec<_> = (0..3).map(|_| OwnedTerm::copy_row(tuple.0)).collect();
        // Use the allocator's rounded sizes, including fragment headers.
        let bytes = |reply: &Reply| reply.fragments.iter().map(HeapFrag::allocated_bytes).sum::<usize>();
        let row_bytes = Copying::default().step(tuple, false, &mut 16384).unwrap().unwrap().frag.allocated_bytes();
        let cons_bytes = HeapFrag::with_capacity(2 * BLOCK).allocated_bytes();
        let mut reply = Reply { result: Some(Eterm::NIL), ..Reply::default() };
        let mut left = rows.len();
        while !reply.read(&rows, &mut left, None, &mut 7).unwrap() {}
        assert_eq!(bytes(&reply), rows.len() * row_bytes + cons_bytes);
        assert_eq!(reply.result.unwrap().list_iter().count(), rows.len());
        for selected in [Selected::Pair(tuple, 0), Selected::Row(tuple)] {
            let mut batch = Batch::group(0, tuple, GroupOp::Lookup);
            let group = batch.group.as_mut().unwrap();
            group.selected = Some(selected);
            while !group.selected(&mut 7).unwrap() {}
            assert!(bytes(&group.reply) <= row_bytes + cons_bytes);
        }
    }

    #[test]
    fn suspended_readers_hold_the_original_tuple_and_follow_only_equivalent_keys() {
        use crate::bif_ext::{ets_take, ets_update_counter};
        use crate::process::{Entry, Process};
        let mut f = HeapFrag::new();
        let a = make_list(&mut f, &vec![Eterm::OK; 1024]);
        let b = make_list(&mut f, &vec![Eterm::OK; 1024]);
        let one = make_tuple(&mut f, &[Eterm::small(1), a]);
        let two = make_tuple(&mut f, &[Eterm::small(2), b]);
        let tab = table(TableType::OrderedSet, 9_700_063, None);
        let id = tid_term(&tab, &mut f);
        let owner = tab.owner();
        let Store::Ordered(tree) = &tab.store else { unreachable!() };
        let hold = || {
            let mut tree = tree.write().unwrap_or_else(|e| e.into_inner());
            let mut entry = tree.entries.first_entry().unwrap();
            let key = entry.key().term();
            entry.get_mut().pin(key)
        };
        tab.insert(owner, &[one.0]).unwrap();
        let first = hold();
        let key = first.current_key().unwrap();
        tab.insert(owner, &[two.0]).unwrap();
        let second = hold();
        assert_ne!(first.current_key(), Some(key));
        assert_eq!(first.current_key(), second.current_key());
        assert!(heap::eq_exact(first.term(), one.0));
        let mut p = Process::new(9_700_062, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let inc = make_tuple(&mut f, &[Eterm::small(1), Eterm::small(1)]);
        let mut invoke = |call: fn(&mut Process, &[Eterm]) -> crate::bif::BifResult, args: &[Eterm]| {
            for _ in 0..8192 {
                p.ctx.reds_left = 1;
                match call(&mut p, args) {
                    Err(e) if e.is_trap() => continue,
                    result => return result.unwrap(),
                }
            }
            panic!("operation did not finish")
        };
        assert_eq!(invoke(ets_update_counter, &[id, b, inc]), Eterm::small(3));
        assert!(heap::eq_exact(second.term(), two.0));
        let third = hold();
        let taken = invoke(ets_take, &[id, a]);
        assert!(taken.tail().is_nil());
        assert_ne!(taken.head().0, third.term());
        assert!(heap::eq_exact(taken.head().0, third.term()));
        tab.insert(owner, &[one.0]).unwrap();
        assert_eq!(first.current_key(), None);
        assert_eq!(second.current_key(), None);
        assert_eq!(third.current_key(), None);
        delete_table(&tab, owner).unwrap();
        for pin in [first, second, third] {
            let mut cleanup = Cleanup::default();
            cleanup.row(pin.release().unwrap());
            while !cleanup.finish(&mut 1, BYTES_PER_RED) {}
        }
    }

    #[test]
    fn equivalent_replacements_redirect_the_ordered_key_to_the_new_row() {
        let mut f = HeapFrag::new();
        let small = Eterm::small(1);
        let float = rt_heap::make_float(&mut f, 1.0);
        let bytes = vec![0x33; 128 * 1024];
        let a = rt_heap::make_binary(&mut f, &bytes);
        let b = rt_heap::make_binary(&mut f, &bytes);
        assert_ne!(a, b);
        for (old, new) in [(small, float), (a, b)] {
            let tab = table(TableType::OrderedSet, 9_700_051, None);
            let id = tid_term(&tab, &mut f);
            let owner = tab.owner();
            let before = make_tuple(&mut f, &[Eterm::FALSE, old]);
            let after = make_tuple(&mut f, &[Eterm::TRUE, new]);
            tab.insert(owner, &[before.0]).unwrap();
            let (ok, _) = run(&mut Batch::new(after), &tab, id.0, false, 1);
            assert!(ok);
            // Check the actual stored word as well as the externally
            // visible value. Two independent binaries compare equal.
            let Store::Ordered(tree) = &tab.store else { unreachable!() };
            {
                let guard = tree.read().unwrap_or_else(|e| e.into_inner());
                let (word, row) = guard.first_key_value().unwrap();
                assert_eq!(word.term(), row.tuple_elem(1).unwrap());
            }
            let mut h = Heap::new();
            let first = tab.first(owner, &mut h).unwrap().unwrap();
            assert!(heap::eq_exact(first, new.0));
            let next = tab.next(owner, Eterm::small(0).0, &mut h).unwrap().unwrap();
            assert!(heap::eq_exact(next, new.0));
            for rows in [tab.lookup(owner, old.0, &mut h).unwrap(), tab.take(owner, old.0, &mut h).unwrap()] {
                assert_eq!(rows.len(), 1);
                assert!(heap::eq_exact(rows[0], after.0));
            }
            assert_eq!(tab.size(), 0);
            delete_by_id(id.0, owner).unwrap();
        }
    }

    #[test]
    fn counter_reply_delivery_can_pause_or_be_abandoned_after_commit() {
        use crate::process::{Entry, Process};
        let mut f = HeapFrag::new();
        let mut p = Process::new(9_700_052, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let tab = table(TableType::Set, 9_700_053, None);
        let key = Eterm::small(42);
        let id = tid_term(&tab, &mut f);
        let row = make_tuple(&mut f, &[Eterm::small(0), key]);
        let inc = make_tuple(&mut f, &[Eterm::small(1), Eterm::small(1)]);
        let count = 4 * BLOCK + 1;
        let ops = make_list(&mut f, &vec![inc; count]);
        tab.insert(tab.owner(), &[row.0]).unwrap();
        let mut first = Batch::counters(ops, key, None);
        assert!(run(&mut first, &tab, id.0, false, 1).0);
        for _ in 0..4 {
            assert!(first.deliver(&mut p, &mut 1).is_none());
        }
        let list = first.deliver(&mut p, &mut 1).unwrap().unwrap();
        assert!(list.list_iter().eq((1..=count as i64).map(Eterm::small)));
        let mut second = Batch::counters(ops, key, None);
        assert!(run(&mut second, &tab, id.0, false, 1).0);
        assert!(second.deliver(&mut p, &mut 1).is_none());
        assert!(!second.exit(&mut 1));
        assert!((0..100).any(|_| second.exit(&mut 1)));
        let mut out = Heap::new();
        let final_row = tab.lookup(tab.owner(), key.0, &mut out).unwrap()[0];
        assert_eq!(Eterm(final_row).tuple_elems()[0], Eterm::small((2 * count) as i64));
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn wide_updates_commit_all_fields_or_none_with_one_credit() {
        use crate::bif_ext::{ets_update_counter, ets_update_element};
        use crate::process::{Entry, Process};
        let mut f = HeapFrag::new();
        let key = Eterm::small(17);
        let width = 1024;
        let default = make_tuple(&mut f, &vec![Eterm::small(0); width]);
        let mut pairs = Vec::new();
        for pos in (1..=width).filter(|&p| p != 2) {
            pairs.push(make_tuple(&mut f, &[Eterm::small(pos as i64), Eterm::small(3)]));
        }
        let good = make_list(&mut f, &pairs);
        pairs.push(make_tuple(&mut f, &[Eterm::small(width as i64 + 1), Eterm::small(99)]));
        let bad = make_list(&mut f, &pairs);
        for ty in [TableType::Set, TableType::OrderedSet] {
            let mut p = Process::new(9_700_048, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
            let tab = table(ty, 9_700_049, None);
            let id = tid_term(&tab, &mut f);
            let mut invoke = |fun: fn(&mut Process, &[Eterm]) -> crate::bif::BifResult, args: &[Eterm]| {
                for turns in 1..20_000 {
                    p.ctx.reds_left = 1;
                    let result = fun(&mut p, args);
                    if !result.as_ref().is_err_and(|e| e.is_trap()) {
                        assert!(turns >= width.div_ceil(FIELDS_PER_RED), "{ty:?} completed after {turns} turns");
                        return result;
                    }
                }
                panic!("no progress")
            };
            assert_eq!(invoke(ets_update_element, &[id, key, good]).unwrap(), Eterm::FALSE);
            assert_eq!(invoke(ets_update_counter, &[id, key, Eterm::small(1), default]).unwrap(), Eterm::small(1));
            assert_eq!(invoke(ets_update_element, &[id, key, good]).unwrap(), Eterm::TRUE);
            let words = tab.memory_words();
            assert!(invoke(ets_update_element, &[id, key, bad]).is_err());
            assert!(invoke(ets_update_counter, &[id, key, bad]).is_err());
            assert_eq!(words, tab.memory_words());
            let list = invoke(ets_update_counter, &[id, key, good]).unwrap();
            assert_eq!(heap::list_to_vec(list.0).unwrap(), vec![heap::small(6); width - 1]);
            let mut h = Heap::new();
            let rows = tab.lookup(tab.owner(), key.0, &mut h).unwrap();
            let mut expected = vec![Eterm::small(6); width];
            expected[1] = key;
            assert_eq!(Eterm(rows[0]).tuple_elems(), &expected);
            delete_by_id(id.0, tab.owner()).unwrap();
        }
    }

    #[test]
    fn a_reader_spends_its_own_reductions_only_when_it_gets_the_work() {
        use crate::process::{Entry, Process};
        let mut p = Process::new(9_700_032, Entry::Rust(None), 233, crate::asm_ctx::alloc_stack(65536));
        let tab = table(TableType::OrderedSet, 9_700_031, None);
        let mut f = HeapFrag::new();
        let id = tid_term(&tab, &mut f);
        let mut op = Batch::new(rows(&mut f, 2048, Eterm::NIL));
        assert_eq!(op.step(id.0, tab.owner(), false, &mut 2049), Ok(None));
        let Store::Ordered(tree) = &tab.store else { unreachable!() };
        let physical = || tree.read().unwrap_or_else(|e| e.into_inner()).len();
        let before = physical();
        let read = |p: &mut Process| crate::bif_ext::ets_member(p, &[id, Eterm::small(0)]);
        p.ctx.reds_left = 1;
        let other = tab.pending.lock().unwrap();
        assert!(read(&mut p).is_err_and(|e| e.is_trap()));
        assert_eq!(p.ctx.reds_left, 1);
        assert_eq!(physical(), before);
        drop(other);
        assert!(read(&mut p).is_err_and(|e| e.is_trap()));
        assert_eq!(p.ctx.reds_left, 0);
        assert_eq!(physical(), before + 1);
        assert!(run(&mut op, &tab, id.0, false, 47).0);
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn memory_matches_a_full_walk_after_writes_and_rebuilds() {
        fn check(tab: &Table) {
            let (mut count, mut words) = (0, 0);
            tab.fold(|item| {
                count += 1;
                words += item.heap_words() + 4;
            }).unwrap();
            assert_eq!(tab.statistics(), Ok((count, words)));
            assert_eq!(tab.memory_words(), words);
        }

        for ty in [TableType::Set, TableType::Bag, TableType::DuplicateBag, TableType::OrderedSet] {
            let mut f = HeapFrag::new();
            let opts = TableOpts { ty, ..Default::default() };
            let tab = new_table(Eterm::OK.0, opts, Eterm::from_pid(9_700_027).0).unwrap();
            let id = tid_term(&tab, &mut f).0;
            let who = tab.owner();
            let mut input = Eterm::NIL;
            for i in 0..2048 {
                let item = make_tuple(&mut f, &[Eterm::small(i), Eterm::small(2)]);
                input = make_cons(&mut f, item, input);
            }
            let mut batch = Batch::new(input);
            let mut budget = 2048 + 10;
            assert_eq!(batch.step(id, who, false, &mut budget), Ok(None));
            assert_eq!(tab.statistics(), Err(EtsError::Busy));
            assert_eq!(tab.memory_words(), 0);
            assert!(run(&mut batch, &tab, id, false, 47).0);
            check(&tab);
            let original = tab.statistics().unwrap();
            let mut conflict = Eterm::NIL;
            for i in 0..512 {
                let key = if i == 0 { 0 } else { 4096 + i };
                let row = make_tuple(&mut f, &[Eterm::small(key), Eterm::OK]);
                conflict = make_cons(&mut f, row, conflict);
            }
            let mut rejected = Batch::new(conflict);
            let mut polls = 0;
            while rejected.step(id, who, true, &mut 13).unwrap().is_none() {
                if tab.state.load(AO::Acquire) == BUSY {
                    assert_eq!((tab.size(), tab.memory_words()), original);
                    polls += 1;
                }
            }
            assert!(polls > 2);
            assert_eq!(rejected.ticket.unwrap().answer.done.get(), Some(&Ok(false)));
            assert_eq!(tab.statistics(), Ok(original));
            check(&tab);
            for i in 0..1600 {
                tab.delete(who, Eterm::small(i).0).unwrap();
            }
            check(&tab);
            // The next new key compacts a hashed table. Replace rows with
            // different sizes and revive deleted keys in a repeatable order.
            let mut seed = 19u32;
            let wide = make_tuple(&mut f, &[Eterm::OK; 43]);
            for i in 0..4096 {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                let key = Eterm::small(2048 + ((seed >> 8) % 127) as i64);
                let value = if seed & 256 == 0 { wide } else { Eterm::small(3) };
                let row = make_tuple(&mut f, &[key, value]);
                match seed >> 29 {
                    0 => tab.delete(who, key.0).unwrap(),
                    1 => tab.delete_object(who, row.0).unwrap(),
                    2 if matches!(ty, TableType::Set | TableType::OrderedSet) => {
                        tab.update_element(who, key.0, Some(&[(2, value.0)]), None).unwrap();
                    }
                    3 => { tab.insert_new(who, &[row.0]).unwrap(); }
                    _ => tab.insert(who, &[row.0]).unwrap(),
                }
                if i % 59 == 0 {
                    check(&tab);
                }
            }
            check(&tab);
            tab.delete_all_objects(who).unwrap();
            check(&tab);
            if matches!(ty, TableType::Set | TableType::OrderedSet) {
                let k = Eterm::small(1);
                let row = make_tuple(&mut f, &[k, wide]);
                tab.insert(who, &[row.0]).unwrap();
                check(&tab);
                let row = make_tuple(&mut f, &[k, Eterm::small(heap::MAX_SMALL)]);
                let mut cursor = tab.scan_cursor(None, false);
                let mut budget = 128;
                assert_eq!(tab.replace_scan_slice(who, &mut cursor, &mut budget, |_| {
                    Some(OwnedTerm::new(row.0))
                }), Ok((1, true)));
                check(&tab);
                let mut out = Heap::new();
                let value = tab.update_counter(who, k.0, heap::small(1), None, &mut out).unwrap();
                assert!(!heap::is_small(value));
                check(&tab);
                tab.update_element(who, k.0, Some(&[(2, wide.0)]), None).unwrap();
                check(&tab);
                if ty == TableType::OrderedSet {
                    let one = rt_heap::make_float(&mut f, 1.0);
                    let row = make_tuple(&mut f, &[one, Eterm::OK]);
                    tab.insert(who, &[row.0]).unwrap();
                    assert_eq!(tab.size(), 1);
                    check(&tab);
                }
            }
            delete_table(&tab, who).unwrap();
        }
    }

    #[test]
    fn the_table_is_bound_after_copying_and_a_bad_row_never_writes() {
        let mut f = HeapFrag::new();
        let name = crate::atom::atom("ets_batch_binding").0;
        let original = table(TableType::Set, 9_700_002, Some(name));
        let who = original.owner();
        let mut op = Batch::new(rows(&mut f, 97, Eterm::NIL));
        let mut budget = 9;
        assert_eq!(op.step(name, who, false, &mut budget), Ok(None));
        delete_table(&original, who).unwrap();
        let tab = table(TableType::Bag, 9_700_003, Some(name));
        let opt = make_tuple(&mut f, &[crate::atom!("protection"), crate::atom!("private")]);
        tab.setopts(tab.owner(), opt.0).unwrap();
        let mut budget = 200;
        assert_eq!(op.step(name, who, false, &mut budget), Err(EtsError::Badarg));
        assert_eq!(tab.size(), 0);
        let short = make_tuple(&mut f, &[Eterm::OK]);
        let mut bad = make_list(&mut f, &[short]);
        bad = rows(&mut f, 97, bad);
        for suffix in [bad, Eterm::OK] {
            let mut op = Batch::new(rows(&mut f, 97, suffix));
            let mut rounds = 0;
            loop {
                let mut budget = 8;
                let answer = op.step(name, tab.owner(), true, &mut budget);
                if answer == Err(EtsError::Badarg) { break }
                assert_eq!(answer, Ok(None));
                assert_eq!(budget, 0);
                rounds += 1;
                assert!(rounds < 100);
            }
            assert!(rounds >= 24 && op.rows.first().is_none());
            assert_eq!(tab.size(), 0);
        }
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn publication_binds_the_current_name_and_key_position() {
        let mut f = HeapFrag::new();
        let name = crate::atom::atom("ets_key_position_rebound").0;
        let old = table(TableType::Set, 9_700_025, Some(name));
        let mut insert = Batch::new(rows(&mut f, 513, Eterm::NIL));
        let mut budget = 512;
        assert_eq!(insert.step(name, old.owner(), false, &mut budget), Ok(None));
        delete_table(&old, old.owner()).unwrap();
        // Key position 1 makes all of these objects share the same key.
        let opts = TableOpts { named_table: true, ..Default::default() };
        let tab = new_table(name, opts, old.owner()).unwrap();
        assert!(run(&mut insert, &tab, name, false, 10).0);
        assert_eq!(tab.read_size(), Ok(1));
        let mut h = Heap::new();
        let got = tab.lookup(tab.owner(), Eterm::OK.0, &mut h).unwrap();
        assert_eq!(Eterm(got[0]).tuple_elems()[1], Eterm::small(512));
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn a_reader_that_passed_check_before_publication_still_waits() {
        let mut f = HeapFrag::new();
        let opts = TableOpts {
            write_concurrency: WriteConcurrency::On, decentralized_counters: true,
            ..Default::default()
        };
        let tab = new_table(Eterm::OK.0, opts, Eterm::from_pid(9_700_026).0).unwrap();
        let id = tid_term(&tab, &mut f).0;
        let mut list = Eterm::NIL;
        for k in 0..4096 {
            let row = make_tuple(&mut f, &[Eterm::small(k)]);
            list = make_cons(&mut f, row, list);
        }
        tab.check(tab.owner(), false).unwrap();
        let mut op = Batch::new(list);
        let mut budget = 4096 + 100;
        assert_eq!(op.step(id, tab.owner(), false, &mut budget), Ok(None));
        let Store::Hashed { shards, .. } = &tab.store else { unreachable!() };
        let read = shards[0].read().unwrap_or_else(|e| e.into_inner());
        assert!(matches!(tab.live(read), Err(EtsError::Busy)));
        // One observer drops its reference mid-operation. The next one
        // uses the table's cursor, and no observer gets a partial count.
        let helper = tab.clone();
        assert_eq!(helper.read_size(), Err(EtsError::Busy));
        helper.help(&mut 32);
        drop(helper);
        assert_eq!(tab.memory_words(), 0);
        let mut cursor = tab.scan_cursor(None, false);
        let mut left = 64;
        assert_eq!(tab.visit_slice(&mut cursor, false, &mut left, |_| panic!("partial batch")), Ok(false));
        for _ in 0..10_000 {
            match tab.read_size() {
                Ok(4096) => break,
                Err(EtsError::Busy) => tab.help(&mut 64),
                other => panic!("partial count: {other:?}"),
            }
        }
        assert_eq!(tab.read_size(), Ok(4096));
        let mut words = 0;
        tab.fold(|item| words += item.heap_words() + 4).unwrap();
        assert_eq!(tab.statistics(), Ok((4096, words)));
        assert!(op.exit(&mut budget));
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn the_initiator_can_exit_before_or_after_publication() {
        let mut f = HeapFrag::new();
        let tab = table(TableType::Set, 9_700_004, None);
        let id = tid_term(&tab, &mut f).0;
        let list = rows(&mut f, 1024, Eterm::NIL);
        for before in [true, false] {
            let mut op = Batch::new(list);
            let mut budget = if before { 1000 } else { 1030 };
            assert_eq!(op.step(id, tab.owner(), false, &mut budget), Ok(None));
            let mut turns = 0;
            loop {
                let mut budget = 17;
                if op.exit(&mut budget) { break }
                turns += 1;
                assert_eq!(budget, 0);
                assert!(turns < 2000);
            }
            assert!(turns >= 58);
            assert_eq!(tab.read_size(), Ok(if before { 0 } else { 1024 }));
        }
        delete_table(&tab, tab.owner()).unwrap();
    }

    #[test]
    fn deletion_and_owner_exit_finish_insert_new_before_reusing_the_name() {
        let name = crate::atom::atom("ets_deleting_batch").0;
        let mut f = HeapFrag::new();
        let list = rows(&mut f, 2048, Eterm::NIL);
        let last = make_tuple(&mut f, &[Eterm::OK, Eterm::small(2047)]);
        for exiting in [false, true] {
            for conflict in [true, false] {
                let tab = table(TableType::Set, 9_700_005, Some(name));
                let owner = tab.owner();
                let caller = Eterm::from_pid(9_700_006).0;
                if conflict {
                    tab.insert(owner, &[last.0]).unwrap();
                }
                let mut op = Batch::new(list);
                let mut budget = 2049;
                assert_eq!(op.step(name, caller, true, &mut budget), Ok(None));
                assert_eq!(tab.state.load(AO::Acquire), BUSY);
                assert_eq!(whereis_ref(name).unwrap().tid, tab.tid);
                assert_eq!(tab.member(caller, Eterm::small(0).0), Err(EtsError::Busy));
                assert_eq!(tab.read_size(), Err(EtsError::Busy));
                let mut waits = 0;
                loop {
                    if exiting {
                        match exit_table(owner).unwrap() {
                            ExitTable::Pending(t) => {
                                let mut credits = 64;
                                t.help(&mut credits);
                            }
                            ExitTable::Delete(_) => break,
                            ExitTable::Transfer(..) => panic!("no heir"),
                        }
                    } else {
                        match begin_delete_table(&tab, owner) {
                            Ok(Some(_)) => break,
                            Err(EtsError::Busy) => tab.help(&mut 64),
                            _ => panic!("table must stay registered until done"),
                        }
                    }
                    waits += 1;
                    assert!(waits < 1000);
                }
                assert!(waits >= 4);
                let other = table(TableType::OrderedSet, 9_700_005, Some(name));
                let mut budget = 1;
                assert_eq!(op.step(name, caller, true, &mut budget), Ok(Some(!conflict)));
                assert_eq!(other.size(), 0);
                delete_table(&other, owner).unwrap();
            }
        }
    }
}
