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

pub(crate) struct Batch {
    tail: Eterm,
    minimum: usize,
    rows: Rows,
    invalid: bool,
    ticket: Option<Ticket>,
    counter: Option<Box<Counter>>,
    reserve: Option<u64>,
    group: Option<Box<Group>>,
}

struct Ticket {
    table: Arc<Table>,
    answer: Arc<Completion>,
}

#[derive(Default)]
struct Completion {
    done: OnceLock<bool>,
    values: Mutex<Option<(Eterm, rt_heap::HeapFrag)>>,
    reply: Mutex<Option<Box<Reply>>>,
}

impl Batch {
    pub(crate) fn new(tail: Eterm) -> Self {
        Self { tail, minimum: usize::MAX, rows: Rows::default(), invalid: false, ticket: None, counter: None, reserve: None, group: None }
    }

    pub(crate) fn group(tid: u64, arg: Eterm, op: GroupOp) -> Self {
        let group = Group { tid, arg: OwnedTerm::new(arg.0), op, reply: Reply::default(), frozen: None, walk: None };
        Self { group: Some(Box::new(group)), ..Self::new(Eterm::NIL) }
    }

    pub(crate) fn deliver(&self, p: &mut crate::process::Process, budget: &mut usize) -> Option<Option<Eterm>> {
        let answer = &self.ticket.as_ref().unwrap().answer;
        let mut reply = answer.reply.lock().unwrap_or_else(|e| e.into_inner());
        let reply = reply.as_mut().unwrap();
        reply.consume(budget, |fragment| p.attach_frag(fragment)).then_some(reply.result)
    }

    pub(crate) fn counters(tail: Eterm, key: Eterm, default: Option<Eterm>) -> Self {
        Self { counter: Some(Box::new(Counter::new(key, default))), ..Self::new(tail) }
    }

    pub(crate) fn reserve(key: Eterm) -> Self {
        Self { reserve: Some(key_hash(key.0)), ..Self::new(Eterm::NIL) }
    }

    pub(crate) fn values(self) -> (Eterm, rt_heap::HeapFrag) {
        let answer = self.ticket.unwrap().answer;
        let mut values = answer.values.lock().unwrap_or_else(|e| e.into_inner());
        values.take().expect("completed counter list")
    }

    fn finish(&mut self, budget: &mut usize, bytes_per_credit: usize) -> Option<bool> {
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
            if crate::scope::current().is_ending() {
                return true;
            }
            if self.finish(budget, crate::scheduler::EXIT_BYTES_PER_WORK).is_none() {
                return false;
            }
            let answer = &self.ticket.as_ref().unwrap().answer;
            let mut reply = answer.reply.lock().unwrap_or_else(|e| e.into_inner());
            reply.as_mut().is_none_or(|r| r.consume(budget, drop))
        } else {
            self.discard(budget)
        }
    }

    fn discard(&mut self, budget: &mut usize) -> bool {
        self.rows.drain(budget) && self.counter.as_mut().is_none_or(|c| c.ops.drain(budget))
    }

    pub(crate) fn step(
        &mut self, id: Term, caller: Term, only_new: bool, budget: &mut usize,
    ) -> Result<Option<bool>, EtsError> {
        if self.ticket.is_some() {
            return Ok(self.finish(budget, BYTES_PER_RED));
        }
        while !self.invalid && *budget > 0 && !self.tail.is_nil() {
            if let Some(counter) = &mut self.counter {
                if !self.tail.is_cons() || !counter.push(self.tail.head()) {
                    self.invalid = true;
                    break;
                }
                self.tail = self.tail.tail();
                *budget -= 1;
                continue;
            }
            let row = if self.tail.is_cons() {
                let row = self.tail.head();
                self.tail = self.tail.tail();
                row
            } else if self.rows.first().is_none() && self.tail.is_tuple() {
                // One tuple whose insertion would grow a large shard.
                core::mem::replace(&mut self.tail, Eterm::NIL)
            } else {
                self.invalid = true;
                break;
            };
            if !row.is_tuple() {
                self.invalid = true;
                break;
            }
            self.minimum = self.minimum.min(row.tuple_elems().len());
            let owned = OwnedTerm::copy_row(row.0);
            *budget = budget.saturating_sub(1 + owned.heap_words() / 16);
            if crate::scope::current().is_ending() {
                return Ok(None);
            }
            self.rows.push(owned);
        }
        if *budget == 0 || crate::scope::current().is_ending() {
            return Ok(None);
        }
        if !self.invalid {
            match self.publish(id, caller, only_new, budget) {
                Ok(()) => return Ok(self.finish(budget, BYTES_PER_RED)),
                // Do not carry a group chosen on an old table across
                // name reuse. Retry at the BIF gate after helping.
                Err(EtsError::Busy) if self.group.is_some() => return Err(EtsError::Busy),
                Err(EtsError::Busy) => return Ok(None),
                Err(_) => self.invalid = true,
            }
        }
        if self.discard(budget) {
            Err(EtsError::Badarg)
        } else {
            Ok(None)
        }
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
            table.check(caller, self.group.as_ref().is_none_or(|g| matches!(g.op, GroupOp::Delete)))?;
            if self.minimum < table.opts.keypos || self.counter.as_ref().is_some_and(|counter|
                !matches!(table.opts.ty, TableType::Set | TableType::OrderedSet)
                    || counter.default.as_ref().is_some_and(|d| !is_object(d.term(), table.opts.keypos))
            ) {
                return Err(EtsError::Badarg);
            }
            let answer = Arc::new(Completion::default());
            let single = self.rows.0.len() == 1 && self.rows.0.front().unwrap().len() == 1;
            self.ticket = Some(Ticket { table: table.clone(), answer: answer.clone() });
            *table.pending.lock().unwrap_or_else(|e| e.into_inner()) = Some(Box::new(Work {
                answer,
                rows: core::mem::take(&mut self.rows),
                reserve: self.reserve,
                counter: self.counter.take(),
                group: self.group.take(),
                checking: only_new.then(Checking::default),
                conflict: false,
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
                let _ = work.answer.done.set(!work.conflict);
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
    reserve: Option<u64>,
    counter: Option<Box<Counter>>,
    conflict: bool,
    rebuild: Option<(usize, hashed::Rebuild)>,
    moving: Option<VecDeque<OwnedTerm>>,
    bag: Option<Bag>,
    group: Option<Box<Group>>,
}

impl Work {
    pub(super) fn discard(&mut self, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if !drain_moving(&mut self.moving, budget, bytes_per_credit)
            || self.group.as_mut().is_some_and(|g| !g.discard(budget, bytes_per_credit))
        {
            return false;
        }
        self.rows.drain(budget)
            && self.counter.as_mut().is_none_or(|c| c.ops.drain(budget))
            && self.checking.as_mut().is_none_or(|check| check.done.drain(budget))
            && self.bag.as_mut().is_none_or(|bag| bag.drain(budget))
            && self.rebuild.as_mut().is_none_or(|(_, rebuild)| rebuild.discard(budget, bytes_per_credit))
    }

    fn step(&mut self, table: &Table, budget: &mut usize, bytes_per_credit: usize) -> bool {
        let keypos = table.opts.keypos;
        while *budget != 0 {
            if self.conflict {
                return self.discard(budget, bytes_per_credit);
            }
            if let Some(group) = &mut self.group {
                match group.step(table, budget, bytes_per_credit) {
                    Ok(true) => {
                        let reply = Box::new(core::mem::take(&mut group.reply));
                        *self.answer.reply.lock().unwrap_or_else(|e| e.into_inner()) = Some(reply);
                        return true;
                    }
                    Ok(false) => return false,
                    Err(_) => self.conflict = true,
                }
                continue;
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
                if !rebuild.step(&mut shard, budget) {
                    return false;
                }
                drop(shard);
                if !rebuild.release_slots(budget, bytes_per_credit) {
                    return false;
                }
                self.rebuild = None;
                continue;
            }
            if let Some(hash) = self.reserve.take() {
                // A default row in an update can need room too. Finish
                // maintenance first, then retry the update from the gate.
                if let Store::Hashed { shards, .. } = &table.store {
                    let index = shard_of(hash, shards.len());
                    let mut shard = shards[index].write().unwrap_or_else(|e| e.into_inner());
                    if shard.defer(1) {
                        let Some(rebuild) = shard.start_rebuild() else { return false };
                        self.rebuild = Some((index, rebuild));
                    }
                }
                continue;
            }
            if let Some(counter) = &mut self.counter {
                match counter.step(table, budget) {
                    Ok(Some(obj)) => {
                        self.rows.push(obj);
                        let c = self.counter.take().unwrap();
                        let list = c.results.finish(Eterm::NIL);
                        *self.answer.values.lock().unwrap_or_else(|e| e.into_inner()) = Some((list, c.heap));
                    }
                    Ok(None) => return false,
                    Err(_) => self.conflict = true,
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
            *budget = budget.saturating_sub(1 + obj.heap_words() / 16);
            match &table.store {
                Store::Ordered(tree) => {
                    let mut tree = tree.write().unwrap_or_else(|e| e.into_inner());
                    if self.checking.is_some() {
                        let exists = tree.contains(KeyRef::<Equal>::new(&key));
                        drop(tree);
                        self.checked(exists);
                        continue;
                    }
                    let old = tree.replace(OrderedEntry::from_owned(self.rows.take_front().unwrap(), keypos));
                    drop(tree);
                    drop(old);
                }
                Store::Hashed { shards, bag, .. } => {
                    let hash = key_hash(key);
                    let index = shard_of(hash, shards.len());
                    let mut shard = shards[index].write().unwrap_or_else(|e| e.into_inner());
                    if self.checking.is_some() {
                        let exists = shard.contains(hash, key);
                        drop(shard);
                        self.checked(exists);
                        continue;
                    }
                    if shard.needs_space(1) && shard.slot_for_key(hash, key).is_none() {
                        let Some(rebuild) = shard.start_rebuild() else { return false };
                        self.rebuild = Some((index, rebuild));
                        continue;
                    }
                    if self.moving.is_none() {
                        if let Some(seen) = &mut self.bag {
                            match seen.unique(&shard, hash, key, keypos, obj.term(), budget) {
                                None => return false,
                                Some(false) => {
                                    drop(shard);
                                    self.rows.take_front();
                                    continue;
                                }
                                Some(true) => {}
                            }
                        }
                    }
                    if *bag && !grow_values(&mut self.moving, &mut shard, hash, key, budget) {
                        return false;
                    }
                    let word = obj.term();
                    let added = shard.put_with(hash, key, word, || self.rows.take_front().unwrap(), *bag, true);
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
            self.conflict = true;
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
    hash: u64, key: Term, budget: &mut usize,
) -> bool {
    let Some(mut values) = shard.edit_slot(hash, key) else { return true };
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
    Field(usize),
    Delete,
    Slot(usize),
    Neighbor { after: bool, lookup: bool },
}

// Only the initiating process attaches these fragments. Build from the
// tail and hand them over in that same order so every cross-fragment
// reference points at storage which the process already owns.
#[derive(Default)]
struct Reply {
    result: Option<Eterm>,
    fragments: LinkedList<rt_heap::HeapFrag>,
    filled: usize,
}

impl Reply {
    fn consume(&mut self, budget: &mut usize, mut consume: impl FnMut(rt_heap::HeapFrag)) -> bool {
        while *budget != 0 {
            let Some(fragment) = self.fragments.pop_front() else { break };
            *budget -= 1;
            consume(fragment);
        }
        self.fragments.is_empty()
    }
}

struct Group {
    tid: u64,
    arg: OwnedTerm,
    op: GroupOp,
    reply: Reply,
    frozen: Option<Frozen>,
    walk: Option<ScanCursor>,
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

impl Group {
    fn walk(&mut self, table: &Table, budget: &mut usize) -> Result<bool, EtsError> {
        let end = || crate::atom::atom("$end_of_table");
        if self.walk.is_none() {
            self.reply.result = Some(Eterm::NIL);
            self.walk = Some(match (&table.store, self.op) {
                (Store::Hashed { shards, .. }, GroupOp::Slot(shard)) => {
                    let s = shards[shard].read().unwrap_or_else(|e| e.into_inner());
                    ScanCursor::Hashed { shard, slot: s.slot_count(), object: 0 }
                }
                (Store::Ordered(_), GroupOp::Slot(_)) => ScanCursor::Ordered { last_key: None },
                (Store::Hashed { shards, .. }, GroupOp::Neighbor { after, .. }) => {
                    let (shard, slot) = if after {
                        let key = self.arg.term();
                        let hash = key_hash(key);
                        let i = shard_of(hash, shards.len());
                        let s = shards[i].read().unwrap_or_else(|e| e.into_inner());
                        (i, s.slot_for_key(hash, key).ok_or(EtsError::Badarg)? + 1)
                    } else {
                        (0, 0)
                    };
                    ScanCursor::Hashed { shard, slot, object: 0 }
                }
                _ => unreachable!(),
            });
        }
        match (&table.store, self.walk.as_mut().unwrap(), &mut self.op) {
            (Store::Hashed { shards, .. }, ScanCursor::Hashed { shard, slot, object }, GroupOp::Slot(_)) => {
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
            (Store::Hashed { shards, .. }, ScanCursor::Hashed { shard, slot, object }, GroupOp::Neighbor { lookup, .. }) => {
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
                    } else {
                        *budget -= 1;
                    }
                    let mut heap = rt_heap::HeapFrag::new();
                    let key = rt_heap::copy_term(Eterm(table.key_of(rows[0].term())?), &mut heap);
                    self.reply.result = Some(if *lookup {
                        rt_heap::make_tuple(&mut heap, &[key, self.reply.result.unwrap()])
                    } else {
                        key
                    });
                    self.reply.fragments.push_back(heap);
                    return Ok(true);
                }
                self.reply.result = Some(end());
                Ok(true)
            }
            (Store::Ordered(tree), ScanCursor::Ordered { last_key }, GroupOp::Slot(left)) => {
                let tree = tree.read().unwrap_or_else(|e| e.into_inner());
                if last_key.is_none() && *left >= tree.len() {
                    if *left > tree.len() {
                        return Err(EtsError::Badarg);
                    }
                    self.reply.result = Some(end());
                    return Ok(true);
                }
                let from = last_key.as_ref().map(OwnedTerm::term);
                let bound = from.as_ref().map_or(Bound::Unbounded, |key| Bound::Excluded(KeyRef::new(key)));
                let mut entries = tree.range::<KeyRef<Equal>, _>((bound, Bound::Unbounded));
                let count = (*left + 1).min(*budget);
                *budget -= count;
                crate::scope::pass_wide(count);
                let entry = entries.nth(count - 1).unwrap();
                if *left >= count {
                    *left -= count;
                    *last_key = Some(OwnedTerm::new(entry.key()));
                    return Ok(false);
                }
                let mut heap = rt_heap::HeapFrag::new();
                self.reply.result = Some(copy_objects(core::slice::from_ref(entry.obj()), &mut heap));
                self.reply.fragments.push_back(heap);
                Ok(true)
            }
            _ => unreachable!(),
        }
    }

    fn step(&mut self, table: &Table, budget: &mut usize, bytes_per_credit: usize) -> Result<bool, EtsError> {
        if matches!(self.op, GroupOp::Neighbor { .. } | GroupOp::Slot(_)) {
            return self.walk(table, budget);
        }
        let Store::Hashed { shards, bag: true, .. } = &table.store else { unreachable!() };
        let key = match self.op {
            GroupOp::Delete => table.key_of(self.arg.term())?,
            _ => self.arg.term(),
        };
        if self.frozen.is_none() {
            let hash = key_hash(key);
            let shard = shard_of(hash, shards.len());
            let found = shards[shard].write().unwrap_or_else(|e| e.into_inner()).detach_group(hash, key);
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
            GroupOp::Delete => Ok(group.filter(self.arg.term(), table, budget, bytes_per_credit)),
            GroupOp::Lookup => self.reply.read(&group.rows, &mut group.cursor, None, budget),
            GroupOp::Field(i) => self.reply.read(&group.rows, &mut group.cursor, Some(i), budget),
            _ => unreachable!(),
        };
        if result != Ok(false) {
            // Even a late bad field must put the entire original group back.
            let group = self.frozen.take().unwrap();
            shards[group.shard].write().unwrap_or_else(|e| e.into_inner())
                .restore_group(group.at, Objs::Many(group.rows, group.words), key);
        }
        result
    }

    fn discard(&mut self, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if let Some(group) = &mut self.frozen {
            if !hashed::drain_rows(&mut group.rows, budget, bytes_per_credit)
                || !drain_moving(&mut group.old, budget, bytes_per_credit)
            {
                return false;
            }
        }
        self.reply.consume(budget, drop)
    }
}

impl Reply {
    fn read(
        &mut self, rows: &[OwnedTerm], cursor: &mut usize, field: Option<usize>, budget: &mut usize,
    ) -> Result<bool, EtsError> {
        while *cursor != 0 && *budget != 0 {
            if self.filled == 0 {
                self.fragments.push_back(rt_heap::HeapFrag::new());
            }
            let fragment = self.fragments.back_mut().unwrap();
            let mut list = self.result.unwrap();
            let count = (*cursor).min(BLOCK - self.filled).min(*budget);
            for _ in 0..count {
                *cursor -= 1;
                *budget -= 1;
                let row = &rows[*cursor];
                let item = match field {
                    None => row.term(),
                    Some(index) => row.tuple_elem(index).ok_or(EtsError::Badarg)?,
                };
                let value = rt_heap::copy_term(Eterm(item), fragment);
                list = rt_heap::make_cons(fragment, value, list);
            }
            self.filled = (self.filled + count) % BLOCK;
            self.result = Some(list);
        }
        Ok(*cursor == 0)
    }
}

impl Frozen {
    // A stable partition, with the rejects in the suffix. No memmove
    // of the remaining rows on each match. Compact a sparse buffer in
    // slices just as for a growing bag, and return the old pages separately.
    fn filter(&mut self, obj: Term, table: &Table, budget: &mut usize, bytes_per_credit: usize) -> bool {
        while self.cursor < self.rows.len() && *budget != 0 {
            *budget -= 1;
            if !heap::eq_exact(self.rows[self.cursor].term(), obj) {
                if self.cursor != self.kept {
                    self.rows.swap(self.cursor, self.kept);
                }
                self.kept += 1;
            }
            self.cursor += 1;
        }
        if self.cursor < self.rows.len() {
            return false;
        }
        while self.rows.len() > self.kept && *budget != 0 {
            *budget -= 1;
            self.words -= row_words(&self.rows.pop().unwrap());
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

fn drain_moving(old: &mut Option<VecDeque<OwnedTerm>>, budget: &mut usize, bytes_per_credit: usize) -> bool {
    let Some(old) = old else { return true };
    let n = (*budget).min(old.len());
    *budget -= n;
    drop(old.drain(..n));
    old.is_empty() && release_queue(old, budget, bytes_per_credit)
}

struct Counter {
    key: OwnedTerm,
    default: Option<OwnedTerm>,
    ops: Blocks<CounterOp>,
    fields: Vec<Term>,
    heap: rt_heap::HeapFrag,
    results: rt_heap::ListBuilder,
}

impl Counter {
    fn new(key: Eterm, default: Option<Eterm>) -> Self {
        Self {
            key: OwnedTerm::new(key.0),
            default: default.map(|d| OwnedTerm::new(d.0)),
            ops: Blocks::default(),
            fields: Vec::new(),
            heap: rt_heap::HeapFrag::new(),
            results: rt_heap::ListBuilder::new(),
        }
    }

    fn push(&mut self, term: Eterm) -> bool {
        let Ok(op) = counter_tuple(term.0) else { return false };
        self.ops.push(op);
        true
    }

    // The table is frozen. Untouched fields refer to that row or to
    // our own default. Only the private vector and integer list change;
    // a bad instruction even at the very end leaves the row untouched.
    fn start(&mut self, table: &Table) -> Result<(), EtsError> {
        let key = self.key.term();
        let fields = |row: &OwnedTerm| Eterm(row.term()).tuple_elems().iter().map(|t| t.0).collect();
        let current = match &table.store {
            Store::Hashed { shards, .. } => {
                let hash = key_hash(key);
                let shard = shards[shard_of(hash, shards.len())].read().unwrap_or_else(|e| e.into_inner());
                shard.get(hash, key).map(|o| fields(&o.as_slice()[0]))
            }
            Store::Ordered(set) => set.read().unwrap_or_else(|e| e.into_inner())
                .get(KeyRef::<Equal>::new(&key)).map(|e| fields(e.obj())),
        };
        self.fields = if let Some(current) = current {
            current
        } else {
            let mut values: Vec<_> = fields(self.default.as_ref().ok_or(EtsError::Badarg)?);
            values[table.opts.keypos - 1] = key;
            values
        };
        Ok(())
    }

    fn step(&mut self, table: &Table, budget: &mut usize) -> Result<Option<OwnedTerm>, EtsError> {
        if self.fields.is_empty() {
            self.start(table)?;
        }
        let keypos = table.opts.keypos;
        while *budget != 0 {
            *budget -= 1;
            let Some((pos, incr, limit)) = self.ops.pop() else {
                return Ok(Some(OwnedTerm::from_tuple_elems(&self.fields)));
            };
            if pos == keypos {
                return Err(EtsError::Badarg);
            }
            let field = self.fields.get_mut(pos - 1).ok_or(EtsError::Badarg)?;
            let old = heap::int_value(*field).ok_or(EtsError::Badarg)?;
            let new = rt_heap::make_int_i128(&mut self.heap, counter_step(old, incr, limit)?);
            *field = new.0;
            self.results.push(&mut self.heap, new);
        }
        Ok(None)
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
    keys: BTreeSet<Seen>,
    objects: BTreeSet<Seen>,
    offset: usize,
}

impl Bag {
    // A lone object needs only a cursor over the existing values.
    // For a batch, index those values once per key.
    fn unique(
        &mut self, shard: &HashShard, hash: u64, key: Term, keypos: usize,
        word: Term, budget: &mut usize,
    ) -> Option<bool> {
        if !self.keys.contains(&Seen(hash, key)) {
            if let Some(old) = shard.get(hash, key) {
                let start = self.offset;
                for obj in &old.as_slice()[start..] {
                    if *budget == 0 && self.offset != start {
                        return None;
                    }
                    *budget = budget.saturating_sub(1 + obj.heap_words() / 16);
                    self.offset += 1;
                    if self.single {
                        if super::same_row(word, obj.term()) {
                            return Some(false);
                        }
                    } else {
                        self.objects.insert(Seen(key_hash(obj.term()), obj.term()));
                    }
                }
                if !self.single {
                    self.keys.insert(Seen(hash, old.as_slice()[0].tuple_elem(keypos - 1).unwrap()));
                }
                self.offset = 0;
            }
        }
        if self.single {
            return Some(true);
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
            for turn in 0..8000 {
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
        let mut rows: Vec<_> = (0..800).map(|n| make_tuple(&mut f, &[Eterm::TRUE, Eterm::small(n)]).0).collect();
        let key = Eterm::small(800);
        rows.extend((0..600).map(|n| make_tuple(&mut f, &[Eterm::small(n), key]).0));
        rows.push(make_tuple(&mut f, &[Eterm::OK, Eterm::small(801)]).0);
        tab.insert(tab.owner(), &rows).unwrap();
        for n in 0..800 {
            tab.remove_objects(tab.owner(), Eterm::small(n).0).unwrap();
        }
        assert_eq!(run(ets_first, &[id]), key);
        assert_eq!(run(ets_prev, &[id, Eterm::small(0)]), key);
        for pair in [run(ets_last_lookup, &[id]), run(ets_next_lookup, &[id, Eterm::small(0)])] {
            assert_eq!(pair.tuple_elems()[0], key);
            let values = pair.tuple_elems()[1];
            assert_eq!(values.list_iter().count(), 600);
            assert!(values.list_iter().zip(&rows[800..]).all(|(a, &b)| heap::eq_exact(a.0, b)));
        }
        let values = run(ets_slot, &[id, Eterm::small(0)]);
        assert_eq!(values.list_iter().count(), 601);
        assert!(values.list_iter().zip(&rows[800..]).all(|(a, &b)| heap::eq_exact(a.0, b)));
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
            assert_eq!(rejected.ticket.unwrap().answer.done.get(), Some(&false));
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
