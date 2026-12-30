//! One shard of a `set` / `bag` / `duplicate_bag` table: an insertion-ordered hash table
//! (Track 9C).
//!
//! * `slots` keeps the keys in insertion order (this is the table's `first`/`next`/`tab2list`
//!   order, like ERTS's hash order it is unspecified to Erlang code but stable);
//! * `index` is an open-addressing (linear probing) table of slot numbers keyed by the
//!   key's [`heap::hash_exact`], so a lookup costs one hash of the key plus, normally, one
//!   `=:=` comparison — instead of `O(log n)` full term comparisons in a B-tree.
//!
//! Deleting a key leaves a *dead* slot holding a copy of the key. It stays in the index, so
//! `next(Tab, DeletedKey)` still continues from where that key was (the
//! delete-while-traversing pattern keeps working without `safe_fixtable`), and re-inserting
//! the key revives the slot in place. Dead slots are compacted away only on insert, once
//! they outnumber the live ones; after that `next/2` on a key that is gone is `badarg`, as
//! in ERTS for an unfixed table.

use crate::nif::heap::{self, OwnedTerm, Term};
use crate::scope;
use super::batch::{release, release_queue, Cleanup};
use std::collections::VecDeque;

const EMPTY: u32 = u32::MAX;
const MIN_INDEX: usize = 16;

/// The objects stored under one key: exactly one for a `set`, one or more for bags.
pub enum Objs {
    // Keep row_words with the key even for a single row. Removing
    // the key then needs no visit to its fragment under the lock.
    One(OwnedTerm, usize),
    /// Values in insertion order and their combined row_words.
    Many(Vec<OwnedTerm>, usize),
}

impl Objs {
    #[inline]
    pub(super) fn one(obj: OwnedTerm) -> Self {
        let words = super::row_words(&obj);
        Self::One(obj, words)
    }

    #[inline]
    pub fn as_slice(&self) -> &[OwnedTerm] {
        match self {
            Objs::One(o, _) => core::slice::from_ref(o),
            Objs::Many(v, _) => v,
        }
    }

    #[inline]
    pub(super) fn words(&self) -> usize {
        match self {
            Self::One(_, words) | Self::Many(_, words) => *words,
        }
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    // A bag scans previous values for equality. A duplicate_bag only
    // touches them when push would have to move the backing allocation.
    #[inline]
    pub(super) fn defer_push(&self, dup: bool, additional: usize) -> bool {
        let Self::Many(items, _) = self else { return false };
        let total = items.len() + additional;
        total > super::batch::SLICE && (!dup || total > items.capacity())
    }

    pub fn push(&mut self, o: OwnedTerm) {
        let words = super::row_words(&o);
        self.push_counted(o, words);
    }

    #[inline]
    fn push_counted(&mut self, o: OwnedTerm, added: usize) {
        match self {
            Objs::Many(v, words) => {
                v.push(o);
                *words += added;
            }
            Objs::One(_, words) => {
                let words = *words + added;
                let Objs::One(first, _) = core::mem::replace(self, Objs::Many(Vec::new(), 0)) else {
                    unreachable!()
                };
                *self = Objs::Many(vec![first, o], words);
            }
        }
    }

    /// Keeps the objects `keep` accepts; returns how many were removed.
    pub fn retain(&mut self, mut keep: impl FnMut(&OwnedTerm) -> bool) -> usize {
        match self {
            Objs::One(o, _) => {
                if keep(o) {
                    0
                } else {
                    *self = Objs::Many(Vec::new(), 0);
                    1
                }
            }
            Objs::Many(v, words) => {
                let before = v.len();
                v.retain(|obj| {
                    let kept = keep(obj);
                    if !kept {
                        *words -= super::row_words(obj);
                    }
                    kept
                });
                Self::shrink(v);
                before - v.len()
            }
        }
    }

    /// Give back spare capacity once few objects remain.
    fn shrink(objects: &mut Vec<OwnedTerm>) {
        if objects.len() < objects.capacity() / 4 {
            objects.shrink_to(2 * objects.len());
        }
    }

    pub fn into_vec(self) -> Vec<OwnedTerm> {
        match self {
            Objs::One(o, _) => vec![o],
            Objs::Many(v, _) => v,
        }
    }
}

enum State {
    Live(Objs),
    /// A deleted key (a copy of it), kept for `next/2` until the shard is compacted.
    Dead(DeadKey),
}

// Only a non-immediate key needs storage after its row is detached.
// Keep immediates as one word, without initializing an empty fragment.
enum DeadKey {
    Immediate(Term),
    Stored(OwnedTerm),
}

struct Slot {
    hash: u64,
    state: State,
}

pub(super) fn drain_rows(
    items: &mut Vec<OwnedTerm>, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize,
) -> bool {
    // Release the small fragments while inspecting their headers.
    // Only a row spanning turns moves into FragmentCleanup.
    while cleanup.finish(budget, bytes_per_credit) && *budget != 0 {
        let end = items.len();
        let start = end.saturating_sub(*budget);
        let large = items[start..].iter_mut().rposition(|row| !row.clear_small());
        let keep = large.map_or(start, |i| start + i + 1);
        *budget -= end - keep;
        items.truncate(keep);
        if large.is_none() {
            break;
        }
        *budget -= 1;
        cleanup.row(items.pop().unwrap());
    }
    items.is_empty() && cleanup.finish(budget, bytes_per_credit) && release(items, budget, bytes_per_credit)
}

impl State {
    fn defer_replace(&self, bag: bool) -> bool {
        match self {
            State::Live(Objs::One(row, _)) if !bag => !row.small_drop(),
            State::Dead(DeadKey::Stored(key)) => !key.small_drop(),
            _ => false,
        }
    }
}

impl Slot {
    fn drain(&mut self, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if let State::Live(Objs::Many(items, _)) = &mut self.state {
            return drain_rows(items, cleanup, budget, bytes_per_credit);
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        match core::mem::replace(&mut self.state, State::Dead(DeadKey::Immediate(0))) {
            State::Live(Objs::One(row, _)) | State::Dead(DeadKey::Stored(row)) => cleanup.row(row),
            State::Dead(DeadKey::Immediate(_)) => {}
            State::Live(Objs::Many(..)) => unreachable!(),
        }
        cleanup.finish(budget, bytes_per_credit)
    }
}

/// The same word can hold an immediate key, or (for other keys)
/// a single live row. A row is always a boxed tuple. Immediate keys
/// need no visit to the tuple, including a bag's first tuple.
#[derive(Clone, Copy)]
struct Entry {
    slot: u32,
    tag: u32,
    hint: Term,
}

const EMPTY_ENTRY: Entry = Entry {
    slot: EMPTY,
    tag: 0,
    hint: 0,
};

#[inline]
fn tag(hash: u64) -> u32 {
    (hash >> 32) as u32
}

/// One hash shard (see the module docs).
pub struct HashShard {
    keypos: usize,
    slots: Vec<Slot>,
    index: Vec<Entry>,
    /// `64 - log2(index.len())` (multiply-shift bucket selection).
    shift: u32,
    live: usize,
    pub(super) words: usize,
}

#[inline]
fn bucket(hash: u64, shift: u32) -> usize {
    (hash.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> shift) as usize
}

/// Live objects of one key, borrowed mutably from a shard; the index's cached object root
/// is brought up to date when the borrow ends (the objects may have been replaced).
pub struct ObjsMut<'a> {
    shard: &'a mut HashShard,
    before: Option<usize>,
    pos: usize,
    slot: usize,
}

impl core::ops::Deref for ObjsMut<'_> {
    type Target = Objs;
    fn deref(&self) -> &Objs {
        match &self.shard.slots[self.slot].state {
            State::Live(o) => o,
            State::Dead(_) => unreachable!("ObjsMut on a dead slot"),
        }
    }
}

impl core::ops::DerefMut for ObjsMut<'_> {
    fn deref_mut(&mut self) -> &mut Objs {
        match &mut self.shard.slots[self.slot].state {
            State::Live(o) => o,
            State::Dead(_) => unreachable!("ObjsMut on a dead slot"),
        }
    }
}

impl Drop for ObjsMut<'_> {
    fn drop(&mut self) {
        if let Some(before) = self.before {
            self.shard.words = self.shard.words - before + self.words();
        }
        let hint = self.shard.hint(&self.shard.slots[self.slot]);
        self.shard.index[self.pos].hint = hint;
    }
}

impl HashShard {
    pub fn new(keypos: usize) -> Self {
        HashShard {
            keypos,
            slots: Vec::new(),
            index: Vec::new(),
            shift: 64,
            live: 0,
            words: 0,
        }
    }

    /// Number of live keys.
    pub fn len(&self) -> usize {
        self.live
    }

    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    #[inline]
    fn slot_key(&self, s: &Slot) -> Term {
        match &s.state {
            State::Live(o) => o.as_slice()[0]
                .tuple_elem(self.keypos - 1)
                .expect("ETS object holds its key"),
            State::Dead(DeadKey::Immediate(k)) => *k,
            State::Dead(DeadKey::Stored(k)) => k.term(),
        }
    }

    #[inline]
    fn hint(&self, slot: &Slot) -> Term {
        let key = self.slot_key(slot);
        if crate::term::Eterm(key).is_immed() { key } else { Self::root_of(slot) }
    }

    #[inline]
    fn single_root(&self, pos: usize, slot: usize) -> Term {
        let hint = self.index[pos].hint;
        if crate::term::Eterm(hint).is_immed() { Self::root_of(&self.slots[slot]) } else { hint }
    }

    #[inline]
    fn root_of(s: &Slot) -> Term {
        match &s.state {
            State::Live(Objs::One(o, _)) => o.term(),
            State::Live(Objs::Many(v, _)) if v.len() == 1 => v[0].term(),
            _ => 0,
        }
    }

    /// `(index cell, slot)` of `key` (live or dead), or `Err(empty_pos)` when absent
    /// (`empty_pos == usize::MAX` if `self.index` is empty).
    #[inline]
    fn find_slot(&self, hash: u64, key: Term) -> Result<(usize, usize), usize> {
        if self.index.is_empty() {
            return Err(usize::MAX);
        }
        let mask = self.index.len() - 1;
        let t = tag(hash);
        let key_immed = crate::term::Eterm(key).is_immed();
        let mut i = bucket(hash, self.shift);
        loop {
            let e = self.index[i];
            if e.slot == EMPTY {
                return Err(i);
            }
            if e.tag == t {
                // Only immediate keys are stored verbatim. A non-immediate
                // hint may be the root tuple, never compare it as a key.
                if key_immed && e.hint == key {
                    return Ok((i, e.slot as usize));
                }
                let found = if crate::term::Eterm(e.hint).is_immed() {
                    !key_immed && heap::eq_exact(e.hint, key)
                } else if e.hint != 0 {
                    // SAFETY: a cached root is the live object of slot `e.slot`, a tuple
                    // holding its key at `keypos`.
                    let k = heap::tuple_elems(e.hint)
                        .and_then(|el| el.get(self.keypos - 1).copied())
                        .expect("ETS object holds its key");
                    k == key
                        || (!(key_immed && crate::term::Eterm(k).is_immed())
                            && heap::eq_exact(k, key))
                } else {
                    let slot = &self.slots[e.slot as usize];
                    slot.hash == hash && {
                        let k = self.slot_key(slot);
                        k == key
                            || (!(key_immed && crate::term::Eterm(k).is_immed())
                                && heap::eq_exact(k, key))
                    }
                };
                if found {
                    return Ok((i, e.slot as usize));
                }
            }
            i = (i + 1) & mask;
        }
    }

    /// `(index cell, slot)` of `key` (live or dead).
    #[inline]
    fn find(&self, hash: u64, key: Term) -> Option<(usize, usize)> {
        self.find_slot(hash, key).ok()
    }

    /// The root tuple of the single live object under `key`
    /// (`None` when absent, dead or a bag key with several objects). `&mut self`: the
    /// caller may write immediates into that tuple in place.
    #[inline]
    pub fn live_root(&mut self, hash: u64, key: Term) -> Option<Term> {
        let (pos, slot) = self.find(hash, key)?;
        let r = self.single_root(pos, slot);
        (r != 0).then_some(r)
    }

    /// The live objects under `key`.
    #[inline]
    pub fn get(&self, hash: u64, key: Term) -> Option<&Objs> {
        match &self.slots[self.find(hash, key)?.1].state {
            State::Live(o) => Some(o),
            State::Dead(_) => None,
        }
    }

    #[inline]
    pub fn get_mut(&mut self, hash: u64, key: Term) -> Option<ObjsMut<'_>> {
        let mut objects = self.edit_slot(hash, key)?;
        objects.before = Some(objects.words());
        Some(objects)
    }

    // For changes with a known delta. In particular do not recount a
    // whole bag while moving its backing storage or editing one item.
    pub(super) fn edit_slot(&mut self, hash: u64, key: Term) -> Option<ObjsMut<'_>> {
        let (pos, slot) = self.find(hash, key)?;
        match self.slots[slot].state {
            State::Live(_) => Some(ObjsMut {
                before: None,
                shard: self,
                pos,
                slot,
            }),
            State::Dead(_) => None,
        }
    }

    pub fn contains(&self, hash: u64, key: Term) -> bool {
        self.get(hash, key).is_some()
    }

    fn index_insert(index: &mut [Entry], shift: u32, hash: u64, e: Entry) {
        let mask = index.len() - 1;
        let mut i = bucket(hash, shift);
        while index[i].slot != EMPTY {
            i = (i + 1) & mask;
        }
        index[i] = e;
    }

    // Outside a rebuild every slot is either live or a tombstone.
    // During a rebuild no insert can reach the shard until all slots
    // have moved, so removal need only maintain one count.
    #[inline]
    fn needs_compaction(&self) -> bool {
        let dead = self.slots.len() - self.live;
        dead > 16 && dead > self.live
    }

    #[inline]
    pub(super) fn needs_space(&self, additional: usize) -> bool {
        self.needs_compaction() || (self.slots.len() + additional) * 2 > self.index.len()
    }

    pub(super) fn defer(&self, additional: usize) -> bool {
        if self.slots.len() + additional > super::batch::SLICE {
            self.needs_space(additional)
        } else {
            self.needs_compaction() && self.slots.iter().any(|s|
                matches!(&s.state, State::Dead(DeadKey::Stored(k)) if !k.small_drop()))
        }
    }

    pub(super) fn start_rebuild(&mut self) -> Option<Rebuild> {
        let compact = self.needs_compaction();
        // Reusing the old capacity after a large purge could make the
        // next tiny compaction refill a mostly empty, enormous index.
        let size = if compact {
            (2 * (self.live + 1)).next_power_of_two().max(MIN_INDEX)
        } else {
            (self.index.len() * 2).max(MIN_INDEX)
        };
        let bytes = size / 2 * size_of::<Slot>() + size * size_of::<Entry>();
        if bytes > scope::WIDE_BYTES && !scope::has_room(bytes) {
            return None;
        }
        // Neither Vec grows in place. An allocator's realloc could copy the entire
        // old buffer on this turn. Only the initialized prefixes are ever dropped.
        let index = core::mem::replace(&mut self.index, Vec::with_capacity(size));
        self.shift = 64 - size.trailing_zeros();
        let old = core::mem::replace(&mut self.slots, Vec::with_capacity(size / 2));
        Some(Rebuild { index, old: old.into(), size, compact, probe: None })
    }

    #[inline]
    fn append_new_at(&mut self, hash: u64, objs: Objs, empty_pos: usize) -> bool {
        let mut needs_probe = empty_pos == usize::MAX;
        if self.needs_space(1) {
            let Some(mut rebuild) = self.start_rebuild() else { return false };
            let mut budget = usize::MAX;
            assert!(rebuild.step(self, &mut budget, None));
            needs_probe = true;
        }
        let n = u32::try_from(self.slots.len()).expect("ETS shard overflow");
        assert!(n != EMPTY, "ETS shard overflow");
        self.words += objs.words();
        self.slots.push(Slot {
            hash,
            state: State::Live(objs),
        });
        let e = Entry {
            slot: n,
            tag: tag(hash),
            hint: self.hint(&self.slots[n as usize]),
        };
        if needs_probe {
            Self::index_insert(&mut self.index, self.shift, hash, e);
        } else {
            debug_assert_eq!(self.index[empty_pos].slot, EMPTY);
            self.index[empty_pos] = e;
            scope::crowd(empty_pos.wrapping_sub(bucket(hash, self.shift)) & (self.index.len() - 1));
        }
        self.live += 1;
        true
    }

    /// Single-probe `update_counter` fast path for `set` tables: updates a live single object
    /// in place, or inserts/revives a default object at the exact slot found by `find_slot`
    /// without releasing the write lock or re-probing. Returns `Ok(Some((val, inserted)))`.
    #[inline]
    pub fn update_or_insert_one<E>(
        &mut self,
        hash: u64,
        key: Term,
        update: impl FnOnce(Term) -> Result<Option<i64>, E>,
        insert: impl FnOnce() -> Result<Option<(OwnedTerm, i64)>, E>,
    ) -> Result<Option<(i64, bool)>, E> {
        match self.find_slot(hash, key) {
            Ok((pos, i)) => {
                let root = self.single_root(pos, i);
                if root != 0 {
                    return Ok(update(root)?.map(|v| (v, false)));
                }
                if matches!(self.slots[i].state, State::Dead(_)) {
                    let Some((owned, v)) = insert()? else {
                        return Ok(None);
                    };
                    let value = Objs::one(owned);
                    self.words += value.words();
                    self.slots[i].state = State::Live(value);
                    self.index[pos].hint = self.hint(&self.slots[i]);
                    self.live += 1;
                    return Ok(Some((v, true)));
                }
                Ok(None)
            }
            Err(empty_pos) => {
                let Some((owned, v)) = insert()? else {
                    return Ok(None);
                };
                Ok(self.append_new_at(hash, Objs::one(owned), empty_pos).then_some((v, true)))
            }
        }
    }

    /// Stores `objs` under `key`, which has no live objects (a dead slot is revived in place).
    pub fn insert_new(&mut self, hash: u64, key: Term, objs: Objs) -> bool {
        debug_assert!(!objs.is_empty());
        match self.find_slot(hash, key) {
            Ok((pos, i)) => {
                let slot = &mut self.slots[i];
                debug_assert!(matches!(slot.state, State::Dead(_)));
                self.words += objs.words();
                slot.state = State::Live(objs);
                self.index[pos].hint = self.hint(&self.slots[i]);
                self.live += 1;
                true
            }
            Err(empty_pos) => self.append_new_at(hash, objs, empty_pos),
        }
    }

    /// Stores object `o` (a term to copy) under `key`: replaces the object of a `set` key,
    /// appends to a `duplicate_bag` key, appends to a `bag` key unless an equal object is
    /// there. Returns whether the table gained an object.
    pub fn put(&mut self, hash: u64, key: Term, o: Term, bag: bool, dup: bool) -> bool {
        self.put_at(hash, self.find_slot(hash, key), o, || OwnedTerm::copy_row(o), (bag, dup), drop)
    }

    #[inline]
    pub(super) fn put_prepared(
        &mut self, hash: u64, key: Term, obj: Term, make: impl FnOnce() -> OwnedTerm, bag: bool,
    ) -> (bool, Option<OwnedTerm>) {
        let mut old = None;
        let added = self.put_at(hash, self.find_slot(hash, key), obj, make, (bag, true), |row| old = Some(row));
        (added, old)
    }

    #[inline]
    pub(super) fn defer_replace(&self, hash: u64, key: Term, bag: bool) -> bool {
        self.find(hash, key).is_some_and(|(_, i)| self.slots[i].state.defer_replace(bag))
    }

    // Use the same probe to check for a conflict, decide whether the
    // insertion must yield, and place the row. None means a conflict.
    #[inline]
    pub(super) fn put_one<const DEFER: bool>(
        &mut self, hash: u64, key: Term, obj: Term, bag: bool, dup: bool, only_new: bool,
    ) -> Result<Option<bool>, super::EtsError> {
        let found = self.find_slot(hash, key);
        if let Ok((_, slot)) = found {
            if let State::Live(v) = &self.slots[slot].state {
                if only_new {
                    return Ok(None);
                }
                if DEFER && bag && v.defer_push(dup, 1) {
                    return Err(super::EtsError::Rebuild);
                }
            }
            if DEFER && self.slots[slot].state.defer_replace(bag) {
                return Err(super::EtsError::Rebuild);
            }
        } else if DEFER && self.defer(1) {
            return Err(super::EtsError::Rebuild);
        }
        if DEFER && !super::immediate_row(obj) {
            return Err(super::EtsError::Rebuild);
        }
        Ok(Some(self.put_at(hash, found, obj, || OwnedTerm::copy_row(obj), (bag, dup), drop)))
    }

    fn put_at(
        &mut self, hash: u64, found: Result<(usize, usize), usize>, obj: Term,
        make: impl FnOnce() -> OwnedTerm, (bag, dup): (bool, bool), retire: impl FnOnce(OwnedTerm),
    ) -> bool {
        match found {
            Ok((pos, i)) => match &mut self.slots[i].state {
                State::Live(v) => {
                    if !bag {
                        let item = Objs::one(make());
                        self.words = self.words - v.words() + item.words();
                        let Objs::One(old, _) = core::mem::replace(v, item) else { unreachable!() };
                        retire(old);
                        self.index[pos].hint = self.hint(&self.slots[i]);
                        return false;
                    }
                    if !dup {
                        scope::pass_wide(v.len());
                    }
                    if dup || !v.as_slice().iter().any(|x| super::same_row(x.term(), obj)) {
                        if let Objs::Many(items, _) = v {
                            if items.len() == items.capacity() && items.len() > scope::WIDE
                                && !scope::has_room(2 * items.len() * size_of::<OwnedTerm>())
                            {
                                return false;
                            }
                        }
                        let item = make();
                        let added = super::row_words(&item);
                        self.words += added;
                        v.push_counted(item, added);
                        self.index[pos].hint = self.hint(&self.slots[i]);
                        return true;
                    }
                    false
                }
                dead @ State::Dead(_) => {
                    let item = Objs::one(make());
                    self.words += item.words();
                    if let State::Dead(DeadKey::Stored(old)) = core::mem::replace(dead, State::Live(item)) {
                        retire(old);
                    }
                    self.index[pos].hint = self.hint(&self.slots[i]);
                    self.live += 1;
                    true
                }
            },
            Err(empty_pos) => self.append_new_at(hash, Objs::one(make()), empty_pos),
        }
    }

    /// Removes and returns the objects under `key`.
    #[inline]
    pub fn remove(&mut self, hash: u64, key: Term) -> Option<Objs> {
        let (pos, i) = self.find(hash, key)?;
        self.remove_at(pos, i, key)
    }

    #[inline(always)]
    fn remove_at(&mut self, pos: usize, i: usize, key: Term) -> Option<Objs> {
        if !matches!(self.slots[i].state, State::Live(_)) {
            return None;
        }
        // find already established exact equality. An immediate lookup
        // key needs neither a second visit to the tuple nor a copy.
        let k = if crate::term::Eterm(key).is_immed() {
            DeadKey::Immediate(key)
        } else {
            DeadKey::Stored(OwnedTerm::new(key))
        };
        let State::Live(objs) = core::mem::replace(&mut self.slots[i].state, State::Dead(k)) else {
            unreachable!()
        };
        self.index[pos].hint = if crate::term::Eterm(key).is_immed() { key } else { 0 };
        self.words -= objs.words();
        self.live -= 1;
        Some(objs)
    }

    /// Keeps the objects under `key` that `keep` accepts (removing the key when none is
    /// left); returns how many objects were removed.
    pub fn retain_objs(
        &mut self, hash: u64, key: Term, keep: impl FnMut(&OwnedTerm) -> bool,
    ) -> usize {
        self.retain_short::<false>(hash, key, keep).unwrap()
    }

    #[inline]
    pub(super) fn retain_short<const DEFER: bool>(
        &mut self,
        hash: u64,
        key: Term,
        mut keep: impl FnMut(&OwnedTerm) -> bool,
    ) -> Option<usize> {
        let Some((pos, i)) = self.find(hash, key) else { return Some(0) };
        let State::Live(objs) = &mut self.slots[i].state else { return Some(0) };
        if DEFER && (objs.len() > super::SLICE || objs.as_slice().iter().any(|row| !row.small_drop())) {
            return None;
        }
        scope::pass_wide(objs.len());
        if objs.as_slice().iter().any(&mut keep) {
            let before = objs.words();
            let removed = objs.retain(keep);
            self.words = self.words - before + objs.words();
            self.index[pos].hint = self.hint(&self.slots[i]);
            return Some(removed);
        }
        Some(self.remove_at(pos, i, key).map_or(0, |o| o.len()))
    }

    // Only the published operation can access this slot until it puts
    // the rows back. Teardown can drain the empty placeholder as usual.
    pub(super) fn detach_group(&mut self, hash: u64, key: Term) -> Option<((usize, usize), Objs)> {
        let at @ (pos, i) = self.find(hash, key)?;
        let State::Live(rows) = &mut self.slots[i].state else { return None };
        self.index[pos].hint = 0;
        self.words -= rows.words();
        Some((at, core::mem::replace(rows, Objs::Many(Vec::new(), 0))))
    }

    pub(super) fn restore_group(&mut self, (pos, i): (usize, usize), rows: Objs, key: Term) {
        if rows.is_empty() {
            self.remove_at(pos, i, key);
        } else {
            self.words += rows.words();
            self.slots[i].state = State::Live(rows);
            self.index[pos].hint = self.hint(&self.slots[i]);
        }
    }

    pub(super) fn slot_for_key(&self, hash: u64, key: Term) -> Option<usize> {
        self.find(hash, key).map(|(_, slot)| slot)
    }

    pub(super) fn delete_one_at(&mut self, slot: usize, object: usize) {
        let hash = self.slots[slot].hash;
        let key = self.slot_key(&self.slots[slot]);
        if self.live_at(slot).expect("selected live slot").len() == 1 {
            drop(self.remove(hash, key));
        } else {
            let mut objects = self.get_mut(hash, key).expect("selected live slot");
            let Objs::Many(values, words) = &mut *objects else { unreachable!() };
            *words -= super::row_words(&values.remove(object));
            Objs::shrink(values);
        }
    }

    /// Drops a bounded number of objects or tombstones from a detached shard.
    /// Once detached, its lookup index is never read again.
    pub(super) fn drain_detached(&mut self, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> bool {
        self.index.clear();
        if !release(&mut self.index, budget, bytes_per_credit) {
            return false;
        }
        while let Some(slot) = self.slots.last_mut() {
            if !slot.drain(cleanup, budget, bytes_per_credit) {
                return false;
            }
            self.slots.pop();
        }
        release(&mut self.slots, budget, bytes_per_credit)
    }

    /// Removes everything (dead slots included).
    pub fn clear(&mut self) {
        self.slots.clear();
        self.index.clear();
        self.shift = 64;
        self.live = 0;
        self.words = 0;
    }

    /// Live objects, per key in insertion order.
    pub fn values(&self) -> impl Iterator<Item = &Objs> {
        self.slots.iter().filter_map(|s| match &s.state {
            State::Live(o) => Some(o),
            State::Dead(_) => None,
        })
    }

    /// Number of slots (live + dead) currently allocated in this shard.
    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }

    /// Live objects at `slot`, if live and in bounds.
    pub fn live_at(&self, slot: usize) -> Option<&Objs> {
        match &self.slots.get(slot)?.state {
            State::Live(o) => Some(o),
            State::Dead(_) => None,
        }
    }

    /// Puts `new`, which has the same key, in the place of an object of a live slot.
    pub(super) fn replace_at(&mut self, slot: usize, object: usize, new: OwnedTerm) {
        let hash = self.slots[slot].hash;
        let key = self.slot_key(&self.slots[slot]);
        let mut objects = self.get_mut(hash, key).expect("selected live slot");
        match &mut *objects {
            Objs::One(o, words) => {
                *words = super::row_words(&new);
                *o = new;
            }
            Objs::Many(values, words) => {
                *words = *words - super::row_words(&values[object]) + super::row_words(&new);
                values[object] = new;
            }
        }
    }

    /// The first live `(key, objects)`.
    pub fn first_entry(&self) -> Option<(Term, &[OwnedTerm])> {
        self.first_entry_from(0)
    }

    pub(super) fn seek(
        &self, slot: &mut usize, budget: &mut usize,
    ) -> Result<Option<&[OwnedTerm]>, super::EtsError> {
        let rest = &self.slots[(*slot).min(self.slots.len())..];
        let dead = rest.iter().take(*budget).take_while(|s| matches!(s.state, State::Dead(_))).count();
        scope::pass_wide(dead);
        *slot += dead;
        *budget -= dead;
        if dead == rest.len() {
            return Ok(None);
        }
        if *budget == 0 {
            return Err(super::EtsError::Rebuild);
        }
        Ok(Some(self.live_at(*slot).unwrap().as_slice()))
    }

    fn first_entry_from(&self, from: usize) -> Option<(Term, &[OwnedTerm])> {
        let mut slot = from;
        let mut budget = usize::MAX;
        let rows = self.seek(&mut slot, &mut budget).unwrap()?;
        Some((self.slot_key(&self.slots[slot]), rows))
    }

    /// The live `(key, objects)` after `key` (`Some(None)` = none): `None` when `key` is not in
    /// this shard at all.
    pub fn next_entry(&self, hash: u64, key: Term) -> Option<Option<(Term, &[OwnedTerm])>> {
        let (_, i) = self.find(hash, key)?;
        Some(self.first_entry_from(i + 1))
    }

    /// The first live key.
    pub fn first_key(&self) -> Option<Term> {
        self.first_entry().map(|(k, _)| k)
    }

    /// The live key after `key` (`Some(None)` = none): `None` when `key` is not in this
    /// shard at all.
    pub fn next_key(&self, hash: u64, key: Term) -> Option<Option<Term>> {
        self.next_entry(hash, key).map(|opt| opt.map(|(k, _)| k))
    }

    /// Checks the index against the slots (tests).
    #[cfg(test)]
    fn check(&self) {
        let mut seen = 0;
        for e in &self.index {
            if e.slot != EMPTY {
                let s = &self.slots[e.slot as usize];
                assert_eq!(e.tag, tag(s.hash));
                assert_eq!(e.hint, self.hint(s), "stale index hint");
                seen += 1;
            }
        }
        assert_eq!(seen, self.slots.len());
    }
}

/// Private while Busy. No pointers to the old slot vector survive publication.
pub(super) struct Rebuild {
    index: Vec<Entry>,
    old: VecDeque<Slot>,
    size: usize,
    compact: bool,
    probe: Option<usize>,
}

impl Rebuild {
    pub(super) fn release_index(&mut self, budget: &mut usize, bytes_per_credit: usize) -> bool {
        self.index.clear();
        release(&mut self.index, budget, bytes_per_credit)
    }

    pub(super) fn release_slots(&mut self, budget: &mut usize, bytes_per_credit: usize) -> bool {
        release_queue(&mut self.old, budget, bytes_per_credit)
    }

    pub(super) fn discard(&mut self, cleanup: &mut Cleanup, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if !self.release_index(budget, bytes_per_credit) {
            return false;
        }
        while let Some(slot) = self.old.back_mut() {
            if !slot.drain(cleanup, budget, bytes_per_credit) {
                return false;
            }
            self.old.pop_back();
        }
        self.release_slots(budget, bytes_per_credit)
    }

    pub(super) fn step(&mut self, shard: &mut HashShard, budget: &mut usize, cleanup: Option<&mut Cleanup>) -> bool {
        let fill = (*budget).min(self.size - shard.index.len());
        shard.index.resize(shard.index.len() + fill, EMPTY_ENTRY);
        *budget -= fill;
        while *budget > 0 {
            let mut pos = if let Some(pos) = self.probe.take() {
                *budget -= 1;
                pos
            } else {
                let Some(slot) = self.old.pop_front() else { return true };
                *budget -= 1;
                if self.compact {
                    if let State::Dead(dead) = slot.state {
                        if let DeadKey::Stored(key) = dead {
                            if !key.small_drop() {
                                if let Some(cleanup) = cleanup {
                                    cleanup.row(key);
                                    return false;
                                }
                            }
                        }
                        continue;
                    }
                }
                let pos = bucket(slot.hash, shard.shift);
                shard.slots.push(slot);
                pos
            };
            while shard.index[pos].slot != EMPTY {
                pos = (pos + 1) & (self.size - 1);
                if *budget == 0 {
                    self.probe = Some(pos);
                    return false;
                }
                *budget -= 1;
            }
            let i = shard.slots.len() - 1;
            let slot = &shard.slots[i];
            shard.index[pos] = Entry {
                slot: i as u32, tag: tag(slot.hash), hint: shard.hint(slot),
            };
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nif::heap::{small, Heap};

    fn obj(h: &mut Heap, k: i64, v: i64) -> OwnedTerm {
        let t = h.tuple(&[small(k), small(v)]);
        OwnedTerm::new(t)
    }

    fn hk(k: i64) -> (u64, Term) {
        (heap::hash_exact(small(k), 0x5EED), small(k))
    }

    #[test]
    fn discarding_a_rebuild_returns_the_index_bag_and_slots_in_steps() {
        let mut h = Heap::new();
        let mut shard = HashShard::new(1);
        shard.index = vec![EMPTY_ENTRY; 65536];
        shard.slots = Vec::with_capacity(32768);
        let mut items = Vec::with_capacity(65536);
        items.push(obj(&mut h, 1, 1));
        items.push(obj(&mut h, 1, 2));
        let words = items.iter().map(super::super::row_words).sum();
        shard.slots.push(Slot { hash: hk(1).0, state: State::Live(Objs::Many(items, words)) });
        let mut rebuild = shard.start_rebuild().unwrap();
        for turn in 1..128 {
            let mut budget = 4;
            if rebuild.discard(&mut Cleanup::default(), &mut budget, crate::scheduler::EXIT_BYTES_PER_WORK) {
                assert!(turn > 32);
                assert_eq!(rebuild.old.capacity() + rebuild.index.capacity(), 0);
                return;
            }
            assert_eq!(budget, 0);
        }
        panic!("discard made no progress")
    }

    #[test]
    fn insert_get_remove_iterate_in_insertion_order() {
        let mut h = Heap::new();
        let mut s = HashShard::new(1);
        let order: Vec<i64> = (0..1000).map(|i| (i * 7919) % 1000).collect();
        for &k in &order {
            let (hash, key) = hk(k);
            assert!(!s.contains(hash, key));
            s.insert_new(hash, key, Objs::one(obj(&mut h, k, k * 2)));
        }
        assert_eq!(s.len(), 1000);
        for &k in &order {
            let (hash, key) = hk(k);
            let o = s.get(hash, key).unwrap();
            assert_eq!(o.as_slice()[0].tuple_elem(1), Some(small(k * 2)));
        }
        // first/next walk = insertion order.
        let mut walk = Vec::new();
        let mut k = s.first_key();
        while let Some(key) = k {
            walk.push(heap::small_value(key));
            k = s.next_key(heap::hash_exact(key, 0x5EED), key).unwrap();
        }
        assert_eq!(walk, order);
        s.check();
        // Deleting while traversing: next(DeletedKey) continues after it.
        let mut seen = 0;
        let mut k = s.first_key();
        while let Some(key) = k {
            let hash = heap::hash_exact(key, 0x5EED);
            assert!(s.remove(hash, key).is_some());
            seen += 1;
            k = s.next_key(hash, key).unwrap();
        }
        assert_eq!(seen, 1000);
        assert!(s.is_empty());
        s.check();
        assert_eq!(s.first_key(), None);
        // Revive in place, then compaction on insert drops the dead slots.
        let (h5, k5) = hk(5);
        s.insert_new(h5, k5, Objs::one(obj(&mut h, 5, 1)));
        assert_eq!(s.len(), 1);
        let (h9, k9) = hk(5000);
        s.insert_new(h9, k9, Objs::one(obj(&mut h, 5000, 1)));
        assert_eq!(s.slots.len(), 2, "dead slots compacted");
        assert_eq!(
            s.next_key(hk(7).0, hk(7).1),
            None,
            "gone after compaction"
        );
        assert_eq!(s.first_key(), Some(k5));
        assert_eq!(s.next_key(h5, k5), Some(Some(k9)));
        assert_eq!(s.next_key(h9, k9), Some(None));
        // Replacing / growing the objects through `get_mut` refreshes the index hint.
        *s.get_mut(h5, k5).unwrap() = Objs::one(obj(&mut h, 5, 2));
        s.check();
        s.get_mut(h5, k5).unwrap().push(obj(&mut h, 5, 3));
        s.check();
        assert_eq!(s.live_root(h5, k5), None, "two objects: no single root");
        assert_eq!(s.retain_objs(h5, k5, |o| o.tuple_elem(1) == Some(small(3))), 1);
        s.check();
        let r = s.live_root(h5, k5).unwrap();
        assert_eq!(heap::tuple_elems(r).unwrap()[1], small(3));
    }

    #[test]
    fn colliding_hashes_are_told_apart_by_key() {
        let mut h = Heap::new();
        let mut s = HashShard::new(1);
        // Same (forced) hash for every key: everything probes one cluster.
        for k in 0..100 {
            s.insert_new(42, small(k), Objs::one(obj(&mut h, k, k)));
        }
        for k in 0..100 {
            assert_eq!(
                s.get(42, small(k)).unwrap().as_slice()[0].tuple_elem(1),
                Some(small(k))
            );
        }
        assert!(s.get(42, small(100)).is_none());
        assert!(s.remove(42, small(50)).is_some());
        assert!(s.get(42, small(50)).is_none());
        assert!(s.get(42, small(51)).is_some());
    }

    #[test]
    fn objs_push_retain() {
        let mut h = Heap::new();
        let mut o = Objs::one(obj(&mut h, 1, 1));
        o.push(obj(&mut h, 1, 2));
        o.push(obj(&mut h, 1, 3));
        assert_eq!(o.len(), 3);
        assert_eq!(o.retain(|x| x.tuple_elem(1) != Some(small(2))), 1);
        assert_eq!(o.len(), 2);
        let mut one = Objs::one(obj(&mut h, 1, 1));
        assert_eq!(one.retain(|_| false), 1);
        assert!(one.is_empty());
    }
}
