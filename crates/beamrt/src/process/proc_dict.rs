//! Process-private dictionary storage. The collector relocates keys and values
//! in their slots, so the index hashes term contents independently of their
//! addresses. Erlang sees fresh lists when enumerating the dictionary.

use crate::heap::{release_vec_step, Returned};
use crate::scheduler::COPY_BYTES_PER_WORK;
use crate::scope::{Few, Walk};
use crate::term::{self, Comparison, Eterm, Glance, Hashing};

const SMALL_CAPACITY: usize = 8;
/// A table of so many slots or more is replaced in turns ([`ProcDict::make_room`]).
const LARGE: usize = 1024;
/// The work of moving a key, in slots looked at.
const MOVE: usize = 4;
const HASH_SEED: u64 = 0x6469_6374;

/// The hash of a key that is all in its word.
#[inline]
fn word_hash(key: Eterm) -> u64 {
    // Fold the high bits so fixed low tag bits don't concentrate keys
    // into the same probe chain.
    let mixed = key.0.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    mixed ^ (mixed >> 32)
}

/// The hash of a key if a look settles it.
#[inline]
fn hash_at_a_look(key: Eterm, glance: &mut Glance) -> Option<u64> {
    if key.is_word_only_immed() { Some(word_hash(key)) } else { glance.hash_deep(key, HASH_SEED) }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn key_hash(key: Eterm) -> u64 {
    if key.is_word_only_immed() { word_hash(key) } else { term::hash_term(key, HASH_SEED) }
}

/// Whether `a` and `b`, which is not all in its word, are the same key, if a look settles that.
#[inline(always)]
fn equal_at_a_look(a: Eterm, b: Eterm, glance: &mut Glance) -> Option<bool> {
    if a.0 == b.0 { Some(true) } else if a.is_word_only_immed() { Some(false) } else { glance.equal_deep(a, b) }
}

#[derive(Clone, Copy)]
struct Slot {
    key: Eterm,
    value: Eterm,
    /// In a small table it may be missing: 0.
    hash: u64,
}

impl Slot {
    const EMPTY: Self = Self {
        key: Eterm::THE_NON_VALUE,
        value: Eterm::NIL,
        hash: 0,
    };

    fn is_empty(self) -> bool {
        self.key.is_non_value()
    }
}

/// Puts `slot`, whose key is not in the table, in the first free slot of its probe sequence: how
/// many keys it goes past.
#[inline]
fn settle(slots: &mut [Slot], slot: Slot) -> usize {
    let i = first_free(slots, slot.hash);
    slots[i] = slot;
    i.wrapping_sub(slot.hash as usize) & (slots.len() - 1)
}

#[inline]
fn first_free(slots: &[Slot], hash: u64) -> usize {
    let mask = slots.len() - 1;
    let mut i = hash as usize & mask;
    while !slots[i].is_empty() {
        i = (i + 1) & mask;
    }
    i
}

/// What there is to do before another table is all that is left.
enum Replacing {
    /// The new table as far as it is written, and which slot of the old one, in which everything
    /// still is, is the next to be taken over.
    New { slots: Vec<Slot>, capacity: usize, next: usize },
    /// What is left of the memory of the old one.
    Old(Vec<Slot>),
}

/// The new table, as far as there is one.
fn replacing(replacing: &mut Option<Box<Replacing>>) -> &mut [Slot] {
    match replacing.as_deref_mut() {
        Some(Replacing::New { slots, .. }) => slots,
        _ => &mut [],
    }
}

/// What a call with a key that takes more than a look knows by now.
#[derive(Default)]
pub(crate) struct Seek {
    /// The slot with the key, once that is known.
    found: Option<Option<usize>>,
    /// So many are behind: of those that may have the key, and of a small table those with their hash.
    passed: usize,
    hashed: usize,
    /// Of the key.
    hash: Option<u64>,
    hashing: Option<Box<Hashing>>,
    comparison: Option<Box<Comparison>>,
    /// Work beyond the budget it was done with: what is begun at the end of one is finished. It is taken off the next.
    owed: usize,
}

/// `go` goes through as many words as `budget` is worth, and `owed` is what it goes through beyond that.
fn walk<T>(budget: &mut usize, owed: &mut usize, go: impl FnOnce(&mut Few) -> T) -> T {
    const WORDS: usize = crate::scope::WORDS_PER_RED / crate::scheduler::COPY_WORK_PER_RED;
    let mut few = Few::new(budget.saturating_mul(WORDS));
    let result = go(&mut few);
    let gone = few.gone().div_ceil(WORDS);
    *owed += gone.saturating_sub(*budget);
    *budget = budget.saturating_sub(gone);
    result
}

impl Seek {
    /// For another key.
    pub(crate) fn renew(&mut self) {
        *self = Self { owed: self.owed, ..Self::default() };
    }

    /// Takes what is owed off `budget`; whether some of that is left.
    fn pays(&mut self, budget: &mut usize) -> bool {
        let paid = self.owed.min(*budget);
        self.owed -= paid;
        *budget -= paid;
        *budget != 0
    }

    /// The reductions owed for the last of the work.
    pub(crate) fn owed(&self) -> i64 {
        (self.owed / crate::scheduler::COPY_WORK_PER_RED) as i64
    }

    fn is_equal(&mut self, a: Eterm, b: Eterm, budget: &mut usize) -> Option<bool> {
        if a.0 == b.0 {
            return Some(true);
        }
        if a.is_word_only_immed() || b.is_word_only_immed() {
            return Some(false);
        }
        walk(budget, &mut self.owed, |walk| term::equal_with(a, b, &mut self.comparison, walk))
    }

    fn hash(&mut self, key: Eterm, budget: &mut usize) -> Option<u64> {
        if self.hashing.is_none() {
            let mut glance = Glance::new();
            let hash = hash_at_a_look(key, &mut glance);
            walk(budget, &mut self.owed, |walk| walk.took(glance.gone(), glance.gone() + crate::scope::WORD));
            if hash.is_some() {
                return hash;
            }
        }
        let hashing = self.hashing.get_or_insert_with(|| Box::new(Hashing::of(key, HASH_SEED)));
        let hash = walk(budget, &mut self.owed, |walk| hashing.finish(walk))?;
        self.hashing = None;
        Some(hash)
    }

    fn hash_of(&mut self, key: Eterm, budget: &mut usize) -> Option<u64> {
        if self.hash.is_none() {
            self.hash = self.hash(key, budget);
        }
        self.hash
    }
}

#[derive(Default)]
pub struct ProcDict {
    slots: Box<[Slot]>,
    len: usize,
    replacing: Option<Box<Replacing>>,
}

impl ProcDict {
    fn is_small(&self) -> bool {
        self.slots.len() <= SMALL_CAPACITY
    }

    /// `None` if a look does not settle it.
    #[inline]
    fn small_index(&self, key: Eterm) -> Option<Option<usize>> {
        if key.is_word_only_immed() { Some(self.small_word(key)) } else { self.small_term(key) }
    }

    #[inline(always)]
    fn small_word(&self, key: Eterm) -> Option<usize> {
        self.slots[..self.len].iter().position(|slot| slot.key.0 == key.0)
    }

    #[inline(always)]
    fn small_term(&self, key: Eterm) -> Option<Option<usize>> {
        let slots = &self.slots[..self.len];
        let mut glance = Glance::new();
        for (i, slot) in slots.iter().enumerate() {
            if equal_at_a_look(slot.key, key, &mut glance)? {
                return Some(Some(i));
            }
        }
        Some(None)
    }

    // Returns an occupied slot for this key or the first free slot in its probe
    // sequence, and the hash of the key. A hashed table always has at least one free slot.
    // `None` if a look does not settle it.
    // (Always: a call would be a tenth of a look.)
    #[inline(always)]
    fn find_slot(&self, key: Eterm) -> Option<(usize, u64)> {
        if key.is_word_only_immed() { Some(self.find_word(key)) } else { self.find_term(key) }
    }

    #[inline(always)]
    fn find_word(&self, key: Eterm) -> (usize, u64) {
        let mask = self.slots.len() - 1;
        let hash = word_hash(key);
        let mut i = hash as usize & mask;
        loop {
            let slot = self.slots[i];
            if slot.key.0 == key.0 || slot.is_empty() {
                return (i, hash);
            }
            i = (i + 1) & mask;
        }
    }

    #[inline(always)]
    fn find_term(&self, key: Eterm) -> Option<(usize, u64)> {
        let mask = self.slots.len() - 1;
        let mut glance = Glance::new();
        let hash = hash_at_a_look(key, &mut glance)?;
        let mut i = hash as usize & mask;
        loop {
            let slot = self.slots[i];
            if slot.is_empty() || slot.hash == hash && equal_at_a_look(slot.key, key, &mut glance)? {
                return Some((i, hash));
            }
            i = (i + 1) & mask;
        }
    }

    /// How many keys a look for `hash` that ends at slot `i` goes past.
    #[inline]
    fn passed(&self, i: usize, hash: u64) -> usize {
        let mask = self.slots.len() - 1;
        i.wrapping_sub(hash as usize) & mask
    }

    /// What `key` has, `undefined` if it is not there; `None` if that takes more than a look ([`ProcDict::seek`]).
    #[inline]
    pub fn get_in_place(&self, key: Eterm) -> Option<Eterm> {
        if !key.is_word_only_immed() {
            return self.get_term(key);
        }
        if self.is_small() {
            return Some(self.small_word(key).map_or(Eterm::UNDEFINED, |i| self.slots[i].value));
        }
        Some(self.value_or_undefined(self.find_word(key).0))
    }

    /// (A call of its own: it needs registers that a key which is all in its word does without.)
    #[inline(never)]
    fn get_term(&self, key: Eterm) -> Option<Eterm> {
        self.term_in_place(key)
    }

    /// [`ProcDict::get_in_place`] of a key that is not all in its word.
    #[inline(always)]
    pub(crate) fn term_in_place(&self, key: Eterm) -> Option<Eterm> {
        if self.is_small() {
            return Some(self.small_term(key)?.map_or(Eterm::UNDEFINED, |i| self.slots[i].value));
        }
        Some(self.value_or_undefined(self.find_term(key)?.0))
    }

    #[inline(always)]
    fn value_or_undefined(&self, i: usize) -> Eterm {
        let slot = self.slots[i];
        if slot.is_empty() { Eterm::UNDEFINED } else { slot.value }
    }

    /// Zero-allocation `put` fast path for the process-stack leaf BIF thunk.
    /// Returns `Some(previous_or_undefined)` when the write fits without growing
    /// the backing array, or `None` when a resize allocation is needed, or [`crate::scope::crowd`]
    /// has something to say, which needs the OS stack too, or the key takes more than a look.
    #[inline]
    pub fn put_in_place(&mut self, key: Eterm, value: Eterm) -> Option<Eterm> {
        self.put_quick::<false>(key, value)
    }

    /// The same for who is on the OS stack: a table that is not large may `GROW`.
    #[inline]
    pub(crate) fn put_quick<const GROW: bool>(&mut self, key: Eterm, value: Eterm) -> Option<Eterm> {
        debug_assert!(!key.is_non_value());
        if self.is_small() {
            if let Some(i) = self.small_index(key)? {
                return Some(core::mem::replace(&mut self.slots[i].value, value));
            }
            if self.len == self.slots.len() && !(GROW && self.grow_small()) {
                return None;
            }
            if self.is_small() {
                self.slots[self.len] = Slot { key, value, hash: 0 };
                self.len += 1;
                return Some(Eterm::UNDEFINED);
            }
        }
        let (mut i, hash) = self.find_slot(key)?;
        if !self.slots[i].is_empty() {
            return Some(core::mem::replace(&mut self.slots[i].value, value));
        }
        if self.len == self.slots.len() - self.slots.len() / 4 {
            if !GROW || self.slots.len() >= LARGE {
                return None;
            }
            self.resize(self.slots.len() * 2);
            i = first_free(&self.slots, hash);
        }
        if self.passed(i, hash) > crate::scope::CROWD {
            return None;
        }
        self.slots[i] = Slot { key, value, hash };
        self.len += 1;
        Some(Eterm::UNDEFINED)
    }

    /// Makes room in a small table; whether a look at each key was enough for that.
    #[inline(never)]
    fn grow_small(&mut self) -> bool {
        let size = self.slots.len();
        if size == SMALL_CAPACITY {
            for slot in self.slots.iter_mut().filter(|slot| slot.hash == 0) {
                let Some(hash) = hash_at_a_look(slot.key, &mut Glance::new()) else { return false };
                slot.hash = hash;
            }
        }
        self.resize((size * 2).max(4));
        true
    }

    /// Zero-allocation `erase` fast path for the process-stack leaf BIF thunk.
    /// Returns `Some(previous_or_undefined)` when no shrink resize is needed, or
    /// `None` to defer resizing, or a key that takes more than a look, to the OS-stack path.
    #[inline]
    pub fn erase_in_place(&mut self, key: Eterm) -> Option<Eterm> {
        if self.is_small() {
            let Some(i) = self.small_index(key)? else {
                return Some(Eterm::UNDEFINED);
            };
            return Some(self.remove_small(i));
        }
        let i = self.find_slot(key)?.0;
        let slot = self.slots[i];
        if slot.is_empty() {
            return Some(Eterm::UNDEFINED);
        }
        if self.len - 1 <= self.slots.len() / 4 {
            return None;
        }
        self.remove_slot(i);
        self.len -= 1;
        Some(slot.value)
    }

    #[inline]
    fn remove_small(&mut self, i: usize) -> Eterm {
        let value = self.slots[i].value;
        self.len -= 1;
        self.slots[i] = self.slots[self.len];
        self.slots[self.len] = Slot::EMPTY;
        value
    }

    /// The slot that has `key`, if one has: all that is said of one that the in-place methods leave. It goes on with
    /// `seek`, and is `None` where `budget` ends before that is known. The dictionary must not change before the
    /// whole call is done.
    #[cold]
    pub(crate) fn seek(&self, key: Eterm, seek: &mut Seek, budget: &mut usize) -> Option<Option<usize>> {
        if !seek.pays(budget) {
            return None;
        }
        if let Some(found) = seek.found {
            return Some(found);
        }
        let found = if self.is_small() {
            loop {
                if seek.passed == self.len {
                    break None;
                }
                if seek.is_equal(self.slots[seek.passed].key, key, budget)? {
                    break Some(seek.passed);
                }
                seek.passed += 1;
            }
        } else {
            let hash = seek.hash_of(key, budget)?;
            let mask = self.slots.len() - 1;
            loop {
                if *budget == 0 {
                    return None;
                }
                *budget -= 1;
                let i = (hash as usize).wrapping_add(seek.passed) & mask;
                let slot = self.slots[i];
                if slot.is_empty() {
                    break None;
                }
                if slot.hash == hash && seek.is_equal(slot.key, key, budget)? {
                    break Some(i);
                }
                seek.passed += 1;
            }
        };
        Some(*seek.found.insert(found))
    }

    pub(crate) fn value(&self, i: usize) -> Eterm {
        self.slots[i].value
    }

    pub(crate) fn replace(&mut self, i: usize, value: Eterm) -> Eterm {
        core::mem::replace(&mut self.slots[i].value, value)
    }

    /// Adds a key that [`ProcDict::seek`] did not find; whether that is done, or `budget` ends first.
    pub(crate) fn add(&mut self, key: Eterm, value: Eterm, seek: &mut Seek, budget: &mut usize) -> bool {
        debug_assert!(!key.is_non_value());
        let size = self.slots.len();
        if self.is_small() && self.len < SMALL_CAPACITY {
            if self.len == size {
                self.resize((size * 2).max(4));
            }
            self.slots[self.len] = Slot { key, value, hash: 0 };
            self.len += 1;
            return true;
        }
        if self.is_small() {
            while let Some(slot) = self.slots.get_mut(seek.hashed) {
                if slot.hash == 0 {
                    let Some(hash) = seek.hash(slot.key, budget) else { return false };
                    slot.hash = hash;
                }
                seek.hashed += 1;
            }
        }
        let Some(hash) = seek.hash_of(key, budget) else { return false };
        if !self.has_room(false) && !self.make_room(false, budget) {
            return false;
        }
        let size = self.slots.len();
        if self.is_small() || self.len == size - size / 4 {
            self.resize(size * 2);
        }
        let passed = settle(&mut self.slots, Slot { key, value, hash });
        self.len += 1;
        crate::scope::crowd(passed);
        true
    }

    /// Takes out what is in slot `i` ([`ProcDict::seek`]); its value, or `None` if `budget` ends before that is done.
    pub(crate) fn remove(&mut self, mut i: usize, budget: &mut usize) -> Option<Eterm> {
        if self.is_small() {
            return Some(self.remove_small(i));
        }
        let slot = self.slots[i];
        if !self.has_room(true) {
            if !self.make_room(true, budget) {
                return None;
            }
            let mask = self.slots.len() - 1;
            i = slot.hash as usize & mask;
            while self.slots[i].key.0 != slot.key.0 {
                i = (i + 1) & mask;
            }
        }
        self.remove_slot(i);
        self.len -= 1;
        // Bound the space and GC root scan after many erases. The gap between
        // growing and shrinking thresholds avoids rebuilding on every update.
        if self.len <= self.slots.len() / 4 {
            self.resize(self.slots.len() / 2);
        }
        Some(slot.value)
    }

    #[cold]
    fn resize(&mut self, capacity: usize) {
        let old = core::mem::replace(
            &mut self.slots,
            vec![Slot::EMPTY; capacity].into_boxed_slice(),
        );
        let live = old.iter().copied().filter(|slot| !slot.is_empty());
        if self.is_small() {
            for (dst, src) in self.slots[..self.len].iter_mut().zip(live) {
                *dst = src;
            }
            return;
        }
        for slot in live {
            settle(&mut self.slots, slot);
        }
    }

    /// Whether a key can be put (or erased, if this `erases`) without a large table having to be
    /// replaced first.
    #[inline]
    pub(crate) fn has_room(&self, erases: bool) -> bool {
        let size = self.slots.len();
        size < LARGE || if erases { self.len > size / 4 + 1 } else { self.len < size - size / 4 }
    }

    /// Replaces a table that has no room ([`ProcDict::has_room`]) by another, as far as `budget`
    /// goes: whether there is room now. Until the new one has taken its place the old one has
    /// everything, and the dictionary must not change. The memory of the old one may be left
    /// ([`ProcDict::release_old_step`]).
    #[cold]
    pub(crate) fn make_room(&mut self, erases: bool, budget: &mut usize) -> bool {
        // (That of the one before.)
        while self.has_old() {
            if *budget == 0 {
                return false;
            }
            self.release_old_step(budget, COPY_BYTES_PER_WORK);
        }
        let size = self.slots.len();
        let replacing = self.replacing.get_or_insert_with(|| {
            let capacity = if erases { size / 2 } else { size * 2 };
            Box::new(Replacing::New { slots: Vec::with_capacity(capacity), capacity, next: 0 })
        });
        let Replacing::New { slots, capacity, next } = &mut **replacing else { unreachable!("it is gone") };
        while *budget > 0 {
            if slots.len() < *capacity {
                let some = (*capacity - slots.len()).min(*budget);
                slots.resize(slots.len() + some, Slot::EMPTY);
                *budget -= some;
            } else if let Some(&slot) = self.slots.get(*next) {
                *next += 1;
                let work = if slot.is_empty() { 1 } else { MOVE + settle(slots, slot) };
                *budget = budget.saturating_sub(work);
            } else {
                let new = core::mem::take(slots).into_boxed_slice();
                let mut old = core::mem::replace(&mut self.slots, new).into_vec();
                old.clear();
                **replacing = Replacing::Old(old);
                return true;
            }
        }
        false
    }

    /// Whether there is memory left of a table that has been replaced.
    pub(crate) fn has_old(&self) -> bool {
        matches!(self.replacing.as_deref(), Some(Replacing::Old(_)))
    }

    /// Gives back some of that memory.
    pub(crate) fn release_old_step(&mut self, budget: &mut usize, bytes_per_work: usize) {
        if let Some(Replacing::Old(old)) = self.replacing.as_deref_mut() {
            let returned = release_vec_step(old, budget.saturating_mul(bytes_per_work));
            *budget = budget.saturating_sub(returned.bytes / bytes_per_work + 1);
            if returned.done {
                self.replacing = None;
            }
        }
    }

    /// Gives back some of the memory of a large dictionary that nobody needs any more, or a table of one.
    /// `None` if there is none.
    #[inline]
    pub(crate) fn release_step(&mut self, most: usize) -> Option<Returned> {
        if self.slots.len() < LARGE && self.replacing.is_none() {
            return None;
        }
        Some(self.release_large_step(most))
    }

    #[cold]
    fn release_large_step(&mut self, most: usize) -> Returned {
        let mut table = match self.replacing.take().map(|replacing| *replacing) {
            Some(Replacing::New { slots, .. } | Replacing::Old(slots)) => slots,
            None => {
                self.len = 0;
                core::mem::take(&mut self.slots).into_vec()
            }
        };
        table.clear();
        let returned = release_vec_step(&mut table, most);
        if !returned.done {
            self.replacing = Some(Box::new(Replacing::Old(table)));
        }
        returned
    }

    fn remove_slot(&mut self, mut gap: usize) {
        let mask = self.slots.len() - 1;
        let mut i = (gap + 1) & mask;
        while !self.slots[i].is_empty() {
            let slot = self.slots[i];
            let home = slot.hash as usize & mask;
            // Fill the gap if it lies on this key's probe path, including
            // clusters that wrap around the end of the table.
            if (gap.wrapping_sub(home) & mask) < (i.wrapping_sub(home) & mask) {
                self.slots[gap] = slot;
                gap = i;
            }
            i = (i + 1) & mask;
        }
        self.slots[gap] = Slot::EMPTY;
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    /// What is in slot `i`, of which there are so many as this is `Some` for.
    #[inline]
    pub(crate) fn slot(&self, i: usize) -> Option<Option<(Eterm, Eterm)>> {
        self.slots.get(i).map(|slot| (!slot.is_empty()).then_some((slot.key, slot.value)))
    }

}

/// All at once.
#[cfg(test)]
impl ProcDict {
    fn sought(&self, key: Eterm, seek: &mut Seek) -> Option<usize> {
        self.seek(key, seek, &mut { usize::MAX }).expect("without end")
    }

    pub fn get(&self, key: Eterm) -> Option<Eterm> {
        self.sought(key, &mut Seek::default()).map(|i| self.value(i))
    }

    pub fn put(&mut self, key: Eterm, value: Eterm) -> Option<Eterm> {
        let mut seek = Seek::default();
        if let Some(i) = self.sought(key, &mut seek) {
            return Some(self.replace(i, value));
        }
        assert!(self.add(key, value, &mut seek, &mut { usize::MAX }));
        self.release_old();
        None
    }

    pub fn erase(&mut self, key: Eterm) -> Option<Eterm> {
        let i = self.sought(key, &mut Seek::default())?;
        let value = self.remove(i, &mut { usize::MAX });
        self.release_old();
        value
    }

    fn release_old(&mut self) {
        while self.has_old() {
            self.release_old_step(&mut { usize::MAX }, COPY_BYTES_PER_WORK);
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn sorted_entries(&self) -> Vec<(Eterm, Eterm)> {
        crate::scope::pass_wide(self.len);
        let mut entries = Vec::with_capacity(self.len);
        entries.extend(
            self.slots
                .iter()
                .filter(|slot| !slot.is_empty())
                .map(|slot| (slot.key, slot.value)),
        );
        term::sort_map_entries(&mut entries);
        entries
    }
}

impl ProcDict {
    pub(crate) fn visit_roots(&mut self, mut visit: impl FnMut(&mut Eterm)) {
        for slot in self.slots.iter_mut().chain(replacing(&mut self.replacing)).filter(|slot| !slot.is_empty()) {
            visit(&mut slot.key);
            visit(&mut slot.value);
        }
    }

    /// [`Self::visit_roots`] in turns, `at` slots of which are behind: `visit` says whether to go
    /// on; whether all have been visited.
    pub(crate) fn visit_roots_from(&mut self, at: &mut usize, mut visit: impl FnMut(&mut Eterm, &mut Eterm) -> bool) -> bool {
        let all = self.slots.len();
        while let Some(slot) = match at.checked_sub(all) {
            None => self.slots.get_mut(*at),
            Some(at) => replacing(&mut self.replacing).get_mut(at),
        } {
            *at += 1;
            // Those of an empty slot are immediates.
            if !visit(&mut slot.key, &mut slot.value) {
                return false;
            }
        }
        true
    }

    pub(crate) fn allocated_bytes(&self) -> usize {
        let other = match self.replacing.as_deref() {
            Some(Replacing::New { slots, .. } | Replacing::Old(slots)) => slots.capacity(),
            None => 0,
        };
        core::mem::size_of_val(&*self.slots) + other * core::mem::size_of::<Slot>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::{self, HeapFrag};
    use crate::term::tests::HASH_TEST_KEYS;

    #[test]
    fn structural_keys_keep_probe_chains_short() {
        let mut results = Vec::new();

        for (shape, make_key) in HASH_TEST_KEYS {
            let mut source = HeapFrag::new();
            let mut dict = ProcDict::default();
            for i in 0..1_024 {
                assert_eq!(dict.put(make_key(&mut source, i), Eterm::small(i)), None);
            }
            assert_eq!(dict.slots.len(), 2_048);
            let mask = dict.slots.len() - 1;
            let mut occupied = [false; 2_048];
            let mut longest = 0;
            let mut queries = HeapFrag::new();
            for i in 0..1_024 {
                let key = make_key(&mut queries, i);
                let hash = key_hash(key);
                let home = hash as usize & mask;
                occupied[home] = true;
                let (slot, _) = dict.find_slot(key).unwrap();
                longest = longest.max((slot.wrapping_sub(home) & mask) + 1);
                assert_eq!(dict.get(key), Some(Eterm::small(i)));
            }
            let count = occupied.into_iter().filter(|&bucket| bucket).count();
            results.push((shape, count, longest));
        }

        assert!(
            results.iter().all(|&(_, buckets, probes)| buckets >= 400 && probes <= 32),
            "expected at least 400 initial buckets and at most 32 successful probes: {results:?}"
        );
    }

    /// A look finds the hash that going through all of a key does, and knows keys apart that differ at their end.
    #[test]
    fn a_look_goes_on_into_what_comes_last() {
        type Wrap = fn(&mut HeapFrag, Eterm) -> Eterm;
        let wraps: [Wrap; 6] = [
            |h, t| heap::make_tuple(h, &[Eterm::OK, t]),
            |h, t| heap::make_tuple(h, &[t, Eterm::OK]),
            |h, t| heap::make_cons(h, Eterm::OK, t),
            |h, t| heap::make_cons(h, t, Eterm::NIL),
            |h, t| crate::map::from_pairs(h, &[(Eterm::OK, t)]),
            |h, t| crate::map::from_pairs(h, &[(t, Eterm::OK)]),
        ];
        let ends: [fn(&mut HeapFrag, i64) -> Eterm; 6] = [
            |_, i| Eterm::small(i),
            |h, i| heap::make_float(h, i as f64),
            |h, i| heap::make_ref(h, i as u64, 7),
            |h, i| heap::make_binary(h, &[i as u8; 9]),
            |h, i| heap::make_int_i128(h, (1 << 90) + i as i128),
            |h, i| heap::make_charlist(h, &format!("key {i}")),
        ];
        let mut h = HeapFrag::new();
        for shape in 0..6usize.pow(4) {
            for end in ends {
                let [a, same, other] = [1, 1, 2].map(|i| {
                    let end = end(&mut h, i);
                    (0..4).fold(end, |t, depth| wraps[shape / 6usize.pow(depth) % 6](&mut h, t))
                });
                assert_eq!(hash_at_a_look(a, &mut Glance::new()), Some(key_hash(same)), "{a}");
                assert_eq!(equal_at_a_look(a, same, &mut Glance::new()), Some(true), "{a}");
                assert_eq!(equal_at_a_look(a, other, &mut Glance::new()), Some(false), "{a} {other}");
            }
        }
    }

    #[test]
    fn hashed_dictionary_updates_the_same_boxed_key() {
        let mut dict = ProcDict::default();
        for i in 0..SMALL_CAPACITY {
            dict.put(Eterm::small(i as i64), Eterm::NIL);
        }
        let mut source = HeapFrag::new();
        let key = heap::make_binary(&mut source, b"dictionary key");
        assert_eq!(dict.put(key, Eterm::small(1)), None);
        assert!(!dict.is_small());
        assert_eq!(dict.put(key, Eterm::small(2)), Some(Eterm::small(1)));
        assert_eq!(dict.put(key, Eterm::small(3)), Some(Eterm::small(2)));
        assert_eq!(dict.len, SMALL_CAPACITY + 1);

        let mut query = HeapFrag::new();
        let rebuilt = heap::make_binary(&mut query, b"dictionary key");
        assert_ne!(key.0, rebuilt.0);
        assert_eq!(dict.get(rebuilt), Some(Eterm::small(3)));
    }

    #[test]
    fn top_level_local_identifiers_are_exact_keys() {
        let mut heap = crate::heap::HeapFrag::new();
        let node = term::local_node();
        let pid = term::make_ext_pid(&mut heap, node, 17, 0, 0);
        let port = term::make_ext_port(&mut heap, node, 17, 0);
        for (local, boxed) in [(Eterm::from_pid(17), pid), (Eterm::from_port(17), port)] {
            assert!(term::eq_exact(local, boxed));
            for (key, alias) in [(local, boxed), (boxed, local)] {
                for extra_keys in [0, 2 * SMALL_CAPACITY] {
                    let mut dict = ProcDict::default();
                    assert_eq!(dict.put(key, Eterm::TRUE), None);
                    for i in 0..extra_keys {
                        dict.put(Eterm::small(i as i64), Eterm::NIL);
                    }
                    assert_eq!(dict.is_small(), extra_keys == 0);
                    assert_eq!(dict.get(alias), Some(Eterm::TRUE));
                    assert_eq!(dict.put(alias, Eterm::FALSE), Some(Eterm::TRUE));
                    assert_eq!(dict.len, extra_keys + 1);
                    assert_eq!(dict.get(key), Some(Eterm::FALSE));
                    assert_eq!(dict.erase(alias), Some(Eterm::FALSE));
                    assert_eq!(dict.len, extra_keys);
                    assert_eq!(dict.get(key), None);
                    assert_eq!(dict.get(alias), None);
                }
            }
        }
    }

    #[test]
    fn compound_keys_with_equivalent_local_identifiers_survive_growth() {
        let mut heap = crate::heap::HeapFrag::new();
        let node = term::local_node();
        let pid = term::make_ext_pid(&mut heap, node, 17, 0, 0);
        let port = term::make_ext_port(&mut heap, node, 17, 0);
        let boxed = crate::heap::make_tuple(&mut heap, &[pid, port]);
        let local = crate::heap::make_tuple(&mut heap, &[Eterm::from_pid(17), Eterm::from_port(17)]);
        assert!(term::eq_exact(boxed, local));

        let mut dict = ProcDict::default();
        assert_eq!(dict.put(boxed, Eterm::TRUE), None);
        assert_eq!(dict.get(local), Some(Eterm::TRUE));
        for i in 0..32 {
            dict.put(Eterm::small(i), Eterm::NIL);
        }
        assert_eq!(dict.get(local), Some(Eterm::TRUE));
        assert_eq!(dict.erase(local), Some(Eterm::TRUE));
        assert_eq!(dict.get(boxed), None);
    }

    #[test]
    fn deleting_from_wrapped_probe_chains_keeps_surviving_keys() {
        let mut dict = ProcDict {
            slots: vec![Slot::EMPTY; 16].into_boxed_slice(),
            ..Default::default()
        };
        let keys: Vec<_> = (0..)
            .map(Eterm::small)
            .filter(|&key| key_hash(key) & 15 == 15)
            .take(8)
            .collect();
        for &key in &keys {
            assert_eq!(dict.put(key, key), None);
        }
        assert_eq!(dict.erase(keys[1]), Some(keys[1]));
        assert_eq!(dict.erase(keys[0]), Some(keys[0]));
        for &key in &keys[2..] {
            assert_eq!(dict.get(key), Some(key));
        }
        assert_eq!(dict.get(keys[1]), None);
        assert_eq!(dict.put(keys[1], Eterm::TRUE), None);
        assert_eq!(dict.get(keys[1]), Some(Eterm::TRUE));
    }

    #[test]
    fn a_large_table_is_replaced_in_steps() {
        for budget in [1, 7, 1000, usize::MAX] {
            let mut source = HeapFrag::new();
            let mut key = |i: i64| heap::make_tuple(&mut source, &[Eterm::small(i), Eterm::NIL]);
            let mut dict = ProcDict::default();
            let mut step = |dict: &mut ProcDict, erases: bool, keys: std::ops::Range<i64>, sizes: [usize; 2]| {
                assert!(!dict.has_room(erases) && dict.slots.len() == sizes[0]);
                let (mut steps, mut most) = (1, 0);
                while !dict.make_room(erases, &mut budget.clone()) {
                    let there = keys.start + steps % (keys.end - keys.start);
                    assert_eq!(dict.get(key(there)), Some(Eterm::small(there)));
                    assert!(!dict.has_room(erases) && dict.len == keys.end as usize - keys.start as usize);
                    most = most.max(dict.allocated_bytes());
                    steps += 1;
                }
                assert!(dict.has_room(erases) && dict.has_old() && dict.slots.len() == sizes[1]);
                assert!(keys.clone().all(|i| dict.get(key(i)) == Some(Eterm::small(i))));
                if budget < 1000 {
                    let both = (sizes[0] + sizes[1]) * size_of::<Slot>();
                    assert!(most == both && steps as usize > (sizes[1] + dict.len) / budget, "{most} bytes, {steps} steps");
                }
                while dict.has_old() {
                    dict.release_old_step(&mut budget.clone(), 64);
                }
                assert_eq!(dict.allocated_bytes(), sizes[1] * size_of::<Slot>());
            };
            let mut other = HeapFrag::new();
            let mut again = |i: i64| heap::make_tuple(&mut other, &[Eterm::small(i), Eterm::NIL]);
            for i in 0..1536 {
                dict.put(again(i), Eterm::small(i));
            }
            step(&mut dict, false, 0..1536, [2048, 4096]);
            for i in 0..511 {
                assert!(dict.has_room(true));
                assert_eq!(dict.erase(again(i)), Some(Eterm::small(i)));
            }
            step(&mut dict, true, 511..1536, [4096, 2048]);
        }
    }

    /// Both tables are gone through, and a dictionary that is given up on the way is given back with both.
    #[test]
    fn a_table_that_is_replaced_is_seen_by_the_collector_and_given_back() {
        let mut dict = ProcDict::default();
        (0..1536).for_each(|i| _ = dict.put(Eterm::small(i), Eterm::NIL));
        let mut some = 4096 + 5000;
        assert!(!dict.make_room(false, &mut some));
        let Some(Replacing::New { slots, .. }) = dict.replacing.as_deref() else { panic!("it is not done") };
        let moved = slots.iter().filter(|slot| !slot.is_empty()).count();
        assert!(moved > 100 && moved < 1536, "{moved}");
        let mut seen = 0;
        dict.visit_roots(|term| {
            seen += 1;
            if term.is_nil() {
                *term = Eterm::TRUE;
            }
        });
        assert_eq!(seen, 2 * (1536 + moved));
        while !dict.make_room(false, &mut 100) {}
        assert!((0..1536).all(|i| dict.get(Eterm::small(i)) == Some(Eterm::TRUE)));
        while dict.release_step(1).is_some() {}
        assert_eq!((dict.len, dict.allocated_bytes()), (0, 0));
    }

    #[test]
    fn erasing_many_keys_returns_to_small_storage() {
        let mut dict = ProcDict::default();
        for i in 0..128 {
            assert_eq!(dict.put(Eterm::small(i), Eterm::small(-i)), None);
        }
        for i in 0..125 {
            assert_eq!(dict.erase(Eterm::small(i)), Some(Eterm::small(-i)));
        }
        assert!(dict.is_small());
        for i in 125..128 {
            assert_eq!(dict.get(Eterm::small(i)), Some(Eterm::small(-i)));
        }
    }
}
