//! Process-private dictionary storage. The collector relocates keys and values
//! in their slots, so the index hashes term contents independently of their
//! addresses. Erlang sees fresh lists when enumerating the dictionary.

use crate::heap::{release_vec_step, Returned};
use crate::scheduler::COPY_BYTES_PER_WORK;
use crate::term::{self, Eterm};

const SMALL_CAPACITY: usize = 8;
/// A table of so many slots or more is replaced in turns ([`ProcDict::make_room`]).
const LARGE: usize = 1024;
/// The work of moving a key, in slots looked at.
const MOVE: usize = 4;
const HASH_SEED: u64 = 0x6469_6374;

#[inline]
pub(crate) fn key_hash(key: Eterm) -> u64 {
    if key.is_word_only_immed() {
        // Fold the high bits so fixed low tag bits don't concentrate keys
        // into the same probe chain.
        let mixed = key.0.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        mixed ^ (mixed >> 32)
    } else {
        term::hash_term(key, HASH_SEED)
    }
}

#[derive(Clone, Copy)]
struct Slot {
    key: Eterm,
    value: Eterm,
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
    let mask = slots.len() - 1;
    let home = slot.hash as usize & mask;
    let mut i = home;
    while !slots[i].is_empty() {
        i = (i + 1) & mask;
    }
    slots[i] = slot;
    i.wrapping_sub(home) & mask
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

    fn small_index(&self, key: Eterm) -> Option<usize> {
        let slots = &self.slots[..self.len];
        if key.is_word_only_immed() {
            return slots.iter().position(|slot| slot.key.0 == key.0);
        }
        slots
            .iter()
            .position(|slot| slot.key.0 == key.0 || crate::map::key_eq(slot.key, key))
    }

    // Returns an occupied slot for this key or the first free slot in its probe
    // sequence. A hashed table always has at least one free slot.
    // (Always: a call would be a tenth of a look.)
    #[inline(always)]
    fn find_slot(&self, key: Eterm, hash: u64) -> usize {
        let mask = self.slots.len() - 1;
        let mut i = hash as usize & mask;
        if key.is_word_only_immed() {
            loop {
                let slot = self.slots[i];
                if slot.key.0 == key.0 || slot.is_empty() {
                    return i;
                }
                i = (i + 1) & mask;
            }
        }
        loop {
            let slot = self.slots[i];
            if slot.key.0 == key.0
                || slot.is_empty()
                || (slot.hash == hash && crate::map::key_eq(slot.key, key))
            {
                return i;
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

    #[inline]
    pub fn get(&self, key: Eterm) -> Option<Eterm> {
        if self.is_small() {
            return self.small_index(key).map(|i| self.slots[i].value);
        }
        let index = self.find_slot(key, key_hash(key));
        let slot = self.slots[index];
        (!slot.is_empty()).then_some(slot.value)
    }

    /// Zero-allocation `put` fast path for the process-stack leaf BIF thunk.
    /// Returns `Some(previous_or_undefined)` when the write fits without growing
    /// the backing array, or `None` when a resize allocation is needed, or [`crate::scope::crowd`]
    /// has something to say, which needs the OS stack too.
    #[inline]
    pub fn put_in_place(&mut self, key: Eterm, value: Eterm) -> Option<Eterm> {
        debug_assert!(!key.is_non_value());
        if self.is_small() {
            if let Some(i) = self.small_index(key) {
                return Some(core::mem::replace(&mut self.slots[i].value, value));
            }
            if self.len == self.slots.len() {
                return None;
            }
            self.slots[self.len] = Slot {
                key,
                value,
                hash: 0,
            };
            self.len += 1;
            return Some(Eterm::UNDEFINED);
        }
        let hash = key_hash(key);
        let i = self.find_slot(key, hash);
        if !self.slots[i].is_empty() {
            return Some(core::mem::replace(&mut self.slots[i].value, value));
        }
        if self.len == self.slots.len() - self.slots.len() / 4 || self.passed(i, hash) > crate::scope::CROWD {
            return None;
        }
        self.slots[i] = Slot { key, value, hash };
        self.len += 1;
        Some(Eterm::UNDEFINED)
    }

    /// Zero-allocation `erase` fast path for the process-stack leaf BIF thunk.
    /// Returns `Some(previous_or_undefined)` when no shrink resize is needed, or
    /// `None` to defer resizing to the OS-stack path.
    #[inline]
    pub fn erase_in_place(&mut self, key: Eterm) -> Option<Eterm> {
        if self.is_small() {
            let Some(i) = self.small_index(key) else {
                return Some(Eterm::UNDEFINED);
            };
            let value = self.slots[i].value;
            self.len -= 1;
            self.slots[i] = self.slots[self.len];
            self.slots[self.len] = Slot::EMPTY;
            return Some(value);
        }
        let i = self.find_slot(key, key_hash(key));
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

    pub fn put(&mut self, key: Eterm, value: Eterm) -> Option<Eterm> {
        debug_assert!(!key.is_non_value());
        if self.is_small() {
            if let Some(i) = self.small_index(key) {
                return Some(core::mem::replace(&mut self.slots[i].value, value));
            }
            if self.len == self.slots.len() {
                self.resize((self.slots.len() * 2).max(4));
            }
            if self.is_small() {
                self.slots[self.len] = Slot {
                    key,
                    value,
                    hash: 0,
                };
                self.len += 1;
                return None;
            }
        }
        let hash = key_hash(key);
        let mut i = self.find_slot(key, hash);
        if !self.slots[i].is_empty() {
            return Some(core::mem::replace(&mut self.slots[i].value, value));
        }
        if self.len == self.slots.len() - self.slots.len() / 4 {
            self.resize(self.slots.len() * 2);
            i = self.find_slot(key, hash);
        }
        crate::scope::crowd(self.passed(i, hash));
        self.slots[i] = Slot { key, value, hash };
        self.len += 1;
        None
    }

    #[cold]
    fn resize(&mut self, capacity: usize) {
        let small = self.is_small();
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
        for mut slot in live {
            if small {
                slot.hash = key_hash(slot.key);
            }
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

    pub fn erase(&mut self, key: Eterm) -> Option<Eterm> {
        if self.is_small() {
            let i = self.small_index(key)?;
            let value = self.slots[i].value;
            self.len -= 1;
            self.slots[i] = self.slots[self.len];
            self.slots[self.len] = Slot::EMPTY;
            return Some(value);
        }
        let i = self.find_slot(key, key_hash(key));
        let slot = self.slots[i];
        if slot.is_empty() {
            return None;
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

    #[cfg(all(test, not(target_arch = "wasm32")))]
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
                let slot = dict.find_slot(key, hash);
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
