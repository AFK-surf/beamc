//! Process-private dictionary storage. The collector relocates keys and values
//! in their slots, so the index hashes term contents independently of their
//! addresses. Erlang sees fresh lists when enumerating the dictionary.

use crate::term::{self, Eterm};

const SMALL_CAPACITY: usize = 8;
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

#[derive(Default)]
pub struct ProcDict {
    slots: Box<[Slot]>,
    len: usize,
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
    #[inline]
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
            let i = self.find_slot(slot.key, slot.hash);
            self.slots[i] = slot;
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

    /// OTP leaves the order unspecified. Visit each slot once, without
    /// comparing keys (a single key may itself be an arbitrarily deep term).
    fn slots_for_list(&self) -> &[Slot] {
        // Allow for the snapshot and the resulting list of pairs.
        let room = self.len <= crate::scope::WIDE || crate::scope::has_room_for::<[Eterm; 7]>(self.len);
        if !room {
            return &[];
        }
        crate::work::count(self.slots.len(), crate::work::DICT_SLOTS);
        &self.slots
    }

    pub(crate) fn entries(&self) -> impl DoubleEndedIterator<Item = (Eterm, Eterm)> + '_ {
        self.slots_for_list().iter().filter(|slot| !slot.is_empty()).map(|slot| (slot.key, slot.value))
    }

    // The caller needs to allocate on the same process while consuming
    // these terms. Keep only the fields it needs, and check room first.
    pub(crate) fn snapshot<T>(&self, mut project: impl FnMut((Eterm, Eterm)) -> T) -> Vec<T> {
        let mut out = Vec::new();
        for item in self.entries() {
            if out.is_empty() {
                out.reserve_exact(self.len);
            }
            out.push(project(item));
        }
        out
    }

    pub(crate) fn visit_roots(&mut self, mut visit: impl FnMut(&mut Eterm)) {
        for slot in self.slots.iter_mut().filter(|slot| !slot.is_empty()) {
            visit(&mut slot.key);
            visit(&mut slot.value);
        }
    }

    pub(crate) fn allocated_bytes(&self) -> usize {
        core::mem::size_of_val(&*self.slots)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::heap::{self, HeapFrag};
    use crate::term::tests::HASH_TEST_KEYS;

    #[test]
    fn dictionary_enumeration_visits_each_live_slot_once() {
        for n in [128, 2048] {
            let mut dict = ProcDict::default();
            for i in 0..n {
                dict.put(Eterm::small(n - i), Eterm::small(i));
            }
            for i in (1..=n).step_by(3) {
                dict.erase(Eterm::small(i));
            }
            let mut visited = 0;
            let expected: Vec<_> = dict.slots.iter()
                .filter(|s| !s.is_empty()).map(|s| (s.key, s.value)).collect();
            let pairs = dict.snapshot(|pair| {
                visited += 1;
                pair
            });
            assert_eq!(pairs, expected);
            assert_eq!(visited, dict.len);
            assert!(dict.slots.len() <= 4 * visited);
        }
    }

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
            len: 0,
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
