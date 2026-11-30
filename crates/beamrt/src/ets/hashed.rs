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

const EMPTY: u32 = u32::MAX;
const MIN_INDEX: usize = 16;

/// The objects stored under one key: exactly one for a `set`, one or more for bags.
pub enum Objs {
    One(OwnedTerm),
    Many(Vec<OwnedTerm>),
}

impl Objs {
    #[inline]
    pub fn as_slice(&self) -> &[OwnedTerm] {
        match self {
            Objs::One(o) => core::slice::from_ref(o),
            Objs::Many(v) => v,
        }
    }

    #[inline]
    pub fn first_mut(&mut self) -> Option<&mut OwnedTerm> {
        match self {
            Objs::One(o) => Some(o),
            Objs::Many(v) => v.first_mut(),
        }
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn push(&mut self, o: OwnedTerm) {
        match self {
            Objs::Many(v) => v.push(o),
            Objs::One(_) => {
                let Objs::One(first) = core::mem::replace(self, Objs::Many(Vec::new())) else {
                    unreachable!()
                };
                *self = Objs::Many(vec![first, o]);
            }
        }
    }

    /// Keeps the objects `keep` accepts; returns how many were removed.
    pub fn retain(&mut self, mut keep: impl FnMut(&OwnedTerm) -> bool) -> usize {
        match self {
            Objs::One(o) => {
                if keep(o) {
                    0
                } else {
                    *self = Objs::Many(Vec::new());
                    1
                }
            }
            Objs::Many(v) => {
                let before = v.len();
                v.retain(keep);
                before - v.len()
            }
        }
    }

    pub fn into_vec(self) -> Vec<OwnedTerm> {
        match self {
            Objs::One(o) => vec![o],
            Objs::Many(v) => v,
        }
    }
}

enum State {
    Live(Objs),
    /// A deleted key (a copy of it), kept for `next/2` until the shard is compacted.
    Dead(OwnedTerm),
}

struct Slot {
    hash: u64,
    state: State,
}

/// One hash shard (see the module docs).
pub struct HashShard {
    keypos: usize,
    slots: Vec<Slot>,
    index: Vec<u32>,
    /// `64 - log2(index.len())` (multiply-shift bucket selection).
    shift: u32,
    live: usize,
    dead: usize,
}

#[inline]
fn bucket(hash: u64, shift: u32) -> usize {
    (hash.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> shift) as usize
}

impl HashShard {
    pub fn new(keypos: usize) -> Self {
        HashShard {
            keypos,
            slots: Vec::new(),
            index: Vec::new(),
            shift: 64,
            live: 0,
            dead: 0,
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
            State::Dead(k) => k.term(),
        }
    }

    /// The slot of `key` (live or dead).
    #[inline]
    fn find(&self, hash: u64, key: Term) -> Option<usize> {
        if self.index.is_empty() {
            return None;
        }
        let mask = self.index.len() - 1;
        let mut i = bucket(hash, self.shift);
        loop {
            let s = self.index[i];
            if s == EMPTY {
                return None;
            }
            let slot = &self.slots[s as usize];
            if slot.hash == hash && heap::eq_exact(self.slot_key(slot), key) {
                return Some(s as usize);
            }
            i = (i + 1) & mask;
        }
    }

    /// The live objects under `key`.
    #[inline]
    pub fn get(&self, hash: u64, key: Term) -> Option<&Objs> {
        match &self.slots[self.find(hash, key)?].state {
            State::Live(o) => Some(o),
            State::Dead(_) => None,
        }
    }

    #[inline]
    pub fn get_mut(&mut self, hash: u64, key: Term) -> Option<&mut Objs> {
        let i = self.find(hash, key)?;
        match &mut self.slots[i].state {
            State::Live(o) => Some(o),
            State::Dead(_) => None,
        }
    }

    pub fn contains(&self, hash: u64, key: Term) -> bool {
        self.get(hash, key).is_some()
    }

    fn index_insert(index: &mut [u32], shift: u32, hash: u64, slot: u32) {
        let mask = index.len() - 1;
        let mut i = bucket(hash, shift);
        while index[i] != EMPTY {
            i = (i + 1) & mask;
        }
        index[i] = slot;
    }

    fn rebuild_index(&mut self, size: usize) {
        self.index.clear();
        self.index.resize(size, EMPTY);
        self.shift = 64 - size.trailing_zeros();
        for (i, s) in self.slots.iter().enumerate() {
            Self::index_insert(&mut self.index, self.shift, s.hash, i as u32);
        }
    }

    /// Drops the dead slots once they outnumber the live ones (amortized `O(1)`).
    fn maybe_compact(&mut self) {
        if self.dead > 16 && self.dead > self.live {
            self.slots.retain(|s| matches!(s.state, State::Live(_)));
            self.dead = 0;
            let size = self.index.len();
            self.rebuild_index(size);
        }
    }

    /// Stores `objs` under `key`, which has no live objects (a dead slot is revived in place).
    pub fn insert_new(&mut self, hash: u64, key: Term, objs: Objs) {
        debug_assert!(!objs.is_empty());
        if let Some(i) = self.find(hash, key) {
            let slot = &mut self.slots[i];
            debug_assert!(matches!(slot.state, State::Dead(_)));
            slot.state = State::Live(objs);
            self.dead -= 1;
            self.live += 1;
            return;
        }
        self.maybe_compact();
        if (self.slots.len() + 1) * 2 > self.index.len() {
            let size = (self.index.len() * 2).max(MIN_INDEX);
            self.rebuild_index(size);
        }
        let n = u32::try_from(self.slots.len()).expect("ETS shard overflow");
        assert!(n != EMPTY, "ETS shard overflow");
        self.slots.push(Slot {
            hash,
            state: State::Live(objs),
        });
        Self::index_insert(&mut self.index, self.shift, hash, n);
        self.live += 1;
    }

    /// Removes and returns the objects under `key`.
    pub fn remove(&mut self, hash: u64, key: Term) -> Option<Objs> {
        let i = self.find(hash, key)?;
        if !matches!(self.slots[i].state, State::Live(_)) {
            return None;
        }
        let k = OwnedTerm::new(self.slot_key(&self.slots[i]));
        let State::Live(objs) = core::mem::replace(&mut self.slots[i].state, State::Dead(k)) else {
            unreachable!()
        };
        self.live -= 1;
        self.dead += 1;
        Some(objs)
    }

    /// Keeps the objects under `key` that `keep` accepts (removing the key when none is
    /// left); returns how many objects were removed.
    pub fn retain_objs(
        &mut self,
        hash: u64,
        key: Term,
        mut keep: impl FnMut(&OwnedTerm) -> bool,
    ) -> usize {
        let Some(i) = self.find(hash, key) else {
            return 0;
        };
        let State::Live(objs) = &mut self.slots[i].state else {
            return 0;
        };
        if objs.as_slice().iter().any(&mut keep) {
            objs.retain(keep)
        } else {
            self.remove(hash, key).map_or(0, |o| o.len())
        }
    }

    /// Removes everything (dead slots included).
    pub fn clear(&mut self) {
        self.slots.clear();
        self.index.clear();
        self.shift = 64;
        self.live = 0;
        self.dead = 0;
    }

    /// Live objects, per key in insertion order.
    pub fn values(&self) -> impl Iterator<Item = &Objs> {
        self.slots.iter().filter_map(|s| match &s.state {
            State::Live(o) => Some(o),
            State::Dead(_) => None,
        })
    }

    /// The first live key.
    pub fn first_key(&self) -> Option<Term> {
        self.first_key_from(0)
    }

    fn first_key_from(&self, from: usize) -> Option<Term> {
        self.slots[from.min(self.slots.len())..]
            .iter()
            .find(|s| matches!(s.state, State::Live(_)))
            .map(|s| self.slot_key(s))
    }

    /// The live key after `key` (`Some(None)` = none): `None` when `key` is not in this
    /// shard at all.
    pub fn next_key(&self, hash: u64, key: Term) -> Option<Option<Term>> {
        let i = self.find(hash, key)?;
        Some(self.first_key_from(i + 1))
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
    fn insert_get_remove_iterate_in_insertion_order() {
        let mut h = Heap::new();
        let mut s = HashShard::new(1);
        let order: Vec<i64> = (0..1000).map(|i| (i * 7919) % 1000).collect();
        for &k in &order {
            let (hash, key) = hk(k);
            assert!(!s.contains(hash, key));
            s.insert_new(hash, key, Objs::One(obj(&mut h, k, k * 2)));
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
        assert_eq!(s.first_key(), None);
        // Revive in place, then compaction on insert drops the dead slots.
        let (h5, k5) = hk(5);
        s.insert_new(h5, k5, Objs::One(obj(&mut h, 5, 1)));
        assert_eq!(s.len(), 1);
        let (h9, k9) = hk(5000);
        s.insert_new(h9, k9, Objs::One(obj(&mut h, 5000, 1)));
        assert_eq!(s.slots.len(), 2, "dead slots compacted");
        assert_eq!(
            s.next_key(hk(7).0, hk(7).1),
            None,
            "gone after compaction"
        );
        assert_eq!(s.first_key(), Some(k5));
        assert_eq!(s.next_key(h5, k5), Some(Some(k9)));
        assert_eq!(s.next_key(h9, k9), Some(None));
    }

    #[test]
    fn colliding_hashes_are_told_apart_by_key() {
        let mut h = Heap::new();
        let mut s = HashShard::new(1);
        // Same (forced) hash for every key: everything probes one cluster.
        for k in 0..100 {
            s.insert_new(42, small(k), Objs::One(obj(&mut h, k, k)));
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
        let mut o = Objs::One(obj(&mut h, 1, 1));
        o.push(obj(&mut h, 1, 2));
        o.push(obj(&mut h, 1, 3));
        assert_eq!(o.len(), 3);
        assert_eq!(o.retain(|x| x.tuple_elem(1) != Some(small(2))), 1);
        assert_eq!(o.len(), 2);
        let mut one = Objs::One(obj(&mut h, 1, 1));
        assert_eq!(one.retain(|_| false), 1);
        assert!(one.is_empty());
    }
}
