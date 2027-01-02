//! Dense process relations. Only hashes and slots go in the index: boxed peers can
//! move during GC. Short lists allocate only their Vec buffer.

use super::{same_peer, Link, MonEntry};
use crate::term::Eterm;
use crate::scope;
use hashbrown::HashTable;
use std::hash::{BuildHasher, RandomState};

// Local IDs are allocated by the runtime. Use the upper bits of the
// golden-ratio product so even tag-aligned IDs spread across buckets.
fn scalar_hash(id: u64, seed: u64) -> u32 {
    ((id ^ seed).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 32) as u32
}

pub trait Relation {
    type Key: Copy + Eq;
    fn key(&self) -> Self::Key;
    fn matches(&self, key: Self::Key) -> bool { self.key() == key }
    fn hash(key: Self::Key, seed: u64) -> u32;
}

impl Relation for Link {
    type Key = Eterm;
    fn key(&self) -> Eterm { self.peer }
    fn matches(&self, key: Eterm) -> bool { same_peer(self.peer, key) }
    fn hash(key: Eterm, seed: u64) -> u32 {
        if key.is_boxed() { crate::map::key_hash(key) as u32 } else { scalar_hash(key.0, seed) }
    }
}

impl Relation for u64 {
    type Key = u64;
    fn hash(key: u64, seed: u64) -> u32 { scalar_hash(key, seed) }
    fn key(&self) -> u64 { *self }
}

impl<T> Relation for (u64, bool, T) {
    type Key = u64;
    fn hash(key: u64, seed: u64) -> u32 { scalar_hash(key, seed) }
    fn key(&self) -> u64 { self.0 }
}

impl Relation for MonEntry {
    type Key = (bool, u64);
    fn hash((out, id): Self::Key, seed: u64) -> u32 {
        scalar_hash(if out { !id } else { id }, seed)
    }
    fn key(&self) -> Self::Key {
        match *self {
            MonEntry::Out { ref_id, .. } => (true, ref_id),
            MonEntry::In { ref_id, .. } => (false, ref_id),
        }
    }
}

struct Index {
    slots: HashTable<(u32, u32)>,
    seed: u64,
}

impl Index {
    // hashbrown uses both ends of the hash word. Repeat the saved bits
    // so the bucket and control byte stay the same after a resize.
    fn spread(hash: u32) -> u64 {
        u64::from(hash) * 0x1_0000_0001
    }

    fn stored_hash(&(hash, _): &(u32, u32)) -> u64 {
        Self::spread(hash)
    }

    // Tables start at 64 entries or more. hashbrown 0.17 uses power-of-two
    // buckets at 7/8 load, a control byte per bucket and one trailing group
    // (at most 16 bytes). The slot array is already group-aligned in size.
    // Growing by one doubles the bucket count, except that enough deleted
    // buckets allow an in-place rehash instead.
    fn room(buckets: usize) -> bool {
        let bytes = buckets.saturating_mul(size_of::<(u32, u32)>() + 1).saturating_add(16);
        bytes <= scope::WIDE_BYTES || scope::has_room(bytes)
    }

    // Keep the table operations independent of the record type. Only
    // the cold rebuilds need a callback for hashing existing entries.
    #[inline(never)]
    fn build(len: usize, hash: &dyn Fn(usize, u64) -> u32) -> Option<Box<Self>> {
        u32::try_from(len).ok()?;
        let buckets = len.div_ceil(7).next_power_of_two() * 8;
        if !Self::room(buckets) { return None; }
        let mut index = Box::new(Index { slots: HashTable::new(), seed: RandomState::new().hash_one(0_u64) });
        index.reserve(len).then_some(())?;
        debug_assert!(index.slots.num_buckets() <= buckets);
        for i in 0..len {
            index.add(hash(i, index.seed), i);
        }
        Some(index)
    }

    #[cold]
    #[inline(never)]
    fn reserve(&mut self, more: usize) -> bool {
        self.slots.try_reserve(more, Self::stored_hash).is_ok()
    }

    #[cold]
    fn grow(&mut self) -> bool {
        let buckets = self.slots.num_buckets();
        let in_place = self.slots.len() < buckets / 16 * 7;
        (in_place || Self::room(buckets.saturating_mul(2)))
            && self.reserve(1)
    }

    #[inline(never)]
    fn add(&mut self, hash: u32, i: usize) {
        self.slots.insert_unique(Self::spread(hash), (hash, i as u32), Self::stored_hash);
    }

    #[inline(never)]
    fn remove(&mut self, hash: u32, i: usize) {
        self.slots.find_entry(Self::spread(hash), |&(_, at)| at as usize == i).unwrap().remove();
    }

    #[inline(never)]
    fn moved(&mut self, hash: u32, old: usize, new: usize) {
        self.slots.find_mut(Self::spread(hash), |&(_, at)| at as usize == old).unwrap().1 = new as u32;
    }

    #[inline(never)]
    fn candidates(&self, hash: u32) -> impl Iterator<Item = usize> + '_ {
        self.slots.iter_hash(Self::spread(hash))
            .filter_map(move |&(stored, slot)| (stored == hash).then_some(slot as usize))
    }
}

pub struct Relations<T> {
    entries: Vec<T>,
    index: Option<Box<Index>>,
}

impl<T> Default for Relations<T> {
    fn default() -> Self { Self { entries: Vec::new(), index: None } }
}

impl<T> core::ops::Deref for Relations<T> {
    type Target = [T];
    fn deref(&self) -> &[T] { &self.entries }
}

impl<T: std::fmt::Debug> std::fmt::Debug for Relations<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self[..].fmt(f)
    }
}

impl<'a, T> IntoIterator for &'a Relations<T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter() }
}

impl<T> Relations<T> {
    /// For GC relocation and priority changes only. Neither may change
    /// the identity or order of the entries.
    pub(crate) fn entries_mut(&mut self) -> &mut [T] {
        &mut self.entries
    }
}

impl<T: Relation> Relations<T> {
    // As in the original outgoing monitor list, do not build an index
    // for append-only workloads. Shrink with hysteresis.
    pub(super) const INDEX_FROM: usize = 64;

    #[inline]
    pub fn push(&mut self, entry: T) {
        scope::keep(&mut self.entries, entry);
        if self.index.is_some() {
            self.index_last();
        }
    }

    #[cold]
    fn index_last(&mut self) {
        let index = self.index.as_mut().unwrap();
        if self.entries.len() > u32::MAX as usize || (index.slots.len() == index.slots.capacity() && !index.grow()) {
            self.index = None;
            return;
        }
        let i = self.entries.len() - 1;
        index.add(T::hash(self.entries[i].key(), index.seed), i);
    }

    #[cold]
    fn indexed_position(&mut self, key: T::Key) -> Option<usize> {
        if self.index.is_none() {
            self.index = Index::build(self.entries.len(), &|i, seed| T::hash(self.entries[i].key(), seed));
        }
        let Some(index) = &self.index else {
            // A scope refusing the allocation still owns all its entries.
            return self.entries.iter().position(|e| e.matches(key));
        };
        let hash = T::hash(key, index.seed);
        // Preserve the first match even for duplicate peers or collisions.
        index.candidates(hash).filter(|&slot| self.entries[slot].matches(key)).min()
    }

    #[inline]
    pub(crate) fn position(&mut self, key: T::Key) -> Option<usize> {
        if self.entries.len() < Self::INDEX_FROM && self.index.is_none() {
            self.entries.iter().position(|e| e.matches(key))
        } else {
            self.indexed_position(key)
        }
    }

    pub(crate) fn lookup(&mut self, key: T::Key) -> Option<&T> {
        self.position(key).map(|i| &self.entries[i])
    }

    // Links and aliases have unique keys. A recently established relation
    // can be undone with a pop without searching the other entries.
    #[inline(always)]
    pub(crate) fn remove_unique(&mut self, key: T::Key) -> Option<T> {
        if self.entries.len() < Self::INDEX_FROM && self.index.is_none() {
            if self.entries.last()?.matches(key) {
                return self.entries.pop();
            }
            let i = self.entries.iter().position(|e| e.matches(key))?;
            return Some(self.entries.swap_remove(i));
        }
        self.remove_indexed(key)
    }

    #[cold]
    fn remove_indexed(&mut self, key: T::Key) -> Option<T> {
        let i = self.indexed_position(key)?;
        Some(self.swap_remove(i))
    }

    #[inline]
    pub(crate) fn remove_key(&mut self, key: T::Key) -> Option<T> {
        let i = self.position(key)?;
        Some(self.swap_remove(i))
    }

    #[inline]
    pub(crate) fn swap_remove(&mut self, i: usize) -> T {
        if self.index.is_some() {
            self.unindex(i);
        }
        self.entries.swap_remove(i)
    }

    #[cold]
    fn unindex(&mut self, i: usize) {
        if self.entries.len() <= Self::INDEX_FROM / 2 {
            self.index = None;
            return;
        }
        let index = self.index.as_mut().unwrap();
        let last = self.entries.len() - 1;
        let hash = T::hash(self.entries[i].key(), index.seed);
        index.remove(hash, i);
        if i != last {
            let hash = T::hash(self.entries[last].key(), index.seed);
            index.moved(hash, last, i);
        }
    }

    pub fn pop(&mut self) -> Option<T> {
        Some(self.swap_remove(self.len().checked_sub(1)?))
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        let Some(index) = &mut self.index else {
            self.entries.retain(keep);
            return;
        };
        let mut old = 0;
        let mut new = 0;
        self.entries.retain(|e| {
            let kept = keep(e);
            if !kept || old != new {
                let hash = T::hash(e.key(), index.seed);
                if kept {
                    index.moved(hash, old, new);
                } else {
                    index.remove(hash, old);
                }
            }
            old += 1;
            new += usize::from(kept);
            kept
        });
        if new < Self::INDEX_FROM / 2 { self.index = None; }
    }

    #[cfg(test)]
    pub(crate) fn truncate(&mut self, len: usize) {
        while self.len() > len { self.pop(); }
    }

    #[cfg(test)]
    pub(crate) fn clear(&mut self) { *self = Self::default(); }
}

impl<T: Relation> Extend<T> for Relations<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        for entry in iter { self.push(entry); }
    }
}

impl Relations<Link> {
    // Check the representation once for the whole lookup-and-insert.
    // In particular the normal local link path needs only word equality.
    #[inline(always)]
    pub(super) fn link(&mut self, peer: Eterm, priority: Option<bool>) -> bool {
        let entry = Link { peer, priority: priority.unwrap_or(false) };
        if self.entries.len() < Self::INDEX_FROM && self.index.is_none() {
            let existing = if peer.is_boxed() {
                self.entries.iter_mut().find(|link| same_peer(link.peer, peer))
            } else {
                self.entries.iter_mut().find(|link| link.peer == peer)
            };
            if let Some(link) = existing {
                if let Some(p) = priority { link.priority = p; }
                return false;
            }
            scope::keep(&mut self.entries, entry);
            return true;
        }
        self.link_indexed(entry, priority)
    }

    #[cold]
    fn link_indexed(&mut self, entry: Link, priority: Option<bool>) -> bool {
        if let Some(i) = self.indexed_position(entry.peer) {
            if let Some(p) = priority { self.entries[i].priority = p; }
            return false;
        }
        self.push(entry);
        true
    }
}

impl Relations<MonEntry> {
    pub fn remove_out(&mut self, rid: u64) -> Option<MonEntry> {
        self.remove_key((true, rid))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    thread_local! { static PROBES: Cell<usize> = const { Cell::new(0) }; }

    struct Counted(u64);
    impl Relation for Counted {
        type Key = u64;
        fn hash(key: u64, seed: u64) -> u32 { scalar_hash(key, seed) }
        fn key(&self) -> u64 { self.0 }
        fn matches(&self, key: u64) -> bool {
            PROBES.set(PROBES.get() + 1);
            self.0 == key
        }
    }

    #[test]
    fn small_relations_skip_the_index_and_large_removals_reuse_it() {
        assert_eq!(size_of::<(u64, bool, Option<super::super::AliasMode>)>(), size_of::<(u64, bool)>());
        for n in [256, 4096] {
            let mut list = Relations::default();
            list.extend((0..8).map(Counted));
            assert!(list.index.is_none());
            list.extend((8..n).map(Counted));
            assert!(list.index.is_none());
            assert!(list.lookup(42).is_some());
            list.retain(|e| e.0 % 5 != 0);
            assert!(list.index.is_some());
            PROBES.set(0);
            for i in 0..n {
                assert_eq!(list.remove_key(i).is_some(), i % 5 != 0);
            }
            assert!(list.is_empty());
            assert!(PROBES.get() < 8 * n as usize);
        }
    }

    #[test]
    fn collisions_and_duplicate_keys_stay_in_slot_order_across_growth_and_retain() {
        struct Collide(u64);
        impl Relation for Collide {
            type Key = u64;
            fn key(&self) -> u64 { self.0 }
            fn hash(_: u64, _: u64) -> u32 { 42 }
        }
        let mut list = Relations::default();
        list.extend((0..64).map(Collide));
        assert_eq!(list.position(63), Some(63));
        list.extend((0..512).map(Collide));
        list.swap_remove(1);
        assert_eq!(list.position(63), Some(63));
        list.retain(|e| e.0 % 2 != 0);
        assert!(list.index.is_some());
        for key in 0..512 {
            let expected = list.iter().position(|e| e.0 == key);
            assert_eq!(list.position(key), expected);
        }
        list.retain(|e| e.0 < 16);
        assert!(list.index.is_none());
    }

    #[test]
    fn boxed_link_identity_survives_relocation() {
        let mut heap = crate::heap::HeapFrag::new();
        let mut links = Relations::default();
        let peer = |heap: &mut crate::heap::HeapFrag, i| {
            crate::term::make_ext_pid(heap, crate::atom!("node"), i, 9, 3)
        };
        for i in 0..128 {
            links.push(Link { peer: peer(&mut heap, i), priority: i == 42 });
        }
        assert_eq!(links.position(peer(&mut heap, 42)), Some(42));
        links.entries_mut()[42].peer = peer(&mut heap, 42);
        assert!(links.remove_key(peer(&mut heap, 42)).unwrap().priority);
        assert!(links.remove_key(peer(&mut heap, 42)).is_none());
    }
}
