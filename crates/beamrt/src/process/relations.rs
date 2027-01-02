//! Dense process relations. Only slots go in the index: boxed peers can
//! move during GC. Short lists allocate only their Vec buffer.

use super::{same_peer, Link, MonEntry};
use crate::term::Eterm;
use std::collections::BTreeMap;
use std::hash::{BuildHasher, Hash, RandomState};

pub trait Relation {
    type Key: Copy + Eq + Hash;
    fn key(&self) -> Self::Key;
    fn matches(&self, key: Self::Key) -> bool { self.key() == key }
    fn hash(key: Self::Key, seed: &RandomState) -> u64 { seed.hash_one(key) }
}

impl Relation for Link {
    type Key = Eterm;
    fn key(&self) -> Eterm { self.peer }
    fn matches(&self, key: Eterm) -> bool { same_peer(self.peer, key) }
    fn hash(key: Eterm, seed: &RandomState) -> u64 {
        if key.is_boxed() { crate::map::key_hash(key) } else { seed.hash_one(key) }
    }
}

impl Relation for u64 {
    type Key = u64;
    fn key(&self) -> u64 { *self }
}

impl<T> Relation for (u64, bool, T) {
    type Key = u64;
    fn key(&self) -> u64 { self.0 }
}

impl Relation for MonEntry {
    type Key = (bool, u64);
    fn key(&self) -> Self::Key {
        match *self {
            MonEntry::Out { ref_id, .. } => (true, ref_id),
            MonEntry::In { ref_id, .. } => (false, ref_id),
        }
    }
}

struct Index {
    // Same scalar key and value as the port and distribution indexes.
    // The second component distinguishes collisions and duplicate peers.
    slots: BTreeMap<(u64, u64), usize>,
    seed: RandomState,
}

impl Index {
    #[cold]
    fn insert<T: Relation>(&mut self, entries: &[T], i: usize) {
        self.add(T::hash(entries[i].key(), &self.seed), i);
    }

    #[inline(never)]
    fn add(&mut self, hash: u64, i: usize) {
        self.slots.insert((hash, i as u64), i);
    }

    #[inline(never)]
    fn remove(&mut self, hash: u64, i: usize) {
        self.slots.remove(&(hash, i as u64));
    }

    #[inline(never)]
    fn candidates(&self, hash: u64) -> impl Iterator<Item = usize> + '_ {
        self.slots.range((hash, 0)..=(hash, u64::MAX)).map(|(_, &i)| i)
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
        self.entries.push(entry);
        if let Some(index) = &mut self.index {
            index.insert(&self.entries, self.entries.len() - 1);
        }
    }

    #[cold]
    fn indexed_position(&mut self, key: T::Key) -> Option<usize> {
        let index = self.index.get_or_insert_with(|| {
            let mut index = Box::new(Index {
                slots: BTreeMap::new(),
                seed: RandomState::new(),
            });
            for i in 0..self.entries.len() {
                index.insert(&self.entries, i);
            }
            index
        });
        index.candidates(T::hash(key, &index.seed)).find(|&slot| self.entries[slot].matches(key))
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
        let hash = T::hash(self.entries[i].key(), &index.seed);
        index.remove(hash, i);
        if i != last {
            let hash = T::hash(self.entries[last].key(), &index.seed);
            index.remove(hash, last);
            index.add(hash, i);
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
                let hash = T::hash(e.key(), &index.seed);
                index.remove(hash, old);
                if kept {
                    index.add(hash, new);
                }
            }
            old += 1;
            new += usize::from(kept);
            kept
        });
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
            self.entries.push(entry);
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
