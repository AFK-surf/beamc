//! Persistent terms are immutable, native heap fragments. RCU protects reads
//! of the table. A process that borrows a value keeps its retired fragment
//! alive until a full collection moves every remaining reference off it.

use crate::heap::{self, HeapFrag, TermAlloc};
use crate::nif::heap::{Heap, Term};
use crate::process::Process;
use crate::scope::ScopeRef;
use crate::term::{self, Eterm};
use std::hash::{BuildHasher, RandomState};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

pub struct PersistentSlab {
    key: Eterm,
    value: Eterm,
    range: (usize, usize),
    storage: HeapFrag,
}

// SAFETY: publication freezes the fragment. Each reader either holds a slab
// owner or participates in the scheduler's retirement protocol. The MSO
// list is released by the final owner.
unsafe impl Sync for PersistentSlab {}

/// What to store for `term`, and the words that takes. One too large for the scope is not stored:
/// the scope is ending.
fn sized(term: Eterm) -> (Eterm, usize) {
    heap::copy_words(term).map_or((Eterm::NIL, 0), |words| (term, words))
}

impl PersistentSlab {
    fn new(key: Eterm, value: Eterm) -> Self {
        let (key, key_words) = sized(key);
        let (value, value_words) = sized(value);
        let mut storage = HeapFrag::with_capacity(key_words + value_words);
        let key = if key_words == 0 {
            key
        } else {
            heap::copy_sized_term(key, &mut storage, key_words)
        };
        let value = if value_words == 0 {
            value
        } else {
            heap::copy_sized_term(value, &mut storage, value_words)
        };
        // The copier shares permanent compiler literals, so unordered
        // flatmaps from those pools remain in their original literal area.
        let range = storage.ranges().next().unwrap_or_default();
        debug_assert_eq!(storage.ranges().count(), usize::from(range.0 != range.1));
        Self {
            key,
            value,
            range,
            storage,
        }
    }

    pub fn term(&self) -> Term {
        self.value.0
    }

    fn shares(&self, term: Eterm) -> bool {
        (term.is_cons() || term.is_boxed())
            && (self.range.0..self.range.1).contains(&term.ptr_addr())
    }

    fn shares_value(&self) -> bool {
        self.shares(self.value)
    }

    fn shares_storage(&self) -> bool {
        self.shares(self.key) || self.shares(self.value)
    }
}

#[derive(Clone)]
struct SnapshotEntry {
    hash: u64,
    key: Eterm,
    value: Eterm,
    shares_value: bool,
    slab: Arc<PersistentSlab>,
}

impl SnapshotEntry {
    fn new(hash: u64, slab: Arc<PersistentSlab>) -> Self {
        Self {
            hash,
            key: slab.key,
            value: slab.value,
            shares_value: slab.shares_value(),
            slab,
        }
    }
}

/// Flat open-addressed RCU snapshot keyed by `term::hash_term(key, seed)`.
/// Storing `hash`/`key`/`value`/`shares_value` inline eliminates the `Vec` and `Arc`
/// pointer chases on every `persistent_term:get` lookup.
struct Snapshot {
    seed: u64,
    len: usize,
    /// Power-of-two table with load factor <= 0.5 (never contains tombstones).
    slots: Vec<Option<SnapshotEntry>>,
}

impl Snapshot {
    fn capacity(len: usize) -> usize {
        (len.saturating_mul(2)).next_power_of_two().max(8)
    }

    fn fits(len: usize) -> bool {
        len <= crate::scope::WIDE || crate::scope::has_room(
            Self::capacity(len) * size_of::<Option<SnapshotEntry>>() + len * size_of::<SnapshotEntry>(),
        )
    }

    fn from_entries(seed: u64, entries: Vec<SnapshotEntry>) -> Self {
        let len = entries.len();
        crate::scope::pass_wide(len);
        if len == 0 {
            return Self {
                seed,
                len: 0,
                slots: Vec::new(),
            };
        }
        let cap = Self::capacity(len);
        debug_assert!(cap > len && cap.is_power_of_two());
        let mask = cap - 1;
        let mut slots: Vec<Option<SnapshotEntry>> = vec![None; cap];
        for entry in entries {
            let first = (entry.hash as usize) & mask;
            let mut idx = first;
            while slots[idx].is_some() {
                idx = (idx + 1) & mask;
            }
            crate::scope::crowd(idx.wrapping_sub(first) & mask);
            slots[idx] = Some(entry);
        }
        Self { seed, len, slots }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn find(&self, key: Eterm) -> Option<&SnapshotEntry> {
        let last = self.slots.len().checked_sub(1)?;
        self.probe(key, term::hash_term(key, self.seed), last)
    }

    /// `last` is the index of the last slot; their number is a power of two.
    #[inline]
    fn probe(&self, key: Eterm, hash: u64, last: usize) -> Option<&SnapshotEntry> {
        let mut idx = (hash as usize) & last;
        loop {
            let entry = self.slots[idx].as_ref()?;
            if entry.hash == hash && (entry.key == key || term::eq_exact(entry.key, key)) {
                return Some(entry);
            }
            idx = (idx + 1) & last;
        }
    }

    fn entries(&self) -> impl Iterator<Item = &SnapshotEntry> {
        self.slots.iter().flatten()
    }
}

fn empty_snapshot() -> Snapshot {
    Snapshot {
        seed: RandomState::new().hash_one(0u64),
        len: 0,
        slots: Vec::new(),
    }
}

const STRIPES: usize = 64;

#[repr(align(128))]
struct Padded(AtomicUsize);

struct Store {
    ptr: AtomicPtr<Snapshot>,
    epoch: AtomicUsize,
    readers: [[Padded; STRIPES]; 2],
    writer: Mutex<()>,
}

impl Store {
    fn new() -> Self {
        Store {
            ptr: AtomicPtr::new(Box::into_raw(Box::new(empty_snapshot()))),
            epoch: AtomicUsize::new(0),
            readers: core::array::from_fn(|_| core::array::from_fn(|_| Padded(AtomicUsize::new(0)))),
            writer: Mutex::new(()),
        }
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        // SAFETY: the last snapshot is the store's own, and nothing reads it any more.
        drop(unsafe { Box::from_raw(*self.ptr.get_mut()) });
    }
}

/// The persistent terms of a scope.
#[derive(Default)]
pub(crate) struct Terms {
    store: OnceLock<Box<Store>>,
    /// Oldest first.
    retired: Mutex<Vec<RetiredSlab>>,
    /// How many were freed before the first of `retired`, which guards it: the two together number a slab for good.
    retired_freed: AtomicUsize,
    retired_gen: AtomicU64,
    retired_count: AtomicUsize,
    reap_requested: AtomicBool,
}

impl Terms {
    #[inline]
    fn store(&self) -> &Store {
        self.store.get_or_init(|| Box::new(Store::new()))
    }

    pub(crate) fn generation(&self) -> u64 {
        self.retired_gen.load(Ordering::SeqCst)
    }

    /// Frees the terms.
    ///
    /// # Safety
    /// No process of the scope is left.
    pub(crate) unsafe fn clear(&self) {
        if let Some(store) = self.store.get() {
            let last = store.ptr.swap(Box::into_raw(Box::new(empty_snapshot())), Ordering::SeqCst);
            // SAFETY: the snapshot was the store's own, and nobody reads it any more.
            drop(unsafe { Box::from_raw(last) });
        }
        self.retired.lock().unwrap_or_else(|e| e.into_inner()).clear();
    }

    pub(crate) fn request_reap(&self) {
        if self.retired_count.load(Ordering::Acquire) != 0 {
            self.reap_requested.store(true, Ordering::Release);
        }
    }
}

fn stripe() -> usize {
    thread_local! {
        static IDX: usize = {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            NEXT.fetch_add(1, Ordering::Relaxed) % STRIPES
        };
    }
    IDX.with(|i| *i)
}

struct Reader<'a>(&'a AtomicUsize);

impl Drop for Reader<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

fn read<R>(scope: ScopeRef, f: impl FnOnce(&Snapshot) -> R) -> R {
    let s = scope.terms.store();
    let stripe = stripe();
    let _reader = loop {
        let epoch = s.epoch.load(Ordering::SeqCst);
        let readers = &s.readers[epoch & 1][stripe % STRIPES].0;
        readers.fetch_add(1, Ordering::SeqCst);
        let reader = Reader(readers);
        if s.epoch.load(Ordering::SeqCst) == epoch {
            break reader;
        }
    };
    // SAFETY: the writer waits for our epoch before dropping this snapshot.
    f(unsafe { &*s.ptr.load(Ordering::SeqCst) })
}

struct RetiredSlab {
    generation: u64,
    slab: Arc<PersistentSlab>,
}

pub(crate) const NO_BORROW: u64 = u64::MAX;

fn retire(terms: &Terms, slabs: Vec<Arc<PersistentSlab>>) -> bool {
    if slabs.is_empty() {
        return false;
    }
    let mut retired = terms.retired.lock().unwrap_or_else(|e| e.into_inner());
    let generation = terms.retired_gen.load(Ordering::Relaxed) + 1;
    assert_ne!(generation, NO_BORROW);
    retired.extend(
        slabs
            .into_iter()
            .map(|slab| RetiredSlab { generation, slab }),
    );
    terms.retired_count.store(retired.len(), Ordering::Release);
    terms.retired_gen.store(generation, Ordering::SeqCst);
    true
}

/// Frees what no process of `scope`, the current one, can hold a borrowed term of any more.
pub(crate) fn reap(scope: ScopeRef) {
    let terms = &scope.terms;
    if !terms.reap_requested.load(Ordering::Acquire) || !terms.reap_requested.swap(false, Ordering::AcqRel) {
        return;
    }
    let Some(generation) = crate::scheduler::oldest_literal_generation(scope, terms.generation()) else {
        terms.request_reap();
        return;
    };
    let dropped = {
        let mut retired = match terms.retired.try_lock() {
            Ok(retired) => retired,
            Err(std::sync::TryLockError::Poisoned(e)) => e.into_inner(),
            Err(std::sync::TryLockError::WouldBlock) => {
                terms.request_reap();
                return;
            }
        };
        let count = retired.partition_point(|slab| slab.generation <= generation);
        let dropped = retired.drain(..count).collect::<Vec<_>>();
        terms.retired_freed.fetch_add(count, Ordering::Relaxed);
        terms.retired_count.store(retired.len(), Ordering::Release);
        dropped
    };
    drop(dropped);
}

/// The slabs retired since a process last let go of them, which it may still hold terms of. They
/// stay for as long as it has not recorded `generation`, so where they are is enough.
pub(crate) struct Sweep {
    pub generation: u64,
    /// The numbers ([`Terms::retired_freed`]) of those still to be listed.
    unlisted: core::ops::Range<usize>,
    /// Start and end of each; in order before they are placed ([`Self::place`]).
    slabs: Vec<(usize, usize, bool)>,
    words: usize,
    moved: Moved,
}

/// Where the objects of the slabs of a [`Sweep`] have gone: a word for each word of a slab, by
/// pages that are made as an object of theirs moves.
#[derive(Default)]
struct Moved {
    pages: Vec<Option<Box<[u64; Moved::PAGE]>>>,
    /// The first page of each slab.
    first: Vec<usize>,
}

impl Moved {
    const PAGE: usize = 512;
}

impl Sweep {
    #[inline]
    pub(crate) fn pending(scope: ScopeRef, seen: u64) -> Option<Box<Self>> {
        let terms = &scope.terms;
        if seen == NO_BORROW || terms.retired_count.load(Ordering::Acquire) == 0 || seen >= terms.generation() {
            return None;
        }
        Some(Self::since(terms, seen))
    }

    /// Those retired since `seen`.
    #[cold]
    #[inline(never)]
    fn since(terms: &Terms, seen: u64) -> Box<Self> {
        let retired = terms.retired.lock().unwrap_or_else(|e| e.into_inner());
        let generation = terms.generation();
        let freed = terms.retired_freed.load(Ordering::Relaxed);
        let first = freed + retired.partition_point(|entry| entry.generation <= seen);
        let end = freed + retired.len();
        let slabs = Vec::with_capacity(end - first);
        Box::new(Self { generation, unlisted: first..end, slabs, words: 0, moved: Moved::default() })
    }

    /// Slabs still to be listed.
    pub(crate) fn unlisted(&self) -> usize {
        self.unlisted.len()
    }

    /// Lists up to `most` more of the slabs.
    pub(crate) fn list(&mut self, scope: ScopeRef, most: usize) {
        let retired = scope.terms.retired.lock().unwrap_or_else(|e| e.into_inner());
        let freed = scope.terms.retired_freed.load(Ordering::Relaxed);
        for number in self.unlisted.by_ref().take(most) {
            let (start, end) = retired[number - freed].slab.range;
            self.slabs.push((start, end, false));
            self.words += (end - start) / 8;
        }
    }

    /// What has been listed, for the caller to sort by start.
    pub(crate) fn ranges(&mut self) -> &mut Vec<(usize, usize, bool)> {
        &mut self.slabs
    }

    /// Prepares the places of `most` more slabs, all of which are listed and in order; whether
    /// that was all.
    pub(crate) fn place(&mut self, most: usize) -> bool {
        if self.moved.first.capacity() == 0 {
            self.moved.first.reserve_exact(self.slabs.len() + 1);
            self.moved.first.push(0);
        }
        let done = self.moved.first.len() - 1;
        let mut page = self.moved.first[done];
        for &(start, end, _) in self.slabs.iter().skip(done).take(most) {
            page += ((end - start) / 8).div_ceil(Moved::PAGE);
            self.moved.first.push(page);
        }
        let all = self.moved.first.len() > self.slabs.len();
        if all {
            self.moved.pages = vec![None; page];
        }
        all
    }

    /// Words in the retired slabs: a bound on what a collection copies out of them.
    pub(crate) fn words(&self) -> usize {
        self.words
    }

    /// Where it is written down what the object at `addr` has become, 0 if nothing yet; `None`
    /// if `addr` is in none of the slabs.
    pub(crate) fn moved(&mut self, addr: usize) -> Option<&mut u64> {
        let slab = self.slabs.partition_point(|slab| slab.0 <= addr).checked_sub(1)?;
        let (start, end, _) = self.slabs[slab];
        if addr >= end {
            return None;
        }
        let word = (addr - start) / 8;
        let page = &mut self.moved.pages[self.moved.first[slab] + word / Moved::PAGE];
        Some(&mut page.get_or_insert_with(|| Box::new([0; Moved::PAGE]))[word % Moved::PAGE])
    }

    /// Frees up to `most` pages of it; whether none is left.
    pub(crate) fn release(&mut self, most: usize) -> bool {
        let left = self.moved.pages.len().saturating_sub(most);
        self.moved.pages.truncate(left);
        left == 0
    }
}

/// `caller`: the process that asks. If it has borrowed what is retired it is told directly, not by a signal: a
/// builtin puts nothing into its caller's own queue.
fn update(
    caller: Option<&mut Process>,
    f: impl FnOnce(&Snapshot) -> Option<(Snapshot, Vec<Arc<PersistentSlab>>)>,
) -> bool {
    let scope = caller.as_ref().map_or_else(crate::scope::current, |p| p.scope);
    let terms = &scope.terms;
    let s = terms.store();
    let writer = s.writer.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: writers are serialized and this is the owning snapshot.
    let cur = unsafe { &*s.ptr.load(Ordering::SeqCst) };
    let Some((next, mut removed)) = f(cur) else {
        return false;
    };
    let old = s.ptr.swap(Box::into_raw(Box::new(next)), Ordering::SeqCst);
    let old_parity = s.epoch.fetch_add(1, Ordering::SeqCst) & 1;
    for counter in &s.readers[old_parity] {
        #[cfg(target_arch = "wasm32")]
        assert_eq!(counter.0.load(Ordering::SeqCst), 0, "active persistent_term reader during write");
        #[cfg(not(target_arch = "wasm32"))]
        while counter.0.load(Ordering::SeqCst) != 0 {
            crate::sys::thread::yield_now();
        }
    }
    // Processes that used the old snapshot published their borrow before
    // leaving its epoch. Publish retirement while writers are serialized.
    let wake = retire(terms, removed.extract_if(.., |slab| slab.shares_storage()).collect());
    drop(writer);
    // SAFETY: readers of the old snapshot have left its epoch. Dropping a
    // fragment can run a native resource destructor, so release it unlocked.
    drop(unsafe { Box::from_raw(old) });
    drop(removed);
    if wake {
        crate::scheduler::wake_literal_readers(scope, terms.generation(), caller);
        terms.request_reap();
        reap(scope);
    }
    true
}

/// Borrow a value on a compiled process. Rust-native callers use the copy
/// path since their Rust stacks do not participate in compiled stack maps.
pub(crate) fn get_for_process(p: &mut Process, key: Eterm) -> Option<Eterm> {
    read(p.scope, |snapshot| {
        let entry = snapshot.find(key)?;
        // Who has borrowed before may do so.
        if entry.shares_value && !p.literal_borrower {
            if !p.started || p.is_rust_native() {
                return Some(heap::copy_term(entry.value, p));
            }
            record_borrow(p);
        }
        Some(entry.value)
    })
}

fn record_borrow(p: &mut Process) {
    if !p.literal_borrower {
        p.shared()
            .literal_generation
            .store(p.scope.terms.generation(), Ordering::SeqCst);
        p.literal_borrower = true;
    }
}

/// Every slab `p` may hold a borrowed term of, by what it has recorded: the current ones, and those retired
/// since. Each with its words, and its objects off the heap.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn borrowable(p: &Process) -> Vec<((usize, usize), Vec<*mut u64>)> {
    if !p.literal_borrower {
        return Vec::new();
    }
    let seen = p.shared().literal_generation.load(Ordering::SeqCst);
    // No writer is between the new snapshot and the retirement of what it left out.
    let terms = &p.scope.terms;
    let _writer = terms.store().writer.lock().unwrap_or_else(|e| e.into_inner());
    let part = |slab: &PersistentSlab| (slab.range, slab.storage.offheap().collect());
    let mut parts: Vec<_> = read(p.scope, |s| s.entries().filter(|e| e.slab.shares_storage()).map(|e| part(&e.slab)).collect());
    let retired = terms.retired.lock().unwrap_or_else(|e| e.into_inner());
    parts.extend(retired.iter().filter(|entry| entry.generation > seen).map(|entry| part(&entry.slab)));
    parts
}

/// Compatibility entry point for native users without a BEAM process.
pub fn get(key: Term) -> Option<Arc<PersistentSlab>> {
    read(crate::scope::current(), |s| s.find(Eterm(key)).map(|entry| Arc::clone(&entry.slab)))
}

pub fn get_into(key: Term, out: &mut Heap) -> Option<Term> {
    read(crate::scope::current(), |s| {
        s.find(Eterm(key))
            .map(|entry| heap::copy_term(entry.value, out).0)
    })
}

pub fn put(key: Term, value: Term) {
    put_term(None, Eterm(key), Eterm(value), false);
}

pub fn put_new(key: Term, value: Term) -> bool {
    put_term(None, Eterm(key), Eterm(value), true)
}

pub(crate) fn put_term(caller: Option<&mut Process>, key: Eterm, value: Eterm, only_new: bool) -> bool {
    let mut accepted = true;
    update(caller, |cur| {
        let prev = cur.find(key);
        if let Some(old) = prev {
            if term::eq_exact(old.value, value) {
                return None;
            }
            if only_new {
                accepted = false;
                return None;
            }
        }
        if !Snapshot::fits(cur.len + usize::from(prev.is_none())) {
            accepted = false;
            return None;
        }
        let slab = Arc::new(PersistentSlab::new(key, value));
        let new_entry = SnapshotEntry::new(term::hash_term(slab.key, cur.seed), slab);
        let mut entries: Vec<SnapshotEntry> = cur
            .entries()
            .filter(|e| prev.is_none_or(|old| !Arc::ptr_eq(&e.slab, &old.slab)))
            .cloned()
            .collect();
        entries.push(new_entry);
        let next = Snapshot::from_entries(cur.seed, entries);
        Some((next, prev.map(|e| Arc::clone(&e.slab)).into_iter().collect()))
    });
    accepted
}

pub(crate) fn erase_all(caller: Option<&mut Process>) {
    update(caller, |cur| {
        (!cur.is_empty()).then(|| {
            (
                empty_snapshot(),
                cur.entries().map(|e| Arc::clone(&e.slab)).collect(),
            )
        })
    });
}

pub fn erase(key: Term) -> bool {
    erase_term(None, Eterm(key))
}

pub(crate) fn erase_term(caller: Option<&mut Process>, key: Eterm) -> bool {
    update(caller, |cur| {
        let old = cur.find(key)?;
        if !Snapshot::fits(cur.len - 1) {
            return None;
        }
        let entries: Vec<SnapshotEntry> = cur
            .entries()
            .filter(|e| !Arc::ptr_eq(&e.slab, &old.slab))
            .cloned()
            .collect();
        let next = Snapshot::from_entries(cur.seed, entries);
        Some((next, vec![Arc::clone(&old.slab)]))
    })
}

/// `persistent_term:info/0`: live entries and storage, excluding retired slabs.
pub fn info() -> (usize, usize) {
    read(crate::scope::current(), |s| {
        crate::scope::pass_wide(s.slots.len());
        s.entries().fold((0, 0), |(count, bytes), entry| {
            (
                count + 1,
                bytes + size_of::<PersistentSlab>() + entry.slab.storage.allocated_bytes(),
            )
        })
    })
}

/// Borrow all `(key, value)` pairs on a compiled process without copying
/// persistent slab storage. Rust-native or unstarted callers fall back to
/// copying, matching [`get_for_process`].
pub(crate) fn get_all_for_process(p: &mut Process) -> Vec<(Eterm, Eterm)> {
    let can_borrow = p.started && !p.is_rust_native();
    read(p.scope, |snapshot| {
        crate::scope::pass_wide(snapshot.slots.len());
        let mut borrowed = false;
        let mut entries = Vec::new();
        for entry in snapshot.entries() {
            let slab = &entry.slab;
            let key = if slab.shares(slab.key) {
                if can_borrow {
                    borrowed = true;
                    slab.key
                } else {
                    heap::copy_term(slab.key, p)
                }
            } else {
                slab.key
            };
            let value = if slab.shares(slab.value) {
                if can_borrow {
                    borrowed = true;
                    slab.value
                } else {
                    heap::copy_term(slab.value, p)
                }
            } else {
                slab.value
            };
            entries.push((key, value));
        }
        if borrowed {
            record_borrow(p);
        }
        entries
    })
}

pub(crate) fn get_all_terms<A: TermAlloc>(out: &mut A) -> Vec<(Eterm, Eterm)> {
    read(crate::scope::current(), |s| {
        s.entries()
            .map(|entry| {
                (
                    heap::copy_term(entry.key, out),
                    heap::copy_term(entry.value, out),
                )
            })
            .collect()
    })
}

pub fn get_all(out: &mut Heap) -> Vec<(Term, Term)> {
    get_all_terms(out)
        .into_iter()
        .map(|(k, v)| (k.0, v.0))
        .collect()
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod tests {
    use super::*;
    use crate::process::{from_ctx, Entry, ProcessCtx, ST_WAITING, Y_HIBERNATE};
    use crate::scheduler::{self, SpawnOpts};
    use std::sync::{mpsc, Mutex};
    use std::time::{Duration, Instant};

    /// Serializes `pterm` unit tests that mutate or observe the process-wide persistent-term
    /// table and `crate::scope::current().terms.retired_count` under default multi-threaded `cargo test`.
    static TEST_LOCK: Mutex<()> = Mutex::new(());

    #[test]
    fn structural_hashes_distribute_snapshot_keys() {
        type MakeKey = fn(&mut HeapFrag, u64) -> Eterm;
        let shapes: [(&str, MakeKey); 5] = [
            ("big-endian binary", |heap, i| {
                heap::make_binary(heap, &i.to_be_bytes())
            }),
            ("prefixed binary", |heap, i| {
                heap::make_binary(heap, format!("user_config_{i:04}").as_bytes())
            }),
            ("short prefixed binary", |heap, i| {
                heap::make_binary(heap, format!("node{i:04}").as_bytes())
            }),
            ("float", |heap, i| heap::make_float(heap, i as f64)),
            ("high-bit small integer", |_, i| {
                Eterm::small((i as i64) << 40)
            }),
        ];

        for (shape, make_key) in shapes {
            let mut entries = Vec::with_capacity(1024);
            let mut source = HeapFrag::new();
            let mut occupied = [false; 2048];
            for i in 0..1024 {
                let key = make_key(&mut source, i);
                let hash = term::hash_term(key, 0);
                occupied[(hash & 2047) as usize] = true;
                let slab = Arc::new(PersistentSlab::new(key, Eterm::small(i as i64)));
                entries.push(SnapshotEntry::new(hash, slab));
            }
            let snapshot = Snapshot::from_entries(0, entries);

            // Regenerate the keys independently of the slabs that own the index.
            let mut queries = HeapFrag::new();
            for i in 0..1024 {
                let key = make_key(&mut queries, i);
                assert_eq!(
                    snapshot.find(key).map(|entry| entry.value),
                    Some(Eterm::small(i as i64))
                );
            }
            let count = occupied.into_iter().filter(|&bucket| bucket).count();
            assert!(count >= 400, "{shape} keys used only {count} initial buckets");
        }
    }

    static HIBERNATION_RESULT: AtomicUsize = AtomicUsize::new(0);

    extern "C" fn enter_hibernation(ctx: *mut ProcessCtx) -> u64 {
        let p = unsafe { from_ctx(ctx) };
        let key = p.x(0);
        let Some(value) = get_for_process(p, key) else {
            return Eterm::FALSE.0;
        };
        let name = crate::atom::atom("saved_slab");
        // Exercise dictionary relocation in a hashed table with the retired
        // term as a boxed key as well as a value.
        for key in 0..9 {
            p.dict.put(Eterm::small(key), Eterm::NIL);
        }
        p.dict.put(value, value);
        let args = heap::make_cons(p, value, Eterm::NIL);
        let _ = crate::exports::hibernate(p, &[name, name, args]);
        // Resume through a test entry that can observe the saved call and dictionary.
        p.entry = Entry::Compiled(resume_hibernation as *const () as usize);
        p.yield_reason = Y_HIBERNATE;
        unsafe { crate::asm_ctx::beamrt_ctx_switch_out(ctx) };
        unreachable!("hibernate discarded the old stack");
    }

    extern "C" fn resume_hibernation(ctx: *mut ProcessCtx) -> u64 {
        let p = unsafe { from_ctx(ctx) };
        let call = p.x(0);
        let intact = call.is_tuple() && {
            let value = call.tuple_elems()[2].head();
            p.dict.get(value).is_some_and(|saved| term::eq_exact(value, saved))
                && heap::binary_bytes(value.tuple_elems()[0])
                    .is_some_and(|bytes| bytes.len() == 4096 && bytes.iter().all(|&byte| byte == 7))
        };
        HIBERNATION_RESULT.store(if intact { 1 } else { 2 }, Ordering::Release);
        Eterm::NORMAL.0
    }

    fn assert_hibernating_reader_releases_retired_slabs(value: Eterm) {
        HIBERNATION_RESULT.store(0, Ordering::Release);
        let key = crate::atom::atom("persistent_slab_hibernation_test");
        put_term(None, key, value, false);
        let reader = scheduler::spawn_compiled(
            enter_hibernation as *const () as usize,
            &[key],
            SpawnOpts::default(),
            None,
        );
        let process = scheduler::lookup(reader.pid.pid_id()).unwrap();
        let wait_for = |condition: &dyn Fn() -> bool| {
            let deadline = Instant::now() + Duration::from_secs(10);
            while !condition() {
                assert!(Instant::now() < deadline, "hibernation condition timed out");
                std::thread::sleep(Duration::from_millis(1));
            }
        };
        wait_for(&|| process.sh.state.load(Ordering::Acquire) == ST_WAITING);
        let before = crate::scope::current().terms.generation();
        assert_eq!(
            process.sh.literal_generation.load(Ordering::Acquire),
            before
        );
        assert!(erase_term(None, key));
        wait_for(&|| {
            crate::scope::current().terms.retired_count.load(Ordering::Acquire) == 0
                && process.sh.state.load(Ordering::Acquire) == ST_WAITING
        });
        assert_eq!(
            process.sh.literal_generation.load(Ordering::Acquire),
            before + 1
        );
        assert_eq!(HIBERNATION_RESULT.load(Ordering::Acquire), 0);
        scheduler::send_external(reader.pid, |_| Eterm::TRUE);
        wait_for(&|| HIBERNATION_RESULT.load(Ordering::Acquire) != 0);
        assert_eq!(HIBERNATION_RESULT.load(Ordering::Acquire), 1);
    }

    #[test]
    fn registered_readers_collect_retired_slabs_without_mutating_the_source() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let key = crate::atom::atom("persistent_slab_concurrent_collectors_test");
        let mut heap = HeapFrag::new();
        let bytes = vec![7; 4096];
        let binary = heap::make_binary(&mut heap, &bytes);
        let value = heap::make_tuple(&mut heap, &[binary, binary]);
        put_term(None, key, value, false);
        let source = get(key.0).unwrap();
        let (ready, arrivals) = mpsc::channel();
        let (done, collected) = mpsc::channel();
        let wait = Duration::from_secs(10);
        let readers: Vec<_> = (0..4)
            .map(|_| {
                let ready = ready.clone();
                let done = done.clone();
                scheduler::spawn_rust(
                    move |proc| {
                        // Exercise the compiled reader's generation protocol with
                        // Rust explicit roots so we can assert addresses and counts.
                        let term = read(crate::scope::current(), |snapshot| {
                            let slab = &snapshot.find(key).unwrap().slab;
                            record_borrow(proc.process());
                            slab.value
                        });
                        let original = term.0;
                        let root = proc.push_root(term);
                        let child_root = proc.push_root(term.tuple_elems()[0]);
                        ready.send(()).unwrap();
                        let _ = proc.receive(|msg| msg == Eterm::TRUE, Some(wait)).unwrap();
                        proc.gc(true);
                        let copied = proc.root(root);
                        assert_ne!(copied.0, original);
                        let children = copied.tuple_elems();
                        assert_eq!(children[0], proc.root(child_root));
                        assert_eq!(heap::binary_bytes(children[0]).unwrap(), vec![7; 4096]);
                        done.send(()).unwrap();
                    },
                    SpawnOpts::default(),
                    None,
                )
            })
            .collect();
        for _ in &readers {
            arrivals.recv_timeout(wait).unwrap();
        }
        let before = crate::scope::current().terms.generation();
        put_term(None, key, value, false);
        assert_eq!(crate::scope::current().terms.generation(), before);
        put_term(None, key, Eterm::small(1), false);
        assert_eq!(crate::scope::current().terms.generation(), before + 1);
        assert_eq!(crate::scope::current().terms.retired_count.load(Ordering::Acquire), 1);
        for reader in readers {
            scheduler::send_external(reader, |_| Eterm::TRUE);
        }
        for _ in 0..4 {
            collected.recv_timeout(wait).unwrap();
        }
        let deadline = Instant::now() + wait;
        while crate::scope::current().terms.retired_count.load(Ordering::Acquire) != 0 && Instant::now() < deadline {
            std::thread::yield_now();
        }
        assert_eq!(crate::scope::current().terms.retired_count.load(Ordering::Acquire), 0);
        assert!(term::eq_exact(Eterm(source.term()), value));
        assert!(put_new(key.0, Eterm::small(1).0));
        assert!(!put_new(key.0, Eterm::small(2).0));
        assert!(erase_term(None, key));
        assert_hibernating_reader_releases_retired_slabs(value);
    }

    static GET_ALL_BORROW_RESULT: AtomicUsize = AtomicUsize::new(0);
    static GET_ALL_VAL_PTR: AtomicUsize = AtomicUsize::new(0);
    static GET_ALL_KEY_PTR: AtomicUsize = AtomicUsize::new(0);

    extern "C" fn enter_get_all_hibernation(ctx: *mut ProcessCtx) -> u64 {
        let p = unsafe { from_ctx(ctx) };
        let val_key = p.x(0);
        let box_key_tag = p.x(1);
        let entries = get_all_for_process(p);
        let mut found_val = None;
        let mut found_box_key = None;
        for (k, v) in entries {
            if term::eq_exact(k, val_key) {
                found_val = Some(v);
            } else if k.is_tuple()
                && k.tuple_elems().len() == 2
                && term::eq_exact(k.tuple_elems()[0], box_key_tag)
            {
                found_box_key = Some((k, v));
            }
        }
        let (Some(val), Some((box_key, imm_val))) = (found_val, found_box_key) else {
            GET_ALL_BORROW_RESULT.store(10, Ordering::Release);
            return Eterm::NORMAL.0;
        };
        // Both must be zero-copy pointers directly into their persistent slabs.
        if !p.literal_borrower
            || val.0 as usize != GET_ALL_VAL_PTR.load(Ordering::Acquire)
            || box_key.0 as usize != GET_ALL_KEY_PTR.load(Ordering::Acquire)
            || imm_val != Eterm::small(42)
        {
            GET_ALL_BORROW_RESULT.store(11, Ordering::Release);
            return Eterm::NORMAL.0;
        }
        let name = crate::atom::atom("saved_get_all");
        let pair = heap::make_tuple(p, &[val, box_key]);
        let args = heap::make_cons(p, pair, Eterm::NIL);
        let _ = crate::exports::hibernate(p, &[name, name, args]);
        p.entry = Entry::Compiled(resume_get_all_hibernation as *const () as usize);
        p.yield_reason = Y_HIBERNATE;
        unsafe { crate::asm_ctx::beamrt_ctx_switch_out(ctx) };
        unreachable!("hibernate discarded the old stack");
    }

    extern "C" fn resume_get_all_hibernation(ctx: *mut ProcessCtx) -> u64 {
        let p = unsafe { from_ctx(ctx) };
        let call = p.x(0);
        let intact = call.is_tuple() && {
            let pair = call.tuple_elems()[2].head();
            let elems = pair.tuple_elems();
            let val = elems[0];
            let box_key = elems[1];
            // After overwrite + erase + sweep, both terms must have been evacuated
            // off the retired slabs onto the process heap with intact contents.
            val.0 as usize != GET_ALL_VAL_PTR.load(Ordering::Acquire)
                && box_key.0 as usize != GET_ALL_KEY_PTR.load(Ordering::Acquire)
                && heap::binary_bytes(val.tuple_elems()[0])
                    .is_some_and(|b| b.len() == 4096 && b.iter().all(|&x| x == 5))
                && heap::binary_bytes(box_key.tuple_elems()[1])
                    .is_some_and(|b| b.len() == 1024 && b.iter().all(|&x| x == 9))
        };
        GET_ALL_BORROW_RESULT.store(if intact { 1 } else { 2 }, Ordering::Release);
        Eterm::NORMAL.0
    }

    #[test]
    fn get_all_for_process_borrows_keys_and_values_safely_across_overwrite_and_erase() {
        let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        GET_ALL_BORROW_RESULT.store(0, Ordering::Release);
        let val_key = crate::atom::atom("pterm_get_all_val_key");
        let box_key_tag = crate::atom::atom("pterm_get_all_box_key_tag");
        let mut frag = HeapFrag::new();
        let val_bin = heap::make_binary(&mut frag, &vec![5; 4096]);
        let val_term = heap::make_tuple(&mut frag, &[val_bin, val_bin]);
        let key_bin = heap::make_binary(&mut frag, &vec![9; 1024]);
        let box_key = heap::make_tuple(&mut frag, &[box_key_tag, key_bin]);

        put_term(None, val_key, val_term, false);
        put_term(None, box_key, Eterm::small(42), false);

        // Record the published slab addresses for zero-copy and post-sweep assertions.
        read(crate::scope::current(), |snapshot| {
            let val_slab = &snapshot.find(val_key).unwrap().slab;
            let key_slab = &snapshot.find(box_key).unwrap().slab;
            assert!(val_slab.shares_value());
            assert!(key_slab.shares_storage());
            assert!(!key_slab.shares_value());
            GET_ALL_VAL_PTR.store(val_slab.value.0 as usize, Ordering::Release);
            GET_ALL_KEY_PTR.store(key_slab.key.0 as usize, Ordering::Release);
        });

        let reader = scheduler::spawn_compiled(
            enter_get_all_hibernation as *const () as usize,
            &[val_key, box_key_tag],
            SpawnOpts::default(),
            None,
        );
        let process = scheduler::lookup(reader.pid.pid_id()).unwrap();
        let wait_for = |condition: &dyn Fn() -> bool| {
            let deadline = Instant::now() + Duration::from_secs(10);
            while !condition() {
                assert!(Instant::now() < deadline, "get_all borrow test timed out");
                std::thread::sleep(Duration::from_millis(1));
            }
        };
        wait_for(&|| {
            process.sh.state.load(Ordering::Acquire) == ST_WAITING
                || GET_ALL_BORROW_RESULT.load(Ordering::Acquire) != 0
        });
        assert_eq!(GET_ALL_BORROW_RESULT.load(Ordering::Acquire), 0);

        let gen0 = crate::scope::current().terms.generation();
        // Overwrite boxed-value entry -> must retire old slab.
        put_term(None, val_key, Eterm::small(99), false);
        assert_eq!(crate::scope::current().terms.generation(), gen0 + 1);
        // Erase boxed-key + immediate-value entry -> must ALSO retire its slab!
        assert!(erase_term(None, box_key));
        assert_eq!(crate::scope::current().terms.generation(), gen0 + 2);

        wait_for(&|| {
            crate::scope::current().terms.retired_count.load(Ordering::Acquire) == 0
                && process.sh.state.load(Ordering::Acquire) == ST_WAITING
        });
        scheduler::send_external(reader.pid, |_| Eterm::TRUE);
        wait_for(&|| GET_ALL_BORROW_RESULT.load(Ordering::Acquire) != 0);
        assert_eq!(GET_ALL_BORROW_RESULT.load(Ordering::Acquire), 1);

        assert!(erase_term(None, val_key));
    }

    #[test]
    fn flat_snapshot_handles_collisions_growth_and_rebuilds_without_tombstones() {
        // 1. Forced hash collisions wrapping around the end of the table (slot cap - 1 -> 0).
        let seed = 0;
        let cap_for_4 = 8usize;
        let forced_hash = (cap_for_4 - 1) as u64;
        let keys = [
            Eterm::small(101),
            Eterm::small(102),
            Eterm::small(103),
            Eterm::small(104),
        ];
        let entries: Vec<SnapshotEntry> = keys
            .iter()
            .enumerate()
            .map(|(i, &k)| {
                let slab = Arc::new(PersistentSlab::new(k, Eterm::small((i + 1) as i64)));
                SnapshotEntry::new(forced_hash, slab)
            })
            .collect();
        let snap = Snapshot::from_entries(seed, entries);
        assert_eq!(snap.len, 4);
        assert_eq!(snap.slots.len(), cap_for_4);
        assert!(snap.slots[cap_for_4 - 1].is_some());
        assert!(snap.slots[0].is_some());
        assert!(snap.slots[1].is_some());
        assert!(snap.slots[2].is_some());
        for (i, &k) in keys.iter().enumerate() {
            assert_eq!(
                snap.probe(k, forced_hash, snap.slots.len() - 1).map(|e| e.value),
                Some(Eterm::small((i + 1) as i64))
            );
        }
        assert!(snap.probe(Eterm::small(999), forced_hash, snap.slots.len() - 1).is_none());

        // 2. Power-of-two capacity growth across load-factor boundaries (0..=20).
        for count in [0usize, 1, 4, 5, 8, 9, 16, 17, 20] {
            let mut list = Vec::with_capacity(count);
            for i in 0..count {
                let k = Eterm::small(i as i64);
                let v = Eterm::small((i * 3) as i64);
                let slab = Arc::new(PersistentSlab::new(k, v));
                list.push(SnapshotEntry::new(term::hash_term(k, seed), slab));
            }
            let s = Snapshot::from_entries(seed, list);
            assert_eq!(s.len, count);
            if count == 0 {
                assert!(s.is_empty());
                assert!(s.slots.is_empty());
                assert!(s.find(Eterm::small(0)).is_none());
            } else {
                assert!(s.slots.len().is_power_of_two());
                assert!(s.len * 2 <= s.slots.len());
                for i in 0..count {
                    assert_eq!(
                        s.find(Eterm::small(i as i64)).map(|e| e.value),
                        Some(Eterm::small((i * 3) as i64))
                    );
                }
                assert!(s.find(Eterm::small(count as i64 + 100)).is_none());
            }
        }

        // 3. Live overwrite and erase rebuilds through the RCU store.
        let _guard = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let k1 = crate::atom::atom("pterm_flat_k1");
        let k2 = crate::atom::atom("pterm_flat_k2");
        let mut frag = HeapFrag::new();
        let boxed_val = heap::make_tuple(&mut frag, &[Eterm::small(7), Eterm::small(8)]);

        put_term(None, k1, Eterm::small(1), false);
        put_term(None, k2, Eterm::small(2), false);
        read(crate::scope::current(), |s| {
            let e1 = s.find(k1).unwrap();
            assert_eq!(e1.value, Eterm::small(1));
            assert!(!e1.shares_value);
        });

        // Overwrite immediate with boxed value -> shares_value flips to true.
        put_term(None, k1, boxed_val, false);
        read(crate::scope::current(), |s| {
            let e1 = s.find(k1).unwrap();
            assert!(e1.shares_value);
            assert!(term::eq_exact(e1.value, boxed_val));
        });

        // Erase k1 -> k2 remains intact with no tombstones.
        assert!(erase_term(None, k1));
        read(crate::scope::current(), |s| {
            assert!(s.find(k1).is_none());
            assert_eq!(s.find(k2).map(|e| e.value), Some(Eterm::small(2)));
        });
        assert!(erase_term(None, k2));
    }
}
