//! `persistent_term`: lock-free reads via an RCU-style snapshot pointer.
//!
//! Readers enter a striped epoch counter (one padded atomic per stripe, no
//! shared write), load the snapshot pointer and clone an `Arc` to the value.
//! Writers are serialized, publish a new snapshot (copy-on-write, like ERTS),
//! flip the epoch and wait only for readers that entered under the old parity
//! before freeing the old snapshot. Readers never block on writers.

use crate::nif::heap::{self, Heap, OwnedTerm, Term};
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicPtr, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

/// Exact-equality key wrapper.
struct Key(OwnedTerm);

impl PartialEq for Key {
    fn eq(&self, o: &Self) -> bool {
        heap::eq_exact(self.0.term(), o.0.term())
    }
}
impl Eq for Key {}
impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(heap::hash_exact(self.0.term(), 0));
    }
}

/// Borrowed lookup key.
struct KeyRef(Term);

type Snapshot = HashMap<u64, Vec<(Key, Arc<OwnedTerm>)>>;

const STRIPES: usize = 64;

#[repr(align(128))]
struct Padded(AtomicUsize);

struct Store {
    ptr: AtomicPtr<Snapshot>,
    epoch: AtomicUsize,
    readers: [[Padded; STRIPES]; 2],
    writer: Mutex<()>,
}

fn store() -> &'static Store {
    static S: OnceLock<Store> = OnceLock::new();
    S.get_or_init(|| Store {
        ptr: AtomicPtr::new(Box::into_raw(Box::new(Snapshot::new()))),
        epoch: AtomicUsize::new(0),
        readers: core::array::from_fn(|_| core::array::from_fn(|_| Padded(AtomicUsize::new(0)))),
        writer: Mutex::new(()),
    })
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

fn read<R>(f: impl FnOnce(&Snapshot) -> R) -> R {
    let s = store();
    let st = stripe();
    let parity = loop {
        let e = s.epoch.load(Ordering::SeqCst) & 1;
        s.readers[e][st].0.fetch_add(1, Ordering::SeqCst);
        if s.epoch.load(Ordering::SeqCst) & 1 == e {
            break e;
        }
        s.readers[e][st].0.fetch_sub(1, Ordering::SeqCst);
    };
    // SAFETY: the snapshot cannot be freed while our parity counter is held.
    let r = f(unsafe { &*s.ptr.load(Ordering::SeqCst) });
    s.readers[parity][st].0.fetch_sub(1, Ordering::Release);
    r
}

fn update(f: impl FnOnce(&Snapshot) -> Option<Snapshot>) -> bool {
    let s = store();
    let _w = s.writer.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: writers are serialized; the current snapshot is live.
    let cur = unsafe { &*s.ptr.load(Ordering::SeqCst) };
    let Some(next) = f(cur) else { return false };
    let old = s.ptr.swap(Box::into_raw(Box::new(next)), Ordering::SeqCst);
    let old_parity = s.epoch.fetch_add(1, Ordering::SeqCst) & 1;
    for c in &s.readers[old_parity] {
        while c.0.load(Ordering::SeqCst) != 0 {
            std::hint::spin_loop();
            std::thread::yield_now();
        }
    }
    // SAFETY: no reader can still observe `old`.
    drop(unsafe { Box::from_raw(old) });
    true
}

fn find<'a>(snap: &'a Snapshot, key: &KeyRef) -> Option<&'a Arc<OwnedTerm>> {
    snap.get(&heap::hash_exact(key.0, 0))?
        .iter()
        .find(|(k, _)| heap::eq_exact(k.0.term(), key.0))
        .map(|(_, v)| v)
}

fn clone_snapshot(cur: &Snapshot) -> Snapshot {
    cur.iter()
        .map(|(h, v)| {
            (
                *h,
                v.iter()
                    .map(|(k, val)| (Key(k.0.clone()), Arc::clone(val)))
                    .collect(),
            )
        })
        .collect()
}

/// `persistent_term:get/1`: the stored value (valid while the `Arc` is held).
pub fn get(key: Term) -> Option<Arc<OwnedTerm>> {
    read(|s| find(s, &KeyRef(key)).cloned())
}

/// `persistent_term:get/2`, copying into `out`.
pub fn get_into(key: Term, out: &mut Heap) -> Option<Term> {
    get(key).map(|v| heap::copy_term(v.term(), out))
}

/// `persistent_term:put/2`. A put of an identical value is a no-op (like ERTS).
pub fn put(key: Term, value: Term) {
    put_inner(key, value, false);
}

/// Inserts a key or accepts an identical value. Different existing values are
/// rejected while holding the same writer lock as an ordinary put.
pub fn put_new(key: Term, value: Term) -> bool {
    put_inner(key, value, true)
}

fn put_inner(key: Term, value: Term, only_new: bool) -> bool {
    let mut accepted = true;
    update(|cur| {
        if let Some(old) = find(cur, &KeyRef(key)) {
            if heap::eq_exact(old.term(), value) {
                return None;
            }
            if only_new {
                accepted = false;
                return None;
            }
        }
        let mut next = clone_snapshot(cur);
        let h = heap::hash_exact(key, 0);
        let bucket = next.entry(h).or_default();
        bucket.retain(|(k, _)| !heap::eq_exact(k.0.term(), key));
        bucket.push((Key(OwnedTerm::new(key)), Arc::new(OwnedTerm::new(value))));
        Some(next)
    });
    accepted
}

pub fn erase_all() {
    update(|cur| (!cur.is_empty()).then(HashMap::new));
}

/// `persistent_term:erase/1`.
pub fn erase(key: Term) -> bool {
    update(|cur| {
        find(cur, &KeyRef(key))?;
        let mut next = clone_snapshot(cur);
        let h = heap::hash_exact(key, 0);
        if let Some(b) = next.get_mut(&h) {
            b.retain(|(k, _)| !heap::eq_exact(k.0.term(), key));
            if b.is_empty() {
                next.remove(&h);
            }
        }
        Some(next)
    })
}

/// `persistent_term:info/0`: `(count, memory_bytes)`.
pub fn info() -> (usize, usize) {
    read(|s| {
        let count = s.values().map(Vec::len).sum();
        let words: usize = s
            .values()
            .flatten()
            .map(|(k, v)| k.0.heap_words() + v.heap_words())
            .sum();
        (count, words * 8)
    })
}

/// `persistent_term:get/0` (all pairs, copied into `out`).
pub fn get_all(out: &mut Heap) -> Vec<(Term, Term)> {
    read(|s| {
        s.values()
            .flatten()
            .map(|(k, v)| {
                (
                    heap::copy_term(k.0.term(), out),
                    heap::copy_term(v.term(), out),
                )
            })
            .collect()
    })
}
