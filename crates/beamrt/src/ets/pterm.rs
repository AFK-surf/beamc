//! Persistent terms are immutable, native heap fragments. RCU protects reads
//! of the table. A process that borrows a value keeps its retired fragment
//! alive until a full collection moves every remaining reference off it.

use crate::heap::{self, HeapFrag, TermAlloc};
use crate::nif::heap::{Heap, Term};
use crate::process::Process;
use crate::term::{self, Eterm};
use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher, RandomState};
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

impl PersistentSlab {
    fn new(key: Eterm, value: Eterm) -> Self {
        let key_words = heap::size_of_term(key);
        let value_words = heap::size_of_term(value);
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

    fn shares_value(&self) -> bool {
        (self.value.is_cons() || self.value.is_boxed())
            && (self.range.0..self.range.1).contains(&self.value.ptr_addr())
    }
}

/// Bucket addresses are already hashes of BEAM terms. Generate a fresh seed
/// for structural hashing when starting an empty table.
#[derive(Clone)]
struct Prehashed {
    seed: u64,
}

struct TermHash(u64);

impl BuildHasher for Prehashed {
    type Hasher = TermHash;

    fn build_hasher(&self) -> TermHash {
        TermHash(0)
    }
}

impl Hasher for TermHash {
    fn write(&mut self, _: &[u8]) {
        unreachable!("persistent_term hashes use u64 keys");
    }

    fn write_u64(&mut self, word: u64) {
        self.0 = word;
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

type Snapshot = HashMap<u64, Vec<Arc<PersistentSlab>>, Prehashed>;

fn empty_snapshot() -> Snapshot {
    Snapshot::with_hasher(Prehashed {
        seed: RandomState::new().hash_one(0u64),
    })
}

fn key_hash(snapshot: &Snapshot, key: Eterm) -> u64 {
    let hash = term::hash_term(key, snapshot.hasher().seed);
    // The table picks buckets from the low bits; fold the high half in.
    let wide = u128::from(hash) * 0x9E37_79B9_7F4A_7C15_u128;
    (wide as u64) ^ ((wide >> 64) as u64)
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

fn store() -> &'static Store {
    static STORE: OnceLock<Store> = OnceLock::new();
    STORE.get_or_init(|| Store {
        ptr: AtomicPtr::new(Box::into_raw(Box::new(empty_snapshot()))),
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

struct Reader<'a>(&'a AtomicUsize);

impl Drop for Reader<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::SeqCst);
    }
}

fn read<R>(f: impl FnOnce(&Snapshot) -> R) -> R {
    let s = store();
    let stripe = stripe();
    let _reader = loop {
        let epoch = s.epoch.load(Ordering::SeqCst);
        let readers = &s.readers[epoch & 1][stripe].0;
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

static RETIRED: Mutex<Vec<RetiredSlab>> = Mutex::new(Vec::new());
static RETIRED_GEN: AtomicU64 = AtomicU64::new(0);
static RETIRED_COUNT: AtomicUsize = AtomicUsize::new(0);
static REAP_REQUESTED: AtomicBool = AtomicBool::new(false);

pub(crate) const NO_BORROW: u64 = u64::MAX;

fn retire(slabs: Vec<Arc<PersistentSlab>>) -> bool {
    if slabs.is_empty() {
        return false;
    }
    let mut retired = RETIRED.lock().unwrap_or_else(|e| e.into_inner());
    let generation = RETIRED_GEN.load(Ordering::Relaxed) + 1;
    assert_ne!(generation, NO_BORROW);
    retired.extend(
        slabs
            .into_iter()
            .map(|slab| RetiredSlab { generation, slab }),
    );
    RETIRED_COUNT.store(retired.len(), Ordering::Release);
    RETIRED_GEN.store(generation, Ordering::SeqCst);
    true
}

pub(crate) fn generation() -> u64 {
    RETIRED_GEN.load(Ordering::SeqCst)
}

pub(crate) fn request_reap() {
    if RETIRED_COUNT.load(Ordering::Acquire) != 0 {
        REAP_REQUESTED.store(true, Ordering::Release);
    }
}

pub(crate) fn reap() {
    if !REAP_REQUESTED.load(Ordering::Acquire) || !REAP_REQUESTED.swap(false, Ordering::AcqRel) {
        return;
    }
    let Some(generation) = crate::scheduler::oldest_literal_generation(generation()) else {
        request_reap();
        return;
    };
    let dropped = {
        let mut retired = match RETIRED.try_lock() {
            Ok(retired) => retired,
            Err(std::sync::TryLockError::Poisoned(e)) => e.into_inner(),
            Err(std::sync::TryLockError::WouldBlock) => {
                request_reap();
                return;
            }
        };
        let count = retired.partition_point(|slab| slab.generation <= generation);
        let dropped = retired.drain(..count).collect::<Vec<_>>();
        RETIRED_COUNT.store(retired.len(), Ordering::Release);
        dropped
    };
    drop(dropped);
}

pub(crate) struct Sweep {
    pub generation: u64,
    slabs: Vec<Arc<PersistentSlab>>,
}

impl Sweep {
    pub(crate) fn pending(seen: u64) -> Option<Self> {
        if seen == NO_BORROW || RETIRED_COUNT.load(Ordering::Acquire) == 0 || seen >= generation() {
            return None;
        }
        let retired = RETIRED.lock().unwrap_or_else(|e| e.into_inner());
        let generation = generation();
        let mut slabs: Vec<_> = retired
            .iter()
            .filter(|entry| entry.generation > seen)
            .map(|entry| Arc::clone(&entry.slab))
            .collect();
        slabs.sort_unstable_by_key(|slab| slab.range.0);
        Some(Self { generation, slabs })
    }

    pub(crate) fn contains(&self, addr: usize) -> bool {
        let end = self.slabs.partition_point(|slab| slab.range.0 <= addr);
        end != 0 && addr < self.slabs[end - 1].range.1
    }
}

fn update(f: impl FnOnce(&Snapshot) -> Option<(Snapshot, Vec<Arc<PersistentSlab>>)>) -> bool {
    let s = store();
    let writer = s.writer.lock().unwrap_or_else(|e| e.into_inner());
    // SAFETY: writers are serialized and this is the owning snapshot.
    let cur = unsafe { &*s.ptr.load(Ordering::SeqCst) };
    let Some((next, mut removed)) = f(cur) else {
        return false;
    };
    let old = s.ptr.swap(Box::into_raw(Box::new(next)), Ordering::SeqCst);
    let old_parity = s.epoch.fetch_add(1, Ordering::SeqCst) & 1;
    for counter in &s.readers[old_parity] {
        while counter.0.load(Ordering::SeqCst) != 0 {
            std::thread::yield_now();
        }
    }
    // Processes that used the old snapshot published their borrow before
    // leaving its epoch. Publish retirement while writers are serialized.
    let wake = retire(removed.extract_if(.., |slab| slab.shares_value()).collect());
    drop(writer);
    // SAFETY: readers of the old snapshot have left its epoch. Dropping a
    // fragment can run a native resource destructor, so release it unlocked.
    drop(unsafe { Box::from_raw(old) });
    drop(removed);
    if wake {
        crate::scheduler::wake_literal_readers(generation());
        request_reap();
        reap();
    }
    true
}

fn find(snap: &Snapshot, key: Eterm) -> Option<&Arc<PersistentSlab>> {
    snap.get(&key_hash(snap, key))?
        .iter()
        .find(|slab| term::eq_exact(slab.key, key))
}

/// Borrow a value on a compiled process. Rust-native callers use the copy
/// path since their Rust stacks do not participate in compiled stack maps.
pub(crate) fn get_for_process(p: &mut Process, key: Eterm) -> Option<Eterm> {
    read(|snapshot| {
        let slab = find(snapshot, key)?;
        if slab.shares_value() {
            if !p.started || p.is_rust_native() {
                return Some(heap::copy_term(slab.value, p));
            }
            record_borrow(p);
        }
        Some(slab.value)
    })
}

fn record_borrow(p: &mut Process) {
    if !p.literal_borrower {
        p.shared()
            .literal_generation
            .store(generation(), Ordering::SeqCst);
        p.literal_borrower = true;
    }
}

/// Compatibility entry point for native users without a BEAM process.
pub fn get(key: Term) -> Option<Arc<PersistentSlab>> {
    read(|s| find(s, Eterm(key)).cloned())
}

pub fn get_into(key: Term, out: &mut Heap) -> Option<Term> {
    read(|s| find(s, Eterm(key)).map(|slab| heap::copy_term(slab.value, out).0))
}

pub fn put(key: Term, value: Term) {
    put_term(Eterm(key), Eterm(value), false);
}

pub fn put_new(key: Term, value: Term) -> bool {
    put_term(Eterm(key), Eterm(value), true)
}

pub(crate) fn put_term(key: Eterm, value: Eterm, only_new: bool) -> bool {
    let mut accepted = true;
    update(|cur| {
        let prev = find(cur, key);
        if let Some(old) = prev {
            if term::eq_exact(old.value, value) {
                return None;
            }
            if only_new {
                accepted = false;
                return None;
            }
        }
        let mut next = cur.clone();
        let bucket = next.entry(key_hash(cur, key)).or_default();
        if let Some(old) = prev {
            bucket.retain(|slab| !Arc::ptr_eq(slab, old));
        }
        bucket.push(Arc::new(PersistentSlab::new(key, value)));
        Some((next, prev.cloned().into_iter().collect()))
    });
    accepted
}

pub fn erase_all() {
    update(|cur| {
        (!cur.is_empty()).then(|| (empty_snapshot(), cur.values().flatten().cloned().collect()))
    });
}

pub fn erase(key: Term) -> bool {
    erase_term(Eterm(key))
}

pub(crate) fn erase_term(key: Eterm) -> bool {
    update(|cur| {
        let old = find(cur, key)?;
        let mut next = cur.clone();
        let hash = key_hash(cur, key);
        if let Some(bucket) = next.get_mut(&hash) {
            bucket.retain(|slab| !Arc::ptr_eq(slab, old));
            if bucket.is_empty() {
                next.remove(&hash);
            }
        }
        Some((next, vec![Arc::clone(old)]))
    })
}

/// `persistent_term:info/0`: live entries and storage, excluding retired slabs.
pub fn info() -> (usize, usize) {
    read(|s| {
        s.values().flatten().fold((0, 0), |(count, bytes), slab| {
            (
                count + 1,
                bytes + size_of::<PersistentSlab>() + slab.storage.allocated_bytes(),
            )
        })
    })
}

pub(crate) fn get_all_terms<A: TermAlloc>(out: &mut A) -> Vec<(Eterm, Eterm)> {
    read(|s| {
        s.values()
            .flatten()
            .map(|slab| {
                (
                    heap::copy_term(slab.key, out),
                    heap::copy_term(slab.value, out),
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::process::{from_ctx, Entry, ProcessCtx, ST_WAITING, Y_HIBERNATE};
    use crate::scheduler::{self, SpawnOpts};
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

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
            let mut snapshot = Snapshot::with_hasher(Prehashed { seed: 0 });
            let mut source = HeapFrag::new();
            let mut occupied = [false; 2048];
            for i in 0..1024 {
                let key = make_key(&mut source, i);
                let hash = key_hash(&snapshot, key);
                occupied[(hash & 2047) as usize] = true;
                let slab = PersistentSlab::new(key, Eterm::small(i as i64));
                snapshot.entry(hash).or_default().push(Arc::new(slab));
            }

            // Regenerate the keys independently of the slabs that own the index.
            let mut queries = HeapFrag::new();
            for i in 0..1024 {
                let key = make_key(&mut queries, i);
                assert_eq!(
                    find(&snapshot, key).map(|slab| slab.value),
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
        let key = crate::atom::atom("persistent_slab_hibernation_test");
        put_term(key, value, false);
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
        let before = generation();
        assert_eq!(
            process.sh.literal_generation.load(Ordering::Acquire),
            before
        );
        assert!(erase_term(key));
        wait_for(&|| {
            RETIRED_COUNT.load(Ordering::Acquire) == 0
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
        let key = crate::atom::atom("persistent_slab_concurrent_collectors_test");
        let mut heap = HeapFrag::new();
        let bytes = vec![7; 4096];
        let binary = heap::make_binary(&mut heap, &bytes);
        let value = heap::make_tuple(&mut heap, &[binary, binary]);
        put_term(key, value, false);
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
                        let term = read(|snapshot| {
                            let slab = find(snapshot, key).unwrap();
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
        let before = generation();
        put_term(key, value, false);
        assert_eq!(generation(), before);
        put_term(key, Eterm::small(1), false);
        assert_eq!(generation(), before + 1);
        assert_eq!(RETIRED_COUNT.load(Ordering::Acquire), 1);
        for reader in readers {
            scheduler::send_external(reader, |_| Eterm::TRUE);
        }
        for _ in 0..4 {
            collected.recv_timeout(wait).unwrap();
        }
        let deadline = Instant::now() + wait;
        while RETIRED_COUNT.load(Ordering::Acquire) != 0 && Instant::now() < deadline {
            std::thread::yield_now();
        }
        assert_eq!(RETIRED_COUNT.load(Ordering::Acquire), 0);
        assert!(term::eq_exact(Eterm(source.term()), value));
        assert!(put_new(key.0, Eterm::small(1).0));
        assert!(!put_new(key.0, Eterm::small(2).0));
        assert!(erase_term(key));
        assert_hibernating_reader_releases_retired_slabs(value);
    }
}
