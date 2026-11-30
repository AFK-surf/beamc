//! Concurrent ETS tables, `persistent_term`, `atomics` and `counters`
//! (Track 5: opus-nif-dist-ets).
//!
//! * `set` / `bag` / `duplicate_bag`: hash-sharded (`write_concurrency` → 64
//!   shards, else 1), each shard an `RwLock` (concurrent readers) over an
//!   insertion-ordered open-addressing hash table ([`hashed`]): lookups are one
//!   `hash_exact` + one `=:=` compare; `first`/`next` follow insertion order.
//! * `ordered_set`: one `RwLock<BTreeMap>` in Erlang term order (`==` keys).
//! * Objects are cloned off-heap into [`OwnedTerm`]s on insert and copied
//!   back onto the caller's heap on read, exactly like ERTS.
//! * Multi-object `insert`/`insert_new` lock all touched shards in index order
//!   (atomic + isolated); `update_counter` / `update_element` are atomic per key.
//! * [`ms`] evaluates match specs with a bounded step budget.

pub mod counters;
pub mod hashed;
pub mod ms;
pub mod pterm;

use crate::nif::heap::{self, Heap, OwnedTerm, Term, View};
use core::cmp::Ordering;
use core::marker::PhantomData;
use std::borrow::Borrow;
use std::collections::{BTreeMap, HashMap};
use std::ops::Bound;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering as AO};
use std::sync::{Arc, Mutex, OnceLock, RwLock, RwLockWriteGuard};

pub use counters::{Atomics, Counters};
use hashed::{HashShard, Objs};
pub use ms::MatchSpec;

// ---------------------------------------------------------------------------
// Keys
// ---------------------------------------------------------------------------

/// Key ordering policy.
pub trait KeyOrder: 'static {
    fn cmp(a: Term, b: Term) -> Ordering;
}
/// `=:=` keys (set, bag, duplicate_bag).
pub struct Exact;
/// `==` keys (ordered_set).
pub struct Equal;
impl KeyOrder for Exact {
    fn cmp(a: Term, b: Term) -> Ordering {
        heap::compare_exact(a, b)
    }
}
impl KeyOrder for Equal {
    fn cmp(a: Term, b: Term) -> Ordering {
        heap::compare(a, b)
    }
}

/// Borrowed key view used for lookups.
#[repr(transparent)]
pub struct KeyRef<O: KeyOrder>(Term, PhantomData<O>);
impl<O: KeyOrder> KeyRef<O> {
    fn new(t: &Term) -> &Self {
        // SAFETY: `#[repr(transparent)]` over `Term`.
        unsafe { &*(t as *const Term as *const Self) }
    }
}
impl<O: KeyOrder> PartialEq for KeyRef<O> {
    fn eq(&self, o: &Self) -> bool {
        O::cmp(self.0, o.0) == Ordering::Equal
    }
}
impl<O: KeyOrder> Eq for KeyRef<O> {}
impl<O: KeyOrder> PartialOrd for KeyRef<O> {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl<O: KeyOrder> Ord for KeyRef<O> {
    fn cmp(&self, o: &Self) -> Ordering {
        O::cmp(self.0, o.0)
    }
}

/// Owned key stored in a table.
pub struct Key<O: KeyOrder> {
    owned: OwnedTerm,
    root: Term,
    _o: PhantomData<O>,
}
impl<O: KeyOrder> Key<O> {
    fn new(t: Term) -> Self {
        let owned = OwnedTerm::new(t);
        let root = owned.term();
        Key {
            owned,
            root,
            _o: PhantomData,
        }
    }
    pub fn term(&self) -> Term {
        self.owned.term()
    }
}
impl<O: KeyOrder> Borrow<KeyRef<O>> for Key<O> {
    fn borrow(&self) -> &KeyRef<O> {
        KeyRef::new(&self.root)
    }
}
impl<O: KeyOrder> PartialEq for Key<O> {
    fn eq(&self, o: &Self) -> bool {
        O::cmp(self.root, o.root) == Ordering::Equal
    }
}
impl<O: KeyOrder> Eq for Key<O> {}
impl<O: KeyOrder> PartialOrd for Key<O> {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl<O: KeyOrder> Ord for Key<O> {
    fn cmp(&self, o: &Self) -> Ordering {
        O::cmp(self.root, o.root)
    }
}

// ---------------------------------------------------------------------------
// Tables
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableType {
    Set,
    OrderedSet,
    Bag,
    DuplicateBag,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Access {
    Public,
    Protected,
    Private,
}

/// `ets:new/2` options.
#[derive(Debug, Clone)]
pub struct TableOpts {
    pub ty: TableType,
    pub access: Access,
    /// 1-based key position.
    pub keypos: usize,
    pub named_table: bool,
    pub read_concurrency: bool,
    pub write_concurrency: bool,
    pub decentralized_counters: bool,
    /// `{heir, Pid, Data}`.
    pub heir: Option<(Term, Term)>,
}

impl Default for TableOpts {
    fn default() -> Self {
        TableOpts {
            ty: TableType::Set,
            access: Access::Protected,
            keypos: 1,
            named_table: false,
            read_concurrency: false,
            write_concurrency: false,
            decentralized_counters: false,
            heir: None,
        }
    }
}

impl TableOpts {
    /// Parses the `ets:new/2` option list.
    pub fn parse(opts: Term) -> Result<Self, EtsError> {
        let mut o = TableOpts::default();
        for opt in heap::list_to_vec(opts).ok_or(EtsError::Badarg)? {
            if let Some(a) = heap::atom_text(opt) {
                match a {
                    "set" => o.ty = TableType::Set,
                    "ordered_set" => o.ty = TableType::OrderedSet,
                    "bag" => o.ty = TableType::Bag,
                    "duplicate_bag" => o.ty = TableType::DuplicateBag,
                    "public" => o.access = Access::Public,
                    "protected" => o.access = Access::Protected,
                    "private" => o.access = Access::Private,
                    "named_table" => o.named_table = true,
                    "compressed" => {}
                    _ => return Err(EtsError::Badarg),
                }
                continue;
            }
            match heap::tuple_elems(opt) {
                Some([k, v]) => {
                    let flag = |v: Term| match heap::atom_text(v) {
                        Some("true") => Ok(true),
                        Some("false") => Ok(false),
                        Some("auto") => Ok(true),
                        _ => Err(EtsError::Badarg),
                    };
                    match heap::atom_text(*k) {
                        Some("keypos") => {
                            o.keypos = heap::int_value(*v)
                                .and_then(|x| usize::try_from(x).ok())
                                .filter(|&x| x >= 1)
                                .ok_or(EtsError::Badarg)?
                        }
                        Some("read_concurrency") => o.read_concurrency = flag(*v)?,
                        Some("write_concurrency") => o.write_concurrency = flag(*v)?,
                        Some("decentralized_counters") => o.decentralized_counters = flag(*v)?,
                        Some("heir") if heap::atom_text(*v) == Some("none") => o.heir = None,
                        _ => return Err(EtsError::Badarg),
                    }
                }
                Some([k, pid, data])
                    if heap::atom_text(*k) == Some("heir") && heap::is_pid(*pid) =>
                {
                    o.heir = Some((*pid, *data))
                }
                _ => return Err(EtsError::Badarg),
            }
        }
        Ok(o)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EtsError {
    /// Generic `badarg` (bad table, bad object, access violation…).
    Badarg,
    /// The table does not exist (also `badarg` at the Erlang level).
    NoTable,
    /// Access violation (`badarg`).
    Access,
    /// Name already taken (`badarg`).
    NameTaken,
}

const SHARDS_WRITE_CONCURRENT: usize = 64;

type Shard = RwLock<HashShard>;
type ShardGuard<'a> = RwLockWriteGuard<'a, HashShard>;

enum Store {
    Hashed {
        shards: Box<[Shard]>,
        bag: bool,
        dup: bool,
    },
    Ordered(RwLock<BTreeMap<Key<Equal>, OwnedTerm>>),
}

/// An ETS table.
pub struct Table {
    pub tid: u64,
    pub name: Option<Term>,
    pub opts: TableOpts,
    owner: AtomicU64,
    heir: Mutex<Option<(OwnedTerm, OwnedTerm)>>,
    store: Store,
    size: AtomicUsize,
    deleted: std::sync::atomic::AtomicBool,
}

struct Registry {
    by_tid: HashMap<u64, Arc<Table>>,
    by_name: HashMap<u32, Arc<Table>>,
}

fn registry() -> &'static RwLock<Registry> {
    static R: OnceLock<RwLock<Registry>> = OnceLock::new();
    R.get_or_init(|| {
        RwLock::new(Registry {
            by_tid: HashMap::new(),
            by_name: HashMap::new(),
        })
    })
}

static NEXT_TID: AtomicU64 = AtomicU64::new(1);
/// Number of live tables (lets the per-process exit hook skip the registry scan).
static LIVE_TABLES: AtomicUsize = AtomicUsize::new(0);

/// `ets:new/2`. `owner` is the creating process.
pub fn new_table(name: Term, opts: TableOpts, owner: Term) -> Result<Arc<Table>, EtsError> {
    if !heap::is_atom(name) {
        return Err(EtsError::Badarg);
    }
    let store = match opts.ty {
        TableType::OrderedSet => Store::Ordered(RwLock::new(BTreeMap::new())),
        t => {
            let n = if opts.write_concurrency {
                SHARDS_WRITE_CONCURRENT
            } else {
                1
            };
            Store::Hashed {
                shards: (0..n)
                    .map(|_| RwLock::new(HashShard::new(opts.keypos)))
                    .collect(),
                bag: t != TableType::Set,
                dup: t == TableType::DuplicateBag,
            }
        }
    };
    let heir = opts
        .heir
        .map(|(p, d)| (OwnedTerm::new(p), OwnedTerm::new(d)));
    let tab = Arc::new(Table {
        tid: NEXT_TID.fetch_add(1, AO::Relaxed),
        name: if opts.named_table { Some(name) } else { None },
        opts,
        owner: AtomicU64::new(owner),
        heir: Mutex::new(heir),
        store,
        size: AtomicUsize::new(0),
        deleted: std::sync::atomic::AtomicBool::new(false),
    });
    let mut r = registry().write().unwrap_or_else(|e| e.into_inner());
    if tab.opts.named_table {
        let id = heap::atom_id(name);
        if r.by_name.contains_key(&id) {
            return Err(EtsError::NameTaken);
        }
        r.by_name.insert(id, Arc::clone(&tab));
    }
    r.by_tid.insert(tab.tid, Arc::clone(&tab));
    LIVE_TABLES.store(r.by_tid.len(), AO::SeqCst);
    Ok(tab)
}

const WHEREIS_CACHE: usize = 8;

thread_local! {
    /// Per-thread cache of recent `whereis` results (Track 9C): every ETS BIF resolves its
    /// table first, and the global registry's `RwLock` read count is one cache line all
    /// schedulers bounce. A `tid` is never reused and a name only moves to another table
    /// after the first one is deleted, so a cached table that is not deleted is still the
    /// one the term names. `Weak`: the cache never keeps a deleted table's objects alive.
    static RECENT_TABLES: core::cell::RefCell<Vec<(Term, std::sync::Weak<Table>)>> =
        const { core::cell::RefCell::new(Vec::new()) };
}

/// Resolves a table by name atom or `tid()` (encoded as the small integer returned by [`Table::tid`]).
pub fn whereis(tab: Term) -> Option<Arc<Table>> {
    let cached = RECENT_TABLES
        .try_with(|c| {
            let c = c.borrow();
            c.iter()
                .find(|(t, _)| *t == tab)
                .and_then(|(_, w)| w.upgrade())
                .filter(|t| !t.deleted.load(AO::Acquire))
        })
        .ok()
        .flatten();
    if cached.is_some() {
        return cached;
    }
    let found = {
        let r = registry().read().unwrap_or_else(|e| e.into_inner());
        if heap::is_atom(tab) {
            r.by_name.get(&heap::atom_id(tab)).cloned()
        } else {
            let id = u64::try_from(heap::int_value(tab)?).ok()?;
            r.by_tid.get(&id).cloned()
        }
    }?;
    let _ = RECENT_TABLES.try_with(|c| {
        let mut c = c.borrow_mut();
        c.retain(|(t, w)| *t != tab && w.strong_count() > 0);
        if c.len() >= WHEREIS_CACHE {
            c.remove(0);
        }
        c.push((tab, Arc::downgrade(&found)));
    });
    Some(found)
}

/// Every live table (`ets:all/0`), in creation order.
pub fn all_tables() -> Vec<Arc<Table>> {
    let r = registry().read().unwrap_or_else(|e| e.into_inner());
    let mut v: Vec<Arc<Table>> = r.by_tid.values().cloned().collect();
    v.sort_by_key(|t| t.tid);
    v
}

/// Builds the opaque table identifier term: the name for named tables, else the tid.
pub fn tab_id_term(t: &Table) -> Term {
    t.name.unwrap_or_else(|| heap::small(t.tid as i64))
}

/// `ets:delete/1`.
pub fn delete_table(tab: &Table, caller: Term) -> Result<(), EtsError> {
    if !heap::eq_exact(tab.owner(), caller) && tab.opts.access != Access::Public {
        return Err(EtsError::Access);
    }
    drop_table(tab);
    Ok(())
}

fn drop_table(tab: &Table) {
    tab.deleted.store(true, AO::Release);
    let mut r = registry().write().unwrap_or_else(|e| e.into_inner());
    r.by_tid.remove(&tab.tid);
    if let Some(n) = tab.name {
        r.by_name.remove(&heap::atom_id(n));
    }
    LIVE_TABLES.store(r.by_tid.len(), AO::SeqCst);
}

/// Process exit hook: deletes the tables `pid` owns, or hands them to their heir.
/// Returns the `{'ETS-TRANSFER', Tab, FromPid, HeirData}` notifications to deliver.
pub fn on_process_exit(pid: Term) -> Vec<(Term, OwnedTerm)> {
    if LIVE_TABLES.load(AO::SeqCst) == 0 {
        return Vec::new();
    }
    let owned: Vec<Arc<Table>> = registry()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .by_tid
        .values()
        .filter(|t| heap::eq_exact(t.owner(), pid))
        .cloned()
        .collect();
    let mut notes = Vec::new();
    for t in owned {
        let heir = t.heir.lock().unwrap_or_else(|e| e.into_inner()).take();
        match heir {
            Some((hp, data)) if !heap::eq_exact(hp.term(), pid) => {
                t.owner.store(hp.term(), AO::Release);
                let mut h = Heap::new();
                let msg = h.tuple(&[
                    heap::mk_atom("ETS-TRANSFER"),
                    tab_id_term(&t),
                    pid,
                    data.term(),
                ]);
                notes.push((hp.term(), OwnedTerm::from_heap(h, msg)));
            }
            _ => drop_table(&t),
        }
    }
    notes
}

/// The hash of a `set`/`bag` key: picks its shard (low bits) and its bucket in the shard.
#[inline]
fn key_hash(key: Term) -> u64 {
    heap::hash_exact(key, 0x5EED)
}

#[inline]
fn shard_of(hash: u64, n: usize) -> usize {
    (hash as usize) & (n - 1)
}

impl Table {
    pub fn owner(&self) -> Term {
        self.owner.load(AO::Acquire)
    }

    /// The heir pid (`ets:info(T, heir)`), if one is set.
    pub fn heir_pid(&self) -> Option<Term> {
        self.heir
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .as_ref()
            .map(|(pid, _)| pid.term())
    }

    /// `ets:give_away/3`.
    pub fn give_away(&self, caller: Term, new_owner: Term) -> Result<(), EtsError> {
        if !heap::eq_exact(self.owner(), caller) || !heap::is_pid(new_owner) {
            return Err(EtsError::Access);
        }
        self.owner.store(new_owner, AO::Release);
        Ok(())
    }

    fn check(&self, caller: Term, write: bool) -> Result<(), EtsError> {
        if self.deleted.load(AO::Acquire) {
            return Err(EtsError::NoTable);
        }
        let is_owner = heap::eq_exact(self.owner(), caller);
        match self.opts.access {
            Access::Public => Ok(()),
            Access::Protected if !write || is_owner => Ok(()),
            Access::Private if is_owner => Ok(()),
            _ => Err(EtsError::Access),
        }
    }

    fn key_of(&self, obj: Term) -> Result<Term, EtsError> {
        heap::tuple_elems(obj)
            .and_then(|e| e.get(self.opts.keypos - 1).copied())
            .ok_or(EtsError::Badarg)
    }

    pub fn size(&self) -> usize {
        self.size.load(AO::Relaxed)
    }

    /// Approximate memory in words (`ets:info(T, memory)`).
    pub fn memory_words(&self) -> usize {
        let mut w = 0;
        self.fold(|o| w += o.heap_words() + 4);
        w
    }

    fn fold(&self, mut f: impl FnMut(&OwnedTerm)) {
        match &self.store {
            Store::Hashed { shards, .. } => {
                for s in shards.iter() {
                    for objs in s.read().unwrap_or_else(|e| e.into_inner()).values() {
                        objs.as_slice().iter().for_each(&mut f);
                    }
                }
            }
            Store::Ordered(m) => m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .values()
                .for_each(f),
        }
    }

    // ----- writes -----------------------------------------------------------

    fn lock_shards<'a>(shards: &'a [Shard], hashes: &[u64]) -> Vec<(usize, ShardGuard<'a>)> {
        let mut idx: Vec<usize> = hashes.iter().map(|&h| shard_of(h, shards.len())).collect();
        idx.sort_unstable();
        idx.dedup();
        idx.into_iter()
            .map(|i| (i, shards[i].write().unwrap_or_else(|e| e.into_inner())))
            .collect()
    }

    fn insert_impl(&self, caller: Term, objs: &[Term], only_new: bool) -> Result<bool, EtsError> {
        self.check(caller, true)?;
        if objs.is_empty() {
            return Ok(true);
        }
        let keys: Vec<Term> = objs
            .iter()
            .map(|&o| self.key_of(o))
            .collect::<Result<_, _>>()?;
        match &self.store {
            Store::Hashed { shards, bag, dup } if objs.len() == 1 => {
                // One object (the common `ets:insert(T, {K, V})`): one shard, no lock list.
                let (o, k) = (objs[0], keys[0]);
                let h = key_hash(k);
                let mut shard = shards[shard_of(h, shards.len())]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                match shard.get_mut(h, k) {
                    Some(_) if only_new => return Ok(false),
                    Some(v) if !*bag => *v = Objs::One(OwnedTerm::new(o)),
                    Some(v) => {
                        if *dup || !v.as_slice().iter().any(|x| heap::eq_exact(x.term(), o)) {
                            v.push(OwnedTerm::new(o));
                            self.size.fetch_add(1, AO::Relaxed);
                        }
                    }
                    None => {
                        shard.insert_new(h, k, Objs::One(OwnedTerm::new(o)));
                        self.size.fetch_add(1, AO::Relaxed);
                    }
                }
            }
            Store::Hashed { shards, bag, dup } => {
                let hashes: Vec<u64> = keys.iter().map(|&k| key_hash(k)).collect();
                let mut guards = Self::lock_shards(shards, &hashes);
                let n = shards.len();
                let slot = |guards: &[(usize, ShardGuard<'_>)], h: u64| -> usize {
                    let s = shard_of(h, n);
                    guards.iter().position(|(i, _)| *i == s).expect("locked")
                };
                if only_new {
                    for (i, (&k, &h)) in keys.iter().zip(&hashes).enumerate() {
                        let gi = slot(&guards, h);
                        if guards[gi].1.contains(h, k)
                            || keys[..i].iter().any(|&p| heap::eq_exact(p, k))
                        {
                            return Ok(false);
                        }
                    }
                }
                for ((&o, &k), &h) in objs.iter().zip(keys.iter()).zip(&hashes) {
                    let gi = slot(&guards, h);
                    let shard = &mut guards[gi].1;
                    match shard.get_mut(h, k) {
                        Some(v) if !*bag => {
                            *v = Objs::One(OwnedTerm::new(o));
                        }
                        Some(v) => {
                            if *dup || !v.as_slice().iter().any(|x| heap::eq_exact(x.term(), o)) {
                                v.push(OwnedTerm::new(o));
                                self.size.fetch_add(1, AO::Relaxed);
                            }
                        }
                        None => {
                            shard.insert_new(h, k, Objs::One(OwnedTerm::new(o)));
                            self.size.fetch_add(1, AO::Relaxed);
                        }
                    }
                }
            }
            Store::Ordered(m) => {
                let mut map = m.write().unwrap_or_else(|e| e.into_inner());
                if only_new {
                    for (i, &k) in keys.iter().enumerate() {
                        if map.contains_key(KeyRef::<Equal>::new(&k))
                            || keys[..i]
                                .iter()
                                .any(|&p| heap::compare(p, k) == Ordering::Equal)
                        {
                            return Ok(false);
                        }
                    }
                }
                for (&o, &k) in objs.iter().zip(keys.iter()) {
                    // Replace the stored key too: `{3.0, _}` replacing `{3, _}` changes the key term.
                    if map.remove(KeyRef::<Equal>::new(&k)).is_none() {
                        self.size.fetch_add(1, AO::Relaxed);
                    }
                    map.insert(Key::new(k), OwnedTerm::new(o));
                }
            }
        }
        Ok(true)
    }

    /// `ets:insert/2` (one tuple or a list of tuples, atomically).
    pub fn insert(&self, caller: Term, objs: &[Term]) -> Result<(), EtsError> {
        self.insert_impl(caller, objs, false).map(|_| ())
    }

    /// `ets:insert_new/2`.
    pub fn insert_new(&self, caller: Term, objs: &[Term]) -> Result<bool, EtsError> {
        self.insert_impl(caller, objs, true)
    }

    /// `ets:delete/2`.
    pub fn delete(&self, caller: Term, key: Term) -> Result<(), EtsError> {
        self.take_impl(caller, key, None).map(|_| ())
    }

    /// `ets:take/2`.
    pub fn take(&self, caller: Term, key: Term, out: &mut Heap) -> Result<Vec<Term>, EtsError> {
        self.take_impl(caller, key, Some(out))
    }

    fn take_impl(
        &self,
        caller: Term,
        key: Term,
        out: Option<&mut Heap>,
    ) -> Result<Vec<Term>, EtsError> {
        self.check(caller, true)?;
        let removed: Vec<OwnedTerm> = match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let mut m = shards[shard_of(h, shards.len())]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                m.remove(h, key).map(Objs::into_vec).unwrap_or_default()
            }
            Store::Ordered(m) => m
                .write()
                .unwrap_or_else(|e| e.into_inner())
                .remove(KeyRef::<Equal>::new(&key))
                .into_iter()
                .collect(),
        };
        self.size.fetch_sub(removed.len(), AO::Relaxed);
        Ok(match out {
            Some(h) => removed
                .iter()
                .map(|o| heap::copy_term(o.term(), h))
                .collect(),
            None => Vec::new(),
        })
    }

    /// `ets:delete_object/2`.
    pub fn delete_object(&self, caller: Term, obj: Term) -> Result<(), EtsError> {
        self.check(caller, true)?;
        let key = self.key_of(obj)?;
        match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let mut m = shards[shard_of(h, shards.len())]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                let removed = m.retain_objs(h, key, |x| !heap::eq_exact(x.term(), obj));
                self.size.fetch_sub(removed, AO::Relaxed);
            }
            Store::Ordered(m) => {
                let mut m = m.write().unwrap_or_else(|e| e.into_inner());
                if m.get(KeyRef::<Equal>::new(&key))
                    .is_some_and(|o| heap::eq_exact(o.term(), obj))
                {
                    m.remove(KeyRef::<Equal>::new(&key));
                    self.size.fetch_sub(1, AO::Relaxed);
                }
            }
        }
        Ok(())
    }

    /// `ets:delete_all_objects/1`.
    pub fn delete_all_objects(&self, caller: Term) -> Result<(), EtsError> {
        self.check(caller, true)?;
        match &self.store {
            Store::Hashed { shards, .. } => {
                for s in shards.iter() {
                    let mut m = s.write().unwrap_or_else(|e| e.into_inner());
                    let n: usize = m.values().map(Objs::len).sum();
                    m.clear();
                    self.size.fetch_sub(n, AO::Relaxed);
                }
            }
            Store::Ordered(m) => {
                let mut m = m.write().unwrap_or_else(|e| e.into_inner());
                self.size.fetch_sub(m.len(), AO::Relaxed);
                m.clear();
            }
        }
        Ok(())
    }

    /// Atomically replaces the single object under `key` with `f(old)`.
    fn modify(
        &self,
        caller: Term,
        key: Term,
        default: Option<Term>,
        f: &mut dyn FnMut(Term, &mut Heap) -> Result<Term, EtsError>,
    ) -> Result<bool, EtsError> {
        self.check(caller, true)?;
        let mut scratch = Heap::new();
        let default_obj = |scratch: &mut Heap| -> Result<Option<Term>, EtsError> {
            match default {
                None => Ok(None),
                Some(d) => {
                    let mut e = heap::tuple_elems(d).ok_or(EtsError::Badarg)?.to_vec();
                    let slot = e.get_mut(self.opts.keypos - 1).ok_or(EtsError::Badarg)?;
                    *slot = key;
                    Ok(Some(scratch.tuple(&e)))
                }
            }
        };
        match &self.store {
            Store::Hashed { shards, bag, .. } => {
                if *bag {
                    return Err(EtsError::Badarg);
                }
                let h = key_hash(key);
                let mut m = shards[shard_of(h, shards.len())]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                match m.get_mut(h, key) {
                    Some(v) => {
                        let new = f(v.as_slice()[0].term(), &mut scratch)?;
                        *v = Objs::One(OwnedTerm::new(new));
                    }
                    None => {
                        let Some(d) = default_obj(&mut scratch)? else {
                            return Ok(false);
                        };
                        let new = f(d, &mut scratch)?;
                        m.insert_new(h, key, Objs::One(OwnedTerm::new(new)));
                        self.size.fetch_add(1, AO::Relaxed);
                    }
                }
            }
            Store::Ordered(m) => {
                let mut m = m.write().unwrap_or_else(|e| e.into_inner());
                match m.get_mut(KeyRef::<Equal>::new(&key)) {
                    Some(o) => {
                        let new = f(o.term(), &mut scratch)?;
                        *o = OwnedTerm::new(new);
                    }
                    None => {
                        let Some(d) = default_obj(&mut scratch)? else {
                            return Ok(false);
                        };
                        let new = f(d, &mut scratch)?;
                        m.insert(Key::new(key), OwnedTerm::new(new));
                        self.size.fetch_add(1, AO::Relaxed);
                    }
                }
            }
        }
        Ok(true)
    }

    /// `ets:update_counter/3,4`. `op` is `Incr`, `{Pos, Incr}`,
    /// `{Pos, Incr, Threshold, SetValue}` or a list of those (result is a list then).
    pub fn update_counter(
        &self,
        caller: Term,
        key: Term,
        op: Term,
        default: Option<Term>,
        out: &mut Heap,
    ) -> Result<Term, EtsError> {
        let keypos = self.opts.keypos;
        if !heap::is_list(op) {
            if let Some(v) = self.update_counter_in_place(caller, key, op, default.is_some())? {
                return Ok(heap::small(v));
            }
        }
        let (ops, is_list) = match heap::list_to_vec(op) {
            Some(v) if heap::is_list(op) => (v, true),
            _ => (vec![op], false),
        };
        let mut results: Vec<i128> = Vec::new();
        let mut f = |old: Term, scratch: &mut Heap| -> Result<Term, EtsError> {
            let mut elems = heap::tuple_elems(old).ok_or(EtsError::Badarg)?.to_vec();
            results.clear();
            for &o in &ops {
                let (pos, incr, thr) = counter_op(o, keypos)?;
                if pos == keypos || pos > elems.len() {
                    return Err(EtsError::Badarg);
                }
                let cur = heap::int_value(elems[pos - 1]).ok_or(EtsError::Badarg)?;
                let new = counter_step(cur, incr, thr)?;
                elems[pos - 1] = scratch.int128(new);
                results.push(new);
            }
            Ok(scratch.tuple(&elems))
        };
        if !self.modify(caller, key, default, &mut f)? {
            return Err(EtsError::Badarg);
        }
        let vals: Vec<Term> = results.iter().map(|&v| out.int128(v)).collect();
        Ok(if is_list { out.list(&vals) } else { vals[0] })
    }

    /// `update_counter` with one operation whose counter is a small integer and stays one:
    /// the counter word is rewritten in place under the shard's write lock (no object copy,
    /// no allocation). `Ok(None)` hands everything else (missing key with a default, bag,
    /// bignum counter or result) to the general path, with the table unchanged.
    fn update_counter_in_place(
        &self,
        caller: Term,
        key: Term,
        op: Term,
        has_default: bool,
    ) -> Result<Option<i64>, EtsError> {
        self.check(caller, true)?;
        let keypos = self.opts.keypos;
        let (pos, incr, thr) = counter_op(op, keypos)?;
        let bump = |obj: Option<&mut OwnedTerm>| -> Result<Option<i64>, EtsError> {
            let Some(obj) = obj else {
                return if has_default {
                    Ok(None)
                } else {
                    Err(EtsError::Badarg)
                };
            };
            if pos == keypos {
                return Err(EtsError::Badarg);
            }
            let cur = obj.tuple_elem(pos - 1).ok_or(EtsError::Badarg)?;
            if !heap::is_small(cur) {
                return match heap::int_value(cur) {
                    Some(_) => Ok(None),
                    None => Err(EtsError::Badarg),
                };
            }
            let new = counter_step(heap::small_value(cur) as i128, incr, thr)?;
            if new < heap::MIN_SMALL as i128 || new > heap::MAX_SMALL as i128 {
                return Ok(None);
            }
            let v = new as i64;
            assert!(obj.set_tuple_immediate(pos - 1, heap::small(v)));
            Ok(Some(v))
        };
        match &self.store {
            Store::Hashed { bag: true, .. } => Ok(None),
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let mut m = shards[shard_of(h, shards.len())]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                bump(m.get_mut(h, key).and_then(Objs::first_mut))
            }
            Store::Ordered(m) => {
                let mut m = m.write().unwrap_or_else(|e| e.into_inner());
                bump(m.get_mut(KeyRef::<Equal>::new(&key)))
            }
        }
    }

    /// `ets:update_element/3,4`.
    pub fn update_element(
        &self,
        caller: Term,
        key: Term,
        updates: &[(usize, Term)],
        default: Option<Term>,
    ) -> Result<bool, EtsError> {
        let keypos = self.opts.keypos;
        let mut f = |old: Term, scratch: &mut Heap| -> Result<Term, EtsError> {
            let mut e = heap::tuple_elems(old).ok_or(EtsError::Badarg)?.to_vec();
            for &(pos, v) in updates {
                if pos == keypos || pos == 0 || pos > e.len() {
                    return Err(EtsError::Badarg);
                }
                e[pos - 1] = v;
            }
            Ok(scratch.tuple(&e))
        };
        self.modify(caller, key, default, &mut f)
    }

    // ----- reads ------------------------------------------------------------

    /// `ets:lookup/2`, objects copied into `out`.
    pub fn lookup(&self, caller: Term, key: Term, out: &mut Heap) -> Result<Vec<Term>, EtsError> {
        self.check(caller, false)?;
        Ok(match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                shards[shard_of(h, shards.len())]
                    .read()
                    .unwrap_or_else(|e| e.into_inner())
                    .get(h, key)
                    .map(|v| {
                        v.as_slice()
                            .iter()
                            .map(|o| heap::copy_term(o.term(), out))
                            .collect()
                    })
                    .unwrap_or_default()
            }
            Store::Ordered(m) => m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .get(KeyRef::<Equal>::new(&key))
                .map(|o| vec![heap::copy_term(o.term(), out)])
                .unwrap_or_default(),
        })
    }

    /// `ets:lookup_element/3` (`Err(Badarg)` when missing, like ERTS).
    pub fn lookup_element(
        &self,
        caller: Term,
        key: Term,
        pos: usize,
        out: &mut Heap,
    ) -> Result<Term, EtsError> {
        let objs = self.lookup(caller, key, out)?;
        let mut vals = Vec::with_capacity(objs.len());
        for o in &objs {
            let e = heap::tuple_elems(*o).ok_or(EtsError::Badarg)?;
            vals.push(
                *e.get(pos.checked_sub(1).ok_or(EtsError::Badarg)?)
                    .ok_or(EtsError::Badarg)?,
            );
        }
        match (self.opts.ty, vals.len()) {
            (_, 0) => Err(EtsError::Badarg),
            (TableType::Set | TableType::OrderedSet, _) => Ok(vals[0]),
            _ => Ok(out.list(&vals)),
        }
    }

    /// `ets:member/2`.
    pub fn member(&self, caller: Term, key: Term) -> Result<bool, EtsError> {
        self.check(caller, false)?;
        Ok(match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                shards[shard_of(h, shards.len())]
                    .read()
                    .unwrap_or_else(|e| e.into_inner())
                    .contains(h, key)
            }
            Store::Ordered(m) => m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .contains_key(KeyRef::<Equal>::new(&key)),
        })
    }

    /// `ets:tab2list/1`.
    pub fn tab2list(&self, caller: Term, out: &mut Heap) -> Result<Vec<Term>, EtsError> {
        self.check(caller, false)?;
        let mut v = Vec::with_capacity(self.size());
        self.fold(|o| v.push(heap::copy_term(o.term(), out)));
        Ok(v)
    }

    /// `ets:first/1`.
    pub fn first(&self, caller: Term, out: &mut Heap) -> Result<Option<Term>, EtsError> {
        self.check(caller, false)?;
        Ok(match &self.store {
            Store::Hashed { shards, .. } => shards.iter().find_map(|s| {
                s.read()
                    .unwrap_or_else(|e| e.into_inner())
                    .first_key()
                    .map(|k| heap::copy_term(k, out))
            }),
            Store::Ordered(m) => m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .keys()
                .next()
                .map(|k| heap::copy_term(k.term(), out)),
        })
    }

    /// `ets:last/1` (ordered_set; other types behave like `first/1`).
    pub fn last(&self, caller: Term, out: &mut Heap) -> Result<Option<Term>, EtsError> {
        match &self.store {
            Store::Ordered(m) => {
                self.check(caller, false)?;
                Ok(m.read()
                    .unwrap_or_else(|e| e.into_inner())
                    .keys()
                    .next_back()
                    .map(|k| heap::copy_term(k.term(), out)))
            }
            Store::Hashed { .. } => self.first(caller, out),
        }
    }

    /// `ets:next/2` (`Ok(None)` = `'$end_of_table'`).
    pub fn next(&self, caller: Term, key: Term, out: &mut Heap) -> Result<Option<Term>, EtsError> {
        self.check(caller, false)?;
        Ok(match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let start = shard_of(h, shards.len());
                let after = shards[start]
                    .read()
                    .unwrap_or_else(|e| e.into_inner())
                    .next_key(h, key)
                    // A key that is not (or no longer) in the table: `badarg`, as in ERTS
                    // for a table that is not fixed.
                    .map_err(|()| EtsError::Badarg)?
                    .map(|k| heap::copy_term(k, out));
                after.or_else(|| {
                    shards[start + 1..].iter().find_map(|s| {
                        s.read()
                            .unwrap_or_else(|e| e.into_inner())
                            .first_key()
                            .map(|k| heap::copy_term(k, out))
                    })
                })
            }
            Store::Ordered(m) => m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .range::<KeyRef<Equal>, _>((Bound::Excluded(KeyRef::new(&key)), Bound::Unbounded))
                .next()
                .map(|(k, _)| heap::copy_term(k.term(), out)),
        })
    }

    /// `ets:prev/2` (ordered_set).
    pub fn prev(&self, caller: Term, key: Term, out: &mut Heap) -> Result<Option<Term>, EtsError> {
        self.check(caller, false)?;
        match &self.store {
            Store::Ordered(m) => Ok(m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .range::<KeyRef<Equal>, _>((Bound::Unbounded, Bound::Excluded(KeyRef::new(&key))))
                .next_back()
                .map(|(k, _)| heap::copy_term(k.term(), out))),
            Store::Hashed { .. } => self.next(caller, key, out),
        }
    }

    fn candidates(&self, spec: &MatchSpec, mut f: impl FnMut(&OwnedTerm)) {
        if let Some(keys) = spec.bound_keys(self.opts.keypos) {
            match &self.store {
                Store::Hashed { shards, .. } => {
                    for k in keys {
                        let h = key_hash(k);
                        if let Some(v) = shards[shard_of(h, shards.len())]
                            .read()
                            .unwrap_or_else(|e| e.into_inner())
                            .get(h, k)
                        {
                            v.as_slice().iter().for_each(&mut f);
                        }
                    }
                }
                Store::Ordered(m) => {
                    let m = m.read().unwrap_or_else(|e| e.into_inner());
                    for k in keys {
                        if let Some(o) = m.get(KeyRef::<Equal>::new(&k)) {
                            f(o);
                        }
                    }
                }
            }
            return;
        }
        self.fold(f);
    }

    /// `ets:select/2`.
    pub fn select(
        &self,
        caller: Term,
        spec: &MatchSpec,
        out: &mut Heap,
    ) -> Result<Vec<Term>, EtsError> {
        self.check(caller, false)?;
        let mut res = Vec::new();
        self.candidates(spec, |o| {
            if let Some(r) = spec.run(o.term(), out) {
                res.push(heap::copy_term(r, out));
            }
        });
        Ok(res)
    }

    /// `ets:select_count/2`.
    pub fn select_count(&self, caller: Term, spec: &MatchSpec) -> Result<usize, EtsError> {
        self.check(caller, false)?;
        let mut n = 0;
        let mut scratch = Heap::new();
        self.candidates(spec, |o| {
            if spec.run(o.term(), &mut scratch) == Some(heap::true_term()) {
                n += 1;
            }
            scratch.clear();
        });
        Ok(n)
    }

    /// `ets:select_delete/2`.
    pub fn select_delete(&self, caller: Term, spec: &MatchSpec) -> Result<usize, EtsError> {
        self.check(caller, true)?;
        let mut victims: Vec<OwnedTerm> = Vec::new();
        let mut scratch = Heap::new();
        self.candidates(spec, |o| {
            if spec.run(o.term(), &mut scratch) == Some(heap::true_term()) {
                victims.push(o.clone());
            }
            scratch.clear();
        });
        for v in &victims {
            self.delete_object(caller, v.term())?;
        }
        Ok(victims.len())
    }

    /// `ets:match/2`.
    pub fn match_pattern(
        &self,
        caller: Term,
        pattern: Term,
        out: &mut Heap,
    ) -> Result<Vec<Term>, EtsError> {
        let spec = MatchSpec::from_match_pattern(pattern).map_err(|_| EtsError::Badarg)?;
        self.select(caller, &spec, out)
    }

    /// `ets:match_object/2`.
    pub fn match_object(
        &self,
        caller: Term,
        pattern: Term,
        out: &mut Heap,
    ) -> Result<Vec<Term>, EtsError> {
        let spec = MatchSpec::from_object_pattern(pattern).map_err(|_| EtsError::Badarg)?;
        self.select(caller, &spec, out)
    }

    /// `ets:info/1` subset as `(type, size, keypos, named, owner)`.
    pub fn info(&self) -> (TableType, usize, usize, bool, Term) {
        (
            self.opts.ty,
            self.size(),
            self.opts.keypos,
            self.opts.named_table,
            self.owner(),
        )
    }
}

/// One `update_counter` operation: `Incr`, `{Pos, Incr}` or `{Pos, Incr, Threshold, SetValue}`
/// as `(Pos, Incr, Some((Threshold, SetValue)))`.
type CounterOp = (usize, i128, Option<(i128, i128)>);

fn counter_op(o: Term, keypos: usize) -> Result<CounterOp, EtsError> {
    if let Some(i) = heap::int_value(o) {
        return Ok((keypos + 1, i, None));
    }
    match heap::tuple_elems(o) {
        Some([p, i]) => Ok((
            to_pos(*p)?,
            heap::int_value(*i).ok_or(EtsError::Badarg)?,
            None,
        )),
        Some([p, i, t, s]) => Ok((
            to_pos(*p)?,
            heap::int_value(*i).ok_or(EtsError::Badarg)?,
            Some((
                heap::int_value(*t).ok_or(EtsError::Badarg)?,
                heap::int_value(*s).ok_or(EtsError::Badarg)?,
            )),
        )),
        _ => Err(EtsError::Badarg),
    }
}

/// `cur + incr`, then the threshold rule.
fn counter_step(cur: i128, incr: i128, thr: Option<(i128, i128)>) -> Result<i128, EtsError> {
    let mut new = cur.checked_add(incr).ok_or(EtsError::Badarg)?;
    if let Some((t, s)) = thr {
        if (incr >= 0 && new > t) || (incr < 0 && new < t) {
            new = s;
        }
    }
    Ok(new)
}

fn to_pos(t: Term) -> Result<usize, EtsError> {
    heap::int_value(t)
        .and_then(|v| usize::try_from(v).ok())
        .filter(|&p| p >= 1)
        .ok_or(EtsError::Badarg)
}

/// Whether a term is a valid ETS object (a tuple with at least `keypos` elements).
pub fn is_object(t: Term, keypos: usize) -> bool {
    matches!(heap::view(t), View::Tuple(e) if e.len() >= keypos)
}
