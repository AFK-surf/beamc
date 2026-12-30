//! Concurrent ETS tables, `persistent_term`, `atomics` and `counters`
//! (Track 5: opus-nif-dist-ets).
//!
//! * `set` / `bag` / `duplicate_bag`: hash-sharded (`write_concurrency` → 64
//!   shards, else 1), each shard a [`lock::TableLock`] (concurrent readers, distributed
//!   per thread with `read_concurrency`) over an
//!   insertion-ordered open-addressing hash table ([`hashed`]): lookups are one
//!   `hash_exact` + one `=:=` compare; `first`/`next` follow insertion order.
//! * `ordered_set`: one `TableLock<BTreeMap>` in Erlang term order (`==` keys).
//! * Objects are cloned off-heap into [`OwnedTerm`]s on insert and copied
//!   back onto the caller's heap on read, exactly like ERTS.
//! * Multi-object `insert`/`insert_new` lock all touched shards in index order
//!   (atomic + isolated); `update_counter` / `update_element` are atomic per key.
//! * [`ms`] evaluates match specs with a bounded step budget.

pub mod counters;
pub mod hashed;
pub mod lock;
pub mod ms;
pub mod pterm;

use crate::account::Held;
use crate::heap::{self as rt_heap, TermAlloc};
use crate::nif::heap::{self, Heap, OwnedTerm, Term, View};
use crate::term::Eterm;
use core::cmp::Ordering;
use core::marker::PhantomData;
use std::rc::Rc;
use std::borrow::Borrow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::Bound;
use std::sync::atomic::{AtomicU64, AtomicU8, AtomicUsize, Ordering as AO};
use lock::TableLock;
use std::sync::{Arc, Mutex, OnceLock, RwLock};

pub use counters::{Atomics, Counters};
use hashed::{HashShard, Objs};
pub use ms::{BadMatchSpec, MatchOutcome, MatchSpec, MatchSpecMode};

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

/// Single-allocation `ordered_set` entry: owns the copied tuple in `obj` and caches
/// its `keypos` key word pointing directly into `obj`'s stable heap fragment (or immediate).
/// Eliminates the duplicate `Key` `HeapFrag` copy on every `ordered_set` `ets:insert`.
struct OrderedEntry {
    obj: OwnedTerm,
    key: Term,
}
impl OrderedEntry {
    #[inline]
    fn new(obj: Term, keypos: usize) -> Self {
        Self::from_owned(OwnedTerm::new(obj), keypos)
    }
    #[inline]
    fn from_owned(obj: OwnedTerm, keypos: usize) -> Self {
        let key = obj
            .tuple_elem(keypos - 1)
            .expect("ordered_set object validated as tuple with keypos");
        Self { obj, key }
    }
    #[inline]
    fn key(&self) -> Term {
        self.key
    }
    #[inline]
    fn obj(&self) -> &OwnedTerm {
        &self.obj
    }
    #[inline]
    fn into_obj(self) -> OwnedTerm {
        self.obj
    }
}
impl Borrow<KeyRef<Equal>> for OrderedEntry {
    #[inline]
    fn borrow(&self) -> &KeyRef<Equal> {
        KeyRef::new(&self.key)
    }
}
impl PartialEq for OrderedEntry {
    #[inline]
    fn eq(&self, o: &Self) -> bool {
        Equal::cmp(self.key, o.key) == Ordering::Equal
    }
}
impl Eq for OrderedEntry {}
impl PartialOrd for OrderedEntry {
    #[inline]
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for OrderedEntry {
    #[inline]
    fn cmp(&self, o: &Self) -> Ordering {
        Equal::cmp(self.key, o.key)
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

impl Access {
    fn as_u8(self) -> u8 {
        match self {
            Access::Public => 0,
            Access::Protected => 1,
            Access::Private => 2,
        }
    }

    fn from_u8(v: u8) -> Self {
        match v {
            0 => Access::Public,
            1 => Access::Protected,
            _ => Access::Private,
        }
    }
}

/// OTP `write_concurrency` option for `ets:new/2`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum WriteConcurrency {
    #[default]
    Off,
    On,
    Auto,
    FixedLocks(u16),
}

impl WriteConcurrency {
    #[inline]
    pub fn is_enabled(self) -> bool {
        !matches!(self, Self::Off)
    }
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
    pub write_concurrency: WriteConcurrency,
    pub decentralized_counters: bool,
    pub compressed: bool,
    /// `{heir, Pid, Data}`, or `{heir, Pid}`: the heir gets the table without a message.
    pub heir: Option<(Term, Option<Term>)>,
}

impl Default for TableOpts {
    fn default() -> Self {
        TableOpts {
            ty: TableType::Set,
            access: Access::Protected,
            keypos: 1,
            named_table: false,
            read_concurrency: false,
            write_concurrency: WriteConcurrency::Off,
            decentralized_counters: false,
            compressed: false,
            heir: None,
        }
    }
}

impl TableOpts {
    /// Parses the `ets:new/2` option list.
    pub fn parse(opts: Term) -> Result<Self, EtsError> {
        let mut o = TableOpts::default();
        let mut decentralized = None;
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
                    "compressed" => o.compressed = true,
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
                        Some("write_concurrency") => {
                            if let Some(a) = heap::atom_text(*v) {
                                o.write_concurrency = match a {
                                    "true" => WriteConcurrency::On,
                                    "false" => WriteConcurrency::Off,
                                    "auto" => WriteConcurrency::Auto,
                                    _ => return Err(EtsError::Badarg),
                                };
                            } else if let Some([tag, count]) = heap::tuple_elems(*v) {
                                if heap::atom_text(*tag)
                                    != Some("debug_hash_fixed_number_of_locks")
                                {
                                    return Err(EtsError::Badarg);
                                }
                                let n = heap::int_value(*count)
                                    .and_then(|x| u16::try_from(x).ok())
                                    .filter(|&x| (1..=32768).contains(&x))
                                    .ok_or(EtsError::Badarg)?;
                                o.write_concurrency = WriteConcurrency::FixedLocks(n);
                            } else {
                                return Err(EtsError::Badarg);
                            }
                        }
                        Some("decentralized_counters") => decentralized = Some(flag(*v)?),
                        Some("heir") if heap::atom_text(*v) == Some("none") => o.heir = None,
                        Some("heir") if heap::is_pid(*v) => o.heir = Some((*v, None)),
                        _ => return Err(EtsError::Badarg),
                    }
                }
                Some([k, pid, data])
                    if heap::atom_text(*k) == Some("heir") && heap::is_pid(*pid) =>
                {
                    o.heir = Some((*pid, Some(*data)))
                }
                _ => return Err(EtsError::Badarg),
            }
        }
        if o.access == Access::Private {
            // One process alone uses it: ERTS drops both options.
            o.read_concurrency = false;
            o.write_concurrency = WriteConcurrency::Off;
        }
        o.decentralized_counters = o.write_concurrency.is_enabled()
            && decentralized
                .unwrap_or(o.ty == TableType::OrderedSet || o.write_concurrency == WriteConcurrency::Auto);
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
const _: () = assert!(SHARDS_WRITE_CONCURRENT <= 64);

type Shard = TableLock<HashShard>;
type ShardGuard<'a> = lock::WriteGuard<'a, HashShard>;

impl lock::Clear for HashShard {
    fn clear_all(&mut self) {
        self.clear();
    }
}

impl lock::Clear for BTreeSet<OrderedEntry> {
    fn clear_all(&mut self) {
        self.clear();
    }
}

/// Object count. With `write_concurrency` it is decentralized (as ERTS's
/// `decentralized_counters`): each thread adds to its own cache line and readers sum the
/// stripes, so concurrent writers never share a counter line.
struct Size(Box<[SizeStripe]>);

#[repr(align(64))]
struct SizeStripe(core::sync::atomic::AtomicIsize);

const SIZE_STRIPES: usize = 16;

impl Size {
    fn new(decentralized: bool) -> Self {
        let n = if decentralized { SIZE_STRIPES } else { 1 };
        Size((0..n).map(|_| SizeStripe(Default::default())).collect())
    }

    #[inline]
    fn add(&self, n: isize) {
        let i = if self.0.len() == 1 { 0 } else { size_stripe() };
        self.0[i].0.fetch_add(n, AO::Relaxed);
    }

    fn get(&self) -> usize {
        let sum: isize = self.0.iter().map(|s| s.0.load(AO::Relaxed)).sum();
        sum.max(0) as usize
    }
}

fn size_stripe() -> usize {
    thread_local! {
        static S: usize = {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            NEXT.fetch_add(1, AO::Relaxed) % SIZE_STRIPES
        };
    }
    S.try_with(|s| *s).unwrap_or(0)
}

enum Store {
    Hashed {
        shards: Box<[Shard]>,
        bag: bool,
        dup: bool,
    },
    Ordered(TableLock<BTreeSet<OrderedEntry>>),
}

/// An ETS table.
pub struct Table {
    pub tid: u64,
    /// Table name atom (for both named and unnamed tables; updated by `ets:rename/2`).
    name: AtomicU64,
    pub opts: TableOpts,
    /// Mutable access mode (`ets:setopts/2` `{protection, ...}`).
    access: AtomicU8,
    owner: AtomicU64,
    heir: Mutex<Option<(OwnedTerm, Option<OwnedTerm>)>>,
    store: Store,
    size: Size,
    deleted: std::sync::atomic::AtomicBool,
    force_split_stimulated: std::sync::atomic::AtomicBool,
    /// What the table takes without objects.
    _held: Held,
}

/// Bytes a table takes in the [`Registry`], about.
const REGISTERED_BYTES: usize = 256;

/// The tables of a scope.
pub(crate) type Tables = RwLock<Registry>;

#[derive(Default)]
pub(crate) struct Registry {
    by_tid: crate::pad::FastIdMap<u64, Arc<Table>>,
    by_name: HashMap<u32, Arc<Table>>,
    by_owner: HashMap<Term, BTreeSet<u64>>,
}

impl Registry {
    pub(crate) fn len(&self) -> usize {
        self.by_tid.len()
    }

    /// Bytes the tables hold besides their objects' terms.
    pub(crate) fn footprint(&self) -> usize {
        self.by_tid.values().map(|table| table.footprint()).sum()
    }

    fn remove_owner(&mut self, owner: Term, tid: u64) {
        if let Some(tables) = self.by_owner.get_mut(&owner) {
            tables.remove(&tid);
            if tables.is_empty() {
                self.by_owner.remove(&owner);
            }
        }
    }

    fn transfer(&mut self, table: &Table, owner: Term) {
        self.remove_owner(table.owner(), table.tid);
        self.by_owner.entry(owner).or_default().insert(table.tid);
        table.owner.store(owner, AO::Release);
    }

    fn remove_table(&mut self, tab: &Table) -> bool {
        if tab.deleted.swap(true, AO::AcqRel) {
            return false;
        }
        self.remove_owner(tab.owner(), tab.tid);
        self.by_tid.remove(&tab.tid);
        if tab.opts.named_table {
            self.by_name.remove(&heap::atom_id(tab.name()));
        }
        true
    }
}

pub(crate) static SUPER_USER_COUNT: AtomicUsize = AtomicUsize::new(0);

fn super_users() -> &'static RwLock<HashSet<Term>> {
    static S: OnceLock<RwLock<HashSet<Term>>> = OnceLock::new();
    S.get_or_init(|| RwLock::new(HashSet::new()))
}

/// `erts_internal:ets_super_user/1`: marks/unmarks `pid` as bypassing table access checks.
pub fn set_super_user(pid: Term, enabled: bool) {
    let mut s = super_users().write().unwrap_or_else(|e| e.into_inner());
    if enabled {
        s.insert(pid);
    } else {
        s.remove(&pid);
    }
    SUPER_USER_COUNT.store(s.len(), AO::Release);
}

#[inline]
fn is_super_user(pid: Term) -> bool {
    if SUPER_USER_COUNT.load(AO::Acquire) == 0 {
        return false;
    }
    super_users()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .contains(&pid)
}

/// `ets:new/2`. `owner` is the creating process.
pub fn new_table(name: Term, opts: TableOpts, owner: Term) -> Result<Arc<Table>, EtsError> {
    if !heap::is_atom(name) {
        return Err(EtsError::Badarg);
    }
    let decentralized = opts.write_concurrency.is_enabled();
    let shards = if opts.ty != TableType::OrderedSet && decentralized { SHARDS_WRITE_CONCURRENT } else { 1 };
    let held = Held::new(
        size_of::<Table>()
            + REGISTERED_BYTES
            + if decentralized { SIZE_STRIPES } else { 1 } * size_of::<SizeStripe>()
            + shards * (size_of::<Shard>() + lock::reader_bytes(opts.read_concurrency)),
    );
    let store = match opts.ty {
        TableType::OrderedSet => Store::Ordered(TableLock::new(BTreeSet::new(), opts.read_concurrency)),
        t => {
            Store::Hashed {
                shards: (0..shards)
                    .map(|_| TableLock::new(HashShard::new(opts.keypos), opts.read_concurrency))
                    .collect(),
                bag: t != TableType::Set,
                dup: t == TableType::DuplicateBag,
            }
        }
    };
    let heir = opts
        .heir
        .map(|(p, d)| (OwnedTerm::new(p), d.map(OwnedTerm::new)));
    let access = AtomicU8::new(opts.access.as_u8());
    let size = Size::new(decentralized);
    let tab = Arc::new(Table {
        tid: crate::scheduler::new_ref_id(),
        name: AtomicU64::new(name),
        opts,
        access,
        owner: AtomicU64::new(owner),
        heir: Mutex::new(heir),
        store,
        size,
        deleted: std::sync::atomic::AtomicBool::new(false),
        force_split_stimulated: std::sync::atomic::AtomicBool::new(false),
        _held: held,
    });
    let scope = crate::scope::current();
    let mut r = scope.tables.write().unwrap_or_else(|e| e.into_inner());
    if tab.opts.named_table {
        let id = heap::atom_id(name);
        if r.by_name.contains_key(&id) {
            return Err(EtsError::NameTaken);
        }
        r.by_name.insert(id, Arc::clone(&tab));
    }
    r.by_tid.insert(tab.tid, Arc::clone(&tab));
    r.by_owner.entry(owner).or_default().insert(tab.tid);
    Ok(tab)
}

const WHEREIS_CACHE: usize = 8;

thread_local! {
    /// Per-thread cache of recent `whereis` results (Track 9C): every ETS BIF resolves its
    /// table first, and the global registry's `RwLock` read count is one cache line all
    /// schedulers bounce. A `tid` is never reused and a name only moves to another table
    /// after the first one is deleted or renamed, so a cached table that is not deleted
    /// (and still carries the looked-up name for named lookups) is still valid.
    ///
    /// The cache holds the tables strongly so a hit hands out a [`TableRef`] without
    /// touching the table's shared reference count. A deleted table's objects are freed by
    /// [`drop_table`] itself, so a cached entry only keeps the empty table alive until the
    /// next miss on this thread prunes it.
    static RECENT_TABLES: core::cell::RefCell<Vec<(TableKey, TableRef)>> =
        const { core::cell::RefCell::new(Vec::new()) };
}

/// The tables a thread used last in the scope it is in.
pub(crate) type RecentTables = Vec<(TableKey, TableRef)>;

/// Replaces this thread's cache: it enters another scope, or comes back from one.
pub(crate) fn swap_recent_tables(tables: RecentTables) -> RecentTables {
    RECENT_TABLES.with(|c| c.replace(tables))
}

/// A thread-local reference that can outlive a cache eviction.
#[derive(Clone)]
#[allow(clippy::redundant_allocation, reason = "Cache hits clone only the thread-local Rc")]
pub(crate) struct TableRef(Rc<Arc<Table>>);

impl TableRef {
    /// An owned reference for callers that keep the table past the BIF.
    pub(crate) fn to_arc(&self) -> Arc<Table> {
        Arc::clone(&self.0)
    }
}

impl core::ops::Deref for TableRef {
    type Target = Table;

    fn deref(&self) -> &Table {
        &self.0
    }
}

/// What a table is looked up by.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum TableKey {
    Name(Term),
    /// The unique id of the reference that identifies it.
    Id(u64),
}

/// Resolves a table by its name (an atom) or its identifier (a reference, see [`tab_id_term`]).
pub fn whereis(tab: Term) -> Option<Arc<Table>> {
    whereis_ref(tab).map(|t| t.to_arc())
}

/// [`whereis`] for the duration of a BIF, without shared reference-count traffic on a cache hit.
pub(crate) fn whereis_ref(tab: Term) -> Option<TableRef> {
    let key = if heap::is_atom(tab) {
        TableKey::Name(tab)
    } else {
        TableKey::Id(Eterm(tab).local_ref_id()?)
    };
    let valid = |t: &Table| !t.deleted.load(AO::Acquire) && (key == TableKey::Id(t.tid) || t.name() == tab);
    let hit = RECENT_TABLES
        .try_with(|c| {
            c.borrow()
                .iter()
                .find(|(k, a)| *k == key && valid(a))
                .map(|(_, a)| a.clone())
        })
        .ok()
        .flatten();
    if hit.is_some() {
        return hit;
    }
    let found = {
        let scope = crate::scope::current();
        let r = scope.tables.read().unwrap_or_else(|e| e.into_inner());
        match key {
            TableKey::Name(name) => r.by_name.get(&heap::atom_id(name)).cloned(),
            TableKey::Id(id) => r.by_tid.get(&id).cloned(),
        }
    }?;
    let found = TableRef(Rc::new(found));
    let _ = RECENT_TABLES.try_with(|c| {
        let mut c = c.borrow_mut();
        c.retain(|(k, a)| *k != key && !a.deleted.load(AO::Acquire));
        if c.len() >= WHEREIS_CACHE {
            c.remove(0);
        }
        c.push((key, found.clone()));
    });
    Some(found)
}

/// Every live table (`ets:all/0`), in creation order.
pub fn all_tables() -> Vec<Arc<Table>> {
    let scope = crate::scope::current();
    let r = scope.tables.read().unwrap_or_else(|e| e.into_inner());
    let mut v: Vec<Arc<Table>> = r.by_tid.values().cloned().collect();
    crate::scope::pass_wide(v.len());
    v.sort_by_key(|t| t.tid);
    v
}

/// The table identifier: the name of a named table, else a reference.
pub fn tab_id_term(t: &Table, a: &mut (impl TermAlloc + ?Sized)) -> Eterm {
    if t.opts.named_table {
        Eterm(t.name())
    } else {
        tid_term(t, a)
    }
}

/// The reference of a table, named or not.
pub fn tid_term(t: &Table, a: &mut (impl TermAlloc + ?Sized)) -> Eterm {
    crate::heap::make_ref(a, t.tid, 0)
}

/// Object storage detached atomically from its table. It can be destroyed in
/// slices without holding the locks or keeping the deleted table visible.
pub(crate) struct TableDrain(DetachedStore);

enum DetachedStore {
    Hashed(Vec<HashShard>),
    Ordered(BTreeSet<OrderedEntry>),
}

impl TableDrain {
    pub(crate) fn step(&mut self, budget: &mut usize) -> bool {
        match &mut self.0 {
            DetachedStore::Hashed(shards) => {
                while let Some(shard) = shards.last_mut() {
                    if !shard.drain_detached(budget) {
                        return false;
                    }
                    shards.pop();
                }
                true
            }
            DetachedStore::Ordered(entries) => {
                while *budget != 0 && entries.pop_first().is_some() {
                    *budget -= 1;
                }
                entries.is_empty()
            }
        }
    }
}

/// `ets:delete/1`.
pub fn delete_table(tab: &Table, caller: Term) -> Result<(), EtsError> {
    begin_delete_table(tab, caller).map(drop)
}

pub(crate) fn begin_delete_table(
    tab: &Table,
    caller: Term,
) -> Result<Option<TableDrain>, EtsError> {
    let scope = crate::scope::current();
    let mut r = scope.tables.write().unwrap_or_else(|e| e.into_inner());
    if !heap::eq_exact(tab.owner(), caller)
        && tab.access() != Access::Public
        && !is_super_user(caller)
    {
        return Err(EtsError::Access);
    }
    let removed = r.remove_table(tab);
    drop(r);
    Ok(removed.then(|| detach_deleted(tab)))
}

fn detach_deleted(tab: &Table) -> TableDrain {
    tab.heir.lock().unwrap_or_else(|e| e.into_inner()).take();
    TableDrain(match &tab.store {
        Store::Hashed { shards, .. } => DetachedStore::Hashed(
            shards
                .iter()
                .map(|shard| shard.close_take(HashShard::new(tab.opts.keypos)))
                .collect(),
        ),
        Store::Ordered(set) => DetachedStore::Ordered(set.close_take(BTreeSet::new())),
    })
}

pub(crate) enum ExitTable {
    Delete(TableDrain),
    /// To the heir, with the `ETS-TRANSFER` message if it is to get one.
    Transfer(Term, Option<OwnedTerm>),
}

/// Releases one owned table. Registry changes and ownership transfer are
/// serialized, and the caller completes each deletion before sending DOWN.
pub(crate) fn exit_table(pid: Term) -> Option<ExitTable> {
    exit_table_with_heir(pid, |heir| crate::scheduler::is_alive(Eterm(heir)))
}

fn exit_table_with_heir(pid: Term, can_inherit: impl FnOnce(Term) -> bool) -> Option<ExitTable> {
    let scope = crate::scope::current();
    let mut r = scope.tables.write().unwrap_or_else(|e| e.into_inner());
    let tid = *r.by_owner.get(&pid)?.first()?;
    let tab = Arc::clone(&r.by_tid[&tid]);
    let heir = tab.heir.lock().unwrap_or_else(|e| e.into_inner()).take();
    if let Some((heir, data)) = heir {
        let to = heir.term();
        if !heap::eq_exact(to, pid) && can_inherit(to) {
            r.transfer(&tab, to);
            drop(r);
            let note = data.map(|data| {
                let id = tab_id_term(&tab, &mut Heap::new()).0;
                OwnedTerm::from_tuple_elems(&[heap::mk_atom("ETS-TRANSFER"), id, pid, data.term()])
            });
            return Some(ExitTable::Transfer(to, note));
        }
    }
    r.remove_table(&tab);
    drop(r);
    Some(ExitTable::Delete(detach_deleted(&tab)))
}

pub(crate) fn forget_super_user(pid: Term) {
    if SUPER_USER_COUNT.load(AO::Acquire) != 0 {
        set_super_user(pid, false);
    }
}

// Synchronous Rust entry point for callers outside the scheduler.
pub fn on_process_exit(pid: Term) -> Vec<(Term, OwnedTerm)> {
    forget_super_user(pid);
    let mut notes = Vec::new();
    while let Some(table) = exit_table_with_heir(pid, |_| true) {
        if let ExitTable::Transfer(heir, Some(note)) = table {
            notes.push((heir, note));
        }
    }
    notes
}

/// The hash of a `set`/`bag` key: picks its shard (low bits) and its bucket in the shard.
#[inline]
pub(crate) fn key_hash(key: Term) -> u64 {
    heap::hash_exact(key, 0x5EED)
}

#[inline]
fn shard_of(hash: u64, n: usize) -> usize {
    (hash as usize) & (n - 1)
}

#[inline]
fn copy_objects(objs: &[OwnedTerm], out: &mut impl TermAlloc) -> Eterm {
    rt_heap::copy_term_list(objs.iter().map(|obj| Eterm(obj.term())), out)
}

impl Table {
    pub fn name(&self) -> Term {
        self.name.load(AO::Acquire)
    }

    pub fn access(&self) -> Access {
        Access::from_u8(self.access.load(AO::Acquire))
    }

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
        let scope = crate::scope::current();
        let mut r = scope.tables.write().unwrap_or_else(|e| e.into_inner());
        if self.deleted.load(AO::Acquire) {
            return Err(EtsError::NoTable);
        }
        if !heap::eq_exact(self.owner(), caller) || !crate::scheduler::is_alive(Eterm(new_owner)) {
            return Err(EtsError::Access);
        }
        r.transfer(self, new_owner);
        Ok(())
    }

    /// `ets:rename/2`: renames a named or unnamed table (owner-only).
    pub fn rename(self: &Arc<Self>, caller: Term, new_name: Term) -> Result<(), EtsError> {
        if !heap::is_atom(new_name) {
            return Err(EtsError::Badarg);
        }
        if self.deleted.load(AO::Acquire) {
            return Err(EtsError::NoTable);
        }
        if !heap::eq_exact(self.owner(), caller) && !is_super_user(caller) {
            return Err(EtsError::Access);
        }
        let scope = crate::scope::current();
        let mut r = scope.tables.write().unwrap_or_else(|e| e.into_inner());
        if self.deleted.load(AO::Acquire) {
            return Err(EtsError::NoTable);
        }
        if self.opts.named_table {
            let new_id = heap::atom_id(new_name);
            if r.by_name.contains_key(&new_id) {
                return Err(EtsError::NameTaken);
            }
            let old_id = heap::atom_id(self.name());
            r.by_name.remove(&old_id);
            r.by_name.insert(new_id, Arc::clone(self));
        }
        self.name.store(new_name, AO::Release);
        Ok(())
    }

    /// `ets:setopts/2`: accepts a single option tuple or a list of option tuples (owner-only).
    pub fn setopts(&self, caller: Term, opts: Term) -> Result<(), EtsError> {
        if self.deleted.load(AO::Acquire) {
            return Err(EtsError::NoTable);
        }
        if !heap::eq_exact(self.owner(), caller) && !is_super_user(caller) {
            return Err(EtsError::Access);
        }
        let list = if heap::tuple_elems(opts).is_some() {
            vec![opts]
        } else {
            heap::list_to_vec(opts).ok_or(EtsError::Badarg)?
        };
        let mut new_heir: Option<Option<(OwnedTerm, Option<OwnedTerm>)>> = None;
        let mut new_access: Option<Access> = None;
        for opt in list {
            match heap::tuple_elems(opt) {
                // Each option at most once.
                Some([k, ..])
                    if new_heir.is_some() && heap::atom_text(*k) == Some("heir")
                        || new_access.is_some() && heap::atom_text(*k) == Some("protection") =>
                {
                    return Err(EtsError::Badarg);
                }
                Some([k, v]) if heap::atom_text(*k) == Some("heir") => {
                    new_heir = Some(if heap::atom_text(*v) == Some("none") {
                        None
                    } else if heap::is_pid(*v) {
                        Some((OwnedTerm::new(*v), None))
                    } else {
                        return Err(EtsError::Badarg);
                    });
                }
                Some([k, pid, data])
                    if heap::atom_text(*k) == Some("heir") && heap::is_pid(*pid) =>
                {
                    new_heir = Some(Some((OwnedTerm::new(*pid), Some(OwnedTerm::new(*data)))));
                }
                Some([k, v]) if heap::atom_text(*k) == Some("protection") => {
                    new_access = Some(match heap::atom_text(*v) {
                        Some("public") => Access::Public,
                        Some("protected") => Access::Protected,
                        Some("private") => Access::Private,
                        _ => return Err(EtsError::Badarg),
                    });
                }
                _ => return Err(EtsError::Badarg),
            }
        }
        if let Some(h) = new_heir {
            let mut heir = self.heir.lock().unwrap_or_else(|e| e.into_inner());
            if self.deleted.load(AO::Acquire) {
                return Err(EtsError::NoTable);
            }
            *heir = h;
        }
        if let Some(a) = new_access {
            self.access.store(a.as_u8(), AO::Release);
        }
        Ok(())
    }

    fn check(&self, caller: Term, write: bool) -> Result<(), EtsError> {
        if self.deleted.load(AO::Acquire) {
            return Err(EtsError::NoTable);
        }
        if is_super_user(caller) {
            return Ok(());
        }
        let is_owner = heap::eq_exact(self.owner(), caller);
        match self.access() {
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
        // A write racing the deletion may still count an object its closed lock drops.
        if self.deleted.load(AO::Acquire) {
            return 0;
        }
        self.size.get()
    }

    /// Bytes for the objects besides their terms, which are counted as heap blocks, and what the
    /// table and its shards are charged themselves ([`Held`]).
    fn footprint(&self) -> usize {
        // A node of a `BTreeSet` is at least half full, but for the root.
        const PER_ORDERED: usize = 3 * size_of::<OrderedEntry>();
        self.size.get()
            * match &self.store {
                Store::Hashed { bag: false, .. } => 0,
                Store::Hashed { .. } => hashed::Objs::PER_OBJECT,
                Store::Ordered(_) => PER_ORDERED,
            }
    }

    /// Approximate memory in words (`ets:info(T, memory)`).
    pub fn memory_words(&self) -> usize {
        let mut w = 0;
        crate::scope::pass_wide(self.size());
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
                .iter()
                .for_each(|e| f(e.obj())),
        }
    }

    // ----- writes -----------------------------------------------------------

    fn lock_shards<'a>(shards: &'a [Shard], hashes: &[u64]) -> Vec<(usize, ShardGuard<'a>)> {
        let n = shards.len();
        debug_assert!(n <= 64);
        let all = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
        let mut mask = 0u64;
        for &h in hashes {
            mask |= 1u64 << shard_of(h, n);
            if mask == all {
                break;
            }
        }
        let mut guards = Vec::with_capacity(mask.count_ones() as usize);
        while mask != 0 {
            let i = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            guards.push((i, shards[i].write().unwrap_or_else(|e| e.into_inner())));
        }
        guards
    }

    fn insert_impl(&self, caller: Term, objs: &[Term], only_new: bool) -> Result<bool, EtsError> {
        self.check(caller, true)?;
        if objs.is_empty() {
            return Ok(true);
        }
        let single;
        let batch;
        let keys = if let [obj] = objs {
            single = self.key_of(*obj)?;
            core::slice::from_ref(&single)
        } else {
            batch = objs
                .iter()
                .map(|&o| self.key_of(o))
                .collect::<Result<Vec<_>, _>>()?;
            &batch
        };
        match &self.store {
            Store::Hashed { shards, bag, dup } if objs.len() == 1 => {
                // One object (the common `ets:insert(T, {K, V})`): one shard, no lock list.
                let (o, k) = (objs[0], keys[0]);
                let h = key_hash(k);
                let mut shard = shards[shard_of(h, shards.len())]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                if only_new && shard.contains(h, k) {
                    return Ok(false);
                }
                if shard.put(h, k, o, *bag, *dup) {
                    self.size.add(1);
                }
            }
            Store::Hashed { shards, bag, dup } => {
                // Compute hashes before acquiring any write lock.
                let hashes: Vec<u64> = keys.iter().map(|&k| key_hash(k)).collect();
                let mut guards = Self::lock_shards(shards, &hashes);
                let n = shards.len();
                let mut shard_slot = [0usize; SHARDS_WRITE_CONCURRENT];
                for (gi, (shard_idx, _)) in guards.iter().enumerate() {
                    shard_slot[*shard_idx] = gi;
                }
                if only_new {
                    for (&k, &h) in keys.iter().zip(&hashes) {
                        let gi = shard_slot[shard_of(h, n)];
                        if guards[gi].1.contains(h, k) {
                            return Ok(false);
                        }
                    }
                }
                for ((&o, &k), &h) in objs.iter().zip(keys.iter()).zip(&hashes) {
                    let gi = shard_slot[shard_of(h, n)];
                    if guards[gi].1.put(h, k, o, *bag, *dup) {
                        self.size.add(1);
                    }
                }
            }
            Store::Ordered(m) => {
                let keypos = self.opts.keypos;
                if !only_new && objs.len() == 1 {
                    // Build owned entry outside the write lock to avoid blocking
                    // concurrent readers/takers during term sizing and deep copy.
                    let entry = OrderedEntry::new(objs[0], keypos);
                    let mut set = m.write().unwrap_or_else(|e| e.into_inner());
                    // `replace` swaps both the stored key (e.g. `{3.0, _}` replacing `{3, _}`)
                    // and the object in a single B-tree traversal.
                    if set.replace(entry).is_none() {
                        self.size.add(1);
                    }
                } else {
                    let mut set = m.write().unwrap_or_else(|e| e.into_inner());
                    if only_new {
                        for &k in keys {
                            if set.contains(KeyRef::<Equal>::new(&k)) {
                                return Ok(false);
                            }
                        }
                    }
                    for &o in objs {
                        if set.replace(OrderedEntry::new(o, keypos)).is_none() {
                            self.size.add(1);
                        }
                    }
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
        self.remove_objects(caller, key).map(|_| ())
    }

    /// `ets:take/2`.
    pub fn take(&self, caller: Term, key: Term, out: &mut Heap) -> Result<Vec<Term>, EtsError> {
        Ok(self
            .remove_objects(caller, key)?
            .map(|v| {
                v.as_slice()
                    .iter()
                    .map(|o| heap::copy_term(o.term(), out))
                    .collect()
            })
            .unwrap_or_default())
    }

    /// Remove the objects and build the result list in the caller's allocator.
    #[cfg(test)]
    pub(crate) fn take_list(
        &self,
        caller: Term,
        key: Term,
        out: &mut impl TermAlloc,
    ) -> Result<Eterm, EtsError> {
        let removed = self.remove_objects(caller, key)?;
        Ok(removed
            .as_ref()
            .map_or(Eterm::NIL, |v| {
                crate::scope::pass_wide(v.as_slice().len());
                copy_objects(v.as_slice(), out)
            }))
    }

    /// Remove the objects and attach their exclusively-owned `HeapFrag`s directly to `p`
    /// with zero deep copy (allocating only one cons cell per object on `p`).
    pub(crate) fn take_list_into_process(
        &self,
        caller: Term,
        key: Term,
        p: &mut crate::process::Process,
    ) -> Result<Eterm, EtsError> {
        let Some(removed) = self.remove_objects(caller, key)? else {
            return Ok(Eterm::NIL);
        };
        let mut attach_one = |owned: OwnedTerm, tail: Eterm| -> Eterm {
            match owned.into_frag() {
                Ok((frag, term)) => {
                    let list = rt_heap::make_cons(p, Eterm(term), tail);
                    p.attach_frag(frag);
                    list
                }
                Err((_heap, term)) => {
                    let copied = rt_heap::copy_term(Eterm(term), p);
                    rt_heap::make_cons(p, copied, tail)
                }
            }
        };
        match removed {
            Objs::One(owned) => Ok(attach_one(owned, Eterm::NIL)),
            Objs::Many(vec) => {
                crate::scope::pass_wide(vec.len());
                let mut list = Eterm::NIL;
                for owned in vec.into_iter().rev() {
                    list = attach_one(owned, list);
                }
                Ok(list)
            }
        }
    }

    fn remove_objects(&self, caller: Term, key: Term) -> Result<Option<Objs>, EtsError> {
        self.check(caller, true)?;
        let removed = match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                shards[shard_of(h, shards.len())]
                    .write()
                    .unwrap_or_else(|e| e.into_inner())
                    .remove(h, key)
            }
            Store::Ordered(m) => m
                .write()
                .unwrap_or_else(|e| e.into_inner())
                .take(KeyRef::<Equal>::new(&key))
                .map(|e| Objs::One(e.into_obj())),
        };
        if let Some(objects) = &removed {
            self.size.add(-(objects.len() as isize));
        }
        Ok(removed)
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
                self.size.add(-(removed as isize));
            }
            Store::Ordered(m) => {
                let mut m = m.write().unwrap_or_else(|e| e.into_inner());
                if m.get(KeyRef::<Equal>::new(&key))
                    .is_some_and(|e| heap::eq_exact(e.obj().term(), obj))
                {
                    m.remove(KeyRef::<Equal>::new(&key));
                    self.size.add(-1);
                }
            }
        }
        Ok(())
    }

    /// `ets:delete_all_objects/1`.
    pub fn delete_all_objects(&self, caller: Term) -> Result<(), EtsError> {
        self.delete_all_objects_count(caller).map(|_| ())
    }

    /// `ets:internal_delete_all/2`: removes all objects and returns the deleted count.
    pub fn delete_all_objects_count(&self, caller: Term) -> Result<usize, EtsError> {
        let (count, drain) = self.detach_all_objects(caller)?;
        drop(drain);
        Ok(count)
    }

    pub(crate) fn detach_all_objects(&self, caller: Term) -> Result<(usize, TableDrain), EtsError> {
        self.check(caller, true)?;
        let (count, store) = match &self.store {
            Store::Hashed { shards, .. } => {
                // Lock order is the same as multi-object insert. No writer can change
                // the size stripes while we detach all shards and reset the count.
                let mut guards: Vec<_> = shards
                    .iter()
                    .map(|shard| shard.write().unwrap_or_else(|e| e.into_inner()))
                    .collect();
                let count = self.size();
                let detached = guards
                    .iter_mut()
                    .map(|guard| core::mem::replace(&mut **guard, HashShard::new(self.opts.keypos)))
                    .collect();
                self.size.add(-(count as isize));
                (count, DetachedStore::Hashed(detached))
            }
            Store::Ordered(set) => {
                let mut set = set.write().unwrap_or_else(|e| e.into_inner());
                let count = set.len();
                self.size.add(-(count as isize));
                (count, DetachedStore::Ordered(core::mem::take(&mut *set)))
            }
        };
        Ok((count, TableDrain(store)))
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
        // Judged whether or not the key is there.
        if default.is_some_and(|d| !is_object(d, self.opts.keypos)) {
            return Err(EtsError::Badarg);
        }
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
                let updated = m.get_mut(h, key).map(|mut v| -> Result<(), EtsError> {
                    let new = f(v.as_slice()[0].term(), &mut scratch)?;
                    *v = Objs::One(OwnedTerm::new(new));
                    Ok(())
                });
                match updated {
                    Some(r) => r?,
                    None => {
                        let Some(d) = default_obj(&mut scratch)? else {
                            return Ok(false);
                        };
                        let new = f(d, &mut scratch)?;
                        m.insert_new(h, key, Objs::One(OwnedTerm::new(new)));
                        self.size.add(1);
                    }
                }
            }
            Store::Ordered(m) => {
                let keypos = self.opts.keypos;
                let mut m = m.write().unwrap_or_else(|e| e.into_inner());
                match m.get(KeyRef::<Equal>::new(&key)) {
                    Some(e) => {
                        let new = f(e.obj().term(), &mut scratch)?;
                        m.replace(OrderedEntry::new(new, keypos));
                    }
                    None => {
                        let Some(d) = default_obj(&mut scratch)? else {
                            return Ok(false);
                        };
                        let new = f(d, &mut scratch)?;
                        m.replace(OrderedEntry::new(new, keypos));
                        self.size.add(1);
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
        let (ops, is_list) = match heap::list_to_vec(op) {
            Some(ops) => (ops, true),
            None => {
                let valid = default.is_none_or(|d| is_object(d, keypos));
                if valid {
                    if let Some(v) = self.update_counter_in_place(caller, key, op, default)? {
                        return Ok(heap::small(v));
                    }
                }
                (vec![op], false)
            }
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
    /// on hit the counter word is rewritten in place under the shard's write lock (no copy,
    /// no allocation); on miss with a default (hashed `set`), the initialized object is built
    /// directly in a single `OwnedTerm` and inserted under the same lock/probe. `Ok(None)`
    /// hands bignum, bag, or ordered-set miss cases to the general path, with the table unchanged.
    fn update_counter_in_place(
        &self,
        caller: Term,
        key: Term,
        op: Term,
        default: Option<Term>,
    ) -> Result<Option<i64>, EtsError> {
        self.check(caller, true)?;
        let keypos = self.opts.keypos;
        let (pos, incr, thr) = counter_op(op, keypos)?;
        // `root`: the object's root tuple, owned by the table behind the write lock held
        // while `bump_live` runs.
        let bump_live = |root: Term| -> Result<Option<i64>, EtsError> {
            if pos == keypos {
                return Err(EtsError::Badarg);
            }
            let cur = heap::tuple_elems(root)
                .and_then(|e| e.get(pos - 1).copied())
                .ok_or(EtsError::Badarg)?;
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
            // SAFETY: `root` is a tuple of an object stored in this table, which the held
            // write lock gives us exclusively; `pos - 1` is within its arity (read above).
            unsafe { heap::set_tuple_elem_immediate(root, pos - 1, heap::small(v)) };
            Ok(Some(v))
        };
        match &self.store {
            Store::Hashed { bag: true, .. } => Ok(None),
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let mut m = shards[shard_of(h, shards.len())]
                    .write()
                    .unwrap_or_else(|e| e.into_inner());
                let make_default = || -> Result<Option<(OwnedTerm, i64)>, EtsError> {
                    let Some(def) = default else {
                        return Err(EtsError::Badarg);
                    };
                    if pos == keypos {
                        return Err(EtsError::Badarg);
                    }
                    let def_elems = heap::tuple_elems(def).ok_or(EtsError::Badarg)?;
                    let cur = def_elems.get(pos - 1).copied().ok_or(EtsError::Badarg)?;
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
                    let owned = if def_elems.len() <= 8 {
                        let mut buf = [0u64; 8];
                        let elems = &mut buf[..def_elems.len()];
                        elems.copy_from_slice(def_elems);
                        elems[keypos - 1] = key;
                        elems[pos - 1] = heap::small(v);
                        OwnedTerm::from_tuple_elems(elems)
                    } else {
                        let mut elems = def_elems.to_vec();
                        elems[keypos - 1] = key;
                        elems[pos - 1] = heap::small(v);
                        OwnedTerm::from_tuple_elems(&elems)
                    };
                    Ok(Some((owned, v)))
                };
                match m.update_or_insert_one(h, key, bump_live, make_default)? {
                    Some((v, inserted)) => {
                        if inserted {
                            self.size.add(1);
                        }
                        Ok(Some(v))
                    }
                    None => Ok(None),
                }
            }
            Store::Ordered(m) => {
                let m = m.write().unwrap_or_else(|e| e.into_inner());
                match m.get(KeyRef::<Equal>::new(&key)).map(|e| e.obj().term()) {
                    Some(root) => bump_live(root),
                    None if default.is_some() => Ok(None),
                    None => Err(EtsError::Badarg),
                }
            }
        }
    }

    /// `ets:update_element/3,4`; `updates` is `None` when the argument was no list of
    /// `{Pos, Value}`, which matters only once there is an object to update.
    pub fn update_element(
        &self,
        caller: Term,
        key: Term,
        updates: Option<&[(usize, Term)]>,
        default: Option<Term>,
    ) -> Result<bool, EtsError> {
        let keypos = self.opts.keypos;
        let mut f = |old: Term, scratch: &mut Heap| -> Result<Term, EtsError> {
            let mut e = heap::tuple_elems(old).ok_or(EtsError::Badarg)?.to_vec();
            for &(pos, v) in updates.ok_or(EtsError::Badarg)? {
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

    /// Use the borrowed objects, all of them ([`crate::scope::pass_wide`]), while their owning shard or tree is read-locked.
    #[inline]
    fn with_objects<R>(
        &self,
        caller: Term,
        key: Term,
        read: impl FnOnce(&[OwnedTerm]) -> R,
    ) -> Result<R, EtsError> {
        self.check(caller, false)?;
        match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let shard = shards[shard_of(h, shards.len())]
                    .read()
                    .unwrap_or_else(|e| e.into_inner());
                let objs = shard.get(h, key).map_or(&[][..], Objs::as_slice);
                crate::scope::pass_wide(objs.len());
                Ok(read(objs))
            }
            Store::Ordered(m) => {
                let tree = m.read().unwrap_or_else(|e| e.into_inner());
                Ok(read(
                    tree.get(KeyRef::<Equal>::new(&key))
                        .map_or(&[], |e| core::slice::from_ref(e.obj())),
                ))
            }
        }
    }

    /// `ets:lookup/2`, objects copied into `out`.
    pub fn lookup(&self, caller: Term, key: Term, out: &mut Heap) -> Result<Vec<Term>, EtsError> {
        self.with_objects(caller, key, |objs| {
            objs.iter()
                .map(|o| heap::copy_term(o.term(), out))
                .collect()
        })
    }

    pub(crate) fn lookup_list(
        &self,
        caller: Term,
        key: Term,
        out: &mut impl TermAlloc,
    ) -> Result<Eterm, EtsError> {
        self.with_objects(caller, key, |objs| copy_objects(objs, out))
    }

    /// `ets:lookup_element/3` (`Err(Badarg)` when missing, like ERTS).
    pub fn lookup_element(
        &self,
        caller: Term,
        key: Term,
        pos: usize,
        out: &mut Heap,
    ) -> Result<Term, EtsError> {
        self.lookup_element_or(caller, key, pos, None, out)
            .map(|term| term.0)
    }

    pub(crate) fn lookup_element_or(
        &self,
        caller: Term,
        key: Term,
        pos: usize,
        default: Option<Eterm>,
        out: &mut impl TermAlloc,
    ) -> Result<Eterm, EtsError> {
        let index = pos.checked_sub(1).ok_or(EtsError::Badarg)?;
        self.with_objects(caller, key, |objs| {
            let Some(first) = objs.first() else {
                return default.ok_or(EtsError::Badarg);
            };
            let field = |o: &OwnedTerm| o.tuple_elem(index).map(Eterm).ok_or(EtsError::Badarg);
            if matches!(self.opts.ty, TableType::Set | TableType::OrderedSet) {
                return Ok(rt_heap::copy_term(field(first)?, out));
            }
            let mut list = Eterm::NIL;
            for o in objs.iter().rev() {
                let value = rt_heap::copy_term(field(o)?, out);
                list = rt_heap::make_cons(out, value, list);
            }
            Ok(list)
        })?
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
                .contains(KeyRef::<Equal>::new(&key)),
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
                .first()
                .map(|e| heap::copy_term(e.key(), out)),
        })
    }

    /// `ets:last/1` (ordered_set; other types behave like `first/1`).
    pub fn last(&self, caller: Term, out: &mut Heap) -> Result<Option<Term>, EtsError> {
        match &self.store {
            Store::Ordered(m) => {
                self.check(caller, false)?;
                Ok(m.read()
                    .unwrap_or_else(|e| e.into_inner())
                    .last()
                    .map(|e| heap::copy_term(e.key(), out)))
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
                    .ok_or(EtsError::Badarg)?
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
                .range::<KeyRef<Equal>, _>((Bound::Excluded(Self::step_from(&key)?), Bound::Unbounded))
                .next()
                .map(|e| heap::copy_term(e.key(), out)),
        })
    }

    /// An `ordered_set` steps from any key, there or not, but not from the end.
    fn step_from(key: &Term) -> Result<&KeyRef<Equal>, EtsError> {
        if heap::atom_text(*key) == Some("$end_of_table") {
            return Err(EtsError::Badarg);
        }
        Ok(KeyRef::new(key))
    }

    /// `ets:prev/2` (ordered_set).
    pub fn prev(&self, caller: Term, key: Term, out: &mut Heap) -> Result<Option<Term>, EtsError> {
        self.check(caller, false)?;
        match &self.store {
            Store::Ordered(m) => Ok(m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .range::<KeyRef<Equal>, _>((Bound::Unbounded, Bound::Excluded(Self::step_from(&key)?)))
                .next_back()
                .map(|e| heap::copy_term(e.key(), out))),
            Store::Hashed { .. } => self.next(caller, key, out),
        }
    }

    /// `ets:slot/2`: returns `Ok(Some(objs))` for a valid slot index, `Ok(None)` at the end
    /// (`'$end_of_table'`), or `Err(Badarg)` when `index` is past the end.
    pub fn slot(&self, caller: Term, index: usize, out: &mut Heap) -> Result<Option<Vec<Term>>, EtsError> {
        self.check(caller, false)?;
        match &self.store {
            Store::Hashed { shards, .. } => {
                if index == shards.len() {
                    return Ok(None);
                }
                if index > shards.len() {
                    return Err(EtsError::Badarg);
                }
                let s = shards[index].read().unwrap_or_else(|e| e.into_inner());
                crate::scope::pass_wide(s.slot_count());
                let mut res = Vec::new();
                for objs in s.values() {
                    for o in objs.as_slice() {
                        res.push(heap::copy_term(o.term(), out));
                    }
                }
                Ok(Some(res))
            }
            Store::Ordered(m) => {
                let m = m.read().unwrap_or_else(|e| e.into_inner());
                if index == m.len() {
                    return Ok(None);
                }
                if index > m.len() {
                    return Err(EtsError::Badarg);
                }
                crate::scope::pass_wide(index);
                let Some(e) = m.iter().nth(index) else {
                    return Ok(None);
                };
                Ok(Some(vec![heap::copy_term(e.obj().term(), out)]))
            }
        }
    }

    /// `ets:first_lookup/1`.
    pub fn first_lookup(
        &self,
        caller: Term,
        out: &mut Heap,
    ) -> Result<Option<(Term, Vec<Term>)>, EtsError> {
        self.check(caller, false)?;
        Ok(match &self.store {
            Store::Hashed { shards, .. } => shards.iter().find_map(|s| {
                let guard = s.read().unwrap_or_else(|e| e.into_inner());
                guard.first_entry().map(|(k, objs)| {
                    let kc = heap::copy_term(k, out);
                    let oc = objs.iter().map(|o| heap::copy_term(o.term(), out)).collect();
                    (kc, oc)
                })
            }),
            Store::Ordered(m) => m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .first()
                .map(|e| {
                    (
                        heap::copy_term(e.key(), out),
                        vec![heap::copy_term(e.obj().term(), out)],
                    )
                }),
        })
    }

    /// `ets:last_lookup/1` (ordered_set; other types behave like `first_lookup/1`).
    pub fn last_lookup(
        &self,
        caller: Term,
        out: &mut Heap,
    ) -> Result<Option<(Term, Vec<Term>)>, EtsError> {
        match &self.store {
            Store::Ordered(m) => {
                self.check(caller, false)?;
                Ok(m.read()
                    .unwrap_or_else(|e| e.into_inner())
                    .last()
                    .map(|e| {
                        (
                            heap::copy_term(e.key(), out),
                            vec![heap::copy_term(e.obj().term(), out)],
                        )
                    }))
            }
            Store::Hashed { .. } => self.first_lookup(caller, out),
        }
    }

    /// `ets:next_lookup/2`.
    pub fn next_lookup(
        &self,
        caller: Term,
        key: Term,
        out: &mut Heap,
    ) -> Result<Option<(Term, Vec<Term>)>, EtsError> {
        self.check(caller, false)?;
        Ok(match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let start = shard_of(h, shards.len());
                let after = {
                    let guard = shards[start].read().unwrap_or_else(|e| e.into_inner());
                    guard
                        .next_entry(h, key)
                        .ok_or(EtsError::Badarg)?
                        .map(|(k, objs)| {
                            let kc = heap::copy_term(k, out);
                            let oc = objs.iter().map(|o| heap::copy_term(o.term(), out)).collect();
                            (kc, oc)
                        })
                };
                after.or_else(|| {
                    shards[start + 1..].iter().find_map(|s| {
                        let guard = s.read().unwrap_or_else(|e| e.into_inner());
                        guard.first_entry().map(|(k, objs)| {
                            let kc = heap::copy_term(k, out);
                            let oc = objs.iter().map(|o| heap::copy_term(o.term(), out)).collect();
                            (kc, oc)
                        })
                    })
                })
            }
            Store::Ordered(m) => m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .range::<KeyRef<Equal>, _>((Bound::Excluded(Self::step_from(&key)?), Bound::Unbounded))
                .next()
                .map(|e| {
                    (
                        heap::copy_term(e.key(), out),
                        vec![heap::copy_term(e.obj().term(), out)],
                    )
                }),
        })
    }

    /// `ets:prev_lookup/2` (ordered_set; other types behave like `next_lookup/2`).
    pub fn prev_lookup(
        &self,
        caller: Term,
        key: Term,
        out: &mut Heap,
    ) -> Result<Option<(Term, Vec<Term>)>, EtsError> {
        self.check(caller, false)?;
        match &self.store {
            Store::Ordered(m) => Ok(m
                .read()
                .unwrap_or_else(|e| e.into_inner())
                .range::<KeyRef<Equal>, _>((Bound::Unbounded, Bound::Excluded(Self::step_from(&key)?)))
                .next_back()
                .map(|e| {
                    (
                        heap::copy_term(e.key(), out),
                        vec![heap::copy_term(e.obj().term(), out)],
                    )
                })),
            Store::Hashed { .. } => self.next_lookup(caller, key, out),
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
                    let mut keys = keys;
                    keys.sort_by(|a, b| heap::compare(*a, *b));
                    keys.dedup_by(|a, b| heap::compare(*a, *b) == Ordering::Equal);
                    let m = m.read().unwrap_or_else(|e| e.into_inner());
                    for k in keys {
                        if let Some(e) = m.get(KeyRef::<Equal>::new(&k)) {
                            f(e.obj());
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
            if let Some(r) = spec.run_with_pid(o.term(), out, caller) {
                res.push(heap::copy_term(r, out));
            }
        });
        Ok(res)
    }

    /// `ets:select_reverse/2`.
    pub fn select_reverse(
        &self,
        caller: Term,
        spec: &MatchSpec,
        out: &mut Heap,
    ) -> Result<Vec<Term>, EtsError> {
        self.check(caller, false)?;
        let mut res = Vec::new();
        match &self.store {
            Store::Ordered(m) => {
                let m = m.read().unwrap_or_else(|e| e.into_inner());
                if let Some(mut keys) = spec.bound_keys(self.opts.keypos) {
                    keys.sort_by(|a, b| heap::compare(*b, *a));
                    keys.dedup_by(|a, b| heap::compare(*a, *b) == Ordering::Equal);
                    for k in keys {
                        if let Some(e) = m.get(KeyRef::<Equal>::new(&k)) {
                            if let Some(r) = spec.run_with_pid(e.obj().term(), out, caller) {
                                res.push(heap::copy_term(r, out));
                            }
                        }
                    }
                } else {
                    for e in m.iter().rev() {
                        if let Some(r) = spec.run_with_pid(e.obj().term(), out, caller) {
                            res.push(heap::copy_term(r, out));
                        }
                    }
                }
            }
            Store::Hashed { .. } => {
                self.candidates(spec, |o| {
                    if let Some(r) = spec.run_with_pid(o.term(), out, caller) {
                        res.push(heap::copy_term(r, out));
                    }
                });
            }
        }
        Ok(res)
    }

    /// Whether `ets:select_replace/2` takes `spec`, whose results have to keep the exact (`=:=`) key
    /// by their form ([`MatchSpec::keeps_key`]).
    pub(crate) fn takes_replacements(&self, spec: &MatchSpec) -> bool {
        self.opts.ty != TableType::Bag && spec.keeps_key(self.opts.keypos)
    }

    /// `ets:select_count/2`.
    pub fn select_count(&self, caller: Term, spec: &MatchSpec) -> Result<usize, EtsError> {
        self.check(caller, false)?;
        let mut n = 0;
        let mut scratch = Heap::new();
        self.candidates(spec, |o| {
            if spec.run_with_pid(o.term(), &mut scratch, caller) == Some(heap::true_term()) {
                n += 1;
            }
            scratch.clear();
        });
        Ok(n)
    }

    /// `ets:select_delete/2` and `ets:internal_select_delete/2`.
    pub fn select_delete(&self, caller: Term, spec: &MatchSpec) -> Result<usize, EtsError> {
        self.check(caller, true)?;
        let mut victims: Vec<OwnedTerm> = Vec::new();
        let mut scratch = Heap::new();
        self.candidates(spec, |o| {
            if spec.run_with_pid(o.term(), &mut scratch, caller) == Some(heap::true_term()) {
                victims.push(o.clone());
            }
            scratch.clear();
        });
        for v in &victims {
            self.delete_object(caller, v.term())?;
        }
        Ok(victims.len())
    }

    pub(crate) fn scan_cursor(&self, spec: Option<&MatchSpec>, reverse: bool) -> ScanCursor {
        if let Some(mut keys) = spec.and_then(|spec| spec.bound_keys(self.opts.keypos)) {
            if matches!(self.store, Store::Ordered(_)) {
                keys.sort_by(|a, b| heap::compare(*a, *b));
                keys.dedup_by(|a, b| heap::compare(*a, *b) == Ordering::Equal);
                if reverse {
                    keys.reverse();
                }
            }
            return ScanCursor::Bound {
                keys: keys.into_iter().map(OwnedTerm::new).collect(),
                key: 0,
                object: 0,
            };
        }
        match self.store {
            Store::Ordered(_) => ScanCursor::Ordered { last_key: None },
            Store::Hashed { .. } => ScanCursor::Hashed {
                shard: 0,
                slot: 0,
                object: 0,
            },
        }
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

    pub(crate) fn mark_force_split(&self) {
        self.force_split_stimulated.store(true, AO::Relaxed);
    }

    pub(crate) fn force_split_stimulated(&self) -> bool {
        self.force_split_stimulated.load(AO::Relaxed)
    }

    pub(crate) fn shard_count(&self) -> usize {
        match &self.store {
            Store::Hashed { shards, .. } => shards.len(),
            Store::Ordered(_) => 1,
        }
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

// ---------------------------------------------------------------------------
// Chunked select / match / match_object continuations
// ---------------------------------------------------------------------------

#[derive(Clone)]
pub(crate) enum ScanCursor {
    Bound {
        keys: Arc<[OwnedTerm]>,
        key: usize,
        object: usize,
    },
    Ordered {
        last_key: Option<OwnedTerm>,
    },
    Hashed {
        shard: usize,
        slot: usize,
        object: usize,
    },
}

/// The opaque continuation of a limited Erlang select or match.
#[derive(Clone)]
pub(crate) struct SelectCont {
    pub(crate) tab: Arc<Table>,
    pub(crate) spec: Arc<MatchSpec>,
    pub(crate) limit: usize,
    pub(crate) reverse: bool,
    pub(crate) cursor: ScanCursor,
}

impl Table {
    pub(crate) fn delete_scan_slice(
        &self,
        caller: Term,
        cursor: &mut ScanCursor,
        budget: &mut usize,
        mut matches: impl FnMut(Term) -> bool,
    ) -> Result<(usize, bool), EtsError> {
        self.check(caller, true)?;
        let mut removed = 0;
        let done = match cursor {
            ScanCursor::Bound { keys, key, object } => {
                while *budget > 0 && *key < keys.len() {
                    let term = keys[*key].term();
                    match &self.store {
                        Store::Hashed { shards, .. } => {
                            let hash = key_hash(term);
                            let mut shard = shards[shard_of(hash, shards.len())]
                                .write()
                                .unwrap_or_else(|e| e.into_inner());
                            if let Some(slot) = shard.slot_for_key(hash, term) {
                                let (count, complete) = self.delete_slot(
                                    &mut shard,
                                    slot,
                                    object,
                                    budget,
                                    &mut matches,
                                );
                                removed += count;
                                if !complete {
                                    return Ok((removed, false));
                                }
                            } else {
                                *budget -= 1;
                            }
                        }
                        Store::Ordered(set) => {
                            let mut set = set.write().unwrap_or_else(|e| e.into_inner());
                            *budget -= 1;
                            let key_ref = KeyRef::<Equal>::new(&term);
                            if set
                                .get(key_ref)
                                .is_some_and(|entry| matches(entry.obj().term()))
                            {
                                set.remove(key_ref);
                                self.size.add(-1);
                                removed += 1;
                            }
                        }
                    }
                    *key += 1;
                    *object = 0;
                }
                *key == keys.len()
            }
            ScanCursor::Ordered { last_key } => {
                let Store::Ordered(set) = &self.store else {
                    unreachable!()
                };
                let mut set = set.write().unwrap_or_else(|e| e.into_inner());
                while *budget != 0 {
                    let low = last_key.as_ref().map(OwnedTerm::term);
                    let lower = low.as_ref().map_or(Bound::Unbounded, |term| {
                        Bound::Excluded(KeyRef::<Equal>::new(term))
                    });
                    let Some(entry) = set
                        .range::<KeyRef<Equal>, _>((lower, Bound::Unbounded))
                        .next()
                    else {
                        return Ok((removed, true));
                    };
                    let delete = matches(entry.obj().term());
                    let key = OwnedTerm::new(entry.key());
                    if delete {
                        set.remove(KeyRef::<Equal>::new(&key.term()));
                        self.size.add(-1);
                        removed += 1;
                    }
                    *last_key = Some(key);
                    *budget -= 1;
                }
                false
            }
            ScanCursor::Hashed {
                shard,
                slot,
                object,
            } => {
                let Store::Hashed { shards, .. } = &self.store else {
                    unreachable!()
                };
                while let Some(current) = shards.get(*shard) {
                    let mut guard = current.write().unwrap_or_else(|e| e.into_inner());
                    while *slot < guard.slot_count() && *budget != 0 {
                        let (count, complete) =
                            self.delete_slot(&mut guard, *slot, object, budget, &mut matches);
                        removed += count;
                        if !complete {
                            return Ok((removed, false));
                        }
                        *slot += 1;
                        *object = 0;
                    }
                    if *slot < guard.slot_count() {
                        return Ok((removed, false));
                    }
                    *shard += 1;
                    *slot = 0;
                    *object = 0;
                }
                true
            }
        };
        Ok((removed, done))
    }

    /// Puts what `replacement` gives in the place of the objects it is given, at most `budget` of
    /// them: how many it replaced, and whether that was all.
    pub(crate) fn replace_scan_slice(
        &self,
        caller: Term,
        cursor: &mut ScanCursor,
        budget: &mut usize,
        mut replacement: impl FnMut(Term) -> Option<OwnedTerm>,
    ) -> Result<(usize, bool), EtsError> {
        self.check(caller, true)?;
        // The form of the specification keeps the key; this is what the table rests on.
        let mut replacement = |old: Term| match replacement(old) {
            Some(new) if heap::eq_exact(self.key_of(old)?, self.key_of(new.term())?) => Ok(Some(new)),
            Some(_) => Err(EtsError::Badarg),
            None => Ok(None),
        };
        let mut replaced = 0;
        match cursor {
            ScanCursor::Bound { keys, key, object } => {
                while *budget > 0 && *key < keys.len() {
                    let term = keys[*key].term();
                    match &self.store {
                        Store::Hashed { shards, .. } => {
                            let hash = key_hash(term);
                            let mut shard = shards[shard_of(hash, shards.len())]
                                .write()
                                .unwrap_or_else(|e| e.into_inner());
                            if let Some(slot) = shard.slot_for_key(hash, term) {
                                let (count, complete) =
                                    Self::replace_slot(&mut shard, slot, object, budget, &mut replacement)?;
                                replaced += count;
                                if !complete {
                                    return Ok((replaced, false));
                                }
                            } else {
                                *budget -= 1;
                            }
                        }
                        Store::Ordered(set) => {
                            let mut set = set.write().unwrap_or_else(|e| e.into_inner());
                            *budget -= 1;
                            let new = match set.get(KeyRef::<Equal>::new(&term)) {
                                Some(entry) => replacement(entry.obj().term())?,
                                None => None,
                            };
                            if let Some(new) = new {
                                set.replace(OrderedEntry::from_owned(new, self.opts.keypos));
                                replaced += 1;
                            }
                        }
                    }
                    *key += 1;
                    *object = 0;
                }
                Ok((replaced, *key == keys.len()))
            }
            ScanCursor::Ordered { last_key } => {
                let Store::Ordered(set) = &self.store else {
                    unreachable!()
                };
                let mut set = set.write().unwrap_or_else(|e| e.into_inner());
                let last = last_key.as_ref().map(OwnedTerm::term);
                let lower = last.as_ref().map_or(Bound::Unbounded, |key| {
                    Bound::Excluded(KeyRef::<Equal>::new(key))
                });
                let mut pending = Vec::new();
                let mut reached = None;
                for entry in set.range::<KeyRef<Equal>, _>((lower, Bound::Unbounded)) {
                    if let Some(new) = replacement(entry.obj().term())? {
                        pending.push(OrderedEntry::from_owned(new, self.opts.keypos));
                    }
                    *budget -= 1;
                    if *budget == 0 {
                        reached = Some(OwnedTerm::new(entry.key()));
                        break;
                    }
                }
                replaced += pending.len();
                for entry in pending {
                    set.replace(entry);
                }
                let done = reached.is_none();
                *last_key = reached;
                Ok((replaced, done))
            }
            ScanCursor::Hashed { shard, slot, object } => {
                let Store::Hashed { shards, .. } = &self.store else {
                    unreachable!()
                };
                while let Some(current) = shards.get(*shard) {
                    let mut guard = current.write().unwrap_or_else(|e| e.into_inner());
                    while *slot < guard.slot_count() {
                        let (count, complete) =
                            Self::replace_slot(&mut guard, *slot, object, budget, &mut replacement)?;
                        replaced += count;
                        if !complete {
                            return Ok((replaced, false));
                        }
                        *slot += 1;
                        *object = 0;
                    }
                    *shard += 1;
                    *slot = 0;
                }
                Ok((replaced, true))
            }
        }
    }

    fn replace_slot(
        shard: &mut HashShard,
        slot: usize,
        object: &mut usize,
        budget: &mut usize,
        replacement: &mut impl FnMut(Term) -> Result<Option<OwnedTerm>, EtsError>,
    ) -> Result<(usize, bool), EtsError> {
        let mut replaced = 0;
        while *budget != 0 {
            *budget -= 1;
            let Some(row) = shard
                .live_at(slot)
                .and_then(|objects| objects.as_slice().get(*object))
            else {
                return Ok((replaced, true));
            };
            if let Some(new) = replacement(row.term())? {
                shard.replace_at(slot, *object, new);
                replaced += 1;
            }
            *object += 1;
        }
        Ok((replaced, false))
    }

    fn delete_slot(
        &self,
        shard: &mut HashShard,
        slot: usize,
        object: &mut usize,
        budget: &mut usize,
        matches: &mut impl FnMut(Term) -> bool,
    ) -> (usize, bool) {
        let mut removed = 0;
        while *budget != 0 {
            *budget -= 1;
            let Some(row) = shard
                .live_at(slot)
                .and_then(|objects| objects.as_slice().get(*object))
            else {
                return (removed, true);
            };
            if matches(row.term()) {
                shard.delete_one_at(slot, *object);
                self.size.add(-1);
                removed += 1;
            } else {
                *object += 1;
            }
        }
        (removed, false)
    }

    /// Visit at most `budget` objects or empty slots, dropping all locks on return.
    /// Ordered cursors resume by key. Hash cursors hold indices only, so updates
    /// between slices are safe and have ETS's weak traversal semantics.
    pub(crate) fn scan(
        &self,
        caller: Term,
        cursor: &mut ScanCursor,
        reverse: bool,
        budget: &mut usize,
        mut visit: impl FnMut(&OwnedTerm) -> bool,
    ) -> Result<bool, EtsError> {
        self.check(caller, false)?;
        match cursor {
            ScanCursor::Bound { keys, key, object } => {
                while *budget > 0 && *key < keys.len() {
                    let term = keys[*key].term();
                    match &self.store {
                        Store::Hashed { shards, .. } => {
                            let hash = key_hash(term);
                            let guard = shards[shard_of(hash, shards.len())]
                                .read()
                                .unwrap_or_else(|e| e.into_inner());
                            if let Some(objects) = guard.get(hash, term) {
                                while let Some(item) = objects.as_slice().get(*object) {
                                    *budget -= 1;
                                    *object += 1;
                                    if !visit(item) || *budget == 0 {
                                        return Ok(false);
                                    }
                                }
                            }
                            // Account for missing keys even when no object matched.
                            *budget -= 1;
                        }
                        Store::Ordered(set) => {
                            let guard = set.read().unwrap_or_else(|e| e.into_inner());
                            *budget -= 1;
                            *key += 1;
                            if let Some(item) = guard.get(KeyRef::<Equal>::new(&term)) {
                                if !visit(item.obj()) {
                                    return Ok(false);
                                }
                            }
                            continue;
                        }
                    }
                    *key += 1;
                    *object = 0;
                }
                Ok(*key == keys.len())
            }
            ScanCursor::Ordered { last_key } => {
                let Store::Ordered(set) = &self.store else {
                    unreachable!()
                };
                let set = set.read().unwrap_or_else(|e| e.into_inner());
                let last = last_key.as_ref().map(OwnedTerm::term);
                let bound = last.as_ref().map_or(Bound::Unbounded, |key| {
                    Bound::Excluded(KeyRef::<Equal>::new(key))
                });
                let mut scan = |entry: &OrderedEntry| {
                    *budget -= 1;
                    if !visit(entry.obj()) || *budget == 0 {
                        *last_key = Some(OwnedTerm::new(entry.key()));
                        return false;
                    }
                    true
                };
                Ok(if reverse {
                    set.range::<KeyRef<Equal>, _>((Bound::Unbounded, bound))
                        .rev()
                        .all(&mut scan)
                } else {
                    set.range::<KeyRef<Equal>, _>((bound, Bound::Unbounded))
                        .all(&mut scan)
                })
            }
            ScanCursor::Hashed {
                shard,
                slot,
                object,
            } => {
                let Store::Hashed { shards, .. } = &self.store else {
                    unreachable!()
                };
                while let Some(current) = shards.get(*shard) {
                    let guard = current.read().unwrap_or_else(|e| e.into_inner());
                    while *slot < guard.slot_count() {
                        if let Some(objects) = guard.live_at(*slot) {
                            while let Some(item) = objects.as_slice().get(*object) {
                                *budget -= 1;
                                *object += 1;
                                if !visit(item) || *budget == 0 {
                                    return Ok(false);
                                }
                            }
                        }
                        *slot += 1;
                        *object = 0;
                        *budget -= 1;
                        if *budget == 0 {
                            return Ok(false);
                        }
                    }
                    *shard += 1;
                    *slot = 0;
                    *object = 0;
                }
                Ok(true)
            }
        }
    }
}

/// What others can see of the tables (`rt_calls`), after a change of one if asked: each time another field.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let show = |t: Term| crate::rt_calls::show(Eterm(t));
    let tables = all_tables();
    if change {
        static TURN: AtomicUsize = AtomicUsize::new(0);
        let table = &tables[0];
        let turn = TURN.fetch_add(1, AO::SeqCst);
        match turn % 6 {
            0 => {
                let row = rt_heap::OwnedTerm::build(|f| rt_heap::make_tuple(f, &[Eterm::small(turn as i64)]));
                table.insert(table.owner(), &[row.term.0]).unwrap();
            }
            1 => table.name.store(Eterm::NIL.0, AO::SeqCst),
            2 => table.access.store(0, AO::SeqCst),
            3 => *table.heir.lock().unwrap() = Some((OwnedTerm::new(Eterm::OK.0), None)),
            // Set, and back.
            _ => table.deleted.store(!table.deleted.load(AO::SeqCst), AO::SeqCst),
        }
    }
    let one = |table: &Arc<Table>| {
        let Table {
            tid, name, access, owner, heir, size, deleted,
            opts: _, // never written after `new_table`
            store: _, // the rows, below
            force_split_stimulated: _, // erts_debug's
            _held: _, // never written after `new_table`
        } = &**table;
        let mut out = Heap::new();
        let was_deleted = deleted.swap(false, AO::SeqCst);
        let rows: Vec<_> = table.tab2list(table.owner(), &mut out).unwrap().into_iter().map(show).collect();
        deleted.store(was_deleted, AO::SeqCst);
        let heir = heir.lock().unwrap().as_ref().map(|(pid, data)| (show(pid.term()), data.as_ref().map(|d| show(d.term()))));
        format!("{tid} {name:?} {access:?} {owner:?} {heir:?} {} {deleted:?} {rows:?}", size.get())
    };
    format!("{:?}", tables.iter().map(one).collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use super::*;

    // Scheduler tests in this binary allocate real PIDs starting at one and
    // remove those processes' ETS tables on exit.
    const TEST_OWNER_PID: u64 = 1_000_000_001;
    const TEST_READER_PID: u64 = TEST_OWNER_PID + 1;

    #[test]
    fn structural_keys_spread_across_write_shards() {
        for (shape, make_key) in crate::term::tests::HASH_TEST_KEYS {
            let mut source = rt_heap::HeapFrag::new();
            let mut counts = [0; SHARDS_WRITE_CONCURRENT];
            for i in 0..1_024 {
                let key = make_key(&mut source, i);
                let shard = shard_of(key_hash(key.0), counts.len());
                counts[shard] += 1;
            }
            assert!(
                counts.iter().all(|&n| (1..=40).contains(&n)),
                "{shape} keys had an uneven shard distribution: {counts:?}"
            );
        }
    }

    #[test]
    fn direct_reads_copy_only_selected_fields_and_preserve_bag_order() -> Result<(), EtsError> {
        let caller = Eterm::from_pid(TEST_OWNER_PID).0;
        let opts = TableOpts {
            ty: TableType::Bag,
            keypos: 2,
            ..TableOpts::default()
        };
        let tab = new_table(crate::atom::atom("direct_et_reads").0, opts, caller)?;
        let mut source = rt_heap::HeapFrag::new();
        let binary = rt_heap::make_binary(&mut source, &[42; 1024]);
        let key = rt_heap::make_tuple(&mut source, &[Eterm::small(10), Eterm::small(20)]);
        let first = rt_heap::make_tuple(&mut source, &[Eterm::small(1), key, binary]);
        let second = rt_heap::make_tuple(&mut source, &[Eterm::small(2), key]);
        tab.insert(caller, &[first.0, second.0])?;
        let mut out = rt_heap::HeapFrag::new();
        let list = tab.lookup_element_or(caller, key.0, 1, None, &mut out)?;
        assert_eq!(
            list.list_iter().collect::<Vec<_>>(),
            [Eterm::small(1), Eterm::small(2)]
        );
        assert_eq!(out.used_words(), 4);
        assert_eq!(
            tab.lookup_element_or(caller, key.0, 3, Some(binary), &mut out),
            Err(EtsError::Badarg)
        );
        assert_eq!(
            tab.lookup_element_or(caller, Eterm::NIL.0, 3, Some(binary), &mut out)?,
            binary
        );
        assert!(crate::term::eq_exact(
            tab.lookup_element_or(
                Eterm::from_pid(TEST_READER_PID).0,
                key.0,
                1,
                Some(binary),
                &mut out
            )?,
            list
        ));
        let rows = tab.take_list(caller, key.0, &mut out)?;
        assert!(!tab.member(caller, key.0)?);
        drop(source);
        delete_table(&tab, caller)?;
        assert!(rows.is_cons());
        let first = rows.head();
        assert_eq!(
            crate::binary::as_bytes(first.word_term(2)),
            Some(&[42; 1024][..])
        );
        assert_eq!(rows.tail().head().word_term(0), Eterm::small(2));
        Ok(())
    }

    #[test]
    fn ordered_reads_respect_numeric_key_equivalence_and_access() -> Result<(), EtsError> {
        let caller = Eterm::from_pid(TEST_OWNER_PID).0;
        let stranger = Eterm::from_pid(TEST_READER_PID).0;
        let opts = TableOpts {
            ty: TableType::OrderedSet,
            access: Access::Private,
            ..TableOpts::default()
        };
        let tab = new_table(crate::atom::atom("direct_ordered_reads").0, opts, caller)?;
        let mut src = rt_heap::HeapFrag::new();
        let key = rt_heap::make_float(&mut src, 7.0);
        let field = Eterm::small(8);
        let row = rt_heap::make_tuple(&mut src, &[key, field]);
        let probe = Eterm::small(7).0;
        let mut out = rt_heap::HeapFrag::new();
        tab.insert(caller, &[row.0])?;
        assert_eq!(
            tab.lookup_element_or(stranger, probe, 3, Some(field), &mut out),
            Err(EtsError::Access)
        );
        assert_eq!(
            tab.lookup_element_or(caller, probe, 2, None, &mut out)?,
            field
        );
        assert_eq!(out.used_words(), 0);
        let found = tab.lookup_list(caller, probe, &mut out)?;
        assert!(found.is_cons());
        assert!(crate::term::eq_exact(found.head(), row));
        assert_eq!(found.tail(), Eterm::NIL);
        let removed = tab.take_list(caller, probe, &mut out)?;
        assert!(crate::term::eq_exact(found, removed));
        assert_eq!(tab.lookup_list(caller, probe, &mut out)?, Eterm::NIL);
        delete_table(&tab, caller)
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn direct_takes_return_a_row_to_only_one_concurrent_reader() -> Result<(), EtsError> {
        let caller = Eterm::from_pid(TEST_OWNER_PID).0;
        let opts = TableOpts {
            access: Access::Public,
            write_concurrency: WriteConcurrency::On,
            ..TableOpts::default()
        };
        let tab = new_table(crate::atom::atom("direct_et_take").0, opts, caller)?;
        let mut source = rt_heap::HeapFrag::new();
        let key = Eterm::small(7);
        let row = rt_heap::make_tuple(&mut source, &[key, key]);
        tab.insert(caller, &[row.0])?;
        let start = std::sync::Barrier::new(2);
        let take = |pid| -> Result<usize, EtsError> {
            let mut out = rt_heap::HeapFrag::new();
            start.wait();
            let list = tab.take_list(Eterm::from_pid(pid).0, key.0, &mut out)?;
            if list == Eterm::NIL {
                return Ok(0);
            }
            assert!(crate::term::eq_exact(list.head(), row));
            assert_eq!(list.tail(), Eterm::NIL);
            Ok(1)
        };
        let got = std::thread::scope(|threads| {
            let left = threads.spawn(|| take(TEST_READER_PID));
            let right = take(TEST_READER_PID + 1)?;
            Ok::<_, EtsError>(left.join().expect("ETS reader completed")? + right)
        })?;
        assert_eq!(got, 1);
        assert_eq!(tab.size(), 0);
        delete_table(&tab, caller)
    }

    /// A literal inserted as an object is shared by every process: `update_counter` rewrites the
    /// table's own root tuple, not the literal.
    #[test]
    fn update_counter_leaves_an_inserted_literal_alone() {
        let key = crate::atom::atom("lit_row").0;
        let area = Box::leak(Box::new(crate::heap::HeapFrag::new()));
        let literal = crate::heap::make_tuple(area, &[Eterm(key), Eterm::small(5)]);
        // The header is the word before the elements.
        crate::heap::register_literal_area(literal.tuple_elems().as_ptr() as usize - 8, 24);
        let literal = literal.0;
        for ty in [TableType::Set, TableType::OrderedSet] {
            let owner = heap::local_pid(77_001);
            let tab = new_table(crate::atom::atom("lit_tab").0, TableOpts { ty, ..Default::default() }, owner).unwrap();
            tab.insert(owner, &[literal]).unwrap();
            let mut out = Heap::new();
            assert_eq!(tab.update_counter(owner, key, heap::small(1), None, &mut out), Ok(heap::small(6)));
            assert_eq!(heap::tuple_elems(literal).unwrap()[1], heap::small(5));
            delete_table(&tab, owner).unwrap();
        }
    }

    #[test]
    fn update_counter_default_inserts_revives_dead_and_wide_tuple() -> Result<(), EtsError> {
        let owner = heap::local_pid(77_002);
        let tab = new_table(
            crate::atom::atom("uc_def_tab").0,
            TableOpts {
                ty: TableType::Set,
                ..Default::default()
            },
            owner,
        )?;
        let mut h = Heap::new();
        let mut out = Heap::new();
        let k1 = crate::atom::atom("uc_k1").0;
        let def1 = h.tuple(&[k1, heap::small(10)]);
        // 1. Missing key inserts default and applies increment in one shot.
        assert_eq!(
            tab.update_counter(owner, k1, heap::small(5), Some(def1), &mut out)?,
            heap::small(15)
        );
        assert_eq!(tab.size(), 1);
        assert_eq!(
            tab.update_counter(owner, k1, heap::small(5), Some(def1), &mut out)?,
            heap::small(20)
        );
        // 2. Deleting leaves a dead slot; update_counter with default revives it cleanly.
        tab.delete(owner, k1)?;
        assert_eq!(tab.size(), 0);
        let def2 = h.tuple(&[k1, heap::small(100)]);
        assert_eq!(
            tab.update_counter(owner, k1, heap::small(7), Some(def2), &mut out)?,
            heap::small(107)
        );
        assert_eq!(tab.size(), 1);
        let rows = tab.lookup(owner, k1, &mut out)?;
        assert_eq!(rows.len(), 1);
        assert_eq!(heap::tuple_elems(rows[0]).unwrap()[1], heap::small(107));

        // 3. Default tuple wider than the 8-element stack buffer in `OwnedTerm::from_tuple_elems`.
        let k2 = crate::atom::atom("uc_k2").0;
        let wide_elems = [
            k2,
            heap::small(2),
            heap::small(3),
            heap::small(4),
            heap::small(5),
            heap::small(6),
            heap::small(7),
            heap::small(8),
            heap::small(9),
            heap::small(100),
        ];
        let wide_def = h.tuple(&wide_elems);
        let op = h.tuple(&[heap::small(10), heap::small(3)]);
        assert_eq!(
            tab.update_counter(owner, k2, op, Some(wide_def), &mut out)?,
            heap::small(103)
        );
        assert_eq!(tab.size(), 2);
        let rows = tab.lookup(owner, k2, &mut out)?;
        assert_eq!(rows.len(), 1);
        let got = heap::tuple_elems(rows[0]).unwrap();
        assert_eq!(got.len(), 10);
        assert_eq!(got[9], heap::small(103));
        delete_table(&tab, owner)?;
        Ok(())
    }

    #[test]
    fn table_refs_survive_cache_eviction_and_deletion() -> Result<(), EtsError> {
        let caller = Eterm::from_pid(TEST_OWNER_PID).0;
        let opts = TableOpts {
            access: Access::Public,
            ..TableOpts::default()
        };
        let first = new_table(crate::atom::atom("pin_first").0, opts.clone(), caller)?;
        let mut ids = Heap::new();
        let first_tid = tid_term(&first, &mut ids).0;
        let pin = whereis_ref(first_tid).expect("live table");
        // Resolving many other tables evicts the cache entry while the reference stays live.
        let others: Vec<_> = (0..3 * WHEREIS_CACHE)
            .map(|_| new_table(crate::atom::atom("pin_other").0, opts.clone(), caller))
            .collect::<Result<_, _>>()?;
        for t in &others {
            assert_eq!(whereis_ref(tid_term(t, &mut ids).0).unwrap().tid, t.tid);
        }
        delete_table(&first, caller)?;
        drop(first);
        // The reference still holds the deleted, emptied table.
        assert_eq!(Some(pin.tid), Eterm(first_tid).local_ref_id());
        assert_eq!(pin.size(), 0);
        drop(pin);
        assert!(whereis_ref(first_tid).is_none());
        for t in &others {
            delete_table(t, caller)?;
        }
        Ok(())
    }

    #[test]
    fn insert_new_batch_matches_otp_duplicate_semantics_and_scales_linearly() -> Result<(), EtsError>
    {
        let caller = Eterm::from_pid(TEST_OWNER_PID).0;
        let mut h = Heap::new();
        let a = crate::atom::atom("a").0;
        let b = crate::atom::atom("b").0;

        // Set: duplicate key within the same batch succeeds and keeps the last value.
        let set_tab = new_table(
            crate::atom::atom("dup_set").0,
            TableOpts {
                ty: TableType::Set,
                write_concurrency: WriteConcurrency::On,
                ..TableOpts::default()
            },
            caller,
        )?;
        let t1 = h.tuple(&[a, heap::small(1)]);
        let t2 = h.tuple(&[a, heap::small(2)]);
        assert!(set_tab.insert_new(caller, &[t1, t2])?);
        assert_eq!(set_tab.size(), 1);
        let mut out = Heap::new();
        let got = set_tab.lookup(caller, a, &mut out)?;
        assert_eq!(got.len(), 1);
        assert_eq!(heap::tuple_elems(got[0]).unwrap()[1], heap::small(2));
        // Second insert_new with existing key returns false.
        assert!(!set_tab.insert_new(caller, &[t1])?);

        // Large batch (20,000 items) must finish well under 1s (no O(N^2) scan).
        let mut big = Vec::with_capacity(20_000);
        for i in 0..20_000i64 {
            big.push(h.tuple(&[heap::small(i), heap::small(i)]));
        }
        assert!(set_tab.insert_new(caller, &big)?);
        assert_eq!(set_tab.size(), 20_001);
        delete_table(&set_tab, caller)?;

        // OrderedSet: `{1, a}` followed by `{1.0, b}` in one batch succeeds and keeps `{1.0, b}`.
        let ord_tab = new_table(
            crate::atom::atom("dup_ord").0,
            TableOpts {
                ty: TableType::OrderedSet,
                ..TableOpts::default()
            },
            caller,
        )?;
        let f1 = h.float(1.0);
        let o1 = h.tuple(&[heap::small(1), a]);
        let o2 = h.tuple(&[f1, b]);
        assert!(ord_tab.insert_new(caller, &[o1, o2])?);
        assert_eq!(ord_tab.size(), 1);
        let got_ord = ord_tab.lookup(caller, heap::small(1), &mut out)?;
        assert_eq!(got_ord.len(), 1);
        assert_eq!(heap::tuple_elems(got_ord[0]).unwrap()[1], b);
        delete_table(&ord_tab, caller)?;

        // TableOpts::parse accepts {write_concurrency, {debug_hash_fixed_number_of_locks, 1..=32768}}
        // and rejects 0 or > 32768.
        let ok_inner = h.tuple(&[
            crate::atom::atom("debug_hash_fixed_number_of_locks").0,
            heap::small(2048),
        ]);
        let ok_wc = h.tuple(&[crate::atom::atom("write_concurrency").0, ok_inner]);
        let ok_opts = h.list(&[ok_wc]);
        let parsed = TableOpts::parse(ok_opts)?;
        assert_eq!(parsed.write_concurrency, WriteConcurrency::FixedLocks(2048));

        let max_inner = h.tuple(&[
            crate::atom::atom("debug_hash_fixed_number_of_locks").0,
            heap::small(32768),
        ]);
        let max_wc = h.tuple(&[crate::atom::atom("write_concurrency").0, max_inner]);
        let max_opts = h.list(&[max_wc]);
        assert_eq!(
            TableOpts::parse(max_opts)?.write_concurrency,
            WriteConcurrency::FixedLocks(32768)
        );

        for invalid in [0i64, 32769] {
            let bad_inner = h.tuple(&[
                crate::atom::atom("debug_hash_fixed_number_of_locks").0,
                heap::small(invalid),
            ]);
            let bad_wc = h.tuple(&[crate::atom::atom("write_concurrency").0, bad_inner]);
            let bad_opts = h.list(&[bad_wc]);
            assert_eq!(TableOpts::parse(bad_opts).unwrap_err(), EtsError::Badarg);
        }
        Ok(())
    }

    #[test]
    fn take_list_into_process_zero_copy_attaches_frag_and_mso_across_gc() -> Result<(), EtsError> {
        use crate::binary::RcBinary;
        use crate::process::{Entry, Process};

        let mut p = Process::new(
            TEST_OWNER_PID,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let caller = Eterm::from_pid(TEST_OWNER_PID).0;

        let tab = new_table(
            crate::atom::atom("take_zero_copy_ord").0,
            TableOpts {
                ty: TableType::OrderedSet,
                access: Access::Public,
                ..TableOpts::default()
            },
            caller,
        )?;

        // Build an off-heap 1024-byte RcBinary and insert `{1, Bin}` into ETS.
        let mut src = rt_heap::HeapFrag::new();
        let payload = [0xABu8; 1024];
        let bin = rt_heap::make_binary(&mut src, &payload);
        let rc_ptr = unsafe { rt_heap::offheap_of(bin.boxed_ptr()).cast::<RcBinary>() };
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 1);
        let row = rt_heap::make_tuple(&mut src, &[Eterm::small(1), bin]);
        tab.insert(caller, &[row.0])?;
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 2);
        drop(src);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 1);

        // Bump an extra ref so we can inspect refcount after GC frees the process copy.
        unsafe { RcBinary::inc(rc_ptr) };
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 2);

        // Zero-copy take: refcount stays 2 (no inc/dec), frag and MSO attach directly to `p`.
        let list = tab.take_list_into_process(caller, Eterm::small(1).0, &mut p)?;
        assert_eq!(tab.size(), 0);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 2);
        assert!(p.heap.frag_words > 0);
        assert_eq!(p.heap.mso.len(), 1);
        assert!(list.is_cons());
        assert_eq!(list.tail(), Eterm::NIL);
        assert_eq!(
            crate::binary::as_bytes(list.head().tuple_elems()[1]),
            Some(&payload[..])
        );

        // Keep `list` live across a GC: binary survives with refcount 2.
        p.ctx.x_regs[0] = list.0;
        p.live_x = 1;
        crate::gc::collect(&mut p, 0, false);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 2);
        assert_eq!(
            crate::binary::as_bytes(Eterm(p.ctx.x_regs[0]).head().tuple_elems()[1]),
            Some(&payload[..])
        );

        // Drop the root and GC again: process releases its MSO ref, refcount drops back to 1.
        p.ctx.x_regs[0] = Eterm::NIL.0;
        crate::gc::collect(&mut p, 0, false);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 1);

        // Also exercise `Objs::Many` on a `bag` table.
        let bag = new_table(
            crate::atom::atom("take_zero_copy_bag").0,
            TableOpts {
                ty: TableType::Bag,
                access: Access::Public,
                ..TableOpts::default()
            },
            caller,
        )?;
        let mut src2 = rt_heap::HeapFrag::new();
        let r1 = rt_heap::make_tuple(&mut src2, &[Eterm::small(9), Eterm::small(10)]);
        let r2 = rt_heap::make_tuple(&mut src2, &[Eterm::small(9), Eterm::small(20)]);
        bag.insert(caller, &[r1.0, r2.0])?;
        let bag_list = bag.take_list_into_process(caller, Eterm::small(9).0, &mut p)?;
        assert_eq!(bag.size(), 0);
        assert_eq!(bag_list.head().tuple_elems()[1], Eterm::small(10));
        assert_eq!(bag_list.tail().head().tuple_elems()[1], Eterm::small(20));
        assert_eq!(bag_list.tail().tail(), Eterm::NIL);

        // Empty take returns NIL.
        assert_eq!(
            bag.take_list_into_process(caller, Eterm::small(9).0, &mut p)?,
            Eterm::NIL
        );

        unsafe { RcBinary::dec(rc_ptr) };
        delete_table(&tab, caller)?;
        delete_table(&bag, caller)?;
        Ok(())
    }
}
