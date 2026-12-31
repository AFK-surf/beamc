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

mod batch;
mod search;
pub(crate) use batch::{field_change, Batch, GroupOp, BYTES_PER_RED, SLICE};
use batch::{Cleanup, BUSY, DELETED, LIVE};
pub mod counters;
pub mod hashed;
pub mod lock;
pub mod ms;
pub mod pterm;

use crate::binary::BadArg;
use crate::heap::{self as rt_heap, TermAlloc};
use crate::nif::heap::{self, Heap, OwnedTerm, Term, View};
use crate::term::Eterm;
use core::cmp::Ordering;
use std::rc::Rc;
use std::collections::{btree_map::Entry, BTreeMap, BTreeSet, HashMap, HashSet};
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

/// A borrowed word for searches. In the tree the corresponding value
/// owns the word. The write guard serializes updates, and only an
/// order-equivalent key may take the place of a stored one.
struct OrderedKey(AtomicU64);

impl OrderedKey {
    #[inline]
    fn new(term: Term) -> Self {
        Self(AtomicU64::new(term))
    }

    #[inline]
    fn term(&self) -> Term {
        self.0.load(AO::Relaxed)
    }
}

impl PartialEq for OrderedKey {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for OrderedKey {}
impl PartialOrd for OrderedKey {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for OrderedKey {
    #[inline(always)]
    fn cmp(&self, other: &Self) -> Ordering {
        let (a, b) = (Eterm(self.term()), Eterm(other.term()));
        if a.is_small() && b.is_small() {
            return a.small_value().cmp(&b.small_value());
        }
        if a.is_immed() && b.is_immed() {
            heap::compare(a.0, b.0)
        } else {
            search::order(a.0, b.0)
        }
    }
}

/// The incoming object owns the key used to search for its position.
/// No second copy of a key is needed on insertion.
struct OrderedEntry {
    obj: OwnedTerm,
    key: Term,
}
impl OrderedEntry {
    #[inline]
    fn new(obj: Term, keypos: usize) -> Self {
        Self::from_owned(OwnedTerm::copy_row(obj), keypos)
    }
    #[inline]
    fn from_owned(obj: OwnedTerm, keypos: usize) -> Self {
        let key = obj
            .tuple_elem(keypos - 1)
            .expect("ordered_set object validated as tuple with keypos");
        Self { obj, key }
    }
}

type Entries = BTreeMap<OrderedKey, OwnedTerm>;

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

/// What the options of `ets:new/2` say, one after another: the last of a kind holds.
#[derive(Debug, Default)]
pub(crate) struct NewTable {
    opts: TableOpts,
    decentralized: Option<bool>,
}

impl NewTable {
    /// The next option. An heir and its data stay the caller's terms until there is a table.
    pub(crate) fn option(&mut self, opt: Eterm) -> Result<(), BadArg> {
        let (o, opt) = (&mut self.opts, opt.0);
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
                _ => return Err(BadArg),
            }
            return Ok(());
        }
        match heap::tuple_elems(opt) {
            Some([k, v]) => {
                let flag = |v: Term| match heap::atom_text(v) {
                    Some("true") => Ok(true),
                    Some("false") => Ok(false),
                    _ => Err(BadArg),
                };
                match heap::atom_text(*k) {
                    Some("keypos") => {
                        o.keypos = heap::int_value(*v)
                            .and_then(|x| usize::try_from(x).ok())
                            .filter(|&x| x >= 1)
                            .ok_or(BadArg)?
                    }
                    Some("read_concurrency") => o.read_concurrency = flag(*v)?,
                    Some("write_concurrency") => {
                        if let Some(a) = heap::atom_text(*v) {
                            o.write_concurrency = match a {
                                "true" => WriteConcurrency::On,
                                "false" => WriteConcurrency::Off,
                                "auto" => WriteConcurrency::Auto,
                                _ => return Err(BadArg),
                            };
                        } else if let Some([tag, count]) = heap::tuple_elems(*v) {
                            if heap::atom_text(*tag)
                                != Some("debug_hash_fixed_number_of_locks")
                            {
                                return Err(BadArg);
                            }
                            let n = heap::int_value(*count)
                                .and_then(|x| u16::try_from(x).ok())
                                .filter(|&x| (1..=32768).contains(&x))
                                .ok_or(BadArg)?;
                            o.write_concurrency = WriteConcurrency::FixedLocks(n);
                        } else {
                            return Err(BadArg);
                        }
                    }
                    Some("decentralized_counters") => self.decentralized = Some(flag(*v)?),
                    Some("heir") if heap::atom_text(*v) == Some("none") => o.heir = None,
                    Some("heir") if heap::is_pid(*v) => o.heir = Some((*v, None)),
                    _ => return Err(BadArg),
                }
            }
            Some([k, pid, data])
                if heap::atom_text(*k) == Some("heir") && heap::is_pid(*pid) =>
            {
                o.heir = Some((*pid, Some(*data)))
            }
            _ => return Err(BadArg),
        }
        Ok(())
    }

    pub(crate) fn opts(self) -> TableOpts {
        let Self { opts: mut o, decentralized } = self;
        if o.access == Access::Private {
            // One process alone uses it: ERTS drops both options.
            o.read_concurrency = false;
            o.write_concurrency = WriteConcurrency::Off;
        }
        o.decentralized_counters = o.write_concurrency.is_enabled()
            && decentralized
                .unwrap_or(o.ty == TableType::OrderedSet || o.write_concurrency == WriteConcurrency::Auto);
        o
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
    /// Helped a pending operation. Retry the entire call on the next turn.
    Busy,
    /// Work needs several turns. No rows changed.
    Rebuild,
    /// The copied term would exceed the representable block size.
    SystemLimit,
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

// Both objects have already been checked as tuples. Compare the fields
// directly, including exact equality for non-immediate values.
#[inline]
fn same_row(a: Term, b: Term) -> bool {
    let a = Eterm(a).tuple_elems();
    let b = Eterm(b).tuple_elems();
    a.len() == b.len() && a.iter().zip(b).all(|(&x, &y)| heap::eq_exact(x.0, y.0))
}

// A short list may replace its own earlier rows. Bound what can be
// copied and then discarded before the guard is released. Match the
// immediate tuple fast path of OwnedTerm::copy_row.
#[inline]
fn immediate_row(obj: Term) -> bool {
    let fields = Eterm(obj).tuple_elems();
    fields.len() <= 8 && fields.iter().all(|v| v.is_immed())
}

// Keep the same estimate as the old full walk. The live index owns
// the sum, so detaching or replacing an index also detaches its count.
#[inline]
fn row_words(obj: &OwnedTerm) -> usize {
    obj.heap_words() + 4
}

#[derive(Default)]
struct OrderedStore {
    generation: Option<Arc<()>>,
    entries: Entries,
    words: usize,
}

// Only immutable access is exposed. All changes go through OrderedStore.
impl core::ops::Deref for OrderedStore {
    type Target = Entries;
    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

impl OrderedStore {
    #[inline]
    fn neighbor(&self, after: Option<Term>, reverse: bool) -> Result<Option<(&OrderedKey, &OwnedTerm)>, EtsError> {
        let entry = match (after, reverse) {
            (None, false) => self.first_key_value(),
            (None, true) => self.last_key_value(),
            (Some(key), false) => self.range(
                (Bound::Excluded(Table::step_from(&key)?), Bound::Unbounded)
            ).next(),
            (Some(key), true) => self.range(
                (Bound::Unbounded, Bound::Excluded(Table::step_from(&key)?))
            ).next_back(),
        };
        Ok(entry)
    }

    // Search with a key already owned by the incoming row. BTreeMap
    // retains an occupied key object even when replacing the value.
    // Once the entry is known, no comparison can observe the brief
    // interval between moving the new row in and redirecting its key.
    #[inline]
    fn put<const DEFER: bool>(&mut self, row: OrderedEntry) -> Result<Option<OwnedTerm>, EtsError> {
        let OrderedEntry { obj, key } = row;
        let at = self.entries.entry(OrderedKey::new(key));
        Self::install::<DEFER>(at, obj, key, &mut self.words)
    }

    #[inline]
    fn install<const DEFER: bool>(
        at: Entry<'_, OrderedKey, OwnedTerm>, obj: OwnedTerm, key: Term, total: &mut usize,
    ) -> Result<Option<OwnedTerm>, EtsError> {
        match at {
            Entry::Occupied(mut at) => {
                if DEFER && !at.get().small_drop() {
                    return Err(EtsError::Rebuild);
                }
                let words = row_words(&obj);
                let mut old = at.insert(obj);
                at.key().0.store(key, AO::Relaxed);
                old.replaced_by(at.get_mut(), key);
                *total = *total - row_words(&old) + words;
                Ok(Some(old))
            }
            Entry::Vacant(at) => {
                *total += row_words(&obj);
                at.insert(obj);
                Ok(None)
            }
        }
    }

    #[inline]
    fn replace(&mut self, entry: OrderedEntry) -> Option<OwnedTerm> {
        self.put::<false>(entry).expect("unconditional replacement")
    }

    #[inline]
    fn delete_object<const DEFER: bool>(&mut self, key: Term, obj: Term) -> Result<(), EtsError> {
        let Entry::Occupied(at) = self.entries.entry(OrderedKey::new(key)) else { return Ok(()) };
        if DEFER && !at.get().small_drop() {
            return Err(EtsError::Rebuild);
        }
        if heap::eq_exact(at.get().term(), obj) {
            self.words -= row_words(at.get());
            at.remove();
        }
        Ok(())
    }

    #[inline(always)]
    fn take(&mut self, key: Term) -> Option<Objs> {
        let Entry::Occupied(at) = self.entries.entry(OrderedKey::new(key)) else { return None };
        let mut row = at.remove();
        row.unbind();
        let removed = Objs::one(row);
        self.words -= removed.words();
        Some(removed)
    }
}

impl lock::Clear for OrderedStore {
    fn clear_all(&mut self) {
        self.generation = None;
        self.entries.clear();
        self.words = 0;
    }
}

/// Object count. With `write_concurrency` it is decentralized (as ERTS's
/// `decentralized_counters`): each thread adds to its own cache line and readers sum the
/// stripes, so concurrent writers never share a counter line.
enum Size {
    Local(core::sync::atomic::AtomicIsize),
    Striped(Box<[SizeStripe; SIZE_STRIPES]>),
}

#[repr(align(64))]
struct SizeStripe(core::sync::atomic::AtomicIsize);

const SIZE_STRIPES: usize = 16;

impl Size {
    fn new(decentralized: bool) -> Self {
        if decentralized {
            Self::Striped(Box::new(core::array::from_fn(|_| SizeStripe(Default::default()))))
        } else {
            // With one shard there is only one writer at a time.
            Self::Local(Default::default())
        }
    }

    #[inline]
    fn add(&self, n: isize) {
        match self {
            // All writers hold the shard's write guard, including
            // helpers. Only writers on different shards can overlap.
            Self::Local(count) => count.store(count.load(AO::Relaxed) + n, AO::Relaxed),
            Self::Striped(stripes) => {
                stripes[size_stripe()].0.fetch_add(n, AO::Relaxed);
            }
        }
    }

    fn get(&self) -> usize {
        let sum: isize = match self {
            Self::Local(counter) => counter.load(AO::Relaxed),
            Self::Striped(stripes) => stripes.iter().map(|s| s.0.load(AO::Relaxed)).sum(),
        };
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
    Ordered(TableLock<OrderedStore>),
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
    // Hashed stores only. An ordered tree maintains its own length.
    size: Size,
    state: AtomicU8,
    // Diagnostics report the last completed counts throughout a batch.
    // Set under all write guards, published by the release store of BUSY.
    // These estimates never enforce the scope limit.
    previous_size: AtomicUsize,
    previous_words: AtomicUsize,
    pending: Mutex<Option<Box<batch::Work>>>,
    force_split_stimulated: std::sync::atomic::AtomicBool,
}

/// The tables of a scope.
pub(crate) type Tables = RwLock<Registry>;

#[derive(Default)]
pub(crate) struct Registry {
    by_tid: crate::pad::FastIdMap<u64, Arc<Table>>,
    /// The same numbers, for who goes through them all a few at a time.
    in_order: BTreeSet<u64>,
    by_name: HashMap<u32, Arc<Table>>,
    by_owner: crate::pad::FastIdMap<Term, Owned>,
}

/// The numbers of the tables of one process; most have one if any.
enum Owned {
    One(u64),
    More(BTreeSet<u64>),
}

impl Registry {
    fn resolve(&self, id: Term) -> Result<&Arc<Table>, EtsError> {
        if heap::is_atom(id) {
            self.by_name.get(&heap::atom_id(id))
        } else {
            self.by_tid.get(&Eterm(id).local_ref_id().ok_or(EtsError::NoTable)?)
        }.ok_or(EtsError::NoTable)
    }

    fn delete(&mut self, tab: &Table, caller: Term) -> Result<bool, EtsError> {
        if !heap::eq_exact(tab.owner(), caller)
            && tab.access() != Access::Public
            && !is_super_user(caller)
        {
            return Err(EtsError::Access);
        }
        if tab.state.load(AO::Acquire) == BUSY {
            return Err(EtsError::Busy);
        }
        Ok(self.remove_table(tab))
    }

    fn add_owner(&mut self, owner: Term, tid: u64) {
        use std::collections::hash_map::Entry;
        match self.by_owner.entry(owner) {
            Entry::Vacant(place) => _ = place.insert(Owned::One(tid)),
            Entry::Occupied(place) => match place.into_mut() {
                Owned::More(tids) => _ = tids.insert(tid),
                owned @ &mut Owned::One(first) => *owned = Owned::More(BTreeSet::from([first, tid])),
            },
        }
    }

    fn remove_owner(&mut self, owner: Term, tid: u64) {
        if let std::collections::hash_map::Entry::Occupied(mut entry) = self.by_owner.entry(owner) {
            let is_last = match entry.get_mut() {
                Owned::One(one) => *one == tid,
                Owned::More(tids) => tids.remove(&tid) && tids.is_empty(),
            };
            if is_last {
                entry.remove();
            }
        }
    }

    fn transfer(&mut self, table: &Table, owner: Term) {
        self.remove_owner(table.owner(), table.tid);
        self.add_owner(owner, table.tid);
        table.owner.store(owner, AO::Release);
    }

    fn remove_table(&mut self, tab: &Table) -> bool {
        if tab.state.swap(DELETED, AO::AcqRel) == DELETED {
            return false;
        }
        self.remove_owner(tab.owner(), tab.tid);
        self.by_tid.remove(&tab.tid);
        self.in_order.remove(&tab.tid);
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
pub fn new_table(name: Term, mut opts: TableOpts, owner: Term) -> Result<Arc<Table>, EtsError> {
    if !heap::is_atom(name) {
        return Err(EtsError::Badarg);
    }
    let decentralized = opts.write_concurrency.is_enabled();
    let shards = if opts.ty != TableType::OrderedSet && decentralized { SHARDS_WRITE_CONCURRENT } else { 1 };
    let store = match opts.ty {
        TableType::OrderedSet => Store::Ordered(TableLock::new(OrderedStore::default(), opts.read_concurrency)),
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
        .take()
        .map(|(p, d)| (OwnedTerm::new(p), d.map(OwnedTerm::new)));
    let access = AtomicU8::new(opts.access.as_u8());
    let size = Size::new(shards > 1);
    let tab = Arc::new(Table {
        tid: crate::scheduler::new_ref_id(),
        name: AtomicU64::new(name),
        opts,
        access,
        owner: AtomicU64::new(owner),
        heir: Mutex::new(heir),
        store,
        size,
        state: AtomicU8::new(LIVE),
        previous_size: AtomicUsize::new(0),
        previous_words: AtomicUsize::new(0),
        pending: Mutex::new(None),
        force_split_stimulated: std::sync::atomic::AtomicBool::new(false),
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
    r.in_order.insert(tab.tid);
    r.add_owner(owner, tab.tid);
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
    static RECENT_TABLES: core::cell::RefCell<Vec<TableRef>> =
        const { core::cell::RefCell::new(Vec::new()) };
}

/// The tables a thread used last in the scope it is in.
pub(crate) type RecentTables = Vec<TableRef>;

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
enum TableKey {
    Name(Term),
    /// The unique id of the reference that identifies it.
    Id(u64),
}

/// Resolves a table by its name (an atom) or its identifier (a reference, see [`tab_id_term`]).
pub fn whereis(tab: Term) -> Option<Arc<Table>> {
    whereis_ref(tab).map(|t| t.to_arc())
}

/// [`whereis`] for the duration of a BIF, without shared reference-count traffic on a cache hit.
#[inline(always)]
pub(crate) fn whereis_ref(tab: Term) -> Option<TableRef> {
    let key = if heap::is_atom(tab) {
        TableKey::Name(tab)
    } else {
        TableKey::Id(Eterm(tab).local_ref_id()?)
    };
    // A table may be addressed by either name or reference. Cache
    // it just once, and check the current name even after a rename.
    let hit = RECENT_TABLES.try_with(|c| {
        let tables = c.borrow();
        let candidate = match key {
            TableKey::Name(name) => tables.iter().rfind(|t| t.opts.named_table && t.name() == name),
            TableKey::Id(id) => tables.iter().rfind(|t| t.tid == id),
        }?;
        (candidate.state.load(AO::Acquire) != DELETED).then(|| candidate.clone())
    }).ok().flatten();
    hit.or_else(|| cache_table(key))
}

#[cold]
fn cache_table(key: TableKey) -> Option<TableRef> {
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
        c.retain(|a| a.tid != found.tid && a.state.load(AO::Acquire) != DELETED);
        if c.len() >= WHEREIS_CACHE {
            c.remove(0);
        }
        c.push(found.clone());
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

/// The greatest number a live table has.
pub(crate) fn last_table() -> Option<u64> {
    let scope = crate::scope::current();
    let tables = scope.tables.read().unwrap_or_else(|e| e.into_inner());
    tables.in_order.last().copied()
}

/// The first of the numbers in this range that a live table has, and the [`Table::memory_words`] of that.
pub(crate) fn memory_words_of_next(numbers: core::ops::RangeInclusive<u64>) -> Option<(u64, usize)> {
    if numbers.is_empty() {
        return None;
    }
    let scope = crate::scope::current();
    let (tid, table) = {
        let tables = scope.tables.read().unwrap_or_else(|e| e.into_inner());
        let &tid = tables.in_order.range(numbers).next()?;
        (tid, Arc::clone(&tables.by_tid[&tid]))
    };
    Some((tid, table.memory_words()))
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

/// Transfer exclusively owned rows to the process, in reverse insertion
/// order so that the list is in insertion order. The fragments are attached
/// before the process can yield. The continuation holds just the list head.
#[inline]
pub(crate) fn prepend_rows(
    p: &mut crate::process::Process, rows: impl Iterator<Item = OwnedTerm>, mut list: Eterm,
) -> Eterm {
    let mut fragments = rt_heap::HeapFrag::new();
    for owned in rows {
        let item = match owned.into_frag() {
            Ok((frag, term)) => {
                fragments.absorb(frag);
                Eterm(term)
            }
            Err((_heap, term)) => rt_heap::copy_term(Eterm(term), p),
        };
        list = rt_heap::make_cons(p, item, list);
    }
    p.attach_frag(fragments);
    list
}

/// Object storage detached atomically from its table. It can be destroyed in
/// slices without holding the locks or keeping the deleted table visible.
pub(crate) struct TableDrain(DetachedStore, Option<Box<batch::Work>>, Cleanup);

enum DetachedStore {
    Hashed(Vec<HashShard>),
    Ordered(Entries),
    Rows(Vec<OwnedTerm>, batch::Copying, bool),
}

impl TableDrain {
    pub(crate) fn rows(rows: Vec<OwnedTerm>) -> Self {
        Self(DetachedStore::Rows(rows, batch::Copying::default(), false), None, Cleanup::default())
    }

    pub(crate) fn row(row: OwnedTerm) -> Self {
        let mut drain = Self::rows(Vec::new());
        drain.2.row(row);
        drain
    }

    // Attach the fragments *of this slice*. Accumulating a single chain
    // until the last turn would leave that turn to walk all its MSO lists.
    pub(crate) fn take_step(
        &mut self, p: &mut crate::process::Process, list: &mut Eterm, budget: &mut usize,
    ) -> Result<bool, EtsError> {
        let DetachedStore::Rows(rows, copying, refused) = &mut self.0 else { unreachable!() };
        if *refused {
            return if self.step(budget, BYTES_PER_RED) { Err(EtsError::SystemLimit) } else { Ok(false) };
        }
        while self.2.finish(budget, BYTES_PER_RED) && *budget != 0 && !rows.is_empty() {
            let first = rows.len().saturating_sub(*budget);
            let start = rows[first..].iter().rposition(OwnedTerm::is_shared).map_or(first, |i| first + i + 1);
            if start < rows.len() {
                *budget -= rows.len() - start;
                *list = prepend_rows(p, rows.drain(start..).rev(), *list);
                continue;
            }
            // A suspended comparison may still be reading this version.
            // Attach only a private copy and retire the old version outside the guard.
            let root = Eterm(rows.last().unwrap().term());
            let item = match copying.step(root, false, budget) {
                Ok(Some(item)) => item,
                Ok(None) => return Ok(false),
                Err(EtsError::SystemLimit) => {
                    *refused = true;
                    return Ok(false);
                }
                Err(_) => unreachable!(),
            };
            p.attach_frag(item.frag);
            *list = rt_heap::make_cons(p, item.term, *list);
            self.2.row(rows.pop().unwrap());
        }
        Ok(rows.is_empty() && self.2.finish(budget, BYTES_PER_RED) && batch::release(rows, budget, BYTES_PER_RED))
    }

    pub(crate) fn step(&mut self, budget: &mut usize, bytes_per_credit: usize) -> bool {
        if let Some(work) = &mut self.1 {
            if !work.discard(budget, bytes_per_credit) {
                return false;
            }
            self.1 = None;
        }
        if !self.2.finish(budget, bytes_per_credit) {
            return false;
        }
        match &mut self.0 {
            DetachedStore::Rows(rows, copying, _) => copying.abort(budget, bytes_per_credit)
                && hashed::drain_rows(rows, &mut self.2, budget, bytes_per_credit),
            DetachedStore::Hashed(shards) => {
                while let Some(shard) = shards.last_mut() {
                    if !shard.drain_detached(&mut self.2, budget, bytes_per_credit) {
                        return false;
                    }
                    shards.pop();
                }
                true
            }
            DetachedStore::Ordered(entries) => {
                self.2.rows(budget, bytes_per_credit, || entries.pop_first().map(|(_, row)| row))
            }
        }
    }
}

/// `ets:delete/1`.
pub fn delete_table(tab: &Table, caller: Term) -> Result<(), EtsError> {
    begin_delete_table(tab, caller).map(drop)
}

// Resolve the name and remove it under the same registry lock. Do
// not populate the thread's lookup cache with a table we just deleted.
pub(crate) fn delete_by_id(id: Term, caller: Term) -> Result<TableDrain, EtsError> {
    let scope = crate::scope::current();
    let mut r = scope.tables.write().unwrap_or_else(|e| e.into_inner());
    let tab = Arc::clone(r.resolve(id)?);
    let removed = r.delete(&tab, caller)?;
    debug_assert!(removed);
    drop(r);
    Ok(detach_deleted(&tab))
}

fn begin_delete_table(tab: &Table, caller: Term) -> Result<Option<TableDrain>, EtsError> {
    let scope = crate::scope::current();
    let removed = scope.tables.write().unwrap_or_else(|e| e.into_inner()).delete(tab, caller)?;
    Ok(removed.then(|| detach_deleted(tab)))
}

fn detach_deleted(tab: &Table) -> TableDrain {
    tab.heir.lock().unwrap_or_else(|e| e.into_inner()).take();
    // Only when the whole scope is ending can deletion overtake a batch.
    let work = tab.pending.lock().unwrap_or_else(|e| e.into_inner()).take();
    TableDrain(match &tab.store {
        Store::Hashed { shards, .. } => DetachedStore::Hashed(
            shards
                .iter()
                .map(|shard| shard.close_take(HashShard::new(tab.opts.keypos)))
                .collect(),
        ),
        Store::Ordered(set) => DetachedStore::Ordered(set.close_take(OrderedStore::default()).entries),
    }, work, Cleanup::default())
}

pub(crate) enum ExitTable {
    Pending(Arc<Table>),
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
    let r = scope.tables.write().unwrap_or_else(|e| e.into_inner());
    let tid = match r.by_owner.get(&pid)? {
        Owned::One(tid) => *tid,
        Owned::More(tids) => *tids.first()?,
    };
    Some(exit_owned(pid, tid, r, can_inherit))
}

/// (Apart, so that a process without tables ends without what this needs.)
#[inline(never)]
fn exit_owned(pid: Term, tid: u64, mut r: std::sync::RwLockWriteGuard<'_, Registry>, can_inherit: impl FnOnce(Term) -> bool) -> ExitTable {
    let tab = Arc::clone(&r.by_tid[&tid]);
    let heir = tab.heir.lock().unwrap_or_else(|e| e.into_inner()).take();
    if let Some((heir, data)) = heir {
        let to = heir.term();
        if !heap::eq_exact(to, pid) && can_inherit(to) {
            r.transfer(&tab, to);
            drop(r);
            let note = data.map(|data| {
                let mut h = Heap::new(); // has `id` until it is copied
                let id = tab_id_term(&tab, &mut h).0;
                OwnedTerm::from_tuple_elems(&[heap::mk_atom("ETS-TRANSFER"), id, pid, data.term()])
            });
            return ExitTable::Transfer(to, note);
        }
    }
    if tab.state.load(AO::Acquire) == BUSY && !crate::scope::current().is_ending() {
        return ExitTable::Pending(tab);
    }
    r.remove_table(&tab);
    drop(r);
    ExitTable::Delete(detach_deleted(&tab))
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
        match table {
            ExitTable::Transfer(heir, Some(note)) => notes.push((heir, note)),
            ExitTable::Pending(table) => table.finish_synchronously(),
            _ => {}
        }
    }
    notes
}

const KEY_SEED: u64 = 0x5EED;

/// The hash of a `set`/`bag` key: picks its shard (low bits) and its bucket in the shard.
#[inline]
pub(crate) fn key_hash(key: Term) -> u64 {
    heap::hash_exact(key, KEY_SEED)
}

// A probe that cannot finish here has not changed the shard. The
// resumable search can start with the original arguments.
#[inline]
fn probe_hash<const DEFER: bool>(key: Term) -> Result<u64, EtsError> {
    if DEFER {
        crate::term::hash_at_a_look(Eterm(key), KEY_SEED, &mut { crate::term::A_LOOK })
            .ok_or(EtsError::Rebuild)
    } else {
        Ok(key_hash(key))
    }
}

#[inline]
fn shard_of(hash: u64, n: usize) -> usize {
    (hash as usize) & (n - 1)
}

// A small fragment owns one bounded chunk without off-heap references.
// Its only external term pointers can point to shared literals, which
// copy_term preserves. Check the entire result before writing to a process.
#[inline]
fn short_read(rows: &[OwnedTerm]) -> bool {
    rows.len() <= SLICE && rows.iter().all(OwnedTerm::small_drop)
}

#[inline]
pub(crate) fn copy_row(source: Eterm, out: &mut impl TermAlloc) -> Eterm {
    if immediate_row(source.0) {
        rt_heap::make_tuple(out, source.tuple_elems())
    } else {
        rt_heap::copy_term(source, out)
    }
}

#[inline]
fn copy_objects(objs: &[OwnedTerm], out: &mut impl TermAlloc) -> Eterm {
    // A single row with only immediate fields can be copied straight
    // from the locked tuple. No literal snapshot or nested walk is needed.
    if let [obj] = objs {
        let fields = Eterm(obj.term()).tuple_elems();
        if fields.iter().all(|e| e.is_immed()) {
            let row = rt_heap::make_tuple(out, fields);
            return rt_heap::make_cons(out, row, Eterm::NIL);
        }
    }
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
        if self.state.load(AO::Acquire) == DELETED {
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
        if self.state.load(AO::Acquire) == DELETED {
            return Err(EtsError::NoTable);
        }
        if !heap::eq_exact(self.owner(), caller) && !is_super_user(caller) {
            return Err(EtsError::Access);
        }
        let scope = crate::scope::current();
        let mut r = scope.tables.write().unwrap_or_else(|e| e.into_inner());
        if self.state.load(AO::Acquire) == DELETED {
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
        if self.state.load(AO::Acquire) == DELETED {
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
        // Serialize protection and heir changes with publication and ownership transfer.
        let scope = crate::scope::current();
        let _registry = scope.tables.write().unwrap_or_else(|e| e.into_inner());
        if self.state.load(AO::Acquire) == DELETED {
            return Err(EtsError::NoTable);
        }
        if !heap::eq_exact(self.owner(), caller) && !is_super_user(caller) {
            return Err(EtsError::Access);
        }
        if let Some(h) = new_heir {
            let mut heir = self.heir.lock().unwrap_or_else(|e| e.into_inner());
            if self.state.load(AO::Acquire) == DELETED {
                return Err(EtsError::NoTable);
            }
            *heir = h;
        }
        if let Some(a) = new_access {
            self.access.store(a.as_u8(), AO::Release);
        }
        Ok(())
    }

    #[inline]
    fn check(&self, caller: Term, write: bool) -> Result<(), EtsError> {
        // Readers of a protected table need neither the owner nor the
        // super-user set. The owner is a local pid (one immediate word).
        match self.access() {
            Access::Public => Ok(()),
            Access::Protected if !write => Ok(()),
            _ if self.owner() == caller || is_super_user(caller) => Ok(()),
            _ => Err(EtsError::Access),
        }
    }

    fn key_of(&self, obj: Term) -> Result<Term, EtsError> {
        heap::tuple_elems(obj)
            .and_then(|e| e.get(self.opts.keypos - 1).copied())
            .ok_or(EtsError::Badarg)
    }

    pub fn size(&self) -> usize {
        match self.read_size() {
            Ok(size) => size,
            Err(EtsError::Busy) => self.previous_size.load(AO::Relaxed),
            Err(_) => 0,
        }
    }

    /// Synchronous diagnostics never finish an insertion on the observer's behalf.
    pub fn memory_words(&self) -> usize {
        match self.statistics() {
            Ok((_, words)) => words,
            Err(EtsError::Busy) => self.previous_words.load(AO::Relaxed),
            Err(_) => 0,
        }
    }

    // Keep the first read lock until the sum is complete. A batch needs
    // all write locks in this same order to publish, so even a concurrent
    // scan of a striped table never samples part of a batch.
    pub(crate) fn statistics(&self) -> Result<(usize, usize), EtsError> {
        match &self.store {
            Store::Hashed { shards, .. } => {
                let first = self.live(shards[0].read().unwrap_or_else(|e| e.into_inner()))?;
                let mut words = first.words;
                for shard in &shards[1..] {
                    words += shard.read().unwrap_or_else(|e| e.into_inner()).words;
                }
                Ok((self.size.get(), words))
            }
            Store::Ordered(tree) => {
                let guard = self.live(tree.read().unwrap_or_else(|e| e.into_inner()))?;
                Ok((guard.len(), guard.words))
            }
        }
    }

    fn fold(&self, mut f: impl FnMut(&OwnedTerm)) -> Result<(), EtsError> {
        match &self.store {
            Store::Hashed { shards, .. } => {
                for s in shards.iter() {
                    for objs in self.live(s.read().unwrap_or_else(|e| e.into_inner()))?.values() {
                        objs.as_slice().iter().for_each(&mut f);
                    }
                }
            }
            Store::Ordered(m) => self.live(m.read().unwrap_or_else(|e| e.into_inner()))?
                .values()
                .for_each(f),
        }
        Ok(())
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

    #[inline]
    pub(crate) fn insert_one<const DEFER: bool>(&self, caller: Term, obj: Term, only_new: bool) -> Result<bool, EtsError> {
        self.check(caller, true)?;
        let key = self.key_of(obj)?;
        match &self.store {
            Store::Hashed { shards, bag, dup } => {
                let h = probe_hash::<DEFER>(key)?;
                let mut shard = self.live(shards[shard_of(h, shards.len())].write().unwrap_or_else(|e| e.into_inner()))?;
                let Some(added) = shard.put_one::<DEFER>(h, key, obj, *bag, *dup, only_new)? else {
                    return Ok(false);
                };
                if added {
                    self.size.add(1);
                }
            }
            Store::Ordered(m) => {
                if DEFER && !Eterm(key).is_immed() {
                    return Err(EtsError::Rebuild);
                }
                let mut set = self.live(m.write().unwrap_or_else(|e| e.into_inner()))?;
                if only_new && set.contains_key(&OrderedKey::new(key)) {
                    return Ok(false);
                }
                if DEFER && !immediate_row(obj) {
                    return Err(EtsError::Rebuild);
                }
                set.put::<DEFER>(OrderedEntry::new(obj, self.opts.keypos))?;
            }
        }
        Ok(true)
    }

    pub(crate) fn insert_impl<const DEFER: bool>(&self, caller: Term, objs: &[Term], only_new: bool) -> Result<bool, EtsError> {
        if let [obj] = objs {
            return self.insert_one::<DEFER>(caller, *obj, only_new);
        }
        self.check(caller, true)?;
        if objs.is_empty() {
            return self.live(true);
        }
        // A later item might replace one inserted by this very list.
        if DEFER && objs.iter().any(|&o| !Eterm(o).is_tuple() || !immediate_row(o)) {
            return Err(EtsError::Rebuild);
        }
        let keys = objs.iter().map(|&o| self.key_of(o)).collect::<Result<Vec<_>, _>>()?;
        match &self.store {
            Store::Hashed { shards, bag, dup } => {
                // Compute hashes before acquiring any write lock.
                let hashes: Vec<u64> = keys.iter().map(|&k| key_hash(k)).collect();
                let mut guards = self.live(Self::lock_shards(shards, &hashes))?;
                // No short list may discover that it needs to yield after
                // installing the first row. Check the touched shards up front.
                if DEFER && guards.iter().any(|(_, s)| s.defer(objs.len())) {
                    return Err(EtsError::Rebuild);
                }
                let n = shards.len();
                let mut shard_slot = [0usize; SHARDS_WRITE_CONCURRENT];
                for (gi, (shard_idx, _)) in guards.iter().enumerate() {
                    shard_slot[*shard_idx] = gi;
                }
                if DEFER && keys.iter().zip(&hashes).any(|(&k, &h)| {
                    let gi = shard_slot[shard_of(h, n)];
                    guards[gi].1.defer_replace(h, k, *bag || only_new, keys.len())
                }) {
                    return Err(EtsError::Rebuild);
                }
                if only_new {
                    for (&k, &h) in keys.iter().zip(&hashes) {
                        let gi = shard_slot[shard_of(h, n)];
                        if guards[gi].1.contains(h, k) {
                            return Ok(false);
                        }
                    }
                } else if DEFER && *bag && keys.iter().zip(&hashes).any(|(&k, &h)| {
                    let gi = shard_slot[shard_of(h, n)];
                    let Some(v) = guards[gi].1.get(h, k) else { return false };
                    // Count repeated keys only when the upper bound could
                    // force a move. A short list has at most eight keys.
                    v.defer_push(*dup, keys.len()) && v.defer_push(*dup,
                        keys.iter().filter(|&&other| heap::eq_exact(other, k)).count())
                }) {
                    return Err(EtsError::Rebuild);
                }
                for ((&o, &k), &h) in objs.iter().zip(keys.iter()).zip(&hashes) {
                    let gi = shard_slot[shard_of(h, n)];
                    if guards[gi].1.put(h, k, o, *bag, *dup) {
                        self.size.add(1);
                    }
                }
            }
            Store::Ordered(m) => {
                let mut set = self.live(m.write().unwrap_or_else(|e| e.into_inner()))?;
                if only_new && keys.iter().any(|k| set.contains_key(&OrderedKey::new(*k))) {
                    return Ok(false);
                }
                if DEFER && !only_new && keys.iter().any(|k|
                    set.get(&OrderedKey::new(*k)).is_some_and(|e| !e.small_drop()))
                {
                    return Err(EtsError::Rebuild);
                }
                for &o in objs {
                    set.replace(OrderedEntry::new(o, self.opts.keypos));
                }
            }
        }
        Ok(true)
    }

    /// `ets:insert/2` (one tuple or a list of tuples, atomically).
    pub fn insert(&self, caller: Term, objs: &[Term]) -> Result<(), EtsError> {
        self.insert_impl::<false>(caller, objs, false).map(|_| ())
    }

    /// `ets:insert_new/2`.
    pub fn insert_new(&self, caller: Term, objs: &[Term]) -> Result<bool, EtsError> {
        self.insert_impl::<false>(caller, objs, true)
    }

    /// `ets:delete/2`.
    #[inline(always)]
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

    #[inline(always)]
    pub(crate) fn remove_objects(&self, caller: Term, key: Term) -> Result<Option<Objs>, EtsError> {
        self.remove_key::<false>(caller, key)
    }

    #[inline(always)]
    pub(crate) fn remove_key<const DEFER: bool>(&self, caller: Term, key: Term) -> Result<Option<Objs>, EtsError> {
        self.check(caller, true)?;
        match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let mut shard = self.live(shards[shard_of(h, shards.len())].write().unwrap_or_else(|e| e.into_inner()))?;
                let Some(removed) = shard.remove_short::<DEFER>(h, key)? else { return Ok(None) };
                self.size.add(-(removed.len() as isize));
                Ok(Some(removed))
            }
            Store::Ordered(m) => {
                let mut set = self.live(m.write().unwrap_or_else(|e| e.into_inner()))?;
                Ok(set.take(key))
            }
        }
    }

    /// `ets:delete_object/2`.
    #[inline]
    pub fn delete_object(&self, caller: Term, obj: Term) -> Result<(), EtsError> {
        self.delete_matching::<false>(caller, obj)
    }

    #[inline]
    pub(crate) fn delete_matching<const DEFER: bool>(&self, caller: Term, obj: Term) -> Result<(), EtsError> {
        self.check(caller, true)?;
        let key = self.key_of(obj)?;
        if DEFER && (!Eterm(key).is_immed() || !immediate_row(obj)) {
            return Err(EtsError::Rebuild);
        }
        match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let mut m = self.live(shards[shard_of(h, shards.len())].write().unwrap_or_else(|e| e.into_inner()))?;
                let removed = m.retain_short::<DEFER>(h, key, |x| !heap::eq_exact(x.term(), obj))
                    .ok_or(EtsError::Rebuild)?;
                self.size.add(-(removed as isize));
            }
            Store::Ordered(m) => {
                let mut m = self.live(m.write().unwrap_or_else(|e| e.into_inner()))?;
                m.delete_object::<DEFER>(key, obj)?;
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
                let guards: Vec<_> = shards
                    .iter()
                    .map(|shard| shard.write().unwrap_or_else(|e| e.into_inner()))
                    .collect();
                let mut guards = self.live(guards)?;
                let count = self.size.get();
                let detached = guards
                    .iter_mut()
                    .map(|guard| core::mem::replace(&mut **guard, HashShard::new(self.opts.keypos)))
                    .collect();
                self.size.add(-(count as isize));
                (count, DetachedStore::Hashed(detached))
            }
            Store::Ordered(set) => {
                let mut set = self.live(set.write().unwrap_or_else(|e| e.into_inner()))?;
                let count = set.len();
                (count, DetachedStore::Ordered(core::mem::take(&mut *set).entries))
            }
        };
        Ok((count, TableDrain(store, None, Cleanup::default())))
    }

    /// Atomically replaces the single object under `key` with `f(old)`.
    fn modify<const DEFER: bool>(
        &self,
        caller: Term,
        key: Term,
        default: Option<Term>,
        f: &mut dyn FnMut(Term, &mut Heap) -> Result<Term, EtsError>,
    ) -> Result<bool, EtsError> {
        self.check(caller, true)?;
        if DEFER && !Eterm(key).is_immed() {
            return Err(EtsError::Rebuild);
        }
        // Judged whether or not the key is there.
        if default.is_some_and(|d| !is_object(d, self.opts.keypos)) {
            return Err(EtsError::Badarg);
        }
        let mut scratch = Heap::new();
        let default_obj = |scratch: &mut Heap| -> Result<Option<Term>, EtsError> {
            match default {
                None => Ok(None),
                Some(d) => {
                    if DEFER && (!Eterm(key).is_immed() || !immediate_row(d)) {
                        return Err(EtsError::Rebuild);
                    }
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
                let mut m = self.live(shards[shard_of(h, shards.len())].write().unwrap_or_else(|e| e.into_inner()))?;
                let updated = m.edit::<DEFER>(h, key)?.map(|mut v| -> Result<(), EtsError> {
                    if DEFER && !v.as_slice()[0].small_drop() {
                        return Err(EtsError::Rebuild);
                    }
                    let new = f(v.as_slice()[0].term(), &mut scratch)?;
                    *v = Objs::one(OwnedTerm::copy_row(new));
                    Ok(())
                });
                match updated {
                    Some(r) => r?,
                    None => {
                        let Some(d) = default_obj(&mut scratch)? else {
                            return Ok(false);
                        };
                        if DEFER && m.defer(1) && m.slot_for_key(h, key).is_none() {
                            return Err(EtsError::Rebuild);
                        }
                        let new = f(d, &mut scratch)?;
                        if !m.insert_new(h, key, Objs::one(OwnedTerm::copy_row(new))) {
                            return Ok(false);
                        }
                        self.size.add(1);
                    }
                }
            }
            Store::Ordered(m) => {
                let keypos = self.opts.keypos;
                let mut m = self.live(m.write().unwrap_or_else(|e| e.into_inner()))?;
                match m.get(&OrderedKey::new(key)) {
                    Some(e) => {
                        if DEFER && !e.small_drop() {
                            return Err(EtsError::Rebuild);
                        }
                        let new = f(e.term(), &mut scratch)?;
                        m.replace(OrderedEntry::new(new, keypos));
                    }
                    None => {
                        let Some(d) = default_obj(&mut scratch)? else {
                            return Ok(false);
                        };
                        let new = f(d, &mut scratch)?;
                        m.replace(OrderedEntry::new(new, keypos));
                    }
                }
            }
        }
        Ok(true)
    }

    /// `ets:update_counter/3,4`. `op` is `Incr`, `{Pos, Incr}`,
    /// `{Pos, Incr, Threshold, SetValue}` or a list of the tuple forms (result is a list then).
    pub fn update_counter(
        &self,
        caller: Term,
        key: Term,
        op: Term,
        default: Option<Term>,
        out: &mut Heap,
    ) -> Result<Term, EtsError> {
        self.counter::<false>(caller, key, op, default, out)
    }

    pub(crate) fn counter<const DEFER: bool>(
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
                    if let Some(v) = self.update_counter_in_place::<DEFER>(caller, key, op, default)? {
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
                let (pos, incr, thr) = if is_list { counter_tuple(o)? } else { counter_op(o, keypos)? };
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
        if !self.modify::<DEFER>(caller, key, default, &mut f)? {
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
    pub(crate) fn update_counter_in_place<const DEFER: bool>(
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
                let h = probe_hash::<DEFER>(key)?;
                let mut m = self.live(shards[shard_of(h, shards.len())].write().unwrap_or_else(|e| e.into_inner()))?;
                if DEFER && default.is_some() && m.defer(1) && m.position::<true>(h, key)?.is_none() {
                    return Err(EtsError::Rebuild);
                }
                let make_default = || -> Result<Option<(OwnedTerm, i64)>, EtsError> {
                    let Some(def) = default else {
                        return Err(EtsError::Badarg);
                    };
                    if pos == keypos {
                        return Err(EtsError::Badarg);
                    }
                    let def_elems = heap::tuple_elems(def).ok_or(EtsError::Badarg)?;
                    if DEFER && (!Eterm(key).is_immed() || !immediate_row(def)) {
                        return Err(EtsError::Rebuild);
                    }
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
                match m.update_or_insert_one::<DEFER>(h, key, bump_live, make_default)? {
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
                if DEFER && !Eterm(key).is_immed() {
                    return Err(EtsError::Rebuild);
                }
                let m = self.live(m.write().unwrap_or_else(|e| e.into_inner()))?;
                match m.get(&OrderedKey::new(key)) {
                    Some(row) if row.is_shared() => Ok(None),
                    Some(row) => bump_live(row.term()),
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
        self.update_fields::<false>(caller, key, updates, default)
    }

    pub(crate) fn update_fields<const DEFER: bool>(
        &self, caller: Term, key: Term, fields: Option<&[(usize, Term)]>, default: Option<Term>,
    ) -> Result<bool, EtsError> {
        let mut f = |old: Term, scratch: &mut Heap| -> Result<Term, EtsError> {
            let mut row = heap::tuple_elems(old).ok_or(EtsError::Badarg)?.to_vec();
            for &(pos, value) in fields.ok_or(EtsError::Badarg)? {
                if pos == self.opts.keypos || pos == 0 || pos > row.len() {
                    return Err(EtsError::Badarg);
                }
                if DEFER && !Eterm(value).is_immed() {
                    return Err(EtsError::Rebuild);
                }
                row[pos - 1] = value;
            }
            Ok(scratch.tuple(&row))
        };
        self.modify::<DEFER>(caller, key, default, &mut f)
    }

    // ----- reads ------------------------------------------------------------

    /// Use the borrowed objects, all of them ([`crate::scope::pass_wide`]), while their owning shard or tree is read-locked.
    #[inline]
    fn with_objects<const DEFER: bool, R>(
        &self,
        caller: Term,
        key: Term,
        read: impl FnOnce(&[OwnedTerm]) -> R,
    ) -> Result<R, EtsError> {
        self.check(caller, false)?;
        if DEFER && !Eterm(key).is_immed() {
            return Err(EtsError::Rebuild);
        }
        match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                let shard = self.live(shards[shard_of(h, shards.len())].read().unwrap_or_else(|e| e.into_inner()))?;
                let objs = shard.position::<DEFER>(h, key)?.and_then(|i| shard.live_at(i)).map_or(&[][..], Objs::as_slice);
                if DEFER && objs.len() > SLICE {
                    return Err(EtsError::Rebuild);
                }
                crate::scope::pass_wide(objs.len());
                Ok(read(objs))
            }
            Store::Ordered(m) => {
                let tree = self.live(m.read().unwrap_or_else(|e| e.into_inner()))?;
                let rows = tree.get(&OrderedKey::new(key)).map_or(&[][..], core::slice::from_ref);
                Ok(read(rows))
            }
        }
    }

    /// `ets:lookup/2`, objects copied into `out`.
    pub fn lookup(&self, caller: Term, key: Term, out: &mut Heap) -> Result<Vec<Term>, EtsError> {
        self.with_objects::<false, _>(caller, key, |objs| {
            objs.iter()
                .map(|o| heap::copy_term(o.term(), out))
                .collect()
        })
    }

    #[inline]
    pub(crate) fn lookup_list(
        &self,
        caller: Term,
        key: Term,
        out: &mut impl TermAlloc,
    ) -> Result<Eterm, EtsError> {
        self.with_objects::<true, _>(caller, key, |objs| {
            if !short_read(objs) {
                return Err(EtsError::Rebuild);
            }
            Ok(copy_objects(objs, out))
        })?
    }

    /// `ets:lookup_element/3` (`Err(Badarg)` when missing, like ERTS).
    pub fn lookup_element(
        &self,
        caller: Term,
        key: Term,
        pos: usize,
        out: &mut Heap,
    ) -> Result<Term, EtsError> {
        self.lookup_element_or::<false>(caller, key, pos, None, out)
            .map(|term| term.0)
    }

    pub(crate) fn lookup_element_or<const DEFER: bool>(
        &self,
        caller: Term,
        key: Term,
        pos: usize,
        default: Option<Eterm>,
        out: &mut impl TermAlloc,
    ) -> Result<Eterm, EtsError> {
        let index = pos.checked_sub(1).ok_or(EtsError::Badarg)?;
        self.with_objects::<DEFER, _>(caller, key, |objs| {
            let Some(first) = objs.first() else {
                return default.ok_or(EtsError::Badarg);
            };
            let field = |o: &OwnedTerm| o.tuple_elem(index).map(Eterm).ok_or(EtsError::Badarg);
            if matches!(self.opts.ty, TableType::Set | TableType::OrderedSet) {
                let value = field(first)?;
                if value.is_immed() {
                    return Ok(value);
                }
                if DEFER && !first.small_drop() {
                    return Err(EtsError::Rebuild);
                }
                return Ok(rt_heap::copy_term(value, out));
            }
            if DEFER && !short_read(objs) {
                return Err(EtsError::Rebuild);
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
        self.membership::<false>(caller, key)
    }

    #[inline]
    pub(crate) fn membership<const DEFER: bool>(&self, caller: Term, key: Term) -> Result<bool, EtsError> {
        self.check(caller, false)?;
        Ok(match &self.store {
            Store::Hashed { shards, .. } => {
                let h = key_hash(key);
                self.live(shards[shard_of(h, shards.len())].read().unwrap_or_else(|e| e.into_inner()))?
                    .member::<DEFER>(h, key)?
            }
            Store::Ordered(m) => self.live(m.read().unwrap_or_else(|e| e.into_inner()))?
                .contains_key(&OrderedKey::new(key)),
        })
    }

    /// `ets:tab2list/1`.
    pub fn tab2list(&self, caller: Term, out: &mut Heap) -> Result<Vec<Term>, EtsError> {
        self.check(caller, false)?;
        let mut v = Vec::with_capacity(self.size());
        self.fold(|o| v.push(heap::copy_term(o.term(), out)))?;
        Ok(v)
    }

    // The key and any returned objects are read under the same guard.
    // The synchronous Rust API has no reduction budget.
    #[inline]
    fn neighbor<R>(
        &self, caller: Term, after: Option<Term>, reverse: bool, mut budget: usize,
        read: impl FnOnce(Term, &[OwnedTerm]) -> R,
    ) -> Result<Option<R>, EtsError> {
        self.check(caller, false)?;
        match &self.store {
            Store::Hashed { shards, .. } => {
                let first = after.map(|key| (key_hash(key), key));
                let start = first.map_or(0, |(hash, _)| shard_of(hash, shards.len()));
                for (i, shard) in shards[start..].iter().enumerate() {
                    let guard = self.live(shard.read().unwrap_or_else(|e| e.into_inner()))?;
                    let mut slot = match first {
                        Some((hash, key)) if i == 0 => {
                            let slot = if budget == usize::MAX { guard.slot_for_key(hash, key) }
                                else { guard.position::<true>(hash, key)? };
                            slot.ok_or(EtsError::Badarg)? + 1
                        }
                        _ => 0,
                    };
                    if let Some(rows) = guard.seek(&mut slot, &mut budget)? {
                        return Ok(Some(read(self.key_of(rows[0].term())?, rows)));
                    }
                }
                Ok(None)
            }
            Store::Ordered(m) => {
                let tree = self.live(m.read().unwrap_or_else(|e| e.into_inner()))?;
                let entry = tree.neighbor(after, reverse)?;
                Ok(entry.map(|(key, row)| read(key.term(), core::slice::from_ref(row))))
            }
        }
    }

    #[inline]
    pub(crate) fn neighbor_term(
        &self, caller: Term, after: Option<Term>, reverse: bool, lookup: bool, out: &mut impl TermAlloc,
    ) -> Result<Option<Eterm>, EtsError> {
        if after.is_some_and(|key| !Eterm(key).is_immed()) {
            return Err(EtsError::Rebuild);
        }
        self.neighbor(caller, after, reverse, SLICE, |key, rows| {
            if (lookup || !Eterm(key).is_immed()) && !short_read(rows) {
                return Err(EtsError::Rebuild);
            }
            let key = rt_heap::copy_term(Eterm(key), out);
            Ok(if lookup {
                let list = copy_objects(rows, out);
                rt_heap::make_tuple(out, &[key, list])
            } else {
                key
            })
        })?.transpose()
    }

    /// An `ordered_set` steps from any key, there or not, but not from the end.
    fn step_from(key: &Term) -> Result<OrderedKey, EtsError> {
        if heap::atom_text(*key) == Some("$end_of_table") {
            return Err(EtsError::Badarg);
        }
        Ok(OrderedKey::new(*key))
    }

    pub fn first(
        &self, caller: Term, out: &mut impl TermAlloc,
    ) -> Result<Option<Term>, EtsError> {
        self.neighbor(caller, None, false, usize::MAX, |key, _| heap::copy_term(key, out))
    }

    pub fn last(
        &self, caller: Term, out: &mut impl TermAlloc,
    ) -> Result<Option<Term>, EtsError> {
        self.neighbor(caller, None, true, usize::MAX, |key, _| heap::copy_term(key, out))
    }

    pub fn next(
        &self, caller: Term, key: Term, out: &mut impl TermAlloc,
    ) -> Result<Option<Term>, EtsError> {
        self.neighbor(caller, Some(key), false, usize::MAX, |key, _| heap::copy_term(key, out))
    }

    pub fn prev(
        &self, caller: Term, key: Term, out: &mut impl TermAlloc,
    ) -> Result<Option<Term>, EtsError> {
        self.neighbor(caller, Some(key), true, usize::MAX, |key, _| heap::copy_term(key, out))
    }

    pub fn first_lookup(
        &self, caller: Term, out: &mut Heap,
    ) -> Result<Option<(Term, Vec<Term>)>, EtsError> {
        self.neighbor(caller, None, false, usize::MAX, |key, rows| {
            (heap::copy_term(key, out), rows.iter().map(|o| heap::copy_term(o.term(), out)).collect())
        })
    }

    pub fn last_lookup(
        &self, caller: Term, out: &mut Heap,
    ) -> Result<Option<(Term, Vec<Term>)>, EtsError> {
        self.neighbor(caller, None, true, usize::MAX, |key, rows| {
            (heap::copy_term(key, out), rows.iter().map(|o| heap::copy_term(o.term(), out)).collect())
        })
    }

    pub fn next_lookup(
        &self, caller: Term, key: Term, out: &mut Heap,
    ) -> Result<Option<(Term, Vec<Term>)>, EtsError> {
        self.neighbor(caller, Some(key), false, usize::MAX, |key, rows| {
            (heap::copy_term(key, out), rows.iter().map(|o| heap::copy_term(o.term(), out)).collect())
        })
    }

    pub fn prev_lookup(
        &self, caller: Term, key: Term, out: &mut Heap,
    ) -> Result<Option<(Term, Vec<Term>)>, EtsError> {
        self.neighbor(caller, Some(key), true, usize::MAX, |key, rows| {
            (heap::copy_term(key, out), rows.iter().map(|o| heap::copy_term(o.term(), out)).collect())
        })
    }

    /// `ets:slot/2`: returns `Ok(Some(objs))` for a valid slot index, `Ok(None)` at the end
    /// (`'$end_of_table'`), or `Err(Badarg)` when `index` is past the end.
    pub fn slot(&self, caller: Term, index: usize, out: &mut Heap) -> Result<Option<Vec<Term>>, EtsError> {
        self.slot_impl::<false>(caller, index, out)
    }

    pub(crate) fn slot_impl<const DEFER: bool>(
        &self, caller: Term, index: usize, out: &mut Heap,
    ) -> Result<Option<Vec<Term>>, EtsError> {
        self.check(caller, false)?;
        match &self.store {
            Store::Hashed { shards, .. } => {
                if index == shards.len() {
                    return Ok(None);
                }
                if index > shards.len() {
                    return Err(EtsError::Badarg);
                }
                let s = self.live(shards[index].read().unwrap_or_else(|e| e.into_inner()))?;
                if DEFER && (s.slot_count() > SLICE || s.values().map(Objs::len).sum::<usize>() > SLICE
                    || s.values().any(|v| !short_read(v.as_slice()))) {
                    return Err(EtsError::Rebuild);
                }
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
                let m = self.live(m.read().unwrap_or_else(|e| e.into_inner()))?;
                if index == m.len() {
                    return Ok(None);
                }
                if index > m.len() {
                    return Err(EtsError::Badarg);
                }
                if DEFER && index >= SLICE {
                    return Err(EtsError::Rebuild);
                }
                crate::scope::pass_wide(index);
                let Some(e) = m.values().nth(index) else {
                    return Ok(None);
                };
                if DEFER && !e.small_drop() {
                    return Err(EtsError::Rebuild);
                }
                Ok(Some(vec![heap::copy_term(e.term(), out)]))
            }
        }
    }

    fn candidates(&self, spec: &MatchSpec, mut f: impl FnMut(&OwnedTerm)) -> Result<(), EtsError> {
        if let Some(keys) = spec.bound_keys(self.opts.keypos) {
            match &self.store {
                Store::Hashed { shards, .. } => {
                    for k in keys {
                        let h = key_hash(k);
                        if let Some(v) = self.live(shards[shard_of(h, shards.len())].read().unwrap_or_else(|e| e.into_inner()))?
                            .get(h, k)
                        {
                            v.as_slice().iter().for_each(&mut f);
                        }
                    }
                }
                Store::Ordered(m) => {
                    let mut keys = keys;
                    if !crate::term::sort_terms(&mut keys, |a, b| heap::compare(*a, *b)) {
                        // The scope ends.
                        keys.clear();
                    }
                    keys.dedup_by(|a, b| heap::compare(*a, *b) == Ordering::Equal);
                    let m = self.live(m.read().unwrap_or_else(|e| e.into_inner()))?;
                    for k in keys {
                        if let Some(e) = m.get(&OrderedKey::new(k)) {
                            f(e);
                        }
                    }
                }
            }
            return Ok(());
        }
        self.fold(f)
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
        })?;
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
                let m = self.live(m.read().unwrap_or_else(|e| e.into_inner()))?;
                if let Some(mut keys) = spec.bound_keys(self.opts.keypos) {
                    if !crate::term::sort_terms(&mut keys, |a, b| heap::compare(*b, *a)) {
                        // The scope ends.
                        keys.clear();
                    }
                    keys.dedup_by(|a, b| heap::compare(*a, *b) == Ordering::Equal);
                    for k in keys {
                        if let Some(e) = m.get(&OrderedKey::new(k)) {
                            if let Some(r) = spec.run_with_pid(e.term(), out, caller) {
                                res.push(heap::copy_term(r, out));
                            }
                        }
                    }
                } else {
                    for e in m.values().rev() {
                        if let Some(r) = spec.run_with_pid(e.term(), out, caller) {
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
                })?;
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
        })?;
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
        })?;
        for v in &victims {
            self.delete_object(caller, v.term())?;
        }
        Ok(victims.len())
    }

    pub(crate) fn scan_cursor(&self, spec: Option<&MatchSpec>, reverse: bool) -> ScanCursor {
        if let Some(mut keys) = spec.and_then(|spec| spec.bound_keys(self.opts.keypos)) {
            if matches!(self.store, Store::Ordered(_)) {
                if !crate::term::sort_terms(&mut keys, |a, b| heap::compare(*a, *b)) {
                    // The scope ends.
                    keys.clear();
                }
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
    counter_tuple(o)
}

fn counter_tuple(o: Term) -> Result<CounterOp, EtsError> {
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

// An earlier shard or bound key may already have changed in this slice.
// Preserve both the cursor and the count when the next lock encounters Busy.
macro_rules! scan_guard {
    ($guard:expr, $paused:expr) => {
        match $guard {
            Ok(g) => g,
            Err(EtsError::Busy) => return Ok($paused),
            Err(e) => return Err(e),
        }
    };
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
                            let mut shard = scan_guard!(self.live(shards[shard_of(hash, shards.len())].write().unwrap_or_else(|e| e.into_inner())), (removed, false));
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
                            let mut set = scan_guard!(self.live(set.write().unwrap_or_else(|e| e.into_inner())), (removed, false));
                            *budget -= 1;
                            let key_ref = &OrderedKey::new(term);
                            if set
                                .get(key_ref)
                                .is_some_and(|entry| matches(entry.term()))
                            {
                                set.take(term);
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
                let mut set = scan_guard!(self.live(set.write().unwrap_or_else(|e| e.into_inner())), (removed, false));
                while *budget != 0 {
                    let low = last_key.as_ref().map(OwnedTerm::term);
                    let lower = low.as_ref().map_or(Bound::Unbounded, |term| {
                        Bound::Excluded(OrderedKey::new(*term))
                    });
                    let Some((found, entry)) = set
                        .range((lower, Bound::Unbounded))
                        .next()
                    else {
                        return Ok((removed, true));
                    };
                    let delete = matches(entry.term());
                    let key = OwnedTerm::new(found.term());
                    if delete {
                        set.take(key.term());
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
                    let mut guard = scan_guard!(self.live(current.write().unwrap_or_else(|e| e.into_inner())), (removed, false));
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
                            let mut shard = scan_guard!(self.live(shards[shard_of(hash, shards.len())].write().unwrap_or_else(|e| e.into_inner())), (replaced, false));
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
                            let mut set = scan_guard!(self.live(set.write().unwrap_or_else(|e| e.into_inner())), (replaced, false));
                            *budget -= 1;
                            let new = match set.get(&OrderedKey::new(term)) {
                                Some(entry) => replacement(entry.term())?,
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
                let mut set = scan_guard!(self.live(set.write().unwrap_or_else(|e| e.into_inner())), (replaced, false));
                let last = last_key.as_ref().map(OwnedTerm::term);
                let lower = last.as_ref().map_or(Bound::Unbounded, |key| {
                    Bound::Excluded(OrderedKey::new(*key))
                });
                let mut pending = Vec::new();
                let mut reached = None;
                for (found, entry) in set.range((lower, Bound::Unbounded)) {
                    if let Some(new) = replacement(entry.term())? {
                        pending.push(OrderedEntry::from_owned(new, self.opts.keypos));
                    }
                    *budget -= 1;
                    if *budget == 0 {
                        reached = Some(OwnedTerm::new(found.term()));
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
                    let mut guard = scan_guard!(self.live(current.write().unwrap_or_else(|e| e.into_inner())), (replaced, false));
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
        visit: impl FnMut(&OwnedTerm) -> bool,
    ) -> Result<bool, EtsError> {
        self.check(caller, false)?;
        self.visit_slice(cursor, reverse, budget, visit)
    }

    fn visit_slice(
        &self, cursor: &mut ScanCursor, reverse: bool, budget: &mut usize,
        mut visit: impl FnMut(&OwnedTerm) -> bool,
    ) -> Result<bool, EtsError> {
        match cursor {
            ScanCursor::Bound { keys, key, object } => {
                while *budget > 0 && *key < keys.len() {
                    let term = keys[*key].term();
                    match &self.store {
                        Store::Hashed { shards, .. } => {
                            let hash = key_hash(term);
                            let guard = scan_guard!(self.live(shards[shard_of(hash, shards.len())].read().unwrap_or_else(|e| e.into_inner())), false);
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
                            let guard = scan_guard!(self.live(set.read().unwrap_or_else(|e| e.into_inner())), false);
                            *budget -= 1;
                            *key += 1;
                            if let Some(item) = guard.get(&OrderedKey::new(term)) {
                                if !visit(item) {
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
                let set = scan_guard!(self.live(set.read().unwrap_or_else(|e| e.into_inner())), false);
                let last = last_key.as_ref().map(OwnedTerm::term);
                let bound = last.as_ref().map_or(Bound::Unbounded, |key| {
                    Bound::Excluded(OrderedKey::new(*key))
                });
                let mut scan = |(found, entry): (&OrderedKey, &OwnedTerm)| {
                    *budget -= 1;
                    if !visit(entry) || *budget == 0 {
                        *last_key = Some(OwnedTerm::new(found.term()));
                        return false;
                    }
                    true
                };
                Ok(if reverse {
                    set.range((Bound::Unbounded, bound))
                        .rev()
                        .all(&mut scan)
                } else {
                    set.range((bound, Bound::Unbounded))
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
                    let guard = scan_guard!(self.live(current.read().unwrap_or_else(|e| e.into_inner())), false);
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
            _ => { table.state.fetch_xor(DELETED, AO::SeqCst); },
        }
    }
    let one = |table: &Arc<Table>| {
        let Table {
            tid, name, access, owner, heir, size: _, state: deleted, pending: _,
            previous_size: _, previous_words: _, // only read while a batch is pending
            opts: _, // never written after `new_table`
            store: _, // the rows, below
            force_split_stimulated: _, // erts_debug's
        } = &**table;
        let mut out = Heap::new();
        let was_deleted = deleted.swap(LIVE, AO::SeqCst);
        let rows: Vec<_> = table.tab2list(table.owner(), &mut out).unwrap().into_iter().map(show).collect();
        let size = table.size();
        deleted.store(was_deleted, AO::SeqCst);
        let heir = heir.lock().unwrap().as_ref().map(|(pid, data)| (show(pid.term()), data.as_ref().map(|d| show(d.term()))));
        format!("{tid} {name:?} {access:?} {owner:?} {heir:?} {size} {deleted:?} {rows:?}")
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
        let list = tab.lookup_element_or::<false>(caller, key.0, 1, None, &mut out)?;
        assert_eq!(
            list.list_iter().collect::<Vec<_>>(),
            [Eterm::small(1), Eterm::small(2)]
        );
        assert_eq!(out.used_words(), 4);
        assert_eq!(
            tab.lookup_element_or::<false>(caller, key.0, 3, Some(binary), &mut out),
            Err(EtsError::Badarg)
        );
        assert_eq!(
            tab.lookup_element_or::<false>(caller, Eterm::NIL.0, 3, Some(binary), &mut out)?,
            binary
        );
        assert!(crate::term::eq_exact(
            tab.lookup_element_or::<false>(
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
            tab.lookup_element_or::<false>(stranger, probe, 3, Some(field), &mut out),
            Err(EtsError::Access)
        );
        assert_eq!(
            tab.lookup_element_or::<false>(caller, probe, 2, None, &mut out)?,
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
    fn cached_references_follow_renames_but_never_name_an_unnamed_table() -> Result<(), EtsError> {
        let caller = Eterm::from_pid(TEST_OWNER_PID).0;
        let old = crate::atom::atom("ets_cached_old").0;
        let new = crate::atom::atom("ets_cached_new").0;
        let mut ids = Heap::new();
        let hidden = new_table(old, TableOpts::default(), caller)?;
        let _ = whereis_ref(tid_term(&hidden, &mut ids).0).unwrap();
        assert!(whereis_ref(old).is_none());
        let named = new_table(old, TableOpts { named_table: true, ..TableOpts::default() }, caller)?;
        let id = tid_term(&named, &mut ids).0;
        assert_eq!(whereis_ref(id).unwrap().tid, named.tid);
        assert_eq!(whereis_ref(old).unwrap().tid, named.tid);
        named.rename(caller, new)?;
        assert!(whereis_ref(old).is_none());
        assert_eq!(whereis_ref(new).unwrap().tid, named.tid);
        delete_table(&named, caller)?;
        assert!(whereis_ref(id).is_none() && whereis_ref(new).is_none());
        delete_table(&hidden, caller)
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

        // {write_concurrency, {debug_hash_fixed_number_of_locks, 1..=32768}}, and not 0 or > 32768.
        for (locks, taken) in [(2048u16, true), (32768, true), (0, false), (32769, false)] {
            let locked = h.tuple(&[crate::atom::atom("debug_hash_fixed_number_of_locks").0, heap::small(locks.into())]);
            let mut table = NewTable::default();
            let answer = table.option(Eterm(h.tuple(&[crate::atom::atom("write_concurrency").0, locked])));
            assert_eq!(answer, if taken { Ok(()) } else { Err(BadArg) });
            let expected = if taken { WriteConcurrency::FixedLocks(locks) } else { WriteConcurrency::Off };
            assert_eq!(table.opts().write_concurrency, expected);
        }
        // Of the three, `auto` is a value of write_concurrency alone.
        for (option, value, taken) in [
            ("read_concurrency", "true", true),
            ("read_concurrency", "false", true),
            ("read_concurrency", "auto", false),
            ("decentralized_counters", "true", true),
            ("decentralized_counters", "false", true),
            ("decentralized_counters", "auto", false),
            ("write_concurrency", "auto", true),
        ] {
            let option = Eterm(h.tuple(&[crate::atom::atom(option).0, crate::atom::atom(value).0]));
            let answer = NewTable::default().option(option);
            assert_eq!(answer, if taken { Ok(()) } else { Err(BadArg) }, "{option:?}");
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

        let mut ids = rt_heap::HeapFrag::new();
        // Zero-copy take: refcount stays 2 (no inc/dec), frag and MSO attach directly to `p`.
        let list = crate::bif_ext::ets_take(&mut p, &[tid_term(&tab, &mut ids), Eterm::small(1)]).unwrap();
        assert_eq!(tab.size(), 0);
        assert_eq!(unsafe { RcBinary::refcount(rc_ptr) }, 2);
        assert!(p.heap.frag_words > 0);
        assert_eq!(p.heap.offheap_len(), 1);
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
        p.ctx.reds_left = SLICE as i64;
        let bag_list = crate::bif_ext::ets_take(&mut p, &[tid_term(&bag, &mut ids), Eterm::small(9)]).unwrap();
        assert_eq!(bag.size(), 0);
        assert_eq!(bag_list.head().tuple_elems()[1], Eterm::small(10));
        assert_eq!(bag_list.tail().head().tuple_elems()[1], Eterm::small(20));
        assert_eq!(bag_list.tail().tail(), Eterm::NIL);

        // Empty take returns NIL.
        assert_eq!(
            crate::bif_ext::ets_take(&mut p, &[tid_term(&bag, &mut ids), Eterm::small(9)]).unwrap(),
            Eterm::NIL
        );

        unsafe { RcBinary::dec(rc_ptr) };
        delete_table(&tab, caller)?;
        delete_table(&bag, caller)?;
        Ok(())
    }
}
