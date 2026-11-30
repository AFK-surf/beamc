//! Runtime library BIFs registered in [`crate::bif::BIFS`] on top of the core set (Track 6D):
//! `ets`, `persistent_term`, `atomics`, `counters` (the Track 5 engines, reached through the
//! `nif_bridge` term conversion), external term format (`term_to_binary` /
//! `binary_to_term`), `erlang:error/2,3`, `list_to_bitstring/1`, and the `binary`, `os`,
//! `math` and `unicode` functions the l4h-sandbox / OTP 29 corpus calls most
//! (`docs/CORPUS_AUDIT.md` §3).
//!
//! ETS / `persistent_term` objects live off-heap as `nif::heap` terms: arguments are
//! converted with [`to_nif`] into a scratch arena and results copied back onto the calling
//! process heap with [`from_nif`], exactly like ERTS copies objects in and out of tables.
//! Work proportional to the data touched is charged as reductions.

use crate::atom;
use crate::bif::{BifResult, Exc};
use crate::bignum::Int;
use crate::binary::{self, BitWriter};
use crate::dist::etf;
use crate::ets::{self, Access, Atomics, Counters, EtsError, MatchSpec, Table, TableType};
use crate::heap;
use crate::map;
use crate::nif::env::ErlNifEnv;
use crate::nif::ffi::ErlNifResourceTypeInit;
use crate::nif::heap::{self as nh, Heap as NHeap};
use crate::nif::resource::{self, ResourceHdr, ResourceType};
use crate::nif_bridge::{from_nif, to_nif};
use crate::process::Process;
use crate::term::Eterm;
use beamc_core::abi;
use core::ffi::c_void;
use std::sync::atomic::AtomicUsize;
use std::sync::{Arc, OnceLock};

#[inline]
fn charge(p: &mut Process, reds: usize) {
    p.ctx.reds_left -= (reds / 16) as i64;
}

fn a(s: &str) -> Eterm {
    atom::atom(s)
}

fn bool_term(b: bool) -> Eterm {
    if b {
        Eterm::TRUE
    } else {
        Eterm::FALSE
    }
}

fn small_usize(t: Eterm) -> Result<usize, Exc> {
    t.as_small()
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(Exc::badarg)
}

fn int_i128(t: Eterm) -> Result<i128, Exc> {
    if let Some(v) = t.as_small() {
        return Ok(v as i128);
    }
    let i = Int::from_term(t).ok_or_else(Exc::badarg)?;
    if i.mag.len() > 2 {
        return Err(Exc::badarg());
    }
    let lo = i.mag.first().copied().unwrap_or(0) as u128;
    let hi = i.mag.get(1).copied().unwrap_or(0) as u128;
    let m = lo | (hi << 64);
    if m > i128::MAX as u128 {
        return Err(Exc::badarg());
    }
    Ok(if i.neg { -(m as i128) } else { m as i128 })
}

fn list_vec(t: Eterm) -> Result<Vec<Eterm>, Exc> {
    t.proper_list_len().ok_or_else(Exc::badarg)?;
    Ok(t.list_iter().collect())
}

// ------------------------------------------------------------------------------------------
// ETS
// ------------------------------------------------------------------------------------------

fn ets_err(_: EtsError) -> Exc {
    Exc::badarg()
}

fn table(t: Eterm) -> Result<Arc<Table>, Exc> {
    if !(t.is_atom() || t.as_small().is_some()) {
        return Err(Exc::badarg());
    }
    ets::whereis(t.0).ok_or_else(Exc::badarg)
}

fn caller(p: &Process) -> nh::Term {
    p.pid().0
}

/// Copies a list of NIF-arena terms onto the process heap as a list.
fn nif_list_out(p: &mut Process, items: &[nh::Term]) -> Eterm {
    charge(p, items.len());
    let v: Vec<Eterm> = items.iter().map(|t| from_nif(*t, p)).collect();
    heap::make_list(p, &v)
}

/// A per-thread reusable NIF arena for the ETS BIFs' arguments and results (Track 9C): the
/// hot calls (`update_counter`, `insert`, `lookup`, ...) no longer allocate and zero a fresh
/// 8 KiB chunk each. Cleared when the BIF is done (a large arena is freed instead); a nested
/// use while the thread's arena is taken gets a fresh one of its own.
struct Scratch {
    /// This thread's slot while we hold it, else null (`own` is used).
    slot: *const ScratchSlot,
    own: NHeap,
}

struct ScratchSlot {
    busy: core::cell::Cell<bool>,
    heap: core::cell::UnsafeCell<NHeap>,
}

thread_local! {
    static ETS_SCRATCH: ScratchSlot = const {
        ScratchSlot {
            busy: core::cell::Cell::new(false),
            heap: core::cell::UnsafeCell::new(NHeap::new()),
        }
    };
}

impl Scratch {
    fn take() -> Self {
        let slot = ETS_SCRATCH
            .try_with(|s| {
                if s.busy.replace(true) {
                    core::ptr::null()
                } else {
                    s as *const ScratchSlot
                }
            })
            .unwrap_or(core::ptr::null());
        Scratch {
            slot,
            own: NHeap::new(),
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if self.slot.is_null() {
            return;
        }
        // SAFETY: `slot` is this thread's (it outlives the BIF call) and `busy` gave us
        // exclusive use of its heap until we release it here.
        unsafe {
            let s = &*self.slot;
            let h = &mut *s.heap.get();
            if h.capacity_words() > 4096 {
                *h = NHeap::new();
            } else {
                h.clear();
            }
            s.busy.set(false);
        }
    }
}

impl core::ops::Deref for Scratch {
    type Target = NHeap;
    fn deref(&self) -> &NHeap {
        if self.slot.is_null() {
            &self.own
        } else {
            // SAFETY: see `Drop`.
            unsafe { &*(*self.slot).heap.get() }
        }
    }
}

impl core::ops::DerefMut for Scratch {
    fn deref_mut(&mut self) -> &mut NHeap {
        if self.slot.is_null() {
            &mut self.own
        } else {
            // SAFETY: see `Drop`.
            unsafe { &mut *(*self.slot).heap.get() }
        }
    }
}

pub fn ets_new(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut h = Scratch::take();
    let opts = ets::TableOpts::parse(to_nif(x[1], &mut h)).map_err(ets_err)?;
    if !x[0].is_atom() {
        return Err(Exc::badarg());
    }
    let tab = ets::new_table(x[0].0, opts, caller(p)).map_err(ets_err)?;
    Ok(Eterm(ets::tab_id_term(&tab)))
}

fn objects(x: Eterm, h: &mut NHeap) -> Result<Vec<nh::Term>, Exc> {
    if x.is_tuple() {
        return Ok(vec![to_nif(x, h)]);
    }
    let items = list_vec(x)?;
    Ok(items.into_iter().map(|o| to_nif(o, h)).collect())
}

pub fn ets_insert(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let objs = objects(x[1], &mut h)?;
    charge(p, objs.len());
    tab.insert(caller(p), &objs).map_err(ets_err)?;
    Ok(Eterm::TRUE)
}

pub fn ets_insert_new(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let objs = objects(x[1], &mut h)?;
    charge(p, objs.len());
    Ok(bool_term(
        tab.insert_new(caller(p), &objs).map_err(ets_err)?,
    ))
}

pub fn ets_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let objs = tab.lookup(caller(p), key, &mut h).map_err(ets_err)?;
    Ok(nif_list_out(p, &objs))
}

pub fn ets_lookup_element(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let pos = small_usize(x[2])?;
    if pos == 0 {
        return Err(Exc::badarg());
    }
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    match tab.lookup_element(caller(p), key, pos, &mut h) {
        Ok(v) => Ok(from_nif(v, p)),
        // `lookup_element/4`: default when the key is missing.
        Err(_) if x.len() == 4 && !tab.member(caller(p), key).map_err(ets_err)? => Ok(x[3]),
        Err(e) => Err(ets_err(e)),
    }
}

pub fn ets_member(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    Ok(bool_term(tab.member(caller(p), key).map_err(ets_err)?))
}

pub fn ets_delete(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    if x.len() == 1 {
        ets::delete_table(&tab, caller(p)).map_err(ets_err)?;
    } else {
        let mut h = Scratch::take();
        let key = to_nif(x[1], &mut h);
        tab.delete(caller(p), key).map_err(ets_err)?;
    }
    Ok(Eterm::TRUE)
}

pub fn ets_delete_object(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let obj = to_nif(x[1], &mut h);
    tab.delete_object(caller(p), obj).map_err(ets_err)?;
    Ok(Eterm::TRUE)
}

pub fn ets_delete_all_objects(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    charge(p, tab.size());
    tab.delete_all_objects(caller(p)).map_err(ets_err)?;
    Ok(Eterm::TRUE)
}

pub fn ets_take(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let objs = tab.take(caller(p), key, &mut h).map_err(ets_err)?;
    Ok(nif_list_out(p, &objs))
}

pub fn ets_update_counter(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let op = to_nif(x[2], &mut h);
    let default = x.get(3).map(|d| to_nif(*d, &mut h));
    let mut out = Scratch::take();
    let r = tab
        .update_counter(caller(p), key, op, default, &mut out)
        .map_err(ets_err)?;
    Ok(from_nif(r, p))
}

pub fn ets_update_element(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let pairs: Vec<Eterm> = if x[2].is_tuple() {
        vec![x[2]]
    } else {
        list_vec(x[2])?
    };
    let mut ups = Vec::with_capacity(pairs.len());
    for pr in pairs {
        let e = if pr.is_tuple() { pr.tuple_elems() } else { &[] };
        if e.len() != 2 {
            return Err(Exc::badarg());
        }
        ups.push((small_usize(e[0])?, to_nif(e[1], &mut h)));
    }
    let default = x.get(3).map(|d| to_nif(*d, &mut h));
    Ok(bool_term(
        tab.update_element(caller(p), key, &ups, default)
            .map_err(ets_err)?,
    ))
}

pub fn ets_tab2list(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let objs = tab.tab2list(caller(p), &mut h).map_err(ets_err)?;
    Ok(nif_list_out(p, &objs))
}

fn key_or_end(p: &mut Process, k: Option<nh::Term>) -> Eterm {
    match k {
        Some(k) => from_nif(k, p),
        None => a("$end_of_table"),
    }
}

pub fn ets_first(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let k = tab.first(caller(p), &mut h).map_err(ets_err)?;
    Ok(key_or_end(p, k))
}

pub fn ets_last(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let k = tab.last(caller(p), &mut h).map_err(ets_err)?;
    Ok(key_or_end(p, k))
}

pub fn ets_next(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let k = tab.next(caller(p), key, &mut h).map_err(ets_err)?;
    Ok(key_or_end(p, k))
}

pub fn ets_prev(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let k = tab.prev(caller(p), key, &mut h).map_err(ets_err)?;
    Ok(key_or_end(p, k))
}

fn match_spec(ms: Eterm, h: &mut NHeap) -> Result<MatchSpec, Exc> {
    MatchSpec::compile(to_nif(ms, h)).map_err(|_| Exc::badarg())
}

pub fn ets_select(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let spec = match_spec(x[1], &mut h)?;
    charge(p, tab.size());
    let res = tab.select(caller(p), &spec, &mut h).map_err(ets_err)?;
    Ok(nif_list_out(p, &res))
}

pub fn ets_select_count(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let spec = match_spec(x[1], &mut h)?;
    charge(p, tab.size());
    let n = tab.select_count(caller(p), &spec).map_err(ets_err)?;
    Ok(Eterm::small(n as i64))
}

pub fn ets_select_delete(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let spec = match_spec(x[1], &mut h)?;
    charge(p, tab.size());
    let n = tab.select_delete(caller(p), &spec).map_err(ets_err)?;
    Ok(Eterm::small(n as i64))
}

pub fn ets_match(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let pat = to_nif(x[1], &mut h);
    charge(p, tab.size());
    let res = tab.match_pattern(caller(p), pat, &mut h).map_err(ets_err)?;
    Ok(nif_list_out(p, &res))
}

pub fn ets_match_object(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let pat = to_nif(x[1], &mut h);
    charge(p, tab.size());
    let res = tab.match_object(caller(p), pat, &mut h).map_err(ets_err)?;
    Ok(nif_list_out(p, &res))
}

pub fn ets_whereis(_: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[0].is_atom() {
        return Err(Exc::badarg());
    }
    Ok(match ets::whereis(x[0].0) {
        Some(t) if t.name.is_some() => Eterm::small(t.tid as i64),
        _ => Eterm::UNDEFINED,
    })
}

pub fn ets_give_away(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    if !x[1].is_local_pid() || !crate::scheduler::is_alive(x[1]) || x[1] == p.pid() {
        return Err(Exc::badarg());
    }
    tab.give_away(caller(p), x[1].0).map_err(ets_err)?;
    let id = Eterm(ets::tab_id_term(&tab));
    let msg = heap::make_tuple(p, &[a("ETS-TRANSFER"), id, p.pid(), x[2]]);
    let _ = crate::scheduler::send(Some(p), x[1], msg, false);
    Ok(Eterm::TRUE)
}

fn info_item(p: &mut Process, tab: &Table, item: Eterm) -> Result<Eterm, Exc> {
    let (ty, size, keypos, named, owner) = tab.info();
    Ok(if item == a("size") {
        Eterm::small(size as i64)
    } else if item == a("type") {
        a(match ty {
            TableType::Set => "set",
            TableType::OrderedSet => "ordered_set",
            TableType::Bag => "bag",
            TableType::DuplicateBag => "duplicate_bag",
        })
    } else if item == a("keypos") {
        Eterm::small(keypos as i64)
    } else if item == a("named_table") {
        bool_term(named)
    } else if item == a("owner") {
        Eterm(owner)
    } else if item == a("name") {
        Eterm(tab.name.unwrap_or_else(|| a("undefined").0))
    } else if item == a("id") {
        Eterm(ets::tab_id_term(tab))
    } else if item == a("protection") {
        a(match tab.opts.access {
            Access::Public => "public",
            Access::Protected => "protected",
            Access::Private => "private",
        })
    } else if item == a("memory") {
        Eterm::small(tab.memory_words() as i64)
    } else if item == a("read_concurrency") {
        bool_term(tab.opts.read_concurrency)
    } else if item == a("write_concurrency") {
        bool_term(tab.opts.write_concurrency)
    } else if item == a("decentralized_counters") {
        bool_term(tab.opts.decentralized_counters)
    } else if item == a("compressed") || item == a("fixed") || item == a("safe_fixed") {
        Eterm::FALSE
    } else if item == a("heir") {
        tab.heir_pid().map(Eterm).unwrap_or_else(|| a("none"))
    } else if item == a("node") {
        crate::term::local_node()
    } else {
        let _ = p;
        return Err(Exc::badarg());
    })
}

const INFO_ITEMS: &[&str] = &[
    "id",
    "decentralized_counters",
    "read_concurrency",
    "write_concurrency",
    "compressed",
    "memory",
    "owner",
    "heir",
    "name",
    "size",
    "node",
    "named_table",
    "type",
    "keypos",
    "protection",
];

pub fn ets_info(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !(x[0].is_atom() || x[0].as_small().is_some()) {
        return Err(Exc::badarg());
    }
    let Some(tab) = ets::whereis(x[0].0) else {
        return Ok(Eterm::UNDEFINED);
    };
    if x.len() == 2 {
        return info_item(p, &tab, x[1]);
    }
    let mut items = Vec::with_capacity(INFO_ITEMS.len());
    for k in INFO_ITEMS {
        let v = info_item(p, &tab, a(k))?;
        items.push(heap::make_tuple(p, &[a(k), v]));
    }
    Ok(heap::make_list(p, &items))
}

/// `ets:safe_fixtable(Table, Fix)`: tables are never rehashed under a traversal here
/// (`first`/`next` are key-based), so fixing only validates the arguments.
pub fn ets_safe_fixtable(_: &mut Process, x: &[Eterm]) -> BifResult {
    table(x[0])?;
    if !x[1].is_boolean() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::TRUE)
}

pub fn ets_all(p: &mut Process, _: &[Eterm]) -> BifResult {
    let ids: Vec<Eterm> = ets::all_tables()
        .iter()
        .map(|t| Eterm(ets::tab_id_term(t)))
        .collect();
    Ok(heap::make_list(p, &ids))
}

// ------------------------------------------------------------------------------------------
// persistent_term
// ------------------------------------------------------------------------------------------

pub fn pt_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut h = NHeap::new();
    let key = to_nif(x[0], &mut h);
    match ets::pterm::get(key) {
        Some(v) => Ok(from_nif(v.term(), p)),
        None if x.len() == 2 => Ok(x[1]),
        None => Err(Exc::error2(p, Eterm::BADARG, x[0])),
    }
}

pub fn pt_get_all(p: &mut Process, _: &[Eterm]) -> BifResult {
    let mut h = NHeap::new();
    let all = ets::pterm::get_all(&mut h);
    charge(p, all.len());
    let items: Vec<Eterm> = all
        .into_iter()
        .map(|(k, v)| {
            let k = from_nif(k, p);
            let v = from_nif(v, p);
            heap::make_tuple(p, &[k, v])
        })
        .collect();
    Ok(heap::make_list(p, &items))
}

pub fn pt_put(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut h = NHeap::new();
    let key = to_nif(x[0], &mut h);
    let val = to_nif(x[1], &mut h);
    charge(p, heap::size_of_term(x[1]));
    ets::pterm::put(key, val);
    Ok(Eterm::OK)
}

pub fn pt_erase(_: &mut Process, x: &[Eterm]) -> BifResult {
    let mut h = NHeap::new();
    let key = to_nif(x[0], &mut h);
    Ok(bool_term(ets::pterm::erase(key)))
}

pub fn pt_info(p: &mut Process, _: &[Eterm]) -> BifResult {
    let (count, mem) = ets::pterm::info();
    let pairs = [
        (a("count"), Eterm::small(count as i64)),
        (a("memory"), Eterm::small(mem as i64)),
    ];
    Ok(map::from_pairs(p, &pairs))
}

// ------------------------------------------------------------------------------------------
// atomics / counters: magic references (runtime-internal NIF resource objects)
// ------------------------------------------------------------------------------------------

/// A runtime-internal resource type (not registered under any NIF module): the object
/// payload is a `T` dropped in place by the destructor.
fn internal_type<T>(name: &str) -> &'static ResourceType {
    unsafe extern "C" fn dtor<T>(_env: *mut ErlNifEnv, obj: *mut c_void) {
        // SAFETY: `obj` holds a `T` written by `make_resource_obj`.
        unsafe { core::ptr::drop_in_place(obj as *mut T) };
    }
    Box::leak(Box::new(ResourceType {
        module: "beamrt".into(),
        name: name.into(),
        init: std::sync::RwLock::new(ErlNifResourceTypeInit {
            dtor: Some(dtor::<T>),
            stop: None,
            down: None,
            members: 1,
            dyncall: None,
        }),
        live: AtomicUsize::new(0),
    }))
}

fn atomics_type() -> &'static ResourceType {
    static T: OnceLock<&'static ResourceType> = OnceLock::new();
    T.get_or_init(|| internal_type::<Atomics>("atomics"))
}

fn counters_type() -> &'static ResourceType {
    static T: OnceLock<&'static ResourceType> = OnceLock::new();
    T.get_or_init(|| internal_type::<Counters>("counters"))
}

/// Allocates a resource of type `ty` holding `v` and returns its process-heap term. Like
/// ERTS magic references, the term is a reference that survives copying, GC, ETS and
/// `persistent_term` (one shared off-heap object, compared by identity).
fn make_resource_obj<T>(p: &mut Process, ty: &'static ResourceType, v: T) -> Result<Eterm, Exc> {
    debug_assert!(core::mem::align_of::<T>() <= 16);
    // SAFETY: `ty` is a live (leaked) resource type; the payload is initialised below.
    unsafe {
        let obj = resource::alloc(ty, core::mem::size_of::<T>());
        if obj.is_null() {
            return Err(Exc::system_limit());
        }
        (obj as *mut T).write(v);
        let hdr = resource::hdr_of(obj);
        let t = crate::nif_bridge::make_resource(p, hdr);
        resource::release(hdr); // the term now owns the reference
        Ok(t)
    }
}

/// The payload of resource term `t` when it is of type `ty`.
fn resource_obj<T>(t: Eterm, ty: &'static ResourceType) -> Option<&'static T> {
    if !(t.is_boxed() && t.subtag() == abi::HDR_RESOURCE_BIN) {
        return None;
    }
    let hdr = t.word(0) as *mut ResourceHdr;
    // SAFETY: the term holds a reference to the live resource.
    unsafe {
        if !core::ptr::eq((*hdr).rtype, ty) {
            return None;
        }
        Some(&*(resource::obj_of(hdr) as *const T))
    }
}

fn atomics_of(t: Eterm) -> Result<&'static Atomics, Exc> {
    resource_obj(t, atomics_type()).ok_or_else(Exc::badarg)
}

fn counters_of(t: Eterm) -> Result<&'static Counters, Exc> {
    resource_obj(t, counters_type()).ok_or_else(Exc::badarg)
}

fn bad(_: ets::counters::Badarg) -> Exc {
    Exc::badarg()
}

fn int_out(p: &mut Process, v: i128) -> Eterm {
    heap::make_int_i128(p, v)
}

pub fn atomics_new(p: &mut Process, x: &[Eterm]) -> BifResult {
    let n = small_usize(x[0])?;
    let mut signed = true;
    for o in list_vec(x[1])? {
        let e = if o.is_tuple() { o.tuple_elems() } else { &[] };
        match e {
            [k, v] if *k == a("signed") && (*v == Eterm::TRUE || *v == Eterm::FALSE) => {
                signed = *v == Eterm::TRUE
            }
            _ => return Err(Exc::badarg()),
        }
    }
    let at = Atomics::new(n, signed).map_err(bad)?;
    make_resource_obj(p, atomics_type(), at)
}

pub fn atomics_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = atomics_of(x[0])?.get(small_usize(x[1])?).map_err(bad)?;
    Ok(int_out(p, v))
}
pub fn atomics_put(_: &mut Process, x: &[Eterm]) -> BifResult {
    atomics_of(x[0])?
        .put(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn atomics_add(_: &mut Process, x: &[Eterm]) -> BifResult {
    atomics_of(x[0])?
        .add(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn atomics_add_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = atomics_of(x[0])?
        .add_get(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(int_out(p, v))
}
pub fn atomics_sub(_: &mut Process, x: &[Eterm]) -> BifResult {
    atomics_of(x[0])?
        .sub(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn atomics_sub_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = atomics_of(x[0])?
        .sub_get(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(int_out(p, v))
}
pub fn atomics_exchange(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = atomics_of(x[0])?
        .exchange(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(int_out(p, v))
}
pub fn atomics_compare_exchange(p: &mut Process, x: &[Eterm]) -> BifResult {
    let r = atomics_of(x[0])?
        .compare_exchange(small_usize(x[1])?, int_i128(x[2])?, int_i128(x[3])?)
        .map_err(bad)?;
    Ok(match r {
        None => Eterm::OK,
        Some(cur) => int_out(p, cur),
    })
}
pub fn atomics_info(p: &mut Process, x: &[Eterm]) -> BifResult {
    let at = atomics_of(x[0])?;
    let (min, max) = at.bounds();
    let pairs = [
        (a("size"), Eterm::small(at.size() as i64)),
        (a("max"), int_out(p, max)),
        (a("min"), int_out(p, min)),
        (a("memory"), Eterm::small((at.size() * 8 + 32) as i64)),
    ];
    Ok(map::from_pairs(p, &pairs))
}

pub fn counters_new(p: &mut Process, x: &[Eterm]) -> BifResult {
    let n = small_usize(x[0])?;
    let mut wc = false;
    for o in list_vec(x[1])? {
        if o == a("write_concurrency") {
            wc = true;
        } else if o == a("atomics") {
            wc = false;
        } else {
            return Err(Exc::badarg());
        }
    }
    let c = Counters::new(n, wc).map_err(bad)?;
    make_resource_obj(p, counters_type(), c)
}
pub fn counters_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = counters_of(x[0])?.get(small_usize(x[1])?).map_err(bad)?;
    Ok(heap::make_int(p, v))
}
pub fn counters_put(_: &mut Process, x: &[Eterm]) -> BifResult {
    counters_of(x[0])?
        .put(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn counters_add(_: &mut Process, x: &[Eterm]) -> BifResult {
    counters_of(x[0])?
        .add(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn counters_sub(_: &mut Process, x: &[Eterm]) -> BifResult {
    counters_of(x[0])?
        .sub(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn counters_info(p: &mut Process, x: &[Eterm]) -> BifResult {
    let c = counters_of(x[0])?;
    let pairs = [
        (a("size"), Eterm::small(c.size() as i64)),
        (a("memory"), Eterm::small(c.memory() as i64)),
    ];
    Ok(map::from_pairs(p, &pairs))
}

// ------------------------------------------------------------------------------------------
// External term format, errors, bitstrings
// ------------------------------------------------------------------------------------------

pub fn term_to_binary(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut opts = etf::EncodeOpts::default();
    if let Some(&o) = x.get(1) {
        for opt in list_vec(o)? {
            if opt == a("compressed") {
                opts.compressed = true;
            } else if opt == a("deterministic") || opt == a("local") {
            } else if opt.is_tuple() && opt.tuple_elems().len() == 2 {
                let [k, v] = [opt.tuple_elems()[0], opt.tuple_elems()[1]];
                if k == a("compressed") {
                    let lvl = v.as_small().filter(|l| (0..=9).contains(l));
                    opts.compressed = lvl.ok_or_else(Exc::badarg)? > 0;
                } else if k != a("minor_version") {
                    return Err(Exc::badarg());
                }
            } else {
                return Err(Exc::badarg());
            }
        }
    }
    charge(p, heap::size_of_term(x[0]));
    let mut h = NHeap::new();
    let t = to_nif(x[0], &mut h);
    let bytes = etf::encode_with(t, opts).map_err(|_| Exc::badarg())?;
    Ok(heap::make_binary_from_vec(p, bytes))
}

pub fn binary_to_term(p: &mut Process, x: &[Eterm]) -> BifResult {
    let data = binary::as_bytes(x[0]).ok_or_else(Exc::badarg)?;
    let (mut safe, mut used) = (false, false);
    if let Some(&o) = x.get(1) {
        for opt in list_vec(o)? {
            if opt == a("safe") {
                safe = true;
            } else if opt == a("used") {
                used = true;
            } else {
                return Err(Exc::badarg());
            }
        }
    }
    charge(p, data.len());
    let mut h = NHeap::new();
    let (t, n) = etf::decode_prefix(data, &mut h, safe).map_err(|_| Exc::badarg())?;
    // Like ERTS, bytes after the first complete term are ignored (`used` reports them).
    let v = from_nif(t, p);
    if used {
        return Ok(heap::make_tuple(p, &[v, Eterm::small(n as i64)]));
    }
    Ok(v)
}

/// `erlang:error/2,3` (`Args` / `Options` only feed the stacktrace in ERTS).
pub fn error_2(_: &mut Process, x: &[Eterm]) -> BifResult {
    Err(Exc::error(x[0]))
}

fn put_bitlist(w: &mut BitWriter, t: Eterm, depth: usize) -> Result<(), Exc> {
    if depth > 100_000 {
        return Err(Exc::system_limit());
    }
    let mut cur = t;
    while cur.is_cons() {
        let h = cur.head();
        if let Some(b) = h.as_small() {
            if !(0..=255).contains(&b) {
                return Err(Exc::badarg());
            }
            w.put_bits(b as u64, 8);
        } else if h.is_bitstring() {
            let (base, off, n) = binary::parts(h);
            w.put_bitstring(base, off, n);
        } else if h.is_cons() || h.is_nil() {
            put_bitlist(w, h, depth + 1)?;
        } else {
            return Err(Exc::badarg());
        }
        cur = cur.tail();
    }
    if cur.is_bitstring() {
        let (base, off, n) = binary::parts(cur);
        w.put_bitstring(base, off, n);
    } else if !cur.is_nil() {
        return Err(Exc::badarg());
    }
    Ok(())
}

pub fn list_to_bitstring(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !(x[0].is_cons() || x[0].is_nil()) {
        return Err(Exc::badarg());
    }
    let mut w = BitWriter::default();
    put_bitlist(&mut w, x[0], 0)?;
    charge(p, w.bytes.len());
    Ok(w.finish(p))
}

// ------------------------------------------------------------------------------------------
// binary
// ------------------------------------------------------------------------------------------

fn bin_bytes(t: Eterm) -> Result<&'static [u8], Exc> {
    if !t.is_binary() {
        return Err(Exc::badarg());
    }
    binary::as_bytes(t).ok_or_else(Exc::badarg)
}

/// Search patterns: a non-empty binary, a non-empty list of non-empty binaries, or a
/// `binary:compile_pattern/1` result (`{bm | ac, Pattern}`).
fn patterns(t: Eterm) -> Result<Vec<&'static [u8]>, Exc> {
    let t = compiled_pattern_source(t).unwrap_or(t);
    let v: Vec<Eterm> = if t.is_binary() { vec![t] } else { list_vec(t)? };
    if v.is_empty() {
        return Err(Exc::badarg());
    }
    v.into_iter()
        .map(|b| {
            let s = bin_bytes(b)?;
            if s.is_empty() {
                Err(Exc::badarg())
            } else {
                Ok(s)
            }
        })
        .collect()
}

/// `{scope, {Start, Len}}` as a byte range of `n`.
fn scope_of(t: Eterm, n: usize) -> Result<(usize, usize), Exc> {
    let e = if t.is_tuple() { t.tuple_elems() } else { &[] };
    if e.len() != 2 {
        return Err(Exc::badarg());
    }
    part_range(n, e[0], e[1])
}

/// Byte range of `binary:part/3`-style `(Pos, Len)` (negative `Len` counts backwards).
fn part_range(n: usize, pos: Eterm, len: Eterm) -> Result<(usize, usize), Exc> {
    let pos = pos.as_small().ok_or_else(Exc::badarg)?;
    let len = len.as_small().ok_or_else(Exc::badarg)?;
    let (s, e) = if len >= 0 {
        (pos, pos.checked_add(len).ok_or_else(Exc::badarg)?)
    } else {
        (pos + len, pos)
    };
    if s < 0 || e < s || e as usize > n {
        return Err(Exc::badarg());
    }
    Ok((s as usize, e as usize))
}

/// Leftmost-longest match of any pattern in `hay[from..to]`: `(pos, len)`.
fn find_any(hay: &[u8], pats: &[&[u8]], from: usize, to: usize) -> Option<(usize, usize)> {
    let mut i = from;
    while i < to {
        let mut best: Option<usize> = None;
        for pat in pats {
            if i + pat.len() <= to && &hay[i..i + pat.len()] == *pat {
                best = Some(best.map_or(pat.len(), |b: usize| b.max(pat.len())));
            }
        }
        if let Some(l) = best {
            return Some((i, l));
        }
        i += 1;
    }
    None
}

struct SearchOpts {
    global: bool,
    trim: bool,
    trim_all: bool,
    scope: (usize, usize),
    insert_at: Vec<usize>,
}

fn search_opts(t: Option<Eterm>, n: usize) -> Result<SearchOpts, Exc> {
    let mut o = SearchOpts {
        global: false,
        trim: false,
        trim_all: false,
        scope: (0, n),
        insert_at: Vec::new(),
    };
    let Some(t) = t else {
        return Ok(o);
    };
    for opt in list_vec(t)? {
        if opt == a("global") {
            o.global = true;
        } else if opt == a("trim") {
            o.trim = true;
        } else if opt == a("trim_all") {
            o.trim_all = true;
        } else if opt.is_tuple() && opt.tuple_elems().len() == 2 {
            let [k, v] = [opt.tuple_elems()[0], opt.tuple_elems()[1]];
            if k == a("scope") {
                o.scope = scope_of(v, n)?;
            } else if k == a("insert_replaced") {
                if v.as_small().is_some() {
                    o.insert_at = vec![small_usize(v)?];
                } else {
                    o.insert_at = list_vec(v)?
                        .into_iter()
                        .map(small_usize)
                        .collect::<Result<_, _>>()?;
                }
            } else {
                return Err(Exc::badarg());
            }
        } else {
            return Err(Exc::badarg());
        }
    }
    Ok(o)
}

/// All (or the first) non-overlapping matches inside the scope.
fn matches_in(hay: &[u8], pats: &[&[u8]], o: &SearchOpts) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = o.scope.0;
    while let Some((pos, len)) = find_any(hay, pats, i, o.scope.1) {
        out.push((pos, len));
        if !o.global {
            break;
        }
        i = pos + len;
    }
    out
}

pub fn binary_split(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let pats = patterns(x[1])?;
    let o = search_opts(x.get(2).copied(), hay.len())?;
    charge(p, hay.len());
    let mut parts: Vec<&[u8]> = Vec::new();
    let mut last = 0;
    for (pos, len) in matches_in(hay, &pats, &o) {
        parts.push(&hay[last..pos]);
        last = pos + len;
    }
    parts.push(&hay[last..]);
    if o.trim_all {
        parts.retain(|s| !s.is_empty());
    } else if o.trim {
        while parts.last().is_some_and(|s| s.is_empty()) {
            parts.pop();
        }
    }
    let items: Vec<Eterm> = parts.into_iter().map(|s| heap::make_binary(p, s)).collect();
    Ok(heap::make_list(p, &items))
}

pub fn binary_match(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let pats = patterns(x[1])?;
    let mut o = search_opts(x.get(2).copied(), hay.len())?;
    o.global = false;
    charge(p, hay.len());
    Ok(match matches_in(hay, &pats, &o).first() {
        Some(&(pos, len)) => {
            heap::make_tuple(p, &[Eterm::small(pos as i64), Eterm::small(len as i64)])
        }
        None => a("nomatch"),
    })
}

pub fn binary_matches(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let pats = patterns(x[1])?;
    let mut o = search_opts(x.get(2).copied(), hay.len())?;
    o.global = true;
    charge(p, hay.len());
    let items: Vec<Eterm> = matches_in(hay, &pats, &o)
        .into_iter()
        .map(|(pos, len)| {
            heap::make_tuple(p, &[Eterm::small(pos as i64), Eterm::small(len as i64)])
        })
        .collect();
    Ok(heap::make_list(p, &items))
}

pub fn binary_replace(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let pats = patterns(x[1])?;
    let rep = bin_bytes(x[2])?;
    let o = search_opts(x.get(3).copied(), hay.len())?;
    if o.insert_at.iter().any(|&i| i > rep.len()) {
        return Err(Exc::badarg());
    }
    charge(p, hay.len());
    let mut out = Vec::with_capacity(hay.len());
    let mut last = 0;
    for (pos, len) in matches_in(hay, &pats, &o) {
        out.extend_from_slice(&hay[last..pos]);
        let mut prev = 0;
        let mut ins = o.insert_at.clone();
        ins.sort_unstable();
        for i in ins {
            out.extend_from_slice(&rep[prev..i]);
            out.extend_from_slice(&hay[pos..pos + len]);
            prev = i;
        }
        out.extend_from_slice(&rep[prev..]);
        last = pos + len;
    }
    out.extend_from_slice(&hay[last..]);
    Ok(heap::make_binary_from_vec(p, out))
}

pub fn binary_part(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let (s, e) = if x.len() == 2 {
        scope_of(x[1], hay.len())?
    } else {
        part_range(hay.len(), x[1], x[2])?
    };
    Ok(heap::make_binary(p, &hay[s..e]))
}

pub fn binary_at(_: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let i = small_usize(x[1])?;
    hay.get(i)
        .map(|b| Eterm::small(*b as i64))
        .ok_or_else(Exc::badarg)
}

/// The pattern a `binary:compile_pattern/1` result was compiled from.
fn compiled_pattern_source(t: Eterm) -> Option<Eterm> {
    let e = if t.is_tuple() { t.tuple_elems() } else { &[] };
    (e.len() == 2 && (e[0] == crate::atom!("bm") || e[0] == crate::atom!("ac"))).then(|| e[1])
}

/// `binary:compile_pattern/1`: validates the pattern and returns `{bm, P}` (one pattern) or
/// `{ac, P}` (several), accepted by `match`/`matches`/`split`/`replace`. Matching is done on
/// demand, so the "compiled" form only carries the validated source pattern.
pub fn binary_compile_pattern(p: &mut Process, x: &[Eterm]) -> BifResult {
    let n = patterns(x[0])?.len();
    let src = compiled_pattern_source(x[0]).unwrap_or(x[0]);
    let kind = if n == 1 {
        crate::atom!("bm")
    } else {
        crate::atom!("ac")
    };
    Ok(heap::make_tuple(p, &[kind, src]))
}

pub fn binary_first(_: &mut Process, x: &[Eterm]) -> BifResult {
    bin_bytes(x[0])?
        .first()
        .map(|b| Eterm::small(*b as i64))
        .ok_or_else(Exc::badarg)
}

pub fn binary_last(_: &mut Process, x: &[Eterm]) -> BifResult {
    bin_bytes(x[0])?
        .last()
        .map(|b| Eterm::small(*b as i64))
        .ok_or_else(Exc::badarg)
}

fn bin_list(t: Eterm) -> Result<Vec<&'static [u8]>, Exc> {
    let v = list_vec(t)?;
    if v.is_empty() {
        return Err(Exc::badarg());
    }
    v.into_iter().map(bin_bytes).collect()
}

pub fn binary_longest_common_prefix(p: &mut Process, x: &[Eterm]) -> BifResult {
    let bins = bin_list(x[0])?;
    let first = bins[0];
    let n = bins.iter().fold(first.len(), |acc, b| {
        acc.min(
            first
                .iter()
                .zip(b.iter())
                .take_while(|(c, d)| c == d)
                .count(),
        )
    });
    charge(p, n * bins.len());
    Ok(Eterm::small(n as i64))
}

pub fn binary_longest_common_suffix(p: &mut Process, x: &[Eterm]) -> BifResult {
    let bins = bin_list(x[0])?;
    let first = bins[0];
    let n = bins.iter().fold(first.len(), |acc, b| {
        acc.min(
            first
                .iter()
                .rev()
                .zip(b.iter().rev())
                .take_while(|(c, d)| c == d)
                .count(),
        )
    });
    charge(p, n * bins.len());
    Ok(Eterm::small(n as i64))
}

fn endianness(t: Option<&Eterm>) -> Result<bool, Exc> {
    match t {
        None => Ok(false),
        Some(e) if *e == a("big") => Ok(false),
        Some(e) if *e == a("little") => Ok(true),
        _ => Err(Exc::badarg()),
    }
}

pub fn binary_encode_unsigned(p: &mut Process, x: &[Eterm]) -> BifResult {
    let little = endianness(x.get(1))?;
    let mut le: Vec<u8> = if let Some(v) = x[0].as_small() {
        if v < 0 {
            return Err(Exc::badarg());
        }
        (v as u64).to_le_bytes().to_vec()
    } else {
        let i = Int::from_term(x[0]).ok_or_else(Exc::badarg)?;
        if i.neg {
            return Err(Exc::badarg());
        }
        i.mag.iter().flat_map(|l| l.to_le_bytes()).collect()
    };
    while le.len() > 1 && le.last() == Some(&0) {
        le.pop();
    }
    if !little {
        le.reverse();
    }
    Ok(heap::make_binary_from_vec(p, le))
}

pub fn binary_decode_unsigned(p: &mut Process, x: &[Eterm]) -> BifResult {
    let little = endianness(x.get(1))?;
    let bytes = bin_bytes(x[0])?;
    let mut le = bytes.to_vec();
    if !little {
        le.reverse();
    }
    charge(p, le.len());
    Ok(crate::bignum::from_twos_complement_le(
        p,
        &le,
        le.len() as u64 * 8,
        false,
    ))
}

pub fn binary_bin_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let (s, e) = match x.len() {
        1 => (0, hay.len()),
        2 => scope_of(x[1], hay.len())?,
        _ => part_range(hay.len(), x[1], x[2])?,
    };
    charge(p, e - s);
    Ok(heap::make_bytelist(p, &hay[s..e]))
}

// ------------------------------------------------------------------------------------------
// os
// ------------------------------------------------------------------------------------------

fn text_arg(t: Eterm) -> Result<String, Exc> {
    crate::bif::text_of(t)
        .filter(|s| !s.contains('\0'))
        .ok_or_else(Exc::badarg)
}

pub fn os_getenv0(p: &mut Process, _: &[Eterm]) -> BifResult {
    let items: Vec<Eterm> = std::env::vars_os()
        .map(|(k, v)| {
            let s = format!("{}={}", k.to_string_lossy(), v.to_string_lossy());
            heap::make_charlist(p, &s)
        })
        .collect();
    Ok(heap::make_list(p, &items))
}

pub fn os_getenv(p: &mut Process, x: &[Eterm]) -> BifResult {
    let name = text_arg(x[0])?;
    match std::env::var_os(&name) {
        Some(v) => Ok(heap::make_charlist(p, &v.to_string_lossy())),
        None => Ok(x.get(1).copied().unwrap_or(Eterm::FALSE)),
    }
}

pub fn os_putenv(_: &mut Process, x: &[Eterm]) -> BifResult {
    let (k, v) = (text_arg(x[0])?, text_arg(x[1])?);
    if k.is_empty() || k.contains('=') {
        return Err(Exc::badarg());
    }
    // `std::env` serialises access through its own lock (ERTS uses an env rwlock too).
    std::env::set_var(k, v);
    Ok(Eterm::TRUE)
}

pub fn os_unsetenv(_: &mut Process, x: &[Eterm]) -> BifResult {
    let k = text_arg(x[0])?;
    if k.is_empty() || k.contains('=') {
        return Err(Exc::badarg());
    }
    std::env::remove_var(k);
    Ok(Eterm::TRUE)
}

pub fn os_getpid(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(heap::make_charlist(p, &std::process::id().to_string()))
}

pub fn os_type(p: &mut Process, _: &[Eterm]) -> BifResult {
    let name = match std::env::consts::OS {
        "macos" => "darwin",
        o => o,
    };
    Ok(heap::make_tuple(p, &[a("unix"), a(name)]))
}

// ------------------------------------------------------------------------------------------
// math
// ------------------------------------------------------------------------------------------

fn num(t: Eterm) -> Result<f64, Exc> {
    if t.is_float() {
        Ok(t.float_value())
    } else if t.is_integer() {
        // A bignum beyond `f64` range: `badarith`, as OTP's `math` (only non-numbers are
        // `badarg`).
        crate::bignum::to_f64(t).ok_or_else(Exc::badarith)
    } else {
        Err(Exc::badarg())
    }
}

fn fres(p: &mut Process, f: f64) -> BifResult {
    if f.is_finite() {
        Ok(heap::make_float(p, f))
    } else {
        Err(Exc::badarith())
    }
}

macro_rules! math1 {
    ($($name:ident => $f:expr),* $(,)?) => {
        $(pub fn $name(p: &mut Process, x: &[Eterm]) -> BifResult {
            let v = num(x[0])?;
            let f: fn(f64) -> f64 = $f;
            fres(p, f(v))
        })*
    };
}

math1! {
    math_floor => f64::floor, math_ceil => f64::ceil, math_exp => f64::exp,
    math_sin => f64::sin, math_cos => f64::cos, math_tan => f64::tan,
    math_asin => f64::asin, math_acos => f64::acos, math_atan => f64::atan,
    math_sinh => f64::sinh, math_cosh => f64::cosh, math_tanh => f64::tanh,
    math_asinh => f64::asinh, math_acosh => f64::acosh, math_atanh => f64::atanh,
    math_erf => erf, math_erfc => |v| 1.0 - erf(v),
}

/// Logarithms and `sqrt` are `badarith` outside their domain (ERTS checks `errno`).
macro_rules! math_domain {
    ($($name:ident => $f:expr, $ok:expr),* $(,)?) => {
        $(pub fn $name(p: &mut Process, x: &[Eterm]) -> BifResult {
            let v = num(x[0])?;
            let ok: fn(f64) -> bool = $ok;
            if !ok(v) {
                return Err(Exc::badarith());
            }
            let f: fn(f64) -> f64 = $f;
            fres(p, f(v))
        })*
    };
}

math_domain! {
    math_log => f64::ln, |v| v > 0.0,
    math_log2 => f64::log2, |v| v > 0.0,
    math_log10 => f64::log10, |v| v > 0.0,
    math_sqrt => f64::sqrt, |v| v >= 0.0,
}

pub fn math_pow(p: &mut Process, x: &[Eterm]) -> BifResult {
    let (b, e) = (num(x[0])?, num(x[1])?);
    fres(p, b.powf(e))
}

pub fn math_atan2(p: &mut Process, x: &[Eterm]) -> BifResult {
    let (y, xx) = (num(x[0])?, num(x[1])?);
    fres(p, y.atan2(xx))
}

pub fn math_fmod(p: &mut Process, x: &[Eterm]) -> BifResult {
    let (n, d) = (num(x[0])?, num(x[1])?);
    if d == 0.0 {
        return Err(Exc::badarith());
    }
    fres(p, n % d)
}

pub fn math_pi(p: &mut Process, _: &[Eterm]) -> BifResult {
    fres(p, std::f64::consts::PI)
}

pub fn math_tau(p: &mut Process, _: &[Eterm]) -> BifResult {
    fres(p, std::f64::consts::TAU)
}

/// `erf` (no libm binding in std): Maclaurin series for |x| < 2.5, the `erfc` continued
/// fraction (modified Lentz) beyond.
fn erf(x: f64) -> f64 {
    if x.is_nan() {
        return x;
    }
    let ax = x.abs();
    let r = if ax < 2.5 {
        // Maclaurin series: erf(x) = 2/sqrt(pi) * sum (-1)^n x^(2n+1) / (n! (2n+1)).
        let mut term = ax;
        let mut sum = ax;
        let x2 = ax * ax;
        let mut n = 0.0;
        while term.abs() > 1e-17 * sum.abs() {
            n += 1.0;
            term *= -x2 / n;
            sum += term / (2.0 * n + 1.0);
        }
        sum * std::f64::consts::FRAC_2_SQRT_PI
    } else {
        // Continued fraction for erfc (Lentz).
        let x2 = ax * ax;
        let mut f = ax;
        let tiny = 1e-300;
        let (mut c, mut d) = (f, 0.0f64);
        let mut k = 1.0;
        loop {
            let an = k / 2.0;
            d = ax + an * d;
            d = if d.abs() < tiny { tiny } else { d };
            c = ax + an / c;
            c = if c.abs() < tiny { tiny } else { c };
            d = 1.0 / d;
            let delta = c * d;
            f *= delta;
            if (delta - 1.0).abs() < 1e-16 || k > 500.0 {
                break;
            }
            k += 1.0;
        }
        1.0 - (-x2).exp() / (f * std::f64::consts::PI.sqrt())
    };
    if x < 0.0 {
        -r
    } else {
        r
    }
}

// ------------------------------------------------------------------------------------------
// unicode
// ------------------------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum Enc {
    Utf8,
    Latin1,
    Utf16(bool),
    Utf32(bool),
}

fn encoding(t: Option<&Eterm>) -> Result<Enc, Exc> {
    let Some(&t) = t else {
        return Ok(Enc::Utf8);
    };
    if t == a("unicode") || t == a("utf8") {
        return Ok(Enc::Utf8);
    }
    if t == a("latin1") {
        return Ok(Enc::Latin1);
    }
    if t == a("utf16") {
        return Ok(Enc::Utf16(false));
    }
    if t == a("utf32") {
        return Ok(Enc::Utf32(false));
    }
    if t.is_tuple() && t.tuple_elems().len() == 2 {
        let [k, e] = [t.tuple_elems()[0], t.tuple_elems()[1]];
        let little = e == a("little");
        if !little && e != a("big") {
            return Err(Exc::badarg());
        }
        if k == a("utf16") {
            return Ok(Enc::Utf16(little));
        }
        if k == a("utf32") {
            return Ok(Enc::Utf32(little));
        }
    }
    Err(Exc::badarg())
}

/// Decodes one code point from `b` in `enc`: `Ok((cp, len))`, `Err(true)` = incomplete
/// (truncated at the end), `Err(false)` = invalid.
fn decode_one(b: &[u8], enc: Enc) -> Result<(u32, usize), bool> {
    match enc {
        Enc::Latin1 => Ok((b[0] as u32, 1)),
        Enc::Utf8 => {
            let b0 = b[0];
            // Valid range of the first continuation byte (Unicode Table 3-7), so that a
            // truncated sequence is only `incomplete` when it could still become valid.
            let (len, min, lo, hi) = match b0 {
                0x00..=0x7F => return Ok((b0 as u32, 1)),
                0xC2..=0xDF => (2, 0x80, 0x80, 0xBF),
                0xE0 => (3, 0x800, 0xA0, 0xBF),
                0xED => (3, 0x800, 0x80, 0x9F),
                0xE1..=0xEF => (3, 0x800, 0x80, 0xBF),
                0xF0 => (4, 0x10000, 0x90, 0xBF),
                0xF4 => (4, 0x10000, 0x80, 0x8F),
                0xF1..=0xF3 => (4, 0x10000, 0x80, 0xBF),
                _ => return Err(false),
            };
            let mut cp = (b0 as u32) & (0x7F >> len);
            for i in 1..len {
                let (l, h) = if i == 1 { (lo, hi) } else { (0x80, 0xBF) };
                match b.get(i) {
                    None => return Err(true),
                    Some(&c) if (l..=h).contains(&c) => cp = (cp << 6) | (c as u32 & 0x3F),
                    Some(_) => return Err(false),
                }
            }
            if cp < min || cp > 0x10FFFF || (0xD800..=0xDFFF).contains(&cp) {
                return Err(false);
            }
            Ok((cp, len))
        }
        Enc::Utf16(little) => {
            let unit = |i: usize| -> Option<u32> {
                let s = b.get(i..i + 2)?;
                Some(if little {
                    u16::from_le_bytes([s[0], s[1]])
                } else {
                    u16::from_be_bytes([s[0], s[1]])
                } as u32)
            };
            let u = unit(0).ok_or(true)?;
            if (0xD800..0xDC00).contains(&u) {
                let l = unit(2).ok_or(true)?;
                if !(0xDC00..0xE000).contains(&l) {
                    return Err(false);
                }
                Ok((0x10000 + ((u - 0xD800) << 10) + (l - 0xDC00), 4))
            } else if (0xDC00..0xE000).contains(&u) {
                Err(false)
            } else {
                Ok((u, 2))
            }
        }
        Enc::Utf32(little) => {
            let s = b.get(0..4).ok_or(true)?;
            let cp = if little {
                u32::from_le_bytes([s[0], s[1], s[2], s[3]])
            } else {
                u32::from_be_bytes([s[0], s[1], s[2], s[3]])
            };
            if cp > 0x10FFFF || (0xD800..=0xDFFF).contains(&cp) {
                return Err(false);
            }
            Ok((cp, 4))
        }
    }
}

/// Why chardata conversion stopped early, with the unconverted rest.
enum Stop {
    Error(Eterm),
    Incomplete(Eterm),
}

/// Flattens chardata into code points; `Err(Exc)` for non-chardata (badarg).
fn decode_chardata(
    p: &mut Process,
    t: Eterm,
    enc: Enc,
    out: &mut Vec<u32>,
    depth: usize,
) -> Result<Option<Stop>, Exc> {
    if depth > 100_000 {
        return Err(Exc::system_limit());
    }
    if t.is_binary() {
        let b = binary::as_bytes(t).ok_or_else(Exc::badarg)?;
        let mut i = 0;
        while i < b.len() {
            match decode_one(&b[i..], enc) {
                Ok((cp, n)) => {
                    out.push(cp);
                    i += n;
                }
                Err(incomplete) => {
                    let rest = heap::make_binary(p, &b[i..]);
                    return Ok(Some(if incomplete {
                        Stop::Incomplete(rest)
                    } else {
                        Stop::Error(rest)
                    }));
                }
            }
        }
        return Ok(None);
    }
    if !(t.is_cons() || t.is_nil()) {
        return Err(Exc::badarg());
    }
    let mut cur = t;
    while cur.is_cons() {
        let h = cur.head();
        if let Some(c) = h.as_small() {
            let ok = (0..=0x10FFFF).contains(&c)
                && !(0xD800..=0xDFFF).contains(&c)
                && (enc != Enc::Latin1 || c <= 255);
            if !ok {
                return Ok(Some(Stop::Error(cur)));
            }
            out.push(c as u32);
        } else if h.is_binary() || h.is_cons() || h.is_nil() {
            if let Some(stop) = decode_chardata(p, h, enc, out, depth + 1)? {
                let tail = cur.tail();
                let wrap = |p: &mut Process, r: Eterm| {
                    if tail.is_nil() {
                        r
                    } else {
                        heap::make_list_with_tail(p, &[r], tail)
                    }
                };
                return Ok(Some(match stop {
                    Stop::Error(r) => Stop::Error(wrap(p, r)),
                    Stop::Incomplete(r) => Stop::Incomplete(wrap(p, r)),
                }));
            }
        } else {
            return Err(Exc::badarg());
        }
        cur = cur.tail();
    }
    if !cur.is_nil() {
        if cur.is_binary() {
            return decode_chardata(p, cur, enc, out, depth + 1);
        }
        return Err(Exc::badarg());
    }
    Ok(None)
}

fn encode_cps(cps: &[u32], enc: Enc) -> Result<Vec<u8>, usize> {
    let mut out = Vec::with_capacity(cps.len());
    for (i, &cp) in cps.iter().enumerate() {
        match enc {
            Enc::Latin1 => {
                if cp > 255 {
                    return Err(i);
                }
                out.push(cp as u8);
            }
            Enc::Utf8 => {
                let c = char::from_u32(cp).ok_or(i)?;
                let mut buf = [0u8; 4];
                out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
            }
            Enc::Utf16(little) => {
                let c = char::from_u32(cp).ok_or(i)?;
                let mut buf = [0u16; 2];
                for u in c.encode_utf16(&mut buf).iter() {
                    out.extend_from_slice(&if little {
                        u.to_le_bytes()
                    } else {
                        u.to_be_bytes()
                    });
                }
            }
            Enc::Utf32(little) => out.extend_from_slice(&if little {
                cp.to_le_bytes()
            } else {
                cp.to_be_bytes()
            }),
        }
    }
    Ok(out)
}

fn stop_tuple(p: &mut Process, stop: Stop, converted: Eterm) -> Eterm {
    match stop {
        Stop::Error(r) => heap::make_tuple(p, &[a("error"), converted, r]),
        Stop::Incomplete(r) => heap::make_tuple(p, &[a("incomplete"), converted, r]),
    }
}

pub fn unicode_characters_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    let enc = encoding(x.get(1))?;
    let mut cps = Vec::new();
    let stop = decode_chardata(p, x[0], enc, &mut cps, 0)?;
    charge(p, cps.len());
    let items: Vec<Eterm> = cps.iter().map(|&c| Eterm::small(c as i64)).collect();
    let list = heap::make_list(p, &items);
    Ok(match stop {
        None => list,
        Some(s) => stop_tuple(p, s, list),
    })
}

pub fn unicode_characters_to_binary(p: &mut Process, x: &[Eterm]) -> BifResult {
    let in_enc = encoding(x.get(1))?;
    let out_enc = encoding(x.get(2))?;
    let mut cps = Vec::new();
    let stop = decode_chardata(p, x[0], in_enc, &mut cps, 0)?;
    charge(p, cps.len());
    match encode_cps(&cps, out_enc) {
        Ok(bytes) => {
            let bin = heap::make_binary_from_vec(p, bytes);
            Ok(match stop {
                None => bin,
                Some(s) => stop_tuple(p, s, bin),
            })
        }
        Err(i) => {
            // Not representable in the output encoding (e.g. > 255 in latin1).
            let done = encode_cps(&cps[..i], out_enc).unwrap_or_default();
            let bin = heap::make_binary_from_vec(p, done);
            let mut rest: Vec<Eterm> = cps[i..].iter().map(|&c| Eterm::small(c as i64)).collect();
            // Input that was never decoded (invalid/incomplete tail) stays in the rest.
            if let Some(Stop::Error(r) | Stop::Incomplete(r)) = stop {
                rest.push(r);
            }
            let rest = heap::make_list(p, &rest);
            Ok(heap::make_tuple(p, &[a("error"), bin, rest]))
        }
    }
}

// ------------------------------------------------------------------------------------------
// erts_internal map iteration (OTP 29 `maps:next/1`, `maps:to_list/1` on iterators,
// `maps:iterator/2`), compiled `stdlib` `maps` code calls these.
// ------------------------------------------------------------------------------------------

/// `erts_internal:map_next(Path, Map, iterator | Acc)`. `Path` is `0` (start of the
/// unordered iteration) or a list of the keys still to visit (ordered iterators, and the
/// form this runtime continues an unordered iteration with, so each step is O(log n)).
/// With `iterator`: `{K, V, [Path' | Map]}` or `none`. With a list `Acc`: every remaining
/// `{K, V}` prepended to `Acc` (what `maps:to_list_internal/1` expects).
pub fn erts_internal_map_next(p: &mut Process, x: &[Eterm]) -> BifResult {
    let (path, m, acc) = (x[0], x[1], x[2]);
    if !m.is_map() {
        return Err(Exc::badarg());
    }
    let keys: Vec<Eterm> = if path.is_small() {
        let skip = usize::try_from(path.small_value()).map_err(|_| Exc::badarg())?;
        map::sorted_entries(m)
            .into_iter()
            .skip(skip)
            .map(|(k, _)| k)
            .collect()
    } else if path.proper_list_len().is_some() {
        path.list_iter().collect()
    } else {
        return Err(Exc::badarg());
    };
    let value = |k: Eterm| map::get(m, k).ok_or_else(Exc::badarg);
    if acc == crate::atom!("iterator") {
        let Some((&k, rest)) = keys.split_first() else {
            return Ok(crate::atom!("none"));
        };
        let v = value(k)?;
        let rest = heap::make_list(p, rest);
        let it = heap::make_cons(p, rest, m);
        return Ok(heap::make_tuple(p, &[k, v, it]));
    }
    if acc.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    let mut out = acc;
    for &k in keys.iter().rev() {
        let kv = heap::make_tuple(p, &[k, value(k)?]);
        out = heap::make_cons(p, kv, out);
    }
    Ok(out)
}

/// `erts_internal:cmp_term(A, B)`: -1, 0 or 1 in standard term order.
pub fn erts_internal_cmp_term(_: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(Eterm::small(match crate::term::cmp(x[0], x[1]) {
        core::cmp::Ordering::Less => -1,
        core::cmp::Ordering::Equal => 0,
        core::cmp::Ordering::Greater => 1,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn math_bignum_out_of_f64_range_is_badarith() {
        // 1 bsl 2000 (32 limbs, top bit 2000 > f64::MAX_EXP).
        let mut limbs = vec![0u64; 32];
        limbs[31] = 1 << 16;
        let mut f = heap::HeapFrag::new();
        let big = heap::make_bignum(&mut f, false, &limbs);
        assert_eq!(num(big).unwrap_err(), Exc::badarith());
        assert_eq!(num(atom::atom("foo")).unwrap_err(), Exc::badarg());
        let fits = heap::make_bignum(&mut f, false, &[0, 1]);
        assert_eq!(num(fits).unwrap(), 2f64.powi(64));
    }
}
