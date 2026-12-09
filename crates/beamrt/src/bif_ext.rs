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
use crate::ets::{
    self, Access, Atomics, Counters, EtsError, MatchSpec, MatchSpecMode, SelectChunk, SelectCont,
    Table, TableType,
};
use crate::heap;
use crate::map;
use crate::nif::builtin::MagicRef;
use crate::nif::heap::{self as nh, Heap as NHeap};
use crate::nif_bridge::{from_nif, to_nif};
use crate::process::Process;
use crate::term::Eterm;
use beamc_core::abi;
use std::borrow::Cow;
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

#[inline]
fn int_i128(t: Eterm) -> Result<i128, Exc> {
    match t.as_small() {
        Some(v) => Ok(v as i128),
        None => big_i128(t),
    }
}

#[cold]
#[inline(never)]
fn big_i128(t: Eterm) -> Result<i128, Exc> {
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

fn table(t: Eterm) -> Result<ets::TableRef, Exc> {
    if !(t.is_atom() || t.as_small().is_some()) {
        return Err(Exc::badarg());
    }
    ets::whereis_ref(t.0).ok_or_else(Exc::badarg)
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

/// A reusable arena for ETS BIFs that still use a NIF heap, such as `update_counter`
/// and match-spec operations. It is cleared when the BIF returns (or freed if it grew
/// large). A nested call gets its own arena while the thread's slot is in use.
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

fn with_objects<R>(x: Eterm, use_objects: impl FnOnce(&[nh::Term]) -> R) -> Result<R, Exc> {
    if x.is_tuple() {
        return Ok(use_objects(core::slice::from_ref(&x.0)));
    }
    let len = x.proper_list_len().ok_or_else(Exc::badarg)?;
    let mut items = Vec::with_capacity(len);
    items.extend(x.list_iter().map(|o| o.0));
    Ok(use_objects(&items))
}

pub fn ets_insert(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    with_objects(x[1], |objs| {
        charge(p, objs.len());
        tab.insert(caller(p), objs).map_err(ets_err)?;
        Ok(Eterm::TRUE)
    })?
}

pub fn ets_insert_new(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    with_objects(x[1], |objs| {
        charge(p, objs.len());
        Ok(bool_term(tab.insert_new(caller(p), objs).map_err(ets_err)?))
    })?
}

pub fn ets_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    table(x[0])?
        .lookup_list(caller(p), x[1].0, p)
        .map_err(ets_err)
}

pub fn ets_lookup_element(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let pos = small_usize(x[2])?;
    tab.lookup_element_or(caller(p), x[1].0, pos, x.get(3).copied(), p)
        .map_err(ets_err)
}

pub fn ets_member(p: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(bool_term(
        table(x[0])?.member(caller(p), x[1].0).map_err(ets_err)?,
    ))
}

pub fn ets_delete(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    if x.len() == 1 {
        ets::delete_table(&tab, caller(p)).map_err(ets_err)?;
    } else {
        tab.delete(caller(p), x[1].0).map_err(ets_err)?;
    }
    Ok(Eterm::TRUE)
}

pub fn ets_delete_object(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    tab.delete_object(caller(p), x[1].0).map_err(ets_err)?;
    Ok(Eterm::TRUE)
}

pub fn ets_delete_all_objects(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    charge(p, tab.size());
    tab.delete_all_objects(caller(p)).map_err(ets_err)?;
    Ok(Eterm::TRUE)
}

pub fn ets_take(p: &mut Process, x: &[Eterm]) -> BifResult {
    table(x[0])?
        .take_list_into_process(caller(p), x[1].0, p)
        .map_err(ets_err)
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

fn compiled_ms_type() -> &'static MagicRef<Arc<MatchSpec>> {
    static T: OnceLock<MagicRef<Arc<MatchSpec>>> = OnceLock::new();
    T.get_or_init(|| MagicRef::new("ets_compiled_ms"))
}

fn select_cont_type() -> &'static MagicRef<SelectCont> {
    static T: OnceLock<MagicRef<SelectCont>> = OnceLock::new();
    T.get_or_init(|| MagicRef::new("ets_select_cont"))
}

fn match_spec(ms: Eterm, h: &mut NHeap) -> Result<MatchSpec, Exc> {
    MatchSpec::compile(to_nif(ms, h)).map_err(|_| Exc::badarg())
}

fn lookup_pair_or_end(p: &mut Process, entry: Option<(nh::Term, Vec<nh::Term>)>) -> Eterm {
    match entry {
        Some((k, objs)) => {
            let kt = from_nif(k, p);
            let list = nif_list_out(p, &objs);
            heap::make_tuple(p, &[kt, list])
        }
        None => a("$end_of_table"),
    }
}

fn chunk_out(p: &mut Process, chunk: SelectChunk) -> BifResult {
    Ok(match chunk {
        SelectChunk::EndOfTable => a("$end_of_table"),
        SelectChunk::Done(items) => {
            let list = nif_list_out(p, &items);
            heap::make_tuple(p, &[list, a("$end_of_table")])
        }
        SelectChunk::More(items, cont) => {
            let list = nif_list_out(p, &items);
            let cont_term = select_cont_type().make(p, cont)?;
            heap::make_tuple(p, &[list, cont_term])
        }
    })
}

pub fn ets_first_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let entry = tab.first_lookup(caller(p), &mut h).map_err(ets_err)?;
    Ok(lookup_pair_or_end(p, entry))
}

pub fn ets_last_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let entry = tab.last_lookup(caller(p), &mut h).map_err(ets_err)?;
    Ok(lookup_pair_or_end(p, entry))
}

pub fn ets_next_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let entry = tab.next_lookup(caller(p), key, &mut h).map_err(ets_err)?;
    Ok(lookup_pair_or_end(p, entry))
}

pub fn ets_prev_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let entry = tab.prev_lookup(caller(p), key, &mut h).map_err(ets_err)?;
    Ok(lookup_pair_or_end(p, entry))
}

pub fn ets_match_spec_compile(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut h = Scratch::take();
    let spec = Arc::new(match_spec(x[0], &mut h)?);
    compiled_ms_type().make(p, spec)
}

pub fn ets_is_compiled_ms(_: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(bool_term(compiled_ms_type().get(&x[0]).is_some()))
}

pub fn ets_match_spec_run_r(p: &mut Process, x: &[Eterm]) -> BifResult {
    let items = list_vec(x[0])?;
    let spec = Arc::clone(compiled_ms_type().get(&x[1]).ok_or_else(Exc::badarg)?);
    let mut acc = x[2];
    charge(p, items.len());
    let pid = caller(p);
    let mut h = Scratch::take();
    for item in items {
        let term = to_nif(item, &mut h);
        if let Some(res) = spec.run_with_pid(term, &mut h, pid) {
            let out = from_nif(res, p);
            acc = heap::make_cons(p, out, acc);
        }
        h.clear();
    }
    Ok(acc)
}

pub fn erlang_match_spec_test(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mode = if x[2] == a("table") {
        MatchSpecMode::Table
    } else if x[2] == a("trace") {
        MatchSpecMode::Trace
    } else {
        return Err(Exc::badarg());
    };
    if mode == MatchSpecMode::Trace && x[0].proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    let mut h = Scratch::take();
    let ms = to_nif(x[1], &mut h);
    match MatchSpec::compile_with_mode(ms, mode) {
        Err(err) => {
            let msg = heap::make_charlist(p, &err.0);
            let entry = heap::make_tuple(p, &[Eterm::ERROR, msg]);
            let list = heap::make_list(p, &[entry]);
            Ok(heap::make_tuple(p, &[Eterm::ERROR, list]))
        }
        Ok(spec) => {
            let target = to_nif(x[0], &mut h);
            let outcome = spec.run_outcome(target, &mut h, caller(p));
            let result = from_nif(outcome.result, p);
            let flags: Vec<Eterm> = outcome.flags.into_iter().map(a).collect();
            let flags_list = heap::make_list(p, &flags);
            Ok(heap::make_tuple(
                p,
                &[Eterm::OK, result, flags_list, Eterm::NIL],
            ))
        }
    }
}

pub fn ets_select(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let spec = match_spec(x[1], &mut h)?;
    charge(p, tab.size());
    let res = tab.select(caller(p), &spec, &mut h).map_err(ets_err)?;
    Ok(nif_list_out(p, &res))
}

pub fn ets_select3(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let limit = small_usize(x[2])?;
    let mut h = Scratch::take();
    let spec = Arc::new(match_spec(x[1], &mut h)?);
    charge(p, limit);
    let chunk = tab
        .to_arc()
        .select_chunk_start(caller(p), spec, limit, false, &mut h)
        .map_err(ets_err)?;
    chunk_out(p, chunk)
}

pub fn ets_select_cont(p: &mut Process, x: &[Eterm]) -> BifResult {
    if x[0] == a("$end_of_table") {
        return Ok(a("$end_of_table"));
    }
    let cont = select_cont_type()
        .get(&x[0])
        .ok_or_else(Exc::badarg)?
        .clone();
    let mut h = Scratch::take();
    let chunk = cont.step(caller(p), &mut h).map_err(ets_err)?;
    chunk_out(p, chunk)
}

pub fn ets_select_reverse2(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let spec = match_spec(x[1], &mut h)?;
    charge(p, tab.size());
    let res = tab
        .select_reverse(caller(p), &spec, &mut h)
        .map_err(ets_err)?;
    Ok(nif_list_out(p, &res))
}

pub fn ets_select_reverse3(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let limit = small_usize(x[2])?;
    let mut h = Scratch::take();
    let spec = Arc::new(match_spec(x[1], &mut h)?);
    charge(p, limit);
    let chunk = tab
        .to_arc()
        .select_chunk_start(caller(p), spec, limit, true, &mut h)
        .map_err(ets_err)?;
    chunk_out(p, chunk)
}

pub fn ets_select_replace(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let spec = match_spec(x[1], &mut h)?;
    charge(p, tab.size());
    let n = tab.select_replace(caller(p), &spec).map_err(ets_err)?;
    Ok(Eterm::small(n as i64))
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

pub fn ets_match3(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let limit = small_usize(x[2])?;
    let mut h = Scratch::take();
    let pat = to_nif(x[1], &mut h);
    let spec = Arc::new(MatchSpec::from_match_pattern(pat).map_err(|_| Exc::badarg())?);
    charge(p, limit);
    let chunk = tab
        .to_arc()
        .select_chunk_start(caller(p), spec, limit, false, &mut h)
        .map_err(ets_err)?;
    chunk_out(p, chunk)
}

pub fn ets_match_object(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let pat = to_nif(x[1], &mut h);
    charge(p, tab.size());
    let res = tab.match_object(caller(p), pat, &mut h).map_err(ets_err)?;
    Ok(nif_list_out(p, &res))
}

pub fn ets_match_object3(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let limit = small_usize(x[2])?;
    let mut h = Scratch::take();
    let pat = to_nif(x[1], &mut h);
    let spec = Arc::new(MatchSpec::from_object_pattern(pat).map_err(|_| Exc::badarg())?);
    charge(p, limit);
    let chunk = tab
        .to_arc()
        .select_chunk_start(caller(p), spec, limit, false, &mut h)
        .map_err(ets_err)?;
    chunk_out(p, chunk)
}

pub fn ets_internal_delete_all(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    if x[1] != Eterm::UNDEFINED {
        return Ok(x[1]);
    }
    charge(p, tab.size());
    let n = tab.delete_all_objects_count(caller(p)).map_err(ets_err)?;
    Ok(Eterm::small(n as i64))
}

/// `ets:internal_request_all/0`: sends one `{Ref, Tabs}` message per normal scheduler
/// to `self()` (matching OTP 29 `ets:all/0`'s `receive_all(Ref, schedulers, [])` loop).
pub fn ets_internal_request_all(p: &mut Process, _: &[Eterm]) -> BifResult {
    let ref_term = heap::make_ref(p, crate::scheduler::new_ref_id(), 0);
    let ids: Vec<Eterm> = ets::all_tables()
        .iter()
        .map(|t| Eterm(ets::tab_id_term(t)))
        .collect();
    let list = heap::make_list(p, &ids);
    let schedulers = crate::scheduler::runtime().schedulers.len().max(1);
    let self_pid = p.pid();
    let first_msg = heap::make_tuple(p, &[ref_term, list]);
    let _ = crate::scheduler::send(Some(p), self_pid, first_msg, false);
    if schedulers > 1 {
        let empty_msg = heap::make_tuple(p, &[ref_term, Eterm::NIL]);
        for _ in 1..schedulers {
            let _ = crate::scheduler::send(Some(p), self_pid, empty_msg, false);
        }
    }
    Ok(ref_term)
}

pub fn ets_rename(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let res = tab.to_arc().rename(caller(p), x[1].0).map_err(ets_err)?;
    Ok(Eterm(res))
}

pub fn ets_setopts(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let opts = to_nif(x[1], &mut h);
    tab.setopts(caller(p), opts).map_err(ets_err)?;
    Ok(Eterm::TRUE)
}

pub fn ets_slot(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let idx = small_usize(x[1])?;
    let mut h = Scratch::take();
    match tab.slot(caller(p), idx, &mut h).map_err(ets_err)? {
        Some(objs) => Ok(nif_list_out(p, &objs)),
        None => Ok(a("$end_of_table")),
    }
}

pub fn erts_internal_ets_lookup_binary_info(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let objs = tab.lookup(caller(p), key, &mut h).map_err(ets_err)?;
    let mut stack: Vec<Eterm> = objs.iter().map(|&t| from_nif(t, p)).collect();
    let mut infos: Vec<Eterm> = Vec::new();
    while let Some(t) = stack.pop() {
        if t.is_cons() {
            stack.push(t.tail());
            stack.push(t.head());
        } else if t.is_tuple() {
            stack.extend_from_slice(t.tuple_elems());
        } else if t.is_map() {
            for (k, v) in map::sorted_entries(t) {
                stack.push(v);
                stack.push(k);
            }
        } else if t.is_record() {
            let n = crate::record::desc_of(t).fields.len();
            for i in 0..n {
                stack.push(crate::record::value(t, i));
            }
        } else if t.is_boxed() {
            if let Some(rc) = binary::root_rc_binary(t) {
                // SAFETY: `t` is a live `HDR_REFC_BIN` or `HDR_SUB_BIN` on `p`'s heap keeping `rc` alive.
                let (id, size, refc) = unsafe {
                    (
                        rc as u64,
                        (*rc).len() as u64,
                        (*rc).hdr.refc().load(core::sync::atomic::Ordering::Relaxed) as u64,
                    )
                };
                let id_t = heap::make_int_i128(p, i128::from(id));
                let sz_t = heap::make_int_i128(p, i128::from(size));
                let rc_t = heap::make_int_i128(p, i128::from(refc));
                infos.push(heap::make_tuple(p, &[id_t, sz_t, rc_t]));
            }
        }
    }
    Ok(heap::make_list(p, &infos))
}

pub fn erts_internal_ets_super_user(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[0].is_boolean() {
        return Err(Exc::badarg());
    }
    ets::set_super_user(caller(p), x[0] == Eterm::TRUE);
    Ok(Eterm::OK)
}

pub fn ets_whereis(_: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[0].is_atom() {
        return Err(Exc::badarg());
    }
    Ok(match ets::whereis(x[0].0) {
        Some(t) if t.opts.named_table => Eterm::small(t.tid as i64),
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
        Eterm(tab.name())
    } else if item == a("id") {
        Eterm(ets::tab_id_term(tab))
    } else if item == a("protection") {
        a(match tab.access() {
            Access::Public => "public",
            Access::Protected => "protected",
            Access::Private => "private",
        })
    } else if item == a("memory") {
        Eterm::small(tab.memory_words() as i64)
    } else if item == a("read_concurrency") {
        bool_term(tab.opts.read_concurrency)
    } else if item == a("write_concurrency") {
        if ty == TableType::OrderedSet {
            bool_term(tab.opts.write_concurrency.is_enabled())
        } else {
            match tab.opts.write_concurrency {
                ets::WriteConcurrency::Off => Eterm::FALSE,
                ets::WriteConcurrency::On => Eterm::TRUE,
                ets::WriteConcurrency::Auto => a("auto"),
                ets::WriteConcurrency::FixedLocks(n) => heap::make_tuple(
                    p,
                    &[
                        a("debug_hash_fixed_number_of_locks"),
                        Eterm::small(n as i64),
                    ],
                ),
            }
        }
    } else if item == a("decentralized_counters") {
        bool_term(tab.opts.decentralized_counters)
    } else if item == a("compressed")
        || item == a("fixed")
        || item == a("safe_fixed")
        || item == a("safe_fixed_monotonic_time")
    {
        Eterm::FALSE
    } else if item == a("stats") {
        match ty {
            TableType::OrderedSet => {
                if tab.opts.write_concurrency.is_enabled() {
                    // Synthetic stats stub for `write_concurrency` ordered_set:
                    // `{RoutingNodes, MinDepth, MaxDepth}`. When `force_split` is stimulated,
                    // return the self-consistent split tuple `{1, 2, 1}`; otherwise `{0, 1, 0}`.
                    let (routing, min_d, max_d) = if tab.force_split_stimulated() {
                        (1i64, 2i64, 1i64)
                    } else {
                        (0i64, 1i64, 0i64)
                    };
                    heap::make_tuple(
                        p,
                        &[
                            Eterm::small(routing),
                            Eterm::small(min_d),
                            Eterm::small(max_d),
                        ],
                    )
                } else {
                    Eterm::FALSE
                }
            }
            _ => {
                let shards = tab.shard_count().max(1);
                let avg = heap::make_float(p, size as f64 / shards as f64);
                let zero_f = heap::make_float(p, 0.0);
                heap::make_tuple(
                    p,
                    &[
                        Eterm::small(shards as i64),
                        avg,
                        zero_f,
                        zero_f,
                        Eterm::small(0),
                        Eterm::small(0),
                        Eterm::small(0),
                        Eterm::small(shards as i64),
                    ],
                )
            }
        }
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
    match ets::pterm::get_for_process(p, x[0]) {
        Some(value) => Ok(value),
        None if x.len() == 2 => Ok(x[1]),
        None => Err(Exc::badarg()),
    }
}

pub fn pt_get_all(p: &mut Process, _: &[Eterm]) -> BifResult {
    let all = ets::pterm::get_all_for_process(p);
    charge(p, all.len());
    let items: Vec<Eterm> = all
        .into_iter()
        .map(|(key, value)| heap::make_tuple(p, &[key, value]))
        .collect();
    Ok(heap::make_list(p, &items))
}

pub fn pt_put(p: &mut Process, x: &[Eterm]) -> BifResult {
    charge(p, heap::size_of_term(x[1]));
    ets::pterm::put_term(x[0], x[1], false);
    Ok(Eterm::OK)
}

pub fn pt_erase(_: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(bool_term(ets::pterm::erase_term(x[0])))
}

pub fn pt_put_new(_: &mut Process, x: &[Eterm]) -> BifResult {
    if ets::pterm::put_term(x[0], x[1], true) {
        Ok(Eterm::OK)
    } else {
        Err(Exc::badarg())
    }
}

pub fn pt_erase_all(_: &mut Process, _: &[Eterm]) -> BifResult {
    ets::pterm::erase_all();
    Ok(Eterm::OK)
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

fn atomics_type() -> &'static MagicRef<Atomics> {
    static TYPE: OnceLock<MagicRef<Atomics>> = OnceLock::new();
    TYPE.get_or_init(|| MagicRef::new("atomics"))
}

fn counters_type() -> &'static MagicRef<Counters> {
    static TYPE: OnceLock<MagicRef<Counters>> = OnceLock::new();
    TYPE.get_or_init(|| MagicRef::new("counters"))
}

fn atomics_of(term: &Eterm) -> Result<&Atomics, Exc> {
    atomics_type().get(term).ok_or_else(Exc::badarg)
}

fn counters_of(term: &Eterm) -> Result<&Counters, Exc> {
    counters_type().get(term).ok_or_else(Exc::badarg)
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
    make_atomics(p, n, signed)
}

pub fn atomics_new_encoded(p: &mut Process, args: &[Eterm]) -> BifResult {
    let size = small_usize(args[0])?;
    let options = small_usize(args[1])?;
    make_atomics(p, size, options & 1 != 0)
}

fn make_atomics(p: &mut Process, size: usize, signed: bool) -> BifResult {
    let atomics = Atomics::new(size, signed).map_err(bad)?;
    let owned = atomics.owned_bytes();
    atomics_type().make_owning(p, atomics, owned)
}

pub fn atomics_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = atomics_of(&x[0])?.get(small_usize(x[1])?).map_err(bad)?;
    Ok(int_out(p, v))
}
pub fn atomics_put(_: &mut Process, x: &[Eterm]) -> BifResult {
    atomics_of(&x[0])?
        .put(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn atomics_add(_: &mut Process, x: &[Eterm]) -> BifResult {
    atomics_of(&x[0])?
        .add(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn atomics_add_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = atomics_of(&x[0])?
        .add_get(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(int_out(p, v))
}
pub fn atomics_sub(_: &mut Process, x: &[Eterm]) -> BifResult {
    atomics_of(&x[0])?
        .sub(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn atomics_sub_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = atomics_of(&x[0])?
        .sub_get(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(int_out(p, v))
}
pub fn atomics_exchange(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = atomics_of(&x[0])?
        .exchange(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(int_out(p, v))
}
pub fn atomics_compare_exchange(p: &mut Process, x: &[Eterm]) -> BifResult {
    let r = atomics_of(&x[0])?
        .compare_exchange(small_usize(x[1])?, int_i128(x[2])?, int_i128(x[3])?)
        .map_err(bad)?;
    Ok(match r {
        None => Eterm::OK,
        Some(cur) => int_out(p, cur),
    })
}
pub fn atomics_info(p: &mut Process, x: &[Eterm]) -> BifResult {
    let at = atomics_of(&x[0])?;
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
    make_counters(p, n, wc)
}

pub fn counters_new_concurrent(p: &mut Process, args: &[Eterm]) -> BifResult {
    make_counters(p, small_usize(args[0])?, true)
}

fn make_counters(p: &mut Process, size: usize, concurrent: bool) -> BifResult {
    let counters = Counters::new(size, concurrent).map_err(bad)?;
    let owned = counters.owned_bytes();
    counters_type().make_owning(p, counters, owned)
}
pub fn counters_get(p: &mut Process, x: &[Eterm]) -> BifResult {
    let v = counters_of(&x[0])?.get(small_usize(x[1])?).map_err(bad)?;
    Ok(heap::make_int(p, v))
}
pub fn counters_put(_: &mut Process, x: &[Eterm]) -> BifResult {
    counters_of(&x[0])?
        .put(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn counters_add(_: &mut Process, x: &[Eterm]) -> BifResult {
    counters_of(&x[0])?
        .add(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn counters_sub(_: &mut Process, x: &[Eterm]) -> BifResult {
    counters_of(&x[0])?
        .sub(small_usize(x[1])?, int_i128(x[2])?)
        .map_err(bad)?;
    Ok(Eterm::OK)
}
pub fn counters_info(p: &mut Process, x: &[Eterm]) -> BifResult {
    let c = counters_of(&x[0])?;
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
            } else if opt == a("local") {
                opts.local = true;
            } else if opt == a("deterministic") {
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
    let bytes = etf::encode_with(x[0].0, opts).map_err(|_| Exc::badarg())?;
    Ok(heap::make_binary_from_vec(p, bytes))
}

pub fn binary_to_term(p: &mut Process, x: &[Eterm]) -> BifResult {
    let data = bin_bytes(x[0])?;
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
    // Decode into a detached `HeapFrag` (backed by the thread-local SmallBlockPool,
    // zero `mprotect`/futex) so any mid-decode `badarg` drops the fragment cleanly
    // without polluting `p.heap.overflow` / `p.heap.mso` or tripping `max_heap_size`.
    let mut frag = heap::HeapFrag::new();
    let mut h = crate::nif::heap::TermHeap::from_alloc(&mut frag);
    let (t, n) = etf::decode_prefix(&data, &mut h, safe).map_err(|_| Exc::badarg())?;
    p.attach_frag(frag);
    // Like ERTS, bytes after the first complete term are ignored (`used` reports them).
    let v = Eterm(t);
    if used {
        return Ok(heap::make_tuple(p, &[v, Eterm::small(n as i64)]));
    }
    Ok(v)
}

/// `erlang:error/2,3` (`Args` / `Options` only feed the stacktrace in ERTS).
pub fn error_2(_: &mut Process, x: &[Eterm]) -> BifResult {
    Err(Exc::error(x[0]))
}

fn put_bitlist(w: &mut BitWriter, root: Eterm) -> Result<(), Exc> {
    let mut stack = vec![root];
    while let Some(mut cur) = stack.pop() {
        while cur.is_cons() {
            let h = cur.head();
            let tail = cur.tail();
            if let Some(b) = h.as_small() {
                if !(0..=255).contains(&b) {
                    return Err(Exc::badarg());
                }
                w.put_bits(b as u64, 8);
                cur = tail;
            } else if h.is_bitstring() {
                let (base, off, n) = binary::parts(h);
                w.put_bitstring(base, off, n);
                cur = tail;
            } else if h.is_cons() {
                if !tail.is_nil() {
                    stack.push(tail);
                }
                cur = h;
            } else if h.is_nil() {
                cur = tail;
            } else {
                return Err(Exc::badarg());
            }
        }
        if cur.is_bitstring() {
            let (base, off, n) = binary::parts(cur);
            w.put_bitstring(base, off, n);
        } else if !cur.is_nil() {
            return Err(Exc::badarg());
        }
    }
    Ok(())
}

pub fn list_to_bitstring(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !(x[0].is_cons() || x[0].is_nil()) {
        return Err(Exc::badarg());
    }
    let mut w = BitWriter::default();
    put_bitlist(&mut w, x[0])?;
    charge(p, w.bytes.len());
    Ok(w.finish(p))
}

// ------------------------------------------------------------------------------------------
// binary
// ------------------------------------------------------------------------------------------

#[inline]
fn bin_bytes(t: Eterm) -> Result<Cow<'static, [u8]>, Exc> {
    binary::borrow_binary(t).ok_or_else(Exc::badarg)
}

/// Search patterns of `binary:match/split/...`.
enum Pats {
    One(Cow<'static, [u8]>),
    Many(Vec<Cow<'static, [u8]>>),
}

impl Pats {
    fn as_slice(&self) -> &[Cow<'static, [u8]>] {
        match self {
            Pats::One(p) => core::slice::from_ref(p),
            Pats::Many(v) => v,
        }
    }
}

/// Search patterns: a non-empty binary, a non-empty list of non-empty binaries, or a
/// `binary:compile_pattern/1` result (`{bm | ac, Pattern}`).
fn patterns(t: Eterm) -> Result<Pats, Exc> {
    let t = compiled_pattern_source(t).unwrap_or(t);
    let pat = |b: Eterm| {
        let s = bin_bytes(b)?;
        if s.is_empty() {
            Err(Exc::badarg())
        } else {
            Ok(s)
        }
    };
    if t.is_binary() {
        return Ok(Pats::One(pat(t)?));
    }
    if t.proper_list_len().ok_or_else(Exc::badarg)? == 0 {
        return Err(Exc::badarg());
    }
    Ok(Pats::Many(
        t.list_iter().map(pat).collect::<Result<_, _>>()?,
    ))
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
    let start = usize::try_from(s).map_err(|_| Exc::badarg())?;
    let end = usize::try_from(e).map_err(|_| Exc::badarg())?;
    if start > end || end > n {
        return Err(Exc::badarg());
    }
    Ok((start, end))
}

/// Leftmost-longest matcher for several patterns: candidate positions are found by the
/// patterns' first bytes (`memchr` for up to three distinct ones, a byte table otherwise).
struct AnyFinder<'a> {
    pats: &'a [Cow<'static, [u8]>],
    firsts: Vec<u8>,
    table: [bool; 256],
}

impl<'a> AnyFinder<'a> {
    fn new(pats: &'a [Cow<'static, [u8]>]) -> Self {
        let mut table = [false; 256];
        let mut firsts = Vec::new();
        for pat in pats {
            let b = pat[0];
            if !table[b as usize] {
                table[b as usize] = true;
                firsts.push(b);
            }
        }
        AnyFinder {
            pats,
            firsts,
            table,
        }
    }

    /// Leftmost-longest match inside `hay[from..to]`: `(pos, len)`.
    fn find(&self, hay: &[u8], from: usize, to: usize) -> Option<(usize, usize)> {
        let mut i = from;
        while i < to {
            let window = &hay[i..to];
            let at = match *self.firsts.as_slice() {
                [a] => memchr::memchr(a, window),
                [a, b] => memchr::memchr2(a, b, window),
                [a, b, c] => memchr::memchr3(a, b, c, window),
                _ => window.iter().position(|b| self.table[*b as usize]),
            }?;
            let c = i + at;
            let longest = self
                .pats
                .iter()
                .filter(|pat| c + pat.len() <= to && &hay[c..c + pat.len()] == pat.as_ref())
                .map(|pat| pat.len())
                .max();
            if let Some(len) = longest {
                return Some((c, len));
            }
            i = c + 1;
        }
        None
    }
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
    t.proper_list_len().ok_or_else(Exc::badarg)?;
    for opt in t.list_iter() {
        if opt == crate::atom!("global") {
            o.global = true;
        } else if opt == crate::atom!("trim") {
            o.trim = true;
        } else if opt == crate::atom!("trim_all") {
            o.trim_all = true;
        } else if opt.is_tuple() && opt.tuple_elems().len() == 2 {
            let [k, v] = [opt.tuple_elems()[0], opt.tuple_elems()[1]];
            if k == crate::atom!("scope") {
                o.scope = scope_of(v, n)?;
            } else if k == crate::atom!("insert_replaced") {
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

/// All (or the first) non-overlapping matches inside the scope, found lazily: one pattern
/// is searched with `memchr::memmem`, several leftmost-longest by [`AnyFinder`].
fn matches_in<'a>(
    hay: &'a [u8],
    pats: &'a [Cow<'static, [u8]>],
    o: &SearchOpts,
) -> impl Iterator<Item = (usize, usize)> + 'a {
    let (finder, any) = match pats {
        [pat] => (Some(memchr::memmem::Finder::new(pat.as_ref())), None),
        _ => (None, Some(AnyFinder::new(pats))),
    };
    let (mut i, end, global) = (o.scope.0, o.scope.1, o.global);
    let mut done = false;
    core::iter::from_fn(move || {
        if done || i > end {
            return None;
        }
        let found = match &finder {
            Some(f) => f.find(&hay[i..end]).map(|at| (i + at, f.needle().len())),
            None => any.as_ref().and_then(|f| f.find(hay, i, end)),
        };
        match found {
            Some((pos, len)) => {
                i = pos + len;
                done = !global;
                Some((pos, len))
            }
            None => {
                done = true;
                None
            }
        }
    })
}

/// Bytes `[s, e)` of the binary `t` whose bytes are `hay`: a heap binary when small (so no
/// small part keeps a large parent alive), otherwise a sub-binary sharing `t`'s storage,
/// as ERTS does.
fn byte_part(p: &mut Process, t: Eterm, hay: &[u8], s: usize, e: usize) -> Eterm {
    if e - s <= crate::term::HEAP_BIN_LIMIT {
        return heap::make_binary(p, &hay[s..e]);
    }
    // `off` is `t`'s absolute bit offset in `root` (may be non-byte-aligned);
    // byte slice `[s, e)` starts at `off + 8 * s` bits.
    let (root, off) = binary::unwrap_root(t);
    heap::make_sub_binary(p, root, off + 8 * s as u64, 8 * (e - s) as u64)
}

/// Fast path for `binary:split/2,3` when the pattern is a single non-empty binary and
/// options contain only simple flags (`global`, `trim`, `trim_all`) — zero heap `Vec`
/// allocations, direct `memchr::memchr` (1-byte) or stack `memchr::memmem::Finder` (>=2-byte).
fn try_binary_split_single_pattern(
    p: &mut Process,
    hay_term: Eterm,
    hay: &[u8],
    pat_term: Eterm,
    opts_term: Option<Eterm>,
) -> Option<BifResult> {
    if !pat_term.is_binary() {
        return None;
    }
    let pat = bin_bytes(pat_term).ok()?;
    let pat: &[u8] = &pat;
    if pat.is_empty() {
        return Some(Err(Exc::badarg()));
    }
    let (mut global, mut trim, mut trim_all) = (false, false, false);
    if let Some(t) = opts_term {
        let mut cur = t;
        while cur.is_cons() {
            let opt = cur.head();
            cur = cur.tail();
            if opt == crate::atom!("global") {
                global = true;
            } else if opt == crate::atom!("trim") {
                trim = true;
            } else if opt == crate::atom!("trim_all") {
                trim_all = true;
            } else {
                return None;
            }
        }
        if !cur.is_nil() {
            return Some(Err(Exc::badarg()));
        }
    }
    charge(p, hay.len());
    let single_byte = (pat.len() == 1).then(|| pat[0]);
    let finder = (pat.len() > 1).then(|| memchr::memmem::Finder::new(pat));
    let mut list = heap::ListBuilder::new();
    let mut empty = Eterm::NIL;
    let mut held_empty = 0usize;
    let mut last = 0usize;
    let mut i = 0usize;
    loop {
        let pos = if i <= hay.len() {
            if let Some(needle) = single_byte {
                memchr::memchr(needle, &hay[i..]).map(|at| i + at)
            } else {
                finder
                    .as_ref()
                    .and_then(|f| f.find(&hay[i..]))
                    .map(|at| i + at)
            }
        } else {
            None
        };
        let (start, end, next, done) = match pos {
            Some(at) => (last, at, at + pat.len(), !global),
            None => (last, hay.len(), hay.len(), true),
        };
        last = next;
        if start == end {
            if !trim_all {
                held_empty += 1;
            }
        } else {
            if held_empty > 0 {
                push_empty_parts(p, &mut list, &mut empty, core::mem::take(&mut held_empty));
            }
            let part = byte_part(p, hay_term, hay, start, end);
            list.push(p, part);
        }
        if done {
            if pos.is_some() {
                // Non-global split: emit the remainder after the first match.
                let tail_start = last;
                let tail_end = hay.len();
                if tail_start == tail_end {
                    if !trim_all {
                        held_empty += 1;
                    }
                } else {
                    if held_empty > 0 {
                        push_empty_parts(p, &mut list, &mut empty, core::mem::take(&mut held_empty));
                    }
                    let part = byte_part(p, hay_term, hay, tail_start, tail_end);
                    list.push(p, part);
                }
            }
            break;
        }
        i = next;
    }
    if !trim {
        push_empty_parts(p, &mut list, &mut empty, held_empty);
    }
    Some(Ok(list.finish(Eterm::NIL)))
}

pub fn binary_split(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let hay: &[u8] = &hay;
    if let Some(res) = try_binary_split_single_pattern(p, x[0], hay, x[1], x.get(2).copied()) {
        return res;
    }
    let pats = patterns(x[1])?;
    let o = search_opts(x.get(2).copied(), hay.len())?;
    charge(p, hay.len());
    // Parts go straight onto the heap as they are found. `trim` drops trailing empty
    // parts: empty parts are held back (counted) until a non-empty one follows.
    let mut list = heap::ListBuilder::new();
    let mut empty = Eterm::NIL;
    let mut held_empty = 0usize;
    let mut last = 0;
    let ends = matches_in(hay, pats.as_slice(), &o)
        .map(|(pos, len)| (pos, pos + len))
        .chain(core::iter::once((hay.len(), hay.len())));
    for (pos, next) in ends {
        let (start, end) = (last, pos);
        last = next;
        if start == end {
            if !o.trim_all {
                held_empty += 1;
            }
            continue;
        }
        if held_empty > 0 {
            push_empty_parts(p, &mut list, &mut empty, core::mem::take(&mut held_empty));
        }
        let part = byte_part(p, x[0], hay, start, end);
        list.push(p, part);
    }
    if !o.trim {
        push_empty_parts(p, &mut list, &mut empty, held_empty);
    }
    Ok(list.finish(Eterm::NIL))
}

/// Pushes `n` empty binaries, sharing one immutable `<<>>` term.
fn push_empty_parts(p: &mut Process, list: &mut heap::ListBuilder, empty: &mut Eterm, n: usize) {
    if n > 0 && empty.is_nil() {
        *empty = heap::make_binary(p, &[]);
    }
    for _ in 0..n {
        list.push(p, *empty);
    }
}

pub fn binary_match(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let hay: &[u8] = &hay;
    if x.len() == 2 && x[1].is_binary() {
        let pat = bin_bytes(x[1])?;
        let pat: &[u8] = &pat;
        if pat.is_empty() {
            return Err(Exc::badarg());
        }
        charge(p, hay.len());
        if hay.len() < pat.len() {
            return Ok(crate::atom!("nomatch"));
        }
        let found = if pat.len() == 1 {
            memchr::memchr(pat[0], hay)
        } else {
            memchr::memmem::find(hay, pat)
        };
        return Ok(match found {
            Some(pos) => {
                heap::make_tuple(p, &[Eterm::small(pos as i64), Eterm::small(pat.len() as i64)])
            }
            None => crate::atom!("nomatch"),
        });
    }
    let pats = patterns(x[1])?;
    let mut o = search_opts(x.get(2).copied(), hay.len())?;
    o.global = false;
    charge(p, hay.len());
    let first = matches_in(hay, pats.as_slice(), &o).next();
    Ok(match first {
        Some((pos, len)) => {
            heap::make_tuple(p, &[Eterm::small(pos as i64), Eterm::small(len as i64)])
        }
        None => crate::atom!("nomatch"),
    })
}

pub fn binary_matches(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let hay: &[u8] = &hay;
    let pats = patterns(x[1])?;
    let mut o = search_opts(x.get(2).copied(), hay.len())?;
    o.global = true;
    charge(p, hay.len());
    let mut list = heap::ListBuilder::new();
    for (pos, len) in matches_in(hay, pats.as_slice(), &o) {
        let m = heap::make_tuple(p, &[Eterm::small(pos as i64), Eterm::small(len as i64)]);
        list.push(p, m);
    }
    Ok(list.finish(Eterm::NIL))
}

pub fn binary_replace(p: &mut Process, x: &[Eterm]) -> BifResult {
    let hay = bin_bytes(x[0])?;
    let hay: &[u8] = &hay;
    let pats = patterns(x[1])?;
    let rep = bin_bytes(x[2])?;
    let rep: &[u8] = &rep;
    let o = search_opts(x.get(3).copied(), hay.len())?;
    if o.insert_at.iter().any(|&i| i > rep.len()) {
        return Err(Exc::badarg());
    }
    charge(p, hay.len());
    let mut out = Vec::with_capacity(hay.len());
    let mut last = 0;
    for (pos, len) in matches_in(hay, pats.as_slice(), &o) {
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
    let n = binary::exact_byte_len(x[0]).ok_or_else(Exc::badarg)?;
    let (s, e) = if x.len() == 2 {
        scope_of(x[1], n)?
    } else {
        part_range(n, x[1], x[2])?
    };
    let len = e - s;
    if len > crate::term::HEAP_BIN_LIMIT {
        let (root, off) = binary::unwrap_root(x[0]);
        return Ok(heap::make_sub_binary(p, root, off + 8 * s as u64, 8 * len as u64));
    }
    if let Some(hay) = binary::as_bytes(x[0]) {
        return Ok(heap::make_binary(p, &hay[s..e]));
    }
    let mut buf = [0u8; crate::term::HEAP_BIN_LIMIT];
    binary::read_bytes_range_into(x[0], s, &mut buf[..len]);
    Ok(heap::make_binary(p, &buf[..len]))
}

pub fn binary_at(_: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(hay) = binary::as_bytes(x[0]) {
        let i = small_usize(x[1])?;
        return hay
            .get(i)
            .map(|b| Eterm::small(*b as i64))
            .ok_or_else(Exc::badarg);
    }
    if !x[0].is_binary() {
        return Err(Exc::badarg());
    }
    let i = small_usize(x[1])?;
    binary::read_byte_at(x[0], i)
        .map(|b| Eterm::small(b as i64))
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
    let n = patterns(x[0])?.as_slice().len();
    let src = compiled_pattern_source(x[0]).unwrap_or(x[0]);
    let kind = if n == 1 {
        crate::atom!("bm")
    } else {
        crate::atom!("ac")
    };
    Ok(heap::make_tuple(p, &[kind, src]))
}

pub fn binary_first(_: &mut Process, x: &[Eterm]) -> BifResult {
    binary::read_byte_at(x[0], 0)
        .map(|b| Eterm::small(b as i64))
        .ok_or_else(Exc::badarg)
}

pub fn binary_last(_: &mut Process, x: &[Eterm]) -> BifResult {
    if let Some(hay) = binary::as_bytes(x[0]) {
        return hay
            .last()
            .map(|b| Eterm::small(*b as i64))
            .ok_or_else(Exc::badarg);
    }
    let n = binary::exact_byte_len(x[0]).ok_or_else(Exc::badarg)?;
    let last = n.checked_sub(1).ok_or_else(Exc::badarg)?;
    binary::read_byte_at(x[0], last)
        .map(|b| Eterm::small(b as i64))
        .ok_or_else(Exc::badarg)
}

fn bin_list(t: Eterm) -> Result<Vec<Cow<'static, [u8]>>, Exc> {
    let v = list_vec(t)?;
    if v.is_empty() {
        return Err(Exc::badarg());
    }
    v.into_iter().map(bin_bytes).collect()
}

pub fn binary_longest_common_prefix(p: &mut Process, x: &[Eterm]) -> BifResult {
    let bins = bin_list(x[0])?;
    let first: &[u8] = &bins[0];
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
    let first: &[u8] = &bins[0];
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
    let mut le = bytes.into_owned();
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
    let n = binary::exact_byte_len(x[0]).ok_or_else(Exc::badarg)?;
    let (s, e) = match x.len() {
        1 => (0, n),
        2 => scope_of(x[1], n)?,
        _ => part_range(n, x[1], x[2])?,
    };
    let len = e - s;
    charge(p, len);
    if let Some(hay) = binary::as_bytes(x[0]) {
        return Ok(heap::make_bytelist(p, &hay[s..e]));
    }
    if len <= crate::term::HEAP_BIN_LIMIT {
        let mut buf = [0u8; crate::term::HEAP_BIN_LIMIT];
        binary::read_bytes_range_into(x[0], s, &mut buf[..len]);
        return Ok(heap::make_bytelist(p, &buf[..len]));
    }
    let mut buf = vec![0u8; len];
    binary::read_bytes_range_into(x[0], s, &mut buf);
    Ok(heap::make_bytelist(p, &buf))
}

// ------------------------------------------------------------------------------------------
// os
// ------------------------------------------------------------------------------------------

fn text_arg(t: Eterm) -> Result<String, Exc> {
    crate::bif::text_of(t)
        .filter(|s| !s.contains('\0'))
        .ok_or_else(Exc::badarg)
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
pub fn os_getenv0(p: &mut Process, _: &[Eterm]) -> BifResult {
    let items: Vec<Eterm> = std::env::vars_os()
        .map(|(k, v)| {
            let s = format!("{}={}", k.to_string_lossy(), v.to_string_lossy());
            heap::make_charlist(p, &s)
        })
        .collect();
    Ok(heap::make_list(p, &items))
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
pub fn os_env(p: &mut Process, _: &[Eterm]) -> BifResult {
    let items: Vec<_> = std::env::vars_os()
        .map(|(key, val)| {
            let key = heap::make_charlist(p, &key.to_string_lossy());
            let val = heap::make_charlist(p, &val.to_string_lossy());
            heap::make_tuple(p, &[key, val])
        })
        .collect();
    Ok(heap::make_list(p, &items))
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
pub fn os_getenv(p: &mut Process, x: &[Eterm]) -> BifResult {
    let name = text_arg(x[0])?;
    match std::env::var_os(&name) {
        Some(v) => Ok(heap::make_charlist(p, &v.to_string_lossy())),
        None => Ok(x.get(1).copied().unwrap_or(Eterm::FALSE)),
    }
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
pub fn os_putenv(_: &mut Process, x: &[Eterm]) -> BifResult {
    let (k, v) = (text_arg(x[0])?, text_arg(x[1])?);
    if k.is_empty() || k.contains('=') {
        return Err(Exc::badarg());
    }
    // `std::env` serialises access through its own lock (ERTS uses an env rwlock too).
    std::env::set_var(k, v);
    Ok(Eterm::TRUE)
}

#[cfg(any(not(target_arch = "wasm32"), target_os = "wasi"))]
pub fn os_unsetenv(_: &mut Process, x: &[Eterm]) -> BifResult {
    let k = text_arg(x[0])?;
    if k.is_empty() || k.contains('=') {
        return Err(Exc::badarg());
    }
    std::env::remove_var(k);
    Ok(Eterm::TRUE)
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn os_getenv0(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::NIL)
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub use os_getenv0 as os_env;

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn os_getenv(_: &mut Process, x: &[Eterm]) -> BifResult {
    text_arg(x[0])?;
    Ok(x.get(1).copied().unwrap_or(Eterm::FALSE))
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn os_putenv(p: &mut Process, x: &[Eterm]) -> BifResult {
    text_arg(x[1])?;
    os_unsetenv(p, x)
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn os_unsetenv(_: &mut Process, x: &[Eterm]) -> BifResult {
    let k = text_arg(x[0])?;
    if k.is_empty() || k.contains('=') {
        return Err(Exc::badarg());
    }
    Ok(Eterm::FALSE)
}

pub fn os_getpid(p: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(heap::make_charlist(p, &crate::sys::process_id().to_string()))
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

/// Unified iterative chardata walker (SSOT for `unicode` and `re`/`stdio`):
/// flattens `t` (binary or arbitrarily deep improper/proper chardata list) using an
/// explicit heap stack with zero OS-stack recursion.
///
/// When `p` is `Some(proc)`, invalid code points or malformed/truncated binaries return
/// `Ok(Some(Stop))` with the unconverted tail reconstructed onto `proc`'s heap.
/// When `p` is `None`, any invalid/incomplete data immediately returns `Err(Exc::badarg())`.
fn walk_chardata(
    mut p: Option<&mut Process>,
    t: Eterm,
    enc: Enc,
    mut emit: impl FnMut(u32),
) -> Result<Option<Stop>, Exc> {
    if !(t.is_binary() || t.is_cons() || t.is_nil()) {
        return Err(Exc::badarg());
    }
    let unwind = |proc: &mut Process, mut rest: Eterm, tails: &[Eterm]| -> Eterm {
        for &tail in tails.iter().rev() {
            rest = heap::make_cons(proc, rest, tail);
        }
        rest
    };
    let mut tails: Vec<Eterm> = Vec::new();
    let mut cur = t;
    loop {
        if cur.is_binary() {
            let bytes = match binary::as_bytes(cur) {
                Some(b) => std::borrow::Cow::Borrowed(b),
                None => std::borrow::Cow::Owned(binary::to_bytes(cur)),
            };
            let mut i = 0;
            while i < bytes.len() {
                match decode_one(&bytes[i..], enc) {
                    Ok((cp, n)) => {
                        emit(cp);
                        i += n;
                    }
                    Err(incomplete) => {
                        let Some(proc) = p.as_deref_mut() else {
                            return Err(Exc::badarg());
                        };
                        let rest = heap::make_binary(proc, &bytes[i..]);
                        let wrapped = unwind(proc, rest, &tails);
                        return Ok(Some(if incomplete {
                            Stop::Incomplete(wrapped)
                        } else {
                            Stop::Error(wrapped)
                        }));
                    }
                }
            }
            match tails.pop() {
                Some(next) => cur = next,
                None => return Ok(None),
            }
            continue;
        }
        if cur.is_cons() {
            let h = cur.head();
            let tail = cur.tail();
            if let Some(c) = h.as_small() {
                let ok = (0..=0x10FFFF).contains(&c)
                    && !(0xD800..=0xDFFF).contains(&c)
                    && (enc != Enc::Latin1 || c <= 255);
                if !ok {
                    let Some(proc) = p.as_deref_mut() else {
                        return Err(Exc::badarg());
                    };
                    let wrapped = unwind(proc, cur, &tails);
                    return Ok(Some(Stop::Error(wrapped)));
                }
                emit(c as u32);
                cur = tail;
            } else if h.is_binary() || h.is_cons() {
                if !tail.is_nil() {
                    tails.push(tail);
                }
                cur = h;
            } else if h.is_nil() {
                cur = tail;
            } else {
                return Err(Exc::badarg());
            }
            continue;
        }
        if cur.is_nil() {
            match tails.pop() {
                Some(next) => cur = next,
                None => return Ok(None),
            }
            continue;
        }
        return Err(Exc::badarg());
    }
}

/// Flattens UTF-8 chardata into UTF-8 bytes iteratively (shared by `re` and `stdio`).
pub(crate) fn chardata_to_utf8(t: Eterm, out: &mut Vec<u8>) -> Result<(), Exc> {
    walk_chardata(None, t, Enc::Utf8, |cp| {
        if let Some(ch) = char::from_u32(cp) {
            let mut buf = [0u8; 4];
            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
        }
    })?;
    Ok(())
}

/// Flattens chardata into code points; `Err(Exc)` for non-chardata (badarg).
fn decode_chardata(
    p: &mut Process,
    t: Eterm,
    enc: Enc,
    out: &mut Vec<u32>,
) -> Result<Option<Stop>, Exc> {
    walk_chardata(Some(p), t, enc, |cp| out.push(cp))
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
    let stop = decode_chardata(p, x[0], enc, &mut cps)?;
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
    let stop = decode_chardata(p, x[0], in_enc, &mut cps)?;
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

const MAP_ITER_BATCH: usize = 64;

/// `Path` is a packed HAMT position (initially zero) or the remaining ordered keys.
/// OTP consumes tuple chains ending in `none` or `[Path | Map]`. In accumulator
/// mode it resumes from `[Path, Map | Acc]` until it receives the finished list.
pub fn erts_internal_map_next(p: &mut Process, x: &[Eterm]) -> BifResult {
    let (path, map, action) = (x[0], x[1], x[2]);
    let iterator = action == crate::atom!("iterator");
    if !map.is_map() || !(iterator || action.is_nil() || action.is_cons()) {
        return Err(Exc::badarg());
    }
    if iterator && (path.is_cons() || path.is_nil()) {
        return ordered_map_next(p, path, map);
    }

    if let Some((keys, values)) = map::flat_parts(map) {
        // OTP validates the integer path but returns the entire flatmap.
        let index = path.as_small().and_then(|i| usize::try_from(i).ok());
        if !index.is_some_and(|i| i <= keys.len()) {
            return Err(Exc::badarg());
        }
        let mut out = if iterator {
            crate::atom!("none")
        } else {
            action
        };
        for (&key, &value) in keys.iter().zip(values).rev() {
            out = map_iteration_entry(p, Eterm(key), Eterm(value), out, iterator);
        }
        return Ok(out);
    }

    let position = if let Some(position) = path.unsigned_u64() {
        u128::from(position)
    } else if path.is_boxed() && path.subtag() == abi::HDR_BIGNUM_POS && path.arity() == 2 {
        u128::from(path.word(0)) | u128::from(path.word(1)) << 64
    } else {
        return Err(Exc::badarg());
    };
    let mut cursor =
        map::HamtIter::from_position(map, position, !iterator).ok_or_else(Exc::badarg)?;
    let limit = (p.ctx.reds_left / 4).clamp(1, MAP_ITER_BATCH as i64) as usize;
    if iterator {
        let mut pairs = [(Eterm::NIL, Eterm::NIL); MAP_ITER_BATCH];
        let mut used = 0;
        for pair in cursor.by_ref().take(limit) {
            pairs[used] = pair;
            used += 1;
        }
        crate::bif::charge(p, 4 * used as i64);
        let tail = match cursor.position() {
            Some(next) => {
                let next = heap::make_int_i128(p, next as i128);
                heap::make_cons(p, next, map)
            }
            None => crate::atom!("none"),
        };
        return Ok(map_iterator_chain(p, &pairs[..used], tail));
    }

    let mut out = action;
    for (key, value) in cursor.by_ref().take(limit) {
        out = map_iteration_entry(p, key, value, out, false);
        crate::bif::charge(p, 4);
    }
    if let Some(next) = cursor.position() {
        let next = heap::make_int_i128(p, next as i128);
        out = heap::make_list_with_tail(p, &[next, map], out);
    }
    Ok(out)
}

fn ordered_map_next(p: &mut Process, mut keys: Eterm, map: Eterm) -> BifResult {
    let mut pairs = [(Eterm::NIL, Eterm::NIL); MAP_ITER_BATCH];
    let limit = (p.ctx.reds_left / 32).clamp(1, MAP_ITER_BATCH as i64) as usize;
    let mut used = 0;
    while used < limit && keys.is_cons() {
        let key = keys.head();
        let value = map::get(map, key).ok_or_else(Exc::badarg)?;
        pairs[used] = (key, value);
        used += 1;
        keys = keys.tail();
    }
    let tail = if keys.is_nil() {
        crate::atom!("none")
    } else if keys.is_cons() {
        heap::make_cons(p, keys, map)
    } else {
        return Err(Exc::badarg());
    };
    crate::bif::charge(p, 32 * used as i64);
    Ok(map_iterator_chain(p, &pairs[..used], tail))
}

fn map_iterator_chain(p: &mut Process, pairs: &[(Eterm, Eterm)], mut out: Eterm) -> Eterm {
    for &(key, value) in pairs.iter().rev() {
        out = heap::make_tuple(p, &[key, value, out]);
    }
    out
}

#[inline]
fn map_iteration_entry(
    p: &mut Process,
    key: Eterm,
    value: Eterm,
    tail: Eterm,
    iterator: bool,
) -> Eterm {
    if iterator {
        heap::make_tuple(p, &[key, value, tail])
    } else {
        let pair = heap::make_tuple(p, &[key, value]);
        heap::make_cons(p, pair, tail)
    }
}

/// `erts_internal:cmp_term(A, B)`: -1, 0 or 1 in exact term order.
pub fn erts_internal_cmp_term(_: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(Eterm::small(match crate::term::cmp_exact(x[0], x[1]) {
        core::cmp::Ordering::Less => -1,
        core::cmp::Ordering::Equal => 0,
        core::cmp::Ordering::Greater => 1,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn binary_part_rejects_non_addressable_end() {
        assert_eq!(part_range(4, Eterm::small(0), Eterm::small(1 << 32)), Err(Exc::badarg()));
        assert_eq!(part_range(4, Eterm::small(3), Eterm::small(-2)), Ok((1, 3)));
    }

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

    #[test]
    fn iterative_put_bitlist_and_chardata_handle_deep_nesting() {
        let mut f = heap::HeapFrag::new();
        let mut deep_bits = heap::make_list(&mut f, &[Eterm::small(b'a' as i64)]);
        for _ in 0..10_000 {
            deep_bits = heap::make_cons(&mut f, deep_bits, Eterm::NIL);
        }
        let mut w = BitWriter::default();
        put_bitlist(&mut w, deep_bits).expect("deep bitlist");
        assert_eq!(w.bytes, b"a");

        // Shared iterative chardata walker (used by both unicode and re).
        let mut deep_utf8 = heap::make_binary(&mut f, "λ".as_bytes());
        for _ in 0..10_000 {
            deep_utf8 = heap::make_cons(&mut f, deep_utf8, Eterm::NIL);
        }
        let mut out = Vec::new();
        chardata_to_utf8(deep_utf8, &mut out).expect("deep chardata utf8");
        assert_eq!(out, "λ".as_bytes());

        // Invalid UTF-8 buried deeply inside chardata returns badarg cleanly.
        let mut bad_utf8 = heap::make_binary(&mut f, &[0xFF]);
        for _ in 0..10_000 {
            bad_utf8 = heap::make_cons(&mut f, bad_utf8, Eterm::NIL);
        }
        let mut out2 = Vec::new();
        assert_eq!(chardata_to_utf8(bad_utf8, &mut out2), Err(Exc::badarg()));
    }

    #[test]
    fn binary_split_single_byte_fast_path_matches_otp_semantics() {
        let mut p = Process::new(
            990_321,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let sep = heap::make_binary(&mut p, b" ");
        let hay = heap::make_binary(&mut p, b" a  b ");
        let global = heap::make_list(&mut p, &[crate::atom!("global")]);
        let global_trim = heap::make_list(&mut p, &[crate::atom!("global"), crate::atom!("trim")]);
        let global_trim_all =
            heap::make_list(&mut p, &[crate::atom!("global"), crate::atom!("trim_all")]);

        let to_vecs = |list: Eterm| -> Vec<Vec<u8>> {
            list.list_iter().map(binary::to_bytes).collect()
        };

        // Non-global split (first match only).
        assert_eq!(
            to_vecs(binary_split(&mut p, &[hay, sep]).unwrap()),
            vec![b"".to_vec(), b"a  b ".to_vec()]
        );
        // Global split preserves empty segments.
        assert_eq!(
            to_vecs(binary_split(&mut p, &[hay, sep, global]).unwrap()),
            vec![b"".to_vec(), b"a".to_vec(), b"".to_vec(), b"b".to_vec(), b"".to_vec()]
        );
        // Global + trim drops only trailing empty segments.
        assert_eq!(
            to_vecs(binary_split(&mut p, &[hay, sep, global_trim]).unwrap()),
            vec![b"".to_vec(), b"a".to_vec(), b"".to_vec(), b"b".to_vec()]
        );
        // Global + trim_all drops all empty segments.
        assert_eq!(
            to_vecs(binary_split(&mut p, &[hay, sep, global_trim_all]).unwrap()),
            vec![b"a".to_vec(), b"b".to_vec()]
        );
        // Improper options list rejects with badarg.
        let improper = heap::make_cons(&mut p, crate::atom!("global"), Eterm::small(1));
        assert_eq!(binary_split(&mut p, &[hay, sep, improper]), Err(Exc::badarg()));
    }

    #[test]
    fn direct_term_to_binary_and_binary_to_term_roundtrip_and_deep_spill() {
        let mut p = Process::new(
            990_324,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        // Nest left-heavy `{nested, i}` 48 levels deep so reverse pushing puts all 48 sibling
        // `i` frames on `InlineStack<EncodeOp, 32>` at once, exercising spill to `Vec`,
        // plus UTF-8 atom, heap binary, and refc (> 64 B) binary.
        let big_bin = heap::make_binary(&mut p, &[b'z'; 128]);
        let small_bin = heap::make_binary(&mut p, b"raft");
        let mut nested = heap::make_tuple(&mut p, &[crate::atom!("append_entries"), small_bin, big_bin]);
        for i in 0..48i64 {
            nested = heap::make_tuple(&mut p, &[nested, Eterm::small(i)]);
        }

        // Uncompressed direct roundtrip.
        let encoded = term_to_binary(&mut p, &[nested]).unwrap();
        let decoded = binary_to_term(&mut p, &[encoded]).unwrap();
        assert!(crate::nif::heap::eq_exact(nested.0, decoded.0));

        // Compressed roundtrip + `[used, safe]` options.
        let comp_opts = heap::make_list(&mut p, &[crate::atom!("compressed")]);
        let comp_enc = term_to_binary(&mut p, &[nested, comp_opts]).unwrap();
        let dec_opts = heap::make_list(&mut p, &[crate::atom!("used"), crate::atom!("safe")]);
        let dec_used = binary_to_term(&mut p, &[comp_enc, dec_opts]).unwrap();
        assert!(dec_used.is_tuple() && dec_used.tuple_elems().len() == 2);
        assert!(crate::nif::heap::eq_exact(nested.0, dec_used.tuple_elems()[0].0));
        assert_eq!(
            dec_used.tuple_elems()[1].as_small().unwrap() as usize,
            binary::as_bytes(comp_enc).unwrap().len()
        );

        // Truncated input rejects cleanly without corrupting process heap.
        let truncated = heap::make_binary(&mut p, &[131, 104, 2, 97, 1]);
        assert_eq!(binary_to_term(&mut p, &[truncated]), Err(Exc::badarg()));
    }

    #[test]
    fn binary_to_term_badarg_does_not_pollute_heap_or_trip_max_heap_size() {
        let mut p = Process::new(
            990_325,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        // Construct a 3-tuple ETF whose first two elements allocate a list, nested tuple,
        // and a 256-byte refc binary (> 64 B, creating an MSO entry), then truncates in the
        // third element so decoding fails with `badarg` after substantial allocation.
        let mut payload = vec![
            131, // ETF version
            104, 3, // SMALL_TUPLE_EXT(3)
            108, 0, 0, 0, 4, // LIST_EXT(4)
            97, 1, 97, 2, 97, 3, 97, 4, 106, // [1, 2, 3, 4]
            104, 2, // SMALL_TUPLE_EXT(2)
            97, 42, // 42
            109, 0, 0, 1, 0, // BINARY_EXT(256) -> refc binary + MSO entry
        ];
        payload.extend_from_slice(&[b'x'; 256]);
        // Third element: BINARY_EXT claiming 128 bytes with only 2 bytes present -> Truncated.
        payload.extend_from_slice(&[109, 0, 0, 0, 128, 1, 2]);
        let bad_bin = heap::make_binary(&mut p, &payload);

        // Configure a tight max_heap_size with kill + include_shared_binaries enabled.
        let cap = p.heap_words() + p.heap.binary_words() + 32;
        let max_heap_map = crate::map::from_pairs(
            &mut p,
            &[
                (crate::atom!("size"), Eterm::small(cap as i64)),
                (crate::atom!("kill"), Eterm::TRUE),
                (crate::atom!("error_logger"), Eterm::FALSE),
                (crate::atom!("include_shared_binaries"), Eterm::TRUE),
            ],
        );
        crate::max_heap::process_flag(&mut p, max_heap_map).unwrap();

        let frags_before = p.heap.frags.used_words();
        let overflow_before = p.heap.overflow.used_words();
        let frag_words_before = p.heap.frag_words;
        let mso_before = p.heap.mso.len();
        let bin_words_before = p.heap.binary_words();

        // Repeated badarg decodes must leave zero heap/overflow/MSO residue and never kill `p`.
        for _ in 0..16 {
            assert_eq!(binary_to_term(&mut p, &[bad_bin]), Err(Exc::badarg()));
        }
        assert_eq!(p.heap.frags.used_words(), frags_before);
        assert_eq!(p.heap.overflow.used_words(), overflow_before);
        assert_eq!(p.heap.frag_words, frag_words_before);
        assert_eq!(p.heap.mso.len(), mso_before);
        assert_eq!(p.heap.binary_words(), bin_words_before);
        assert!(p.max_heap.allow_collection(&mut p, 0));
        assert!(p.pending_exit.is_none());
    }

    #[test]
    fn binary_split_and_match_single_pattern_fast_paths_cover_multibyte_and_edges() {
        let mut p = Process::new(
            990_326,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        let crlf = heap::make_binary(&mut p, b"\r\n");
        let hdr_end = heap::make_binary(&mut p, b"\r\n\r\n");
        let empty = heap::make_binary(&mut p, b"");
        let hdr = heap::make_binary(&mut p, b"POST /api HTTP/1.1\r\nHost: a\r\n\r\n");
        let global_opts = heap::make_list(&mut p, &[crate::atom!("global")]);
        let trim_opts = heap::make_list(&mut p, &[crate::atom!("global"), crate::atom!("trim")]);
        let trim_all_opts =
            heap::make_list(&mut p, &[crate::atom!("global"), crate::atom!("trim_all")]);

        // binary_match fast path: short hay < pat, hit, miss, empty pat badarg.
        assert_eq!(binary_match(&mut p, &[empty, hdr_end]).unwrap(), crate::atom!("nomatch"));
        let hit = binary_match(&mut p, &[hdr, hdr_end]).unwrap();
        assert_eq!(hit.tuple_elems(), &[Eterm::small(27), Eterm::small(4)]);
        assert_eq!(
            binary_match(&mut p, &[crlf, hdr_end]).unwrap(),
            crate::atom!("nomatch")
        );
        assert_eq!(binary_match(&mut p, &[hdr, empty]), Err(Exc::badarg()));

        // binary_split multi-byte single pattern fast path.
        let parts = binary_split(&mut p, &[hdr, crlf, global_opts]).unwrap();
        let got: Vec<Vec<u8>> = parts.list_iter().map(crate::binary::to_bytes).collect();
        assert_eq!(
            got,
            vec![b"POST /api HTTP/1.1".to_vec(), b"Host: a".to_vec(), b"".to_vec(), b"".to_vec()]
        );

        let trimmed = binary_split(&mut p, &[hdr, crlf, trim_opts]).unwrap();
        let got_t: Vec<Vec<u8>> = trimmed.list_iter().map(crate::binary::to_bytes).collect();
        assert_eq!(got_t, vec![b"POST /api HTTP/1.1".to_vec(), b"Host: a".to_vec()]);

        let with_mid_empty = heap::make_binary(&mut p, b"a\r\n\r\nb\r\n");
        let trimmed_all = binary_split(&mut p, &[with_mid_empty, crlf, trim_all_opts]).unwrap();
        let got_ta: Vec<Vec<u8>> = trimmed_all.list_iter().map(crate::binary::to_bytes).collect();
        assert_eq!(got_ta, vec![b"a".to_vec(), b"b".to_vec()]);

        // Non-global multi-byte split emits remainder after first match.
        let once = binary_split(&mut p, &[hdr, crlf]).unwrap();
        let got_o: Vec<Vec<u8>> = once.list_iter().map(crate::binary::to_bytes).collect();
        assert_eq!(
            got_o,
            vec![b"POST /api HTTP/1.1".to_vec(), b"Host: a\r\n\r\n".to_vec()]
        );

        // Empty pattern must raise badarg.
        assert_eq!(binary_split(&mut p, &[hdr, empty]), Err(Exc::badarg()));
    }

    /// Build a sub-binary with non-byte-aligned `bit_offset` (`1..=7`) and exact byte
    /// payload `bytes` (`bit_len = bytes.len() * 8`, so `is_binary() == true` while
    /// `binary::as_bytes()` returns `None`).
    fn make_unaligned_binary(p: &mut Process, bit_offset: u32, bytes: &[u8]) -> Eterm {
        assert!((1..8).contains(&bit_offset));
        let mut w = BitWriter::default();
        // Distinctive non-zero prefix & suffix bits to catch any bit-shift off-by-one.
        w.put_bits(0b1010_1010, bit_offset);
        for &b in bytes {
            w.put_bits(b as u64, 8);
        }
        w.put_bits(0b0101_0101, 8 - bit_offset);
        let backing = w.finish(p);
        let sub = heap::make_sub_binary(p, backing, bit_offset as u64, bytes.len() as u64 * 8);
        assert!(sub.is_binary(), "whole-byte unaligned sub-binary must be is_binary");
        assert!(
            binary::as_bytes(sub).is_none(),
            "test fixture must be non-byte-aligned"
        );
        sub
    }

    #[test]
    fn unaligned_whole_byte_sub_binaries_match_otp_across_binary_bifs_and_etf() {
        let mut p = Process::new(
            990_327,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );

        let hay = make_unaligned_binary(&mut p, 3, b"POST /api HTTP/1.1\r\nHost: a\r\n\r\n");
        let pat_crlf = make_unaligned_binary(&mut p, 5, b"\r\n");
        let pat_space = make_unaligned_binary(&mut p, 1, b" ");
        let pat_hdr_end = make_unaligned_binary(&mut p, 7, b"\r\n\r\n");
        let rep = make_unaligned_binary(&mut p, 2, b"|");
        let empty_unaligned = make_unaligned_binary(&mut p, 3, b"");

        // Non-whole-byte bitstring (15 bits, unaligned offset 3): NOT a binary -> badarg.
        let mut bw = BitWriter::default();
        bw.put_bits(0b111, 3);
        bw.put_bits(0xABCD, 15);
        let backing_bits = bw.finish(&mut p);
        let non_binary_bits = heap::make_sub_binary(&mut p, backing_bits, 3, 15);
        assert!(!non_binary_bits.is_binary());

        let global_opts = heap::make_list(&mut p, &[crate::atom!("global")]);

        // 1. binary:match/2,3 (fast path + compiled pattern + scope)
        let m1 = binary_match(&mut p, &[hay, pat_hdr_end]).unwrap();
        assert_eq!(m1.tuple_elems(), &[Eterm::small(27), Eterm::small(4)]);
        let m2 = binary_match(&mut p, &[hay, pat_space]).unwrap();
        assert_eq!(m2.tuple_elems(), &[Eterm::small(4), Eterm::small(1)]);
        assert_eq!(
            binary_match(&mut p, &[empty_unaligned, pat_crlf]).unwrap(),
            crate::atom!("nomatch")
        );
        let cp = binary_compile_pattern(&mut p, &[pat_crlf]).unwrap();
        assert_eq!(cp.tuple_elems()[0], crate::atom!("bm"));
        let m3 = binary_match(&mut p, &[hay, cp]).unwrap();
        assert_eq!(m3.tuple_elems(), &[Eterm::small(18), Eterm::small(2)]);
        assert_eq!(binary_match(&mut p, &[non_binary_bits, pat_crlf]), Err(Exc::badarg()));
        assert_eq!(binary_match(&mut p, &[hay, non_binary_bits]), Err(Exc::badarg()));

        // 2. binary:matches/2,3 (single & multi-pattern)
        let pat_list = heap::make_list(&mut p, &[pat_crlf, pat_space]);
        let cp_ac = binary_compile_pattern(&mut p, &[pat_list]).unwrap();
        assert_eq!(cp_ac.tuple_elems()[0], crate::atom!("ac"));
        let ms = binary_matches(&mut p, &[hay, cp_ac]).unwrap();
        let ms_vec: Vec<(i64, i64)> = ms
            .list_iter()
            .map(|t| (t.tuple_elems()[0].as_small().unwrap(), t.tuple_elems()[1].as_small().unwrap()))
            .collect();
        assert_eq!(ms_vec, vec![(4, 1), (9, 1), (18, 2), (25, 1), (27, 2), (29, 2)]);
        assert_eq!(binary_matches(&mut p, &[non_binary_bits, pat_crlf]), Err(Exc::badarg()));

        // 3. binary:split/2,3 (single-pattern fast path + multi-pattern + large >64B sub-binary)
        let trim_opts = heap::make_list(&mut p, &[crate::atom!("global"), crate::atom!("trim")]);
        let split_res = binary_split(&mut p, &[hay, pat_crlf, trim_opts]).unwrap();
        let split_got: Vec<Vec<u8>> = split_res.list_iter().map(binary::to_bytes).collect();
        assert_eq!(split_got, vec![b"POST /api HTTP/1.1".to_vec(), b"Host: a".to_vec()]);

        let left_chunk: Vec<u8> = (0u8..80u8).map(|i| b'a' + (i % 26)).collect();
        let right_chunk: Vec<u8> = (0u8..70u8).map(|i| b'A' + (i % 26)).collect();
        let mut large_payload = left_chunk.clone();
        large_payload.extend_from_slice(b"::");
        large_payload.extend_from_slice(&right_chunk);
        let large_unaligned = make_unaligned_binary(&mut p, 5, &large_payload);
        let sep = make_unaligned_binary(&mut p, 1, b"::");
        let large_parts = binary_split(&mut p, &[large_unaligned, sep, global_opts]).unwrap();
        let large_got: Vec<Vec<u8>> = large_parts.list_iter().map(binary::to_bytes).collect();
        assert_eq!(large_got, vec![left_chunk.clone(), right_chunk]);
        assert_eq!(binary_split(&mut p, &[non_binary_bits, pat_crlf]), Err(Exc::badarg()));

        // 4. binary:replace/3,4
        let replaced = binary_replace(&mut p, &[hay, pat_crlf, rep, global_opts]).unwrap();
        assert_eq!(binary::to_bytes(replaced), b"POST /api HTTP/1.1|Host: a||");
        assert_eq!(binary_replace(&mut p, &[hay, pat_crlf, non_binary_bits]), Err(Exc::badarg()));

        // 5. binary:part/2,3 (small <=64B heap bin + large >64B zero-copy sub-binary)
        let small_part = binary_part(&mut p, &[hay, Eterm::small(5), Eterm::small(4)]).unwrap();
        assert_eq!(binary::to_bytes(small_part), b"/api");
        let neg_part = binary_part(&mut p, &[hay, Eterm::small(9), Eterm::small(-4)]).unwrap();
        assert_eq!(binary::to_bytes(neg_part), b"/api");
        let big_part =
            binary_part(&mut p, &[large_unaligned, Eterm::small(10), Eterm::small(70)]).unwrap();
        let (orig_root, orig_off) = binary::unwrap_root(large_unaligned);
        let (part_root, part_off) = binary::unwrap_root(big_part);
        assert_eq!(orig_off, 5);
        assert_eq!(part_root, orig_root);
        assert_eq!(part_off, 5 + 10 * 8);
        assert_eq!(binary::to_bytes(big_part), left_chunk[10..80]);
        assert_eq!(
            binary_part(&mut p, &[non_binary_bits, Eterm::small(0), Eterm::small(1)]),
            Err(Exc::badarg())
        );

        // 6. binary:at/2, first/1, last/1
        assert_eq!(binary_at(&mut p, &[hay, Eterm::small(0)]).unwrap(), Eterm::small(b'P' as i64));
        assert_eq!(binary_first(&mut p, &[hay]).unwrap(), Eterm::small(b'P' as i64));
        assert_eq!(binary_last(&mut p, &[hay]).unwrap(), Eterm::small(b'\n' as i64));
        assert_eq!(binary_first(&mut p, &[empty_unaligned]), Err(Exc::badarg()));
        assert_eq!(binary_last(&mut p, &[empty_unaligned]), Err(Exc::badarg()));
        assert_eq!(binary_at(&mut p, &[empty_unaligned, Eterm::small(0)]), Err(Exc::badarg()));
        assert_eq!(binary_first(&mut p, &[non_binary_bits]), Err(Exc::badarg()));
        assert_eq!(binary_last(&mut p, &[non_binary_bits]), Err(Exc::badarg()));

        // 7. binary:longest_common_prefix/1 & longest_common_suffix/1
        let p1 = make_unaligned_binary(&mut p, 1, b"foobar");
        let p2 = make_unaligned_binary(&mut p, 6, b"foobaz");
        let p3 = heap::make_binary(&mut p, b"foobaz");
        let lcp_list = heap::make_list(&mut p, &[p1, p2, p3]);
        assert_eq!(binary_longest_common_prefix(&mut p, &[lcp_list]).unwrap(), Eterm::small(5));
        let s1 = make_unaligned_binary(&mut p, 2, b"xx_end");
        let s2 = make_unaligned_binary(&mut p, 7, b"yyy_end");
        let lcs_list = heap::make_list(&mut p, &[s1, s2]);
        assert_eq!(binary_longest_common_suffix(&mut p, &[lcs_list]).unwrap(), Eterm::small(4));

        // 8. binary:decode_unsigned/1,2
        let u_bin = make_unaligned_binary(&mut p, 4, &[0x01, 0x02]);
        assert_eq!(binary_decode_unsigned(&mut p, &[u_bin]).unwrap(), Eterm::small(0x0102));
        assert_eq!(
            binary_decode_unsigned(&mut p, &[u_bin, a("little")]).unwrap(),
            Eterm::small(0x0201)
        );
        assert_eq!(binary_decode_unsigned(&mut p, &[non_binary_bits]), Err(Exc::badarg()));

        // 9. binary:bin_to_list/1,2,3 (small stack path + large >64B range path)
        let bl = binary_bin_to_list(&mut p, &[u_bin]).unwrap();
        let bl_vec: Vec<i64> = bl.list_iter().map(|t| t.as_small().unwrap()).collect();
        assert_eq!(bl_vec, vec![0x01, 0x02]);
        let bl_range =
            binary_bin_to_list(&mut p, &[large_unaligned, Eterm::small(10), Eterm::small(70)])
                .unwrap();
        let bl_range_vec: Vec<u8> = bl_range
            .list_iter()
            .map(|t| t.as_small().unwrap() as u8)
            .collect();
        assert_eq!(bl_range_vec, left_chunk[10..80]);
        assert_eq!(binary_bin_to_list(&mut p, &[non_binary_bits]), Err(Exc::badarg()));

        // 10. erlang:binary_to_term/1,2 on unaligned ETF binary
        let orig_term = heap::make_tuple(&mut p, &[crate::atom!("ok"), Eterm::small(42)]);
        let etf_aligned = term_to_binary(&mut p, &[orig_term]).unwrap();
        let mut etf_bytes = binary::to_bytes(etf_aligned);
        let etf_len = etf_bytes.len();
        etf_bytes.extend_from_slice(b"tail");
        let etf_unaligned = make_unaligned_binary(&mut p, 5, &etf_bytes);
        let decoded = binary_to_term(&mut p, &[etf_unaligned]).unwrap();
        assert_eq!(decoded.tuple_elems(), &[crate::atom!("ok"), Eterm::small(42)]);
        let used_opt = heap::make_list(&mut p, &[a("used")]);
        let decoded_used = binary_to_term(&mut p, &[etf_unaligned, used_opt]).unwrap();
        assert_eq!(decoded_used.tuple_elems()[1], Eterm::small(etf_len as i64));
        assert_eq!(binary_to_term(&mut p, &[non_binary_bits]), Err(Exc::badarg()));
    }
}
