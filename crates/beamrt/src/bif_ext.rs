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
use crate::binary;
use crate::dist::etf;
use crate::ets::{
    self, Access, Atomics, Counters, EtsError, MatchSpec, MatchSpecMode, SelectCont, Table,
    TableType,
};
use crate::heap;
use crate::map;
use crate::nif::builtin::MagicRef;
use crate::nif::heap::{self as nh, Heap as NHeap};
use crate::nif_bridge::{from_nif, to_nif};
use crate::scope;
use crate::process::Process;
use crate::term::Eterm;
use beamc_core::abi;
use std::mem::MaybeUninit;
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

fn ets_credits(p: &Process) -> usize {
    p.ctx.reds_left.clamp(1, ets::SLICE as i64) as usize
}

fn help_table(p: &mut Process, tab: &Table) {
    let credits = ets_credits(p);
    let mut remaining = credits;
    tab.help(&mut remaining);
    crate::bif::charge(p, (credits - remaining) as i64);
}

#[cold]
fn ets_err(p: &mut Process, id: Eterm, error: EtsError) -> Exc {
    if error == EtsError::SystemLimit {
        return Exc::system_limit();
    }
    if error != EtsError::Busy {
        return Exc::badarg();
    }
    // The original guard has been dropped. A name can have been
    // rebound meanwhile: help the table the retry would see.
    if let Some(tab) = ets::whereis_ref(id.0) {
        help_table(p, &tab);
    }
    Exc::trap()
}

#[inline(always)]
fn table(t: Eterm) -> Result<ets::TableRef, Exc> {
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

/// Swap an idle worker cache at a scope boundary. A nested call on a
/// busy slot already uses its own heap.
pub(crate) fn swap_scratch(heap: NHeap) -> NHeap {
    ETS_SCRATCH.with(|s| {
        if s.busy.get() {
            return heap;
        }
        // SAFETY: thread local and idle for the duration of the swap.
        unsafe { s.heap.get().replace(heap) }
    })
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
            if h.capacity_words() > nh::SPARE_WORDS {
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

impl crate::bif::Fold for ets::NewTable {
    const ID: usize = crate::bif::BIF_TABLE_OPTIONS;
}

pub fn ets_new(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[0].is_atom() {
        return Err(Exc::badarg());
    }
    crate::bif::read_then_act(p, x[1], ets::NewTable::default(), ets::NewTable::option, |p, known| {
        let table = ets::new_table(x[0].0, known.opts(), caller(p)).map_err(|_| binary::BadArg)?;
        Ok(ets::tab_id_term(&table, p))
    })
}

pub fn ets_insert(p: &mut Process, x: &[Eterm]) -> BifResult {
    insert(p, x, false)
}

pub fn ets_insert_new(p: &mut Process, x: &[Eterm]) -> BifResult {
    insert(p, x, true)
}

#[inline]
fn insert(p: &mut Process, x: &[Eterm], only_new: bool) -> BifResult {
    if p.trap.is_none() {
        let result = if x[1].is_tuple() {
            table(x[0])?.insert_one::<true>(caller(p), x[1].0, only_new)
        } else {
            short_insert(p, x, only_new)
        };
        if result != Err(EtsError::Rebuild) {
            return result.map(bool_term).map_err(|e| ets_err(p, x[0], e));
        }
    }
    insert_slice(p, x, only_new)
}

fn short_insert(p: &Process, x: &[Eterm], only_new: bool) -> Result<bool, EtsError> {
    // The short path holds only a few borrowed words on the stack.
    let mut rows = [0; 8];
    let mut tail = x[1];
    let mut n = 0;
    while tail.is_cons() && n < rows.len() {
        rows[n] = tail.head().0;
        tail = tail.tail();
        n += 1;
    }
    if tail.is_cons() {
        return Err(EtsError::Rebuild);
    }
    if !tail.is_nil() {
        return Err(EtsError::Badarg);
    }
    ets::whereis_ref(x[0].0).ok_or(EtsError::NoTable)?
        .insert_impl::<true>(caller(p), &rows[..n], only_new)
}

// These continuations can own many rows. If a stop races with resumption,
// leave them for ExitState instead of dropping them all on the current turn.
fn resume_ets<T: 'static>(p: &mut Process, id: usize) -> Result<Option<Box<T>>, Exc> {
    if p.trap.is_none() {
        return Ok(None);
    }
    if crate::scope::current().is_ending() {
        return Err(Exc::trap());
    }
    Ok(p.take_exit_trap(id))
}

fn insert_slice(p: &mut Process, x: &[Eterm], only_new: bool) -> BifResult {
    use crate::bif::{set_trap, BIF_ETS_INSERT};
    let mut state = resume_ets::<ets::Batch>(p, BIF_ETS_INSERT)?
        .map_or_else(|| ets::Batch::new(x[1]), |s| *s);
    let credits = ets_credits(p);
    let mut budget = credits;
    let result = state.step(x[0].0, caller(p), only_new, &mut budget);
    crate::bif::charge(p, (credits - budget) as i64);
    match result.map_err(|e| ets_err(p, x[0], e))? {
        Some(value) => Ok(bool_term(value)),
        None => Err(set_trap(p, BIF_ETS_INSERT, state)),
    }
}

pub fn ets_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    if p.trap.is_some() {
        return group_call(p, x, None);
    }
    let tab = table(x[0])?;
    match tab.lookup_list(caller(p), x[1].0, p) {
        Err(EtsError::Rebuild) => group_call(p, x, Some((tab.tid, ets::GroupOp::Lookup))),
        result => result.map_err(|e| ets_err(p, x[0], e)),
    }
}

pub fn ets_lookup_element(p: &mut Process, x: &[Eterm]) -> BifResult {
    if p.trap.is_some() {
        return group_call(p, x, None);
    }
    let tab = table(x[0])?;
    let pos = small_usize(x[2])?;
    match tab.lookup_element_or::<true>(caller(p), x[1].0, pos, x.get(3).copied(), p) {
        Err(EtsError::Rebuild) => group_call(p, x, Some((tab.tid, ets::GroupOp::Field(pos - 1)))),
        result => result.map_err(|e| ets_err(p, x[0], e)),
    }
}

#[cold]
fn group_call(p: &mut Process, x: &[Eterm], start: Option<(u64, ets::GroupOp)>) -> BifResult {
    use crate::bif::BIF_ETS_INSERT;
    let state = match start {
        Some((tid, op)) => ets::Batch::group(tid, x.get(1).copied().unwrap_or(Eterm::NIL), op),
        None => *resume_ets::<ets::Batch>(p, BIF_ETS_INSERT)?.ok_or_else(Exc::badarg)?,
    };
    batch_reply(p, x[0], state, x.get(3).copied())
}

// A helper can finish the table operation, but only its caller may
// attach the reply. A trap during delivery must never repeat the write.
fn batch_reply(p: &mut Process, id: Eterm, mut state: ets::Batch, default: Option<Eterm>) -> BifResult {
    use crate::bif::{set_trap, BIF_ETS_INSERT};
    let credits = ets_credits(p);
    let mut budget = credits;
    let result = match state.step(id.0, caller(p), false, &mut budget) {
        Ok(Some(true)) => match state.deliver(p, &mut budget) {
            Some(value) => value.or(default).ok_or_else(Exc::badarg),
            None => Err(set_trap(p, BIF_ETS_INSERT, state)),
        },
        Ok(None) => Err(set_trap(p, BIF_ETS_INSERT, state)),
        // Publication already helped the previous operation. Start
        // over without keeping a continuation bound to the old name.
        Err(EtsError::Busy) => Err(Exc::trap()),
        Err(EtsError::SystemLimit) => Err(Exc::system_limit()),
        Ok(Some(false)) | Err(_) => Err(Exc::badarg()),
    };
    crate::bif::charge(p, (credits - budget) as i64);
    result
}

pub fn ets_member(p: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(bool_term(
        table(x[0])?.member(caller(p), x[1].0).map_err(|e| ets_err(p, x[0], e))?,
    ))
}

/// `ets:delete/1` waits for published work before detaching and draining the table.
pub fn ets_delete_table(p: &mut Process, x: &[Eterm]) -> BifResult {
    drain_ets(p, |p| {
        let store = ets::delete_by_id(x[0].0, caller(p)).map_err(|e| ets_err(p, x[0], e))?;
        Ok(EtsDrain { store, result: Eterm::TRUE })
    })
}

pub fn ets_delete(p: &mut Process, x: &[Eterm]) -> BifResult {
    remove_key::<false>(p, x)
}

pub fn ets_take(p: &mut Process, x: &[Eterm]) -> BifResult {
    remove_key::<true>(p, x)
}

// The only table access is the removal itself. A retry after Busy has
// changed nothing. Once detached, even deleting and reusing the table
// name cannot affect either the result or which rows are disposed of.
#[inline]
fn remove_key<const TAKE: bool>(p: &mut Process, x: &[Eterm]) -> BifResult {
    use ets::hashed::Objs;
    if let Some(state) = resume_ets::<EtsDrain>(p, crate::bif::BIF_ETS_DRAIN)? {
        return finish_drain::<TAKE>(p, *state);
    }
    let result = if TAKE { Eterm::NIL } else { Eterm::TRUE };
    let removed = table(x[0])?.remove_objects(caller(p), x[1].0).map_err(|e| ets_err(p, x[0], e))?;
    match removed {
        None => Ok(result),
        Some(Objs::One(mut row, _)) => {
            if TAKE {
                Ok(ets::prepend_rows(p, core::iter::once(row), result))
            } else if row.clear_small() {
                Ok(result)
            } else {
                finish_drain::<false>(p, EtsDrain { store: ets::TableDrain::row(row), result })
            }
        }
        Some(Objs::Many(rows, _)) => {
            let store = ets::TableDrain::rows(rows);
            finish_drain::<TAKE>(p, EtsDrain { store, result })
        }
    }
}

pub fn ets_delete_object(p: &mut Process, x: &[Eterm]) -> BifResult {
    if p.trap.is_some() {
        return group_call(p, x, None);
    }
    let tab = table(x[0])?;
    match tab.delete_matching::<true>(caller(p), x[1].0) {
        Err(EtsError::Rebuild) => group_call(p, x, Some((tab.tid, ets::GroupOp::Delete))),
        result => result.map(|()| Eterm::TRUE).map_err(|e| ets_err(p, x[0], e)),
    }
}

pub fn ets_delete_all_objects(p: &mut Process, x: &[Eterm]) -> BifResult {
    clear_table(p, x[0], false)
}

fn clear_table(p: &mut Process, id: Eterm, count: bool) -> BifResult {
    drain_ets(p, |p| {
        let (n, store) = table(id)?.detach_all_objects(caller(p)).map_err(|e| ets_err(p, id, e))?;
        Ok(EtsDrain { store, result: if count { Eterm::small(n as i64) } else { Eterm::TRUE } })
    })
}

pub(crate) struct EtsDrain {
    pub(crate) store: ets::TableDrain,
    // For take this points into the process heap. As for EtsScan, GC
    // defers while a trap is pending. Exit drains only the unconsumed rows.
    result: Eterm,
}

fn drain_ets(p: &mut Process, begin: impl FnOnce(&mut Process) -> Result<EtsDrain, Exc>) -> BifResult {
    let state = match resume_ets::<EtsDrain>(p, crate::bif::BIF_ETS_DRAIN)? {
        Some(state) => *state,
        None => begin(p)?,
    };
    finish_drain::<false>(p, state)
}

fn finish_drain<const TAKE: bool>(p: &mut Process, mut state: EtsDrain) -> BifResult {
    let credits = ets_credits(p);
    let mut remaining = credits;
    let done = if TAKE {
        state.store.take_step(p, &mut state.result, &mut remaining)
    } else {
        state.store.step(&mut remaining, ets::BYTES_PER_RED)
    };
    crate::bif::charge(p, (credits - remaining) as i64);
    if !done {
        return Err(crate::bif::set_trap(p, crate::bif::BIF_ETS_DRAIN, state));
    }
    Ok(state.result)
}

// A short list needs no continuation. Bound the lookahead just as in
// short_insert, without copying any of the operation terms.
fn long_operations(mut tail: Eterm) -> bool {
    for _ in 0..8 {
        if !tail.is_cons() {
            return false;
        }
        tail = tail.tail();
    }
    tail.is_cons()
}

pub fn ets_update_counter(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::{set_trap, BIF_ETS_INSERT};
    let default = x.get(3).copied();
    if p.trap.is_some() || x[2].is_cons() && long_operations(x[2]) {
        let state = resume_ets::<ets::Batch>(p, BIF_ETS_INSERT)?
            .map_or_else(|| ets::Batch::counters(x[2], x[1], default), |s| *s);
        return batch_reply(p, x[0], state, None);
    }
    let tab = table(x[0])?;
    let mut out = Scratch::take();
    match tab.counter::<true>(caller(p), x[1].0, x[2].0, default.map(|t| t.0), &mut out) {
        Ok(r) => Ok(from_nif(r, p)),
        Err(EtsError::Rebuild) => Err(set_trap(p, BIF_ETS_INSERT, ets::Batch::counters(x[2], x[1], default))),
        Err(e) => Err(ets_err(p, x[0], e)),
    }
}

pub(crate) struct ElementUpdate {
    tail: Eterm,
    // One entry per position. The arguments stay rooted throughout
    // the trap. A superseded value needs no copy.
    values: std::collections::BTreeMap<usize, nh::Term>,
    valid: bool,
    batch: Option<Box<ets::Batch>>,
    answer: Option<Result<bool, EtsError>>,
}

impl ElementUpdate {
    fn push(&mut self, pair: Eterm) {
        if pair.is_tuple() {
            if let &[pos, value] = pair.tuple_elems() {
                if let Ok(pos) = small_usize(pos) {
                    if pos != 0 {
                        self.values.insert(pos, value.0);
                        return;
                    }
                }
            }
        }
        self.valid = false;
    }

    // A bad final pair, a short record or a missing key can leave many
    // distinct positions even though the record itself was tiny.
    pub(crate) fn drain(&mut self, budget: &mut usize) -> bool {
        if let Some(batch) = &mut self.batch {
            if !batch.exit(budget) {
                return false;
            }
            self.batch = None;
        }
        while *budget > 0 && self.values.pop_first().is_some() {
            *budget -= 1;
        }
        self.values.is_empty()
    }

    fn step(&mut self, pid: nh::Term, x: &[Eterm], budget: &mut usize) -> Option<Result<bool, EtsError>> {
        if self.answer.is_none() {
            if let Some(batch) = &mut self.batch {
                while *budget != 0 {
                    let Some((&pos, &value)) = self.values.first_key_value() else { break };
                    match batch.field(pos, value, budget) {
                        Ok(true) => {}
                        Ok(false) => return None,
                        Err(error) => {
                            self.answer = Some(Err(error));
                            return None;
                        }
                    }
                    self.values.pop_first();
                }
                if *budget == 0 {
                    return None;
                }
                return match batch.step(x[0].0, pid, false, budget) {
                    Ok(None) => None,
                    Err(e) => Some(Err(e)),
                    Ok(Some(false)) => Some(Err(EtsError::Badarg)),
                    Ok(Some(true)) => Some(Ok(batch.updated())),
                };
            }
            while *budget != 0 && self.valid && self.tail.is_cons() {
                self.push(self.tail.head());
                self.tail = self.tail.tail();
                *budget -= 1;
            }
            if *budget == 0 {
                return None;
            }
        }
        if self.answer.is_none() {
            let fields = (self.valid && self.tail.is_nil()).then_some(&self.values);
            let result = ets::whereis_ref(x[0].0).ok_or(EtsError::NoTable).and_then(|tab| {
                let result = tab.update_fields::<true>(pid, x[1].0, fields, x.get(3).map(|t| t.0));
                if result == Err(EtsError::Busy) {
                    tab.help(budget);
                }
                result
            });
            match result {
                Err(EtsError::Busy) => return None,
                Err(EtsError::Rebuild) => {
                    // Charge the probe that found the row or a field
                    // too large, even for a single update tuple.
                    *budget -= 1;
                    self.batch = Some(Box::new(ets::Batch::elements(x[1], x.get(3).copied(), fields.is_some())));
                    return None;
                }
                answer => self.answer = Some(answer),
            }
        }
        if self.drain(budget) { self.answer } else { None }
    }
}

pub fn ets_update_element(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::{set_trap, BIF_ETS_UPDATE};
    let mut state = if let Some(s) = resume_ets::<ElementUpdate>(p, BIF_ETS_UPDATE)? {
        *s
    } else {
        let mut s = ElementUpdate {
            tail: x[2], values: Default::default(), valid: true, batch: None, answer: None,
        };
        if x[2].is_tuple() {
            s.push(x[2]);
            s.tail = Eterm::NIL;
        }
        s
    };
    let credits = ets_credits(p);
    let mut budget = credits;
    let done = state.step(caller(p), x, &mut budget);
    crate::bif::charge(p, (credits - budget) as i64);
    match done {
        Some(answer) => answer.map(bool_term).map_err(|e| ets_err(p, x[0], e)),
        None => Err(set_trap(p, BIF_ETS_UPDATE, state)),
    }
}

pub fn ets_tab2list(p: &mut Process, x: &[Eterm]) -> BifResult {
    scan_ets(p, ScanResult::List, || {
        let tab = table(x[0])?.to_arc();
        let cursor = tab.scan_cursor(None, false);
        Ok((tab, None, cursor, false, None))
    })
}

#[inline]
fn neighbor(p: &mut Process, x: &[Eterm], reverse: bool, lookup: bool) -> BifResult {
    if p.trap.is_some() {
        return group_call(p, x, None);
    }
    let tab = table(x[0])?;
    let after = x.get(1).map(|t| t.0);
    match tab.neighbor_term(caller(p), after, reverse, lookup, p) {
        Err(EtsError::Rebuild) => {
            let op = ets::GroupOp::Neighbor { after: after.is_some(), reverse, lookup };
            group_call(p, x, Some((tab.tid, op)))
        }
        result => Ok(result.map_err(|e| ets_err(p, x[0], e))?.unwrap_or_else(|| a("$end_of_table"))),
    }
}

pub fn ets_first(p: &mut Process, x: &[Eterm]) -> BifResult {
    neighbor(p, x, false, false)
}

pub fn ets_last(p: &mut Process, x: &[Eterm]) -> BifResult {
    neighbor(p, x, true, false)
}

pub fn ets_next(p: &mut Process, x: &[Eterm]) -> BifResult {
    neighbor(p, x, false, false)
}

pub fn ets_prev(p: &mut Process, x: &[Eterm]) -> BifResult {
    neighbor(p, x, true, false)
}

pub fn ets_first_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    neighbor(p, x, false, true)
}

pub fn ets_last_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    neighbor(p, x, true, true)
}

pub fn ets_next_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    neighbor(p, x, false, true)
}

pub fn ets_prev_lookup(p: &mut Process, x: &[Eterm]) -> BifResult {
    neighbor(p, x, true, true)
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

pub fn ets_match_spec_compile(p: &mut Process, x: &[Eterm]) -> BifResult {
    let mut h = Scratch::take();
    let spec = Arc::new(match_spec(x[0], &mut h)?);
    compiled_ms_type().make(p, spec)
}

pub fn ets_is_compiled_ms(_: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(bool_term(compiled_ms_type().get(&x[0]).is_some()))
}

/// `ets:match_spec_run_r(List, Spec, Acc)` between two slices.
pub(crate) struct SpecRun {
    left: Eterm,
    acc: Eterm,
}

pub fn ets_match_spec_run_r(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_MATCH_SPEC_RUN};
    let state = take_trap::<SpecRun>(p, BIF_MATCH_SPEC_RUN);
    let SpecRun { mut left, mut acc } = state.map_or(SpecRun { left: x[0], acc: x[2] }, |state| *state);
    let spec = compiled_ms_type().get(&x[1]).ok_or_else(Exc::badarg)?;
    let weight = spec.weight();
    let pid = caller(p);
    let mut h = Scratch::take();
    let mut steps = 0;
    while left.is_cons() {
        let term = to_nif(left.head(), &mut h);
        if let Some(res) = spec.run_with_pid(term, &mut h, pid) {
            let out = from_nif(res, p);
            acc = heap::make_cons(p, out, acc);
        }
        h.clear();
        left = left.tail();
        steps += weight;
        if steps >= 16 {
            charge(p, steps);
            steps %= 16;
        }
        if p.ctx.reds_left <= 0 && left.is_cons() {
            return Err(set_trap(p, BIF_MATCH_SPEC_RUN, SpecRun { left, acc }));
        }
    }
    if !left.is_nil() {
        return Err(Exc::badarg());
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScanResult {
    List,
    Count,
    Delete,
    Replace,
}

struct EtsScan {
    tab: Arc<Table>,
    spec: Option<Arc<MatchSpec>>,
    cursor: ets::ScanCursor,
    reverse: bool,
    limit: Option<usize>,
    count: usize,
    list: heap::ListBuilder,
}

type EtsScanInput = (
    Arc<Table>,
    Option<Arc<MatchSpec>>,
    ets::ScanCursor,
    bool,
    Option<usize>,
);

/// The scan `p` was in the middle of, or the one that `begin`s.
fn scan_ets(
    p: &mut Process,
    output: ScanResult,
    begin: impl FnOnce() -> Result<EtsScanInput, Exc>,
) -> BifResult {
    use crate::bif::{take_trap, BIF_ETS_SCAN};
    let state = if let Some(state) = take_trap::<EtsScan>(p, BIF_ETS_SCAN) {
        *state
    } else {
        let (tab, spec, cursor, reverse, limit) = begin()?;
        EtsScan {
            tab,
            spec,
            cursor,
            reverse,
            limit,
            count: 0,
            list: heap::ListBuilder::new(),
        }
    };
    scan_slice(p, output, state)
}

fn scan_slice(p: &mut Process, output: ScanResult, mut state: EtsScan) -> BifResult {
    use crate::bif::{set_trap, BIF_ETS_SCAN};
    let pid = caller(p);
    let weight = state.spec.as_ref().map_or(1, |spec| spec.weight());
    let credits = (ets_credits(p) / weight).max(1);
    let mut remaining = credits;
    let mut scratch = Scratch::take();
    let done = if output == ScanResult::Delete {
        let spec = state
            .spec
            .as_ref()
            .expect("delete uses a match specification");
        let (count, done) = state
            .tab
            .delete_scan_slice(pid, &mut state.cursor, &mut remaining, |row| {
                let delete = spec.run_with_pid(row, &mut scratch, pid) == Some(Eterm::TRUE.0);
                scratch.clear();
                delete
            })
            .map_err(|_| Exc::badarg())?;
        state.count += count;
        done
    } else if output == ScanResult::Replace {
        let spec = state
            .spec
            .as_ref()
            .expect("replace uses a match specification");
        let (count, done) = state
            .tab
            .replace_scan_slice(pid, &mut state.cursor, &mut remaining, |row| {
                let new = spec.run_with_pid(row, &mut scratch, pid).map(nh::OwnedTerm::new);
                scratch.clear();
                new
            })
            .map_err(|_| Exc::badarg())?;
        state.count += count;
        done
    } else {
        state
            .tab
            .scan(
                pid,
                &mut state.cursor,
                state.reverse,
                &mut remaining,
                |item| {
                    let result = if let Some(spec) = &state.spec {
                        spec.run_with_pid(item.term(), &mut scratch, pid)
                    } else {
                        Some(item.term())
                    };
                    if output == ScanResult::Count {
                        state.count += usize::from(result == Some(Eterm::TRUE.0));
                    } else if let Some(result) = result {
                        let term = from_nif(result, p);
                        state.list.push(p, term);
                        state.count += 1;
                    }
                    scratch.clear();
                    state.limit != Some(state.count)
                },
            )
            .map_err(|_| Exc::badarg())?
    };
    crate::bif::charge(p, ((credits - remaining) * weight) as i64);
    if !done && state.limit != Some(state.count) {
        // scan_guard! preserves partial results on Busy. Spend only
        // reductions left after the weighted match work, then yield.
        if remaining != 0 {
            help_table(p, &state.tab);
        }
        return Err(set_trap(p, BIF_ETS_SCAN, state));
    }
    if output != ScanResult::List {
        return Ok(Eterm::small(state.count as i64));
    }
    let items = state.list.finish(Eterm::NIL);
    let Some(limit) = state.limit else {
        return Ok(items);
    };
    let end = a("$end_of_table");
    if items.is_nil() {
        return Ok(end);
    }
    let next = if done {
        end
    } else {
        select_cont_type().make(
            p,
            SelectCont {
                tab: state.tab,
                spec: state.spec.expect("limited scans use a match specification"),
                limit,
                reverse: state.reverse,
                cursor: state.cursor,
            },
        )?
    };
    Ok(heap::make_tuple(p, &[items, next]))
}

fn scan_spec(
    p: &mut Process,
    x: &[Eterm],
    reverse: bool,
    output: ScanResult,
    compile: fn(Eterm, &mut NHeap) -> Result<MatchSpec, Exc>,
) -> BifResult {
    scan_ets(p, output, || {
        let tab = table(x[0])?.to_arc();
        let limit = x.get(2).copied().map(small_usize).transpose()?;
        if limit == Some(0) {
            return Err(Exc::badarg());
        }
        let mut h = Scratch::take();
        let spec = Arc::new(compile(x[1], &mut h)?);
        let cursor = tab.scan_cursor(Some(&spec), reverse);
        Ok((tab, Some(spec), cursor, reverse, limit))
    })
}

pub fn ets_select(p: &mut Process, x: &[Eterm]) -> BifResult {
    scan_spec(p, x, false, ScanResult::List, match_spec)
}

pub fn ets_select3(p: &mut Process, x: &[Eterm]) -> BifResult {
    ets_select(p, x)
}

pub fn ets_select_cont(p: &mut Process, x: &[Eterm]) -> BifResult {
    if x[0] == a("$end_of_table") {
        return Ok(a("$end_of_table"));
    }
    scan_ets(p, ScanResult::List, || {
        let cont = select_cont_type()
            .get(&x[0])
            .ok_or_else(Exc::badarg)?
            .clone();
        Ok((
            cont.tab,
            Some(cont.spec),
            cont.cursor,
            cont.reverse,
            Some(cont.limit),
        ))
    })
}

pub fn ets_select_reverse2(p: &mut Process, x: &[Eterm]) -> BifResult {
    scan_spec(p, x, true, ScanResult::List, match_spec)
}

pub fn ets_select_reverse3(p: &mut Process, x: &[Eterm]) -> BifResult {
    ets_select_reverse2(p, x)
}

pub fn ets_select_replace(p: &mut Process, x: &[Eterm]) -> BifResult {
    scan_ets(p, ScanResult::Replace, || {
        let tab = table(x[0])?.to_arc();
        let mut h = Scratch::take();
        let spec = Arc::new(match_spec(x[1], &mut h)?);
        if !tab.takes_replacements(&spec) {
            return Err(Exc::badarg());
        }
        let cursor = tab.scan_cursor(Some(&spec), false);
        Ok((tab, Some(spec), cursor, false, None))
    })
}

pub fn ets_select_count(p: &mut Process, x: &[Eterm]) -> BifResult {
    scan_spec(p, x, false, ScanResult::Count, match_spec)
}

pub fn ets_select_delete(p: &mut Process, x: &[Eterm]) -> BifResult {
    scan_spec(p, x, false, ScanResult::Delete, match_spec)
}

fn match_pattern(pattern: Eterm, h: &mut NHeap) -> Result<MatchSpec, Exc> {
    MatchSpec::from_match_pattern(to_nif(pattern, h)).map_err(|_| Exc::badarg())
}

fn object_pattern(pattern: Eterm, h: &mut NHeap) -> Result<MatchSpec, Exc> {
    MatchSpec::from_object_pattern(to_nif(pattern, h)).map_err(|_| Exc::badarg())
}

pub fn ets_match(p: &mut Process, x: &[Eterm]) -> BifResult {
    scan_spec(p, x, false, ScanResult::List, match_pattern)
}

pub fn ets_match3(p: &mut Process, x: &[Eterm]) -> BifResult {
    ets_match(p, x)
}

pub fn ets_match_object(p: &mut Process, x: &[Eterm]) -> BifResult {
    scan_spec(p, x, false, ScanResult::List, object_pattern)
}

pub fn ets_match_object3(p: &mut Process, x: &[Eterm]) -> BifResult {
    ets_match_object(p, x)
}

pub fn ets_internal_delete_all(p: &mut Process, x: &[Eterm]) -> BifResult {
    if x[1] != Eterm::UNDEFINED {
        table(x[0])?;
        return Ok(x[1]);
    }
    clear_table(p, x[0], true)
}

/// `ets:internal_request_all/0`: sends one `{Ref, Tabs}` message per normal scheduler
/// to `self()` (matching OTP 29 `ets:all/0`'s `receive_all(Ref, schedulers, [])` loop).
pub fn ets_internal_request_all(p: &mut Process, _: &[Eterm]) -> BifResult {
    let ref_term = heap::make_ref(p, crate::scheduler::new_ref_id(), 0);
    let ids: Vec<Eterm> = ets::all_tables()
        .iter()
        .map(|t| ets::tab_id_term(t, p))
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
    tab.to_arc().rename(caller(p), x[1].0).map_err(|e| ets_err(p, x[0], e))?;
    Ok(ets::tab_id_term(&tab, p))
}

pub fn ets_setopts(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let opts = to_nif(x[1], &mut h);
    tab.setopts(caller(p), opts).map_err(|e| ets_err(p, x[0], e))?;
    Ok(Eterm::TRUE)
}

pub fn ets_slot(p: &mut Process, x: &[Eterm]) -> BifResult {
    if p.trap.is_some() {
        return group_call(p, x, None);
    }
    let tab = table(x[0])?;
    let idx = small_usize(x[1])?;
    let mut h = Scratch::take();
    match tab.slot_impl::<true>(caller(p), idx, &mut h) {
        Err(EtsError::Rebuild) => group_call(p, x, Some((tab.tid, ets::GroupOp::Slot(idx)))),
        Err(e) => Err(ets_err(p, x[0], e)),
        Ok(Some(objs)) => Ok(nif_list_out(p, &objs)),
        Ok(None) => Ok(a("$end_of_table")),
    }
}

pub fn erts_internal_ets_lookup_binary_info(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    let mut h = Scratch::take();
    let key = to_nif(x[1], &mut h);
    let objs = tab.lookup(caller(p), key, &mut h).map_err(|e| ets_err(p, x[0], e))?;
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
            let n = crate::record::field_count(t);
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

pub fn ets_whereis(p: &mut Process, x: &[Eterm]) -> BifResult {
    if !x[0].is_atom() {
        return Err(Exc::badarg());
    }
    Ok(match ets::whereis(x[0].0) {
        Some(t) if t.opts.named_table => ets::tid_term(&t, p),
        _ => Eterm::UNDEFINED,
    })
}

pub fn ets_give_away(p: &mut Process, x: &[Eterm]) -> BifResult {
    let tab = table(x[0])?;
    if !x[1].is_local_pid() || !crate::scheduler::is_alive(x[1]) || x[1] == p.pid() {
        return Err(Exc::badarg());
    }
    tab.give_away(caller(p), x[1].0).map_err(|e| ets_err(p, x[0], e))?;
    let id = ets::tab_id_term(&tab, p);
    let msg = heap::make_tuple(p, &[a("ETS-TRANSFER"), id, p.pid(), x[2]]);
    let _ = crate::scheduler::send(Some(p), x[1], msg, false);
    Ok(Eterm::TRUE)
}

fn info_item(p: &mut Process, tab: &Table, item: Eterm, size: usize, words: usize) -> Result<Eterm, Exc> {
    let (ty, keypos, named, owner) = (tab.opts.ty, tab.opts.keypos, tab.opts.named_table, tab.owner());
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
        ets::tid_term(tab, p)
    } else if item == a("protection") {
        a(match tab.access() {
            Access::Public => "public",
            Access::Protected => "protected",
            Access::Private => "private",
        })
    } else if item == a("memory") {
        Eterm::small(words as i64)
    } else if item == a("read_concurrency") {
        bool_term(tab.opts.read_concurrency)
    } else if item == a("write_concurrency") {
        match tab.opts.write_concurrency {
            ets::WriteConcurrency::Off => Eterm::FALSE,
            ets::WriteConcurrency::On => Eterm::TRUE,
            ets::WriteConcurrency::FixedLocks(_) if ty == TableType::OrderedSet => Eterm::TRUE,
            ets::WriteConcurrency::Auto => a("auto"),
            ets::WriteConcurrency::FixedLocks(n) => heap::make_tuple(
                p,
                &[
                    a("debug_hash_fixed_number_of_locks"),
                    Eterm::small(n as i64),
                ],
            ),
        }
    } else if item == a("decentralized_counters") {
        bool_term(tab.opts.decentralized_counters)
    } else if item == a("compressed") {
        bool_term(tab.opts.compressed)
    } else if item == a("fixed")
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
        // A dead heir inherits nothing, so it is none.
        tab.heir_pid().map(Eterm).filter(|&pid| crate::scheduler::is_alive(pid)).unwrap_or_else(|| a("none"))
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
    if !(x[0].is_atom() || x[0].local_ref_id().is_some()) {
        return Err(Exc::badarg());
    }
    let Some(tab) = ets::whereis(x[0].0) else {
        return Ok(Eterm::UNDEFINED);
    };
    // Resolve the gate and collect both numbers before allocating any
    // of the answer. Size-only calls need just the first shard.
    if x.len() == 2 && x[1] != a("memory") {
        let size = tab.read_size().map_err(|e| ets_err(p, x[0], e))?;
        return info_item(p, &tab, x[1], size, 0);
    }
    let (size, words) = tab.statistics().map_err(|e| ets_err(p, x[0], e))?;
    if x.len() == 2 {
        return Ok(Eterm::small(words as i64));
    }
    let mut items = Vec::with_capacity(INFO_ITEMS.len());
    for k in INFO_ITEMS {
        let v = info_item(p, &tab, a(k), size, words)?;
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
        .map(|t| ets::tab_id_term(t, p))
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
    ets::pterm::put_term(Some(p), x[0], x[1], false);
    Ok(Eterm::OK)
}

pub fn pt_erase(p: &mut Process, x: &[Eterm]) -> BifResult {
    Ok(bool_term(ets::pterm::erase_term(Some(p), x[0])))
}

pub fn pt_put_new(p: &mut Process, x: &[Eterm]) -> BifResult {
    if ets::pterm::put_term(Some(p), x[0], x[1], true) {
        Ok(Eterm::OK)
    } else {
        Err(Exc::badarg())
    }
}

pub fn pt_erase_all(p: &mut Process, _: &[Eterm]) -> BifResult {
    ets::pterm::erase_all(Some(p));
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
    let [signed] = crate::bif::option_switches(p, x[1], [(crate::atom!("signed"), true)])?;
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

impl crate::bif::Fold for etf::EncodeOpts {
    const ID: usize = crate::bif::BIF_ENCODE_OPTIONS;
}

fn etf_options(p: &mut Process, x: &[Eterm]) -> Result<etf::EncodeOpts, Exc> {
    let options = x.get(1).copied().unwrap_or(Eterm::NIL);
    crate::bif::fold_options(p, options, etf::EncodeOpts::default(), |opts, opt, _| {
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
            } else if k == a("minor_version") {
                // 0, 1 or 2 (the default), as OTP 29.1.2; anything else is `badarg`.
                opts.legacy_minor = match v.as_small() {
                    Some(m @ (0 | 1)) => Some(m as u8),
                    Some(2) => None,
                    _ => return Err(Exc::badarg()),
                };
            } else {
                return Err(Exc::badarg());
            }
        } else {
            return Err(Exc::badarg());
        }
        Ok(())
    })
}

pub fn term_to_binary(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_ETF_ENCODE};
    let mut job = if let Some(job) = take_trap::<etf::EncodeJob>(p, BIF_ETF_ENCODE) {
        *job
    } else {
        etf::EncodeJob::new(x[0].0, etf_options(p, x)?)
    };
    let budget = p.ctx.reds_left.max(1) as usize;
    let (used, done) = job.step(budget).map_err(|e| match e {
        etf::EtfError::SystemLimit => Exc::system_limit(),
        _ => Exc::badarg(),
    })?;
    crate::bif::charge(p, used as i64);
    if !done {
        return Err(set_trap(p, BIF_ETF_ENCODE, job));
    }
    Ok(heap::make_binary_from_vec(p, job.finish()))
}

struct EtfDecode {
    job: etf::DecodeJob,
    frag: heap::HeapFrag,
    packed: Vec<u8>,
    used: bool,
}

pub fn binary_to_term(p: &mut Process, x: &[Eterm]) -> BifResult {
    use crate::bif::{set_trap, take_trap, BIF_ETF_DECODE};
    let mut state = if let Some(state) = take_trap::<EtfDecode>(p, BIF_ETF_DECODE) {
        *state
    } else {
        if !x[0].is_binary() {
            return Err(Exc::badarg());
        }
        let options = x.get(1).copied().unwrap_or(Eterm::NIL);
        let [safe, used] = crate::bif::option_flags(p, options, [crate::atom!("safe"), crate::atom!("used")])?;
        // A failed decode drops its detached arena without affecting the process heap.
        EtfDecode {
            job: etf::DecodeJob::new(safe),
            frag: heap::HeapFrag::new(),
            packed: Vec::new(),
            used,
        }
    };
    let data = if let Some(bytes) = binary::as_bytes(x[0]) {
        bytes
    } else {
        let size = binary::byte_size(x[0]) as usize;
        let mut chunk = [0; 256];
        while state.packed.len() < size {
            let start = state.packed.len();
            let chunk = &mut chunk[..(size - start).min(256)];
            binary::read_bytes_range_into(x[0], start, chunk);
            state.packed.extend_from_slice(chunk);
            crate::bif::charge(p, 1);
            if p.ctx.reds_left <= 0 {
                return Err(set_trap(p, BIF_ETF_DECODE, state));
            }
        }
        &state.packed
    };
    let mut h = crate::nif::heap::TermHeap::from_alloc(&mut state.frag);
    let budget = p.ctx.reds_left.max(1) as usize;
    let (used, result) = state
        .job
        .step(data, &mut h, budget)
        .map_err(|_| Exc::badarg())?;
    crate::bif::charge(p, used as i64);
    let Some((term, bytes)) = result else {
        return Err(set_trap(p, BIF_ETF_DECODE, state));
    };
    p.attach_frag(state.frag);
    let value = Eterm(term);
    Ok(if state.used {
        heap::make_tuple(p, &[value, Eterm::small(bytes as i64)])
    } else {
        value
    })
}

// ------------------------------------------------------------------------------------------
// binary
// ------------------------------------------------------------------------------------------

mod binary_search;
pub use binary_search::{binary_match, binary_matches, binary_replace, binary_split};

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

/// How many patterns there were so far.
struct Patterns(usize);

impl crate::bif::Fold for Patterns {
    const ID: usize = crate::bif::BIF_PATTERNS;
}

/// `binary:compile_pattern/1`: validates the pattern and returns `{bm, P}` (one pattern) or
/// `{ac, P}` (several), accepted by `match`/`matches`/`split`/`replace`. Matching is done on
/// demand, so the "compiled" form only carries the validated source pattern.
pub fn binary_compile_pattern(p: &mut Process, x: &[Eterm]) -> BifResult {
    let src = compiled_pattern_source(x[0]).unwrap_or(x[0]);
    // Whole bytes, and at least one: what is no bitstring has no bits.
    let valid_pattern = |term| {
        let bits = binary::bit_size(term);
        bits != 0 && bits.is_multiple_of(8)
    };
    let n = if valid_pattern(src) {
        1
    } else {
        let Patterns(count) = crate::bif::fold_options(p, src, Patterns(0), |count, pattern, _| {
            count.0 += 1;
            if valid_pattern(pattern) { Ok(()) } else { Err(Exc::badarg()) }
        })?;
        if count == 0 {
            return Err(Exc::badarg());
        }
        count
    };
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

pub fn binary_longest_common_prefix(p: &mut Process, x: &[Eterm]) -> BifResult {
    crate::bulk::common_affix(p, x, false)
}

pub fn binary_longest_common_suffix(p: &mut Process, x: &[Eterm]) -> BifResult {
    crate::bulk::common_affix(p, x, true)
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
    use crate::bif_apps::{skip_zeros, LeadingZeros};
    const MOST: usize = 8 * crate::bignum::BIG_ARITY_MAX;
    let little = endianness(x.get(1))?;
    let n = binary::exact_byte_len(x[0]).ok_or_else(Exc::badarg)?;
    let zeros = if n <= MOST {
        0
    } else {
        let (first, next): (_, fn(&mut LeadingZeros) -> bool) = if little {
            (n, |zeros| {
                let is = zeros.at != 0 && binary::read_byte_at(zeros.rest, zeros.at - 1) == Some(0);
                zeros.at -= usize::from(is);
                is
            })
        } else {
            (0, |zeros| {
                let is = binary::read_byte_at(zeros.rest, zeros.at) == Some(0);
                zeros.at += usize::from(is);
                is
            })
        };
        skip_zeros(p, LeadingZeros { rest: x[0], at: first }, next)?.at.abs_diff(first)
    };
    if n - zeros > MOST {
        return Err(Exc::system_limit());
    }
    let mut le = vec![0; n - zeros];
    binary::read_bytes_range_into(x[0], if little { 0 } else { zeros }, &mut le);
    if !little {
        le.reverse();
    }
    charge(p, le.len());
    crate::bignum::from_twos_complement_le(p, &le, le.len() as u64 * 8, false)
        .ok_or_else(Exc::system_limit)
}

/// `binary:bin_to_list/1,2,3`: the preemptible `binary_to_list/3` walk over the range.
pub fn binary_bin_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    crate::bif::bytes_to_list(p, x[0], |_| {
        let n = binary::exact_byte_len(x[0]).ok_or_else(Exc::badarg)?;
        let (s, e) = match x.len() {
            1 => (0, n),
            2 => scope_of(x[1], n)?,
            _ => part_range(n, x[1], x[2])?,
        };
        Ok((s, e, Eterm::NIL))
    })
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
pub fn os_getenv0(p: &mut Process, _: &[Eterm]) -> BifResult {
    let items: Vec<Eterm> = crate::sys::env::vars()
        .into_iter()
        .map(|(k, v)| heap::make_charlist(p, &format!("{k}={v}")))
        .collect();
    Ok(heap::make_list(p, &items))
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn os_env(p: &mut Process, _: &[Eterm]) -> BifResult {
    let items: Vec<Eterm> = crate::sys::env::vars()
        .into_iter()
        .map(|(key, val)| {
            let key = heap::make_charlist(p, &key);
            let val = heap::make_charlist(p, &val);
            heap::make_tuple(p, &[key, val])
        })
        .collect();
    Ok(heap::make_list(p, &items))
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn os_getenv(p: &mut Process, x: &[Eterm]) -> BifResult {
    let name = text_arg(x[0])?;
    match crate::sys::env::var(&name) {
        Some(v) => Ok(heap::make_charlist(p, &v)),
        None => Ok(x.get(1).copied().unwrap_or(Eterm::FALSE)),
    }
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn os_putenv(_: &mut Process, x: &[Eterm]) -> BifResult {
    let (k, v) = (text_arg(x[0])?, text_arg(x[1])?);
    if !crate::sys::env::valid_key(&k) {
        return Err(Exc::badarg());
    }
    crate::sys::env::set_var(&k, &v);
    Ok(Eterm::TRUE)
}

#[cfg(all(target_arch = "wasm32", not(target_os = "wasi")))]
pub fn os_unsetenv(_: &mut Process, x: &[Eterm]) -> BifResult {
    let k = text_arg(x[0])?;
    if !crate::sys::env::valid_key(&k) {
        return Err(Exc::badarg());
    }
    crate::sys::env::remove_var(&k);
    Ok(Eterm::TRUE)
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

// The C library's, as in ERTS: `f64::erf` is not stable.
extern "C" {
    fn erf(x: f64) -> f64;
    fn erfc(x: f64) -> f64;
}

math1! {
    math_floor => f64::floor, math_ceil => f64::ceil, math_exp => f64::exp,
    math_sin => f64::sin, math_cos => f64::cos, math_tan => f64::tan,
    math_asin => f64::asin, math_acos => f64::acos, math_atan => f64::atan,
    math_sinh => f64::sinh, math_cosh => f64::cosh, math_tanh => f64::tanh,
    math_asinh => f64::asinh, math_acosh => f64::acosh, math_atanh => f64::atanh,
    math_erf => |v| unsafe { erf(v) }, math_erfc => |v| unsafe { erfc(v) },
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

/// The bytes of `b`, a rest that `decode_one` refused, that are missing before it is a whole
/// character: `None` when no more bytes can make it one. The BIFs only look at the first byte
/// (`copy_utf8_bin` of `erl_unicode.c`), `unicode.erl` looks at each of them (`cbv/2`).
fn missing_bytes(b: &[u8], enc: Enc, rules: Rules) -> Option<usize> {
    let plane = |x: u8| x <= 16;
    let no_surrogate = |x: u8, y: u8| plane(x) && (x > 0 || !(0xD8..=0xDF).contains(&y));
    let high = |x: u8| x & 0xFC == 0xD8;
    match enc {
        Enc::Latin1 => None,
        Enc::Utf8 => {
            let len = match b[0] {
                0xC0..=0xDF => 2,
                0xE0..=0xEF => 3,
                0xF0..=0xF7 => 4,
                _ => return None,
            };
            let continues = || b[1..].iter().all(|c| c & 0xC0 == 0x80);
            (b.len() < len && (rules == Rules::Bif || continues())).then(|| len - b.len())
        }
        Enc::Utf16(false) => match *b {
            [x] if !(0xD8..=0xDF).contains(&x) => Some(1),
            [x] if high(x) => Some(3),
            [x, _] if high(x) => Some(2),
            [x, _, y] if high(x) && y & 0xFC == 0xDC => Some(1),
            _ => None,
        },
        Enc::Utf16(true) => match *b {
            [_] => Some(1),
            [_, x] if high(x) => Some(2),
            [_, x, _] if high(x) => Some(1),
            _ => None,
        },
        Enc::Utf32(false) => match *b {
            [0] => Some(3),
            [0, x] if plane(x) => Some(2),
            [0, x, y] if no_surrogate(x, y) => Some(1),
            _ => None,
        },
        Enc::Utf32(true) => match *b {
            [_] => Some(3),
            [_, _] => Some(2),
            [0xFE | 0xFF, 0xFF, 0] => None,
            [_, y, x] if no_surrogate(x, y) => Some(1),
            _ => None,
        },
    }
}

/// Whose reading of chardata an answer follows. OTP converts Latin-1 or UTF-8 into UTF-8 or a
/// list in C (`erl_unicode.c`), and everything else in Erlang (`ml_map/3` of `unicode.erl`).
/// Both take the same input, but what they return as the rest of a failed one differs.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Rules {
    Bif,
    Stdlib,
}

/// The largest binary `ml_map/3` converts in one piece.
const STDLIB_PART: usize = 8192;

/// The first bytes of a character that goes on in the next binary.
#[derive(Clone, Copy, Default)]
struct Partial {
    bytes: [u8; 4],
    len: usize,
    missing: usize,
}

impl Partial {
    fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    fn new(bytes: &[u8], missing: usize) -> Self {
        let mut partial = Self { missing: bytes.len() + missing, ..Self::default() };
        partial.extend(bytes);
        partial
    }

    fn extend(&mut self, more: &[u8]) {
        self.bytes[self.len..self.len + more.len()].copy_from_slice(more);
        self.len += more.len();
        self.missing -= more.len();
    }

    /// `check_leftovers` of `erl_unicode.c`: whether these bytes could still start a character.
    fn could_go_on(&self) -> bool {
        self.bytes[1..self.len].iter().all(|c| c & 0xC0 == 0x80)
    }
}

/// One transition of the iterative chardata walker shared by unicode, re and stdio.
enum CharStep {
    Codepoint(u32),
    Pending,
    Done,
    /// The input ends inside a character, the bytes of which are in `Chardata::partial`.
    End { incomplete: bool },
    /// What is at `Chardata::current` (from `Chardata::offset` in a binary) is refused.
    Invalid,
}

/// Length of the leading ASCII (`0x00..=0x7F`) prefix, scanned 8 bytes at a time.
#[inline]
fn ascii_prefix_len(s: &[u8]) -> usize {
    let mut i = 0;
    while i + 8 <= s.len() {
        let w = u64::from_ne_bytes([
            s[i],
            s[i + 1],
            s[i + 2],
            s[i + 3],
            s[i + 4],
            s[i + 5],
            s[i + 6],
            s[i + 7],
        ]);
        if w & 0x8080_8080_8080_8080 != 0 {
            break;
        }
        i += 8;
    }
    while i < s.len() && s[i] < 0x80 {
        i += 1;
    }
    i
}

pub(crate) struct Chardata {
    current: Eterm,
    tails: Vec<Eterm>,
    offset: usize,
    encoding: Enc,
    rules: Rules,
    /// The largest character that can be converted.
    limit: u32,
    partial: Partial,
    /// `current` is a binary in a list, the tail of which is the last of `tails`.
    element: bool,
}

impl Chardata {
    fn new(input: Eterm, encoding: Enc, rules: Rules) -> Result<Self, Exc> {
        if !(input.is_binary() || input.is_cons() || input.is_nil()) {
            return Err(Exc::badarg());
        }
        Ok(Self {
            current: input,
            tails: Vec::new(),
            offset: 0,
            encoding,
            rules,
            limit: if encoding == Enc::Latin1 { 0xFF } else { 0x10FFFF },
            partial: Partial::default(),
            element: false,
        })
    }

    pub(crate) fn text(input: Eterm, unicode: bool) -> Result<Self, Exc> {
        let encoding = if unicode { Enc::Utf8 } else { Enc::Latin1 };
        Self::new(input, encoding, Rules::Bif)
    }

    /// Copies a validated contiguous byte-aligned binary run directly into `out` when the
    /// input and output encodings share identical byte representation (Latin-1 -> Latin-1,
    /// valid UTF-8 -> UTF-8, or leading ASCII across Latin-1 <-> UTF-8). Returns the number
    /// of bytes copied (`0` if the next item needs per-codepoint handling).
    fn copy_binary_chunk(
        &mut self,
        out_enc: Enc,
        out: &mut crate::bulk::OutBuf,
        max_bytes: usize,
    ) -> Result<usize, Exc> {
        if !self.current.is_binary() || max_bytes == 0 || self.partial.len > 0 {
            return Ok(0);
        }
        let Some(bytes) = binary::as_bytes(self.current) else {
            return Ok(0);
        };
        if self.offset >= bytes.len() {
            return Ok(0);
        }
        let end = bytes.len().min(self.offset.saturating_add(max_bytes));
        let rem = &bytes[self.offset..end];
        let n = match (self.encoding, out_enc) {
            (Enc::Latin1, Enc::Latin1) => rem.len(),
            (Enc::Utf8, Enc::Utf8) => match core::str::from_utf8(rem) {
                Ok(_) => rem.len(),
                Err(e) => e.valid_up_to(),
            },
            (Enc::Latin1, Enc::Utf8) | (Enc::Utf8, Enc::Latin1) => ascii_prefix_len(rem),
            _ => 0,
        };
        if n == 0 {
            return Ok(0);
        }
        out.tail(n)?.extend_from_slice(&rem[..n]);
        self.offset += n;
        if self.offset == bytes.len() {
            self.next_tail();
        }
        Ok(n)
    }

    /// Leaves `current`, a binary or the end of a list, for what comes after it. That can be the
    /// end of another list, a step of its own: the caller counts steps.
    fn next_tail(&mut self) {
        self.offset = 0;
        self.element = false;
        self.current = self.tails.pop().unwrap_or(Eterm::NIL);
    }

    /// Gives `push` the characters up to the end of the list level or of the binary, at most
    /// `max`, and returns how many. What is refused or takes more than a character is left to
    /// [`Self::step`].
    #[inline]
    fn run(
        &mut self,
        max: usize,
        mut push: impl FnMut(u32) -> Result<(), Exc>,
    ) -> Result<usize, Exc> {
        let mut n = 0;
        if self.partial.len > 0 {
            return Ok(0);
        }
        if self.current.is_cons() {
            while n < max && self.current.is_cons() {
                let Some(cp) = self.current.head().as_small().and_then(|cp| self.integer(cp)) else {
                    break;
                };
                push(cp)?;
                self.current = self.current.tail();
                n += 1;
            }
        } else if self.current.is_binary() {
            let Some(bytes) = binary::as_bytes(self.current) else {
                return Ok(0);
            };
            while n < max && self.offset < bytes.len() {
                match decode_one(&bytes[self.offset..], self.encoding) {
                    Ok((cp, len)) if cp <= self.limit => {
                        push(cp)?;
                        self.offset += len;
                        n += 1;
                    }
                    _ => break,
                }
            }
            if n > 0 && self.offset == bytes.len() {
                self.next_tail();
            }
        }
        Ok(n)
    }

    /// The character an integer of the input stands for.
    fn integer(&self, cp: i64) -> Option<u32> {
        let cp = u32::try_from(cp).ok()?;
        (cp <= self.limit && !(0xD800..=0xDFFF).contains(&cp)).then_some(cp)
    }

    /// Bytes `at..at + n` of the binary `current`.
    fn read(&self, at: usize, n: usize) -> [u8; 4] {
        let mut out = [0; 4];
        match binary::as_bytes(self.current) {
            Some(bytes) => out[..n].copy_from_slice(&bytes[at..at + n]),
            None => binary::read_bytes_range_into(self.current, at, &mut out[..n]),
        }
        out
    }

    /// What `ml_map/3` rewrites its input to before it converts a binary: one of more than
    /// 8192 bytes is split in two, and one after an incomplete character gives it its missing
    /// bytes. Returns whether `current` was replaced.
    fn rewrite_binary(&mut self, p: &mut Process) -> bool {
        if self.rules != Rules::Stdlib || self.offset > 0 || !self.current.is_binary() {
            return false;
        }
        let bin = self.current;
        let size = binary::byte_size(bin) as usize;
        let missing = self.partial.missing;
        let (first, second) = if self.partial.len > 0 {
            if size < missing {
                let more = self.read(0, size);
                self.partial.extend(&more[..size]);
                self.next_tail();
                return true;
            }
            if self.element {
                let more = self.read(0, missing);
                self.partial.extend(&more[..missing]);
                (heap::make_binary(p, self.partial.bytes()), sub_bytes(p, bin, missing, size))
            } else {
                (heap::make_binary(p, self.partial.bytes()), bin)
            }
        } else if size > STDLIB_PART {
            (sub_bytes(p, bin, 0, STDLIB_PART), sub_bytes(p, bin, STDLIB_PART, size))
        } else {
            return false;
        };
        self.partial = Partial::default();
        let tail = if self.element { self.tails.pop().unwrap_or(Eterm::NIL) } else { Eterm::NIL };
        let rest = heap::make_cons(p, second, tail);
        self.current = heap::make_cons(p, first, rest);
        self.element = false;
        true
    }

    /// The rest of an input refused at `current`, up to the end of the list it is in.
    fn refused(&self, p: &mut Process) -> Eterm {
        let current = self.current;
        if current.is_binary() {
            return match self.offset {
                0 => current,
                at => sub_bytes(p, current, at, binary::byte_size(current) as usize),
            };
        }
        match self.rules {
            Rules::Bif => current,
            Rules::Stdlib if self.partial.len > 0 => {
                let partial = heap::make_binary(p, self.partial.bytes());
                heap::make_cons(p, partial, current)
            }
            Rules::Stdlib => {
                let refused = heap::make_cons(p, current.head(), Eterm::NIL);
                heap::make_cons(p, refused, current.tail())
            }
        }
    }

    fn step(&mut self) -> Result<CharStep, Exc> {
        let current = self.current;
        let enc = self.encoding;
        if current.is_binary() {
            let size = binary::byte_size(current) as usize;
            if self.partial.len > 0 {
                // Only under the rules of the BIFs: `rewrite_binary` leaves none otherwise.
                let missing = self.partial.missing;
                let more = self.read(0, size.min(missing));
                if size < missing {
                    self.partial.extend(&more[..size]);
                    self.next_tail();
                    return Ok(CharStep::Pending);
                }
                let mut whole = self.partial;
                whole.extend(&more[..missing]);
                return Ok(match decode_one(whole.bytes(), enc) {
                    Ok((cp, _)) => {
                        self.partial = Partial::default();
                        self.offset = missing;
                        CharStep::Codepoint(cp)
                    }
                    Err(_) => CharStep::Invalid,
                });
            }
            if self.offset < size {
                let end = (self.offset + 4).min(size);
                let packed;
                let bytes = if let Some(bytes) = binary::as_bytes(current) {
                    &bytes[self.offset..end]
                } else {
                    packed = self.read(self.offset, end - self.offset);
                    &packed[..end - self.offset]
                };
                return Ok(match decode_one(bytes, enc) {
                    Ok((cp, _)) if cp > self.limit => CharStep::Invalid,
                    Ok((cp, n)) => {
                        self.offset += n;
                        CharStep::Codepoint(cp)
                    }
                    Err(_) => match missing_bytes(bytes, enc, self.rules) {
                        Some(missing) => {
                            self.partial = Partial::new(bytes, missing);
                            self.next_tail();
                            CharStep::Pending
                        }
                        None => CharStep::Invalid,
                    },
                });
            }
        } else if current.is_cons() {
            let head = current.head();
            let tail = current.tail();
            if head.is_integer() {
                return Ok(match head.as_small().and_then(|cp| self.integer(cp)) {
                    Some(cp) if self.partial.len == 0 => {
                        self.current = tail;
                        CharStep::Codepoint(cp)
                    }
                    _ => CharStep::Invalid,
                });
            }
            if head.is_binary() || head.is_cons() {
                // An empty tail is kept too: it is a level of the rest of a refused input.
                self.tails.push(tail);
                self.current = head;
                self.element = head.is_binary();
            } else if head.is_nil() {
                self.current = tail;
            } else {
                return Err(Exc::badarg());
            }
            return Ok(CharStep::Pending);
        } else if !current.is_nil() {
            return Err(Exc::badarg());
        }
        if !self.tails.is_empty() {
            self.next_tail();
            return Ok(CharStep::Pending);
        }
        self.current = Eterm::NIL;
        if self.partial.len == 0 {
            return Ok(CharStep::Done);
        }
        let incomplete = self.rules == Rules::Stdlib || self.partial.could_go_on();
        Ok(CharStep::End { incomplete })
    }
}

/// Bytes `from..to` of `bin`.
fn sub_bytes(p: &mut Process, bin: Eterm, from: usize, to: usize) -> Eterm {
    let (root, bit) = binary::unwrap_root(bin);
    heap::make_sub_binary(p, root, bit + from as u64 * 8, (to - from) as u64 * 8)
}

/// `cp` is a character of `enc`: a decoder of a `limit` for it gave it.
fn encode_cp(out: &mut Vec<u8>, cp: u32, enc: Enc) {
    match enc {
        Enc::Latin1 => out.push(cp as u8),
        Enc::Utf8 => {
            let c = char::from_u32(cp).expect("decoder validated the code point");
            let mut buf = [0u8; 4];
            out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
        }
        Enc::Utf16(little) => {
            let c = char::from_u32(cp).expect("decoder validated the code point");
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

/// Flattens UTF-8 chardata for immediate callers.
pub(crate) fn chardata_to_utf8(t: Eterm, out: &mut Vec<u8>) -> Result<(), Exc> {
    match scope::confined() {
        None => chardata_walk(t, out, scope::Free),
        Some(confined) => (confined.chardata)(t, out),
    }
}

/// [`chardata_to_utf8`] in a scope with a limit.
pub(crate) fn chardata_metered(t: Eterm, out: &mut Vec<u8>) -> Result<(), Exc> {
    chardata_walk(t, out, scope::Meter::new())
}

fn chardata_walk<W: scope::Walk>(t: Eterm, out: &mut Vec<u8>, mut walk: W) -> Result<(), Exc> {
    let mut cursor = Chardata::text(t, true)?;
    loop {
        let words = if cursor.current.is_cons() {
            2
        } else if cursor.current.is_binary() && cursor.offset == 0 {
            // All of it, as it is taken up.
            binary::byte_size(cursor.current) as usize / 8
        } else {
            0
        };
        if words != 0 && !walk.words(words) {
            return Err(Exc::badarg());
        }
        if cursor.current.is_binary() && cursor.partial.len == 0 {
            if let Some(bytes) = binary::as_bytes(cursor.current) {
                if cursor.offset < bytes.len() {
                    let rem = &bytes[cursor.offset..];
                    let n = match core::str::from_utf8(rem) {
                        Ok(_) => rem.len(),
                        Err(e) => e.valid_up_to(),
                    };
                    if n > 0 {
                        out.extend_from_slice(&rem[..n]);
                        cursor.offset += n;
                        continue;
                    }
                }
            }
        }
        match cursor.step()? {
            CharStep::Codepoint(cp) => {
                encode_cp(out, cp, Enc::Utf8);
            }
            CharStep::Pending => {}
            CharStep::Done => return Ok(()),
            CharStep::End { .. } | CharStep::Invalid => return Err(Exc::badarg()),
        }
    }
}

enum UnicodeOutput {
    List(heap::ListBuilder),
    Binary {
        encoding: Enc,
        bytes: crate::bulk::OutBuf,
    },
}

impl UnicodeOutput {
    fn push(&mut self, p: &mut Process, cp: u32) -> Result<(), Exc> {
        match self {
            Self::List(list) => list.push(p, Eterm::small(i64::from(cp))),
            Self::Binary { encoding, bytes } => encode_cp(bytes.tail(4)?, cp, *encoding),
        }
        Ok(())
    }

    /// Joins a large binary output: false when the BIF should trap first.
    fn flatten(&mut self, p: &mut Process) -> Result<bool, Exc> {
        match self {
            Self::List(_) => Ok(true),
            Self::Binary { bytes, .. } => bytes.flatten(p),
        }
    }

    fn finish(self, p: &mut Process, stop: Option<(Eterm, bool)>) -> Eterm {
        let output = match self {
            Self::List(list) => list.finish(Eterm::NIL),
            Self::Binary { bytes, .. } => heap::make_binary_from_vec(p, bytes.into_vec()),
        };
        if let Some((tail, incomplete)) = stop {
            let tag = if incomplete {
                a("incomplete")
            } else {
                a("error")
            };
            heap::make_tuple(p, &[tag, output, tail])
        } else {
            output
        }
    }
}

struct UnicodeState {
    cursor: Chardata,
    output: UnicodeOutput,
    phase: UnicodePhase,
}

enum UnicodePhase {
    Convert,
    /// The rest of a refused input, wrapped in one more list for each of `cursor.tails`.
    Nest(Eterm),
    /// The BIFs look at the whole input before they convert any of it: what is not chardata in
    /// the rest (the first field) is a `badarg`. This is what is still to be looked at.
    Check(Eterm, Vec<Eterm>),
    /// The rest, if any, and whether it is only incomplete.
    Finish(Option<(Eterm, bool)>),
}

fn convert_unicode(p: &mut Process, x: &[Eterm], out: Option<Enc>) -> BifResult {
    use crate::bif::{budget_chunk, set_trap, take_trap, BIF_UNICODE};
    let mut state = match take_trap::<UnicodeState>(p, BIF_UNICODE) {
        Some(state) => *state,
        None => {
            let enc = encoding(x.get(1))?;
            let bif = matches!(enc, Enc::Latin1 | Enc::Utf8) && matches!(out, None | Some(Enc::Utf8));
            let mut input = x[0];
            if bif && out.is_some() && input.is_cons() && input.head().is_binary() && input.tail().is_nil() {
                // `characters_to_binary/2` takes `[Bin]` as `Bin`.
                input = input.head();
            }
            let mut cursor = Chardata::new(input, enc, if bif { Rules::Bif } else { Rules::Stdlib })?;
            if out == Some(Enc::Latin1) {
                cursor.limit = 0xFF;
            }
            let output = match out {
                None => UnicodeOutput::List(heap::ListBuilder::new()),
                Some(encoding) => UnicodeOutput::Binary { encoding, bytes: Default::default() },
            };
            UnicodeState { cursor, output, phase: UnicodePhase::Convert }
        }
    };
    let mut steps = 0;
    loop {
        match &mut state.phase {
            UnicodePhase::Convert => {
                if state.cursor.rewrite_binary(p) {
                    // What is there now is read like any other.
                    if budget_chunk(p, &mut steps) {
                        return Err(set_trap(p, BIF_UNICODE, state));
                    }
                    continue;
                }
                let max = (p.ctx.reds_left.max(1) as usize)
                    .saturating_mul(crate::bif::ELEMS_PER_RED)
                    .min(4096);
                let mut done = 0;
                if let UnicodeOutput::Binary { encoding: out_enc, bytes } = &mut state.output {
                    done = state.cursor.copy_binary_chunk(*out_enc, bytes, max)?;
                }
                if done == 0 {
                    done = state.cursor.run(max, |cp| state.output.push(p, cp))?;
                }
                if done > 0 {
                    // `budget_chunk` charged for the whole reductions in `steps`.
                    let charged = steps / crate::bif::ELEMS_PER_RED;
                    steps += done;
                    let reds = steps / crate::bif::ELEMS_PER_RED - charged;
                    if reds > 0 {
                        crate::bif::charge(p, reds as i64);
                        if p.ctx.reds_left <= 0 {
                            return Err(set_trap(p, BIF_UNICODE, state));
                        }
                    }
                    continue;
                }
                match state.cursor.step()? {
                    CharStep::Codepoint(cp) => state.output.push(p, cp)?,
                    CharStep::Pending => {}
                    CharStep::Done => state.phase = UnicodePhase::Finish(None),
                    CharStep::End { incomplete } => {
                        let rest = heap::make_binary(p, state.cursor.partial.bytes());
                        state.phase = UnicodePhase::Finish(Some((rest, incomplete)));
                    }
                    CharStep::Invalid => {
                        let at = state.cursor.current;
                        if out == Some(Enc::Latin1)
                            && at.is_cons()
                            && state.cursor.partial.len == 0
                            && crate::term::cmp(at.head(), Eterm::small(0)).is_lt()
                        {
                            // `unicode.erl` leaves it to `list_to_binary/1`.
                            return Err(Exc::badarg());
                        }
                        let rest = state.cursor.refused(p);
                        state.phase = UnicodePhase::Nest(rest);
                    }
                }
            }
            UnicodePhase::Nest(rest) => {
                let rest = *rest;
                state.phase = match (state.cursor.tails.pop(), state.cursor.rules) {
                    (Some(tail), _) => UnicodePhase::Nest(heap::make_cons(p, rest, tail)),
                    (None, Rules::Stdlib) => UnicodePhase::Finish(Some((rest, false))),
                    (None, Rules::Bif) => {
                        state.cursor.current = rest;
                        UnicodePhase::Check(rest, Vec::new())
                    }
                };
            }
            UnicodePhase::Check(at, tails) => {
                // A big integer ends the search in OTP too (`utf8_need`): it is refused before
                // anything after it.
                let mut done = false;
                if at.is_cons() && !at.head().is_bignum() {
                    let (head, tail) = (at.head(), at.tail());
                    if head.is_cons() {
                        tails.push(tail);
                        *at = head;
                    } else if head.is_small() || head.is_nil() || head.is_binary() {
                        *at = tail;
                    } else {
                        return Err(Exc::badarg());
                    }
                } else if at.is_cons() {
                    done = true;
                } else if at.is_nil() || at.is_binary() {
                    match tails.pop() {
                        Some(tail) => *at = tail,
                        None => done = true,
                    }
                } else {
                    return Err(Exc::badarg());
                }
                if done {
                    let mut rest = state.cursor.current;
                    if state.cursor.partial.len > 0 {
                        let partial = heap::make_binary(p, state.cursor.partial.bytes());
                        rest = heap::make_list(p, &[partial, rest]);
                    }
                    state.phase = UnicodePhase::Finish(Some((rest, false)));
                }
            }
            UnicodePhase::Finish(rest) => {
                let rest = *rest;
                if !state.output.flatten(p)? {
                    return Err(set_trap(p, BIF_UNICODE, state));
                }
                return Ok(state.output.finish(p, rest));
            }
        }
        if budget_chunk(p, &mut steps) {
            return Err(set_trap(p, BIF_UNICODE, state));
        }
    }
}

pub fn unicode_characters_to_list(p: &mut Process, x: &[Eterm]) -> BifResult {
    convert_unicode(p, x, None)
}

pub fn unicode_characters_to_binary(p: &mut Process, x: &[Eterm]) -> BifResult {
    let out = encoding(x.get(2))?;
    convert_unicode(p, x, Some(out))
}

// ------------------------------------------------------------------------------------------
// erts_internal map iteration (OTP 29 `maps:next/1`, `maps:to_list/1` on iterators,
// `maps:iterator/2`), compiled `stdlib` `maps` code calls these.
// ------------------------------------------------------------------------------------------

const MAP_ITER_BATCH: usize = 64;
/// What a key of an ordered iterator is charged, besides the look at it.
const KEY_REDS: i64 = 32;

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
        if !is_flat_position(path, keys.len()) {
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

    let mut cursor = hamt_cursor(path, map, !iterator).ok_or_else(Exc::badarg)?;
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
        return Ok(heap::make_pair_chain(p, &pairs[..used], tail));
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

fn is_flat_position(path: Eterm, size: usize) -> bool {
    path.as_small().and_then(|i| usize::try_from(i).ok()).is_some_and(|i| i <= size)
}

fn hamt_cursor(path: Eterm, map: Eterm, reverse: bool) -> Option<map::HamtIter> {
    let position = if let Some(position) = path.unsigned_u64() {
        u128::from(position)
    } else if path.is_boxed() && path.subtag() == abi::HDR_BIGNUM_POS && path.arity() == 2 {
        u128::from(path.word(0)) | u128::from(path.word(1)) << 64
    } else {
        return None;
    };
    map::HamtIter::from_position(map, position, reverse)
}

/// Whether [`erts_internal_map_next`] goes on with `map` at `path`, a position in it.
pub(crate) fn is_map_position(path: Eterm, map: Eterm) -> bool {
    map.is_map()
        && match map::flat_parts(map) {
            Some((keys, _)) => is_flat_position(path, keys.len()),
            None => hamt_cursor(path, map, false).is_some(),
        }
}

/// Goes on with the keys that are left, as many as the turn is worth. A large one is the first of the next.
fn ordered_map_next(p: &mut Process, mut keys: Eterm, map: Eterm) -> BifResult {
    let mut pairs = [const { MaybeUninit::<(Eterm, Eterm)>::uninit() }; MAP_ITER_BATCH];
    let mut limit = (p.ctx.reds_left / KEY_REDS).clamp(1, MAP_ITER_BATCH as i64);
    let mut used = 0;
    while (used as i64) < limit && keys.is_cons() {
        let key = keys.head();
        // (Or it goes on with the first one.)
        let looked = if p.trap.is_none() { map::get_at_a_look(p, map, key) } else { None };
        let value = match looked {
            Some(value) => value,
            None if used == 0 => map::find(p, map, key)?,
            None => break,
        };
        let value = value.ok_or_else(Exc::badarg)?;
        pairs[used].write((key, value));
        used += 1;
        keys = keys.tail();
        limit = limit.min(p.ctx.reds_left / KEY_REDS);
    }
    let tail = if keys.is_nil() {
        crate::atom!("none")
    } else if keys.is_cons() {
        heap::make_cons(p, keys, map)
    } else {
        return Err(Exc::badarg());
    };
    crate::bif::charge(p, KEY_REDS * used as i64);
    // SAFETY: the first `used` were written.
    let pairs = unsafe { core::slice::from_raw_parts(pairs.as_ptr().cast(), used) };
    Ok(heap::make_pair_chain(p, pairs, tail))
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
pub fn erts_internal_cmp_term(p: &mut Process, x: &[Eterm]) -> BifResult {
    p.compare(x[0], x[1], true).map(|order| Eterm::small(order as i64)).ok_or_else(Exc::trap)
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
    fn iterative_bitlist_and_chardata_handle_deep_nesting() {
        let mut f = heap::HeapFrag::new();
        let mut deep_bits = heap::make_list(&mut f, &[Eterm::small(b'a' as i64)]);
        for _ in 0..10_000 {
            deep_bits = heap::make_cons(&mut f, deep_bits, Eterm::NIL);
        }
        let mut p = Process::new(
            990_320,
            crate::process::Entry::Rust(None),
            crate::process::MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        p.ctx.reds_left = i64::MAX;
        let bits = crate::bulk::list_to_bitstring(&mut p, &[deep_bits]).expect("deep bitlist");
        assert_eq!(binary::as_bytes(bits), Some(&b"a"[..]));

        // Shared iterative chardata walker (used by both unicode and re).
        let mut deep_utf8 = heap::make_binary(&mut f, "λ".as_bytes());
        for _ in 0..10_000 {
            deep_utf8 = heap::make_cons(&mut f, deep_utf8, Eterm::NIL);
        }
        let mut out = Vec::new();
        chardata_to_utf8(deep_utf8, &mut out).expect("deep chardata utf8");
        assert_eq!(out, "λ".as_bytes());

        // A step enters or leaves one list, so that the callers, which count steps, can yield.
        let mut nested = heap::make_list(&mut f, &[Eterm::small(97)]);
        for _ in 0..10_000 {
            nested = heap::make_cons(&mut f, nested, Eterm::NIL);
        }
        let mut cursor = Chardata::text(nested, true).unwrap();
        for level in 1..=10_000 {
            assert!(matches!(cursor.step(), Ok(CharStep::Pending)));
            assert_eq!(cursor.tails.len(), level);
        }
        assert!(matches!(cursor.step(), Ok(CharStep::Codepoint(97))));
        for level in (0..10_000).rev() {
            assert!(matches!(cursor.step(), Ok(CharStep::Pending)));
            assert_eq!(cursor.tails.len(), level);
        }
        assert!(matches!(cursor.step(), Ok(CharStep::Done)));
        // Each of those 20,002 steps is charged once.
        let before = p.ctx.reds_left;
        unicode_characters_to_list(&mut p, &[nested]).expect("deep chardata");
        assert_eq!(before - p.ctx.reds_left, 20_002 / 16);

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
        // The tail of an improper options list is ignored, except by `binary:replace/4` (OTP 29.1.2).
        let improper = heap::make_cons(&mut p, crate::atom!("global"), Eterm::small(1));
        assert_eq!(to_vecs(binary_split(&mut p, &[hay, sep, improper]).unwrap()).len(), 5);
        assert_eq!(binary_replace(&mut p, &[hay, sep, sep, improper]), Err(Exc::badarg()));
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
        let mso_before = p.heap.offheap_len();
        let bin_words_before = p.heap.binary_words();

        // Repeated badarg decodes must leave zero heap/overflow/MSO residue and never kill `p`.
        for _ in 0..16 {
            assert_eq!(binary_to_term(&mut p, &[bad_bin]), Err(Exc::badarg()));
        }
        assert_eq!(p.heap.frags.used_words(), frags_before);
        assert_eq!(p.heap.overflow.used_words(), overflow_before);
        assert_eq!(p.heap.frag_words, frag_words_before);
        assert_eq!(p.heap.offheap_len(), mso_before);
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
        let mut w = binary::BitWriter::default();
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
        let mut bw = binary::BitWriter::default();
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
        // More zeros than the largest integer has digits are gone by in turns; without them it may be too large.
        let zeros = 8 * crate::bignum::BIG_ARITY_MAX;
        for (little, more) in [(false, 1), (true, 1), (false, 100_000), (true, 100_000)] {
            for (digits, is) in [(&[1u8, 2][..], if little { Some(0x0201) } else { Some(0x0102) }), (&[], Some(0)), (&vec![1; zeros + 1], None)] {
                let zeros = vec![0; zeros + more];
                let bytes = if little { [digits, &zeros].concat() } else { [&zeros, digits].concat() };
                let args = [heap::make_binary(&mut p, &bytes), a(if little { "little" } else { "big" })];
                let mut turns = 0;
                let got = loop {
                    turns += 1;
                    p.ctx.reds_left = 4000;
                    match binary_decode_unsigned(&mut p, &args) {
                        Err(e) if e.is_trap() => assert!(p.ctx.reds_left > -8),
                        got => break got,
                    }
                };
                assert!(turns >= 8);
                assert_eq!(got, is.map(Eterm::small).ok_or_else(Exc::system_limit));
            }
        }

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
