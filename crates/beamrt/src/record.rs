//! OTP 29 native records (EEP 79): self-describing `HDR_NATIVE_RECORD` objects.
//!
//! Layout (`beamc_core::abi::NATIVE_RECORD_*`, shared with beamc's literal pool,
//! `encode::build_literals`):
//! `[hdr(HDR_NATIVE_RECORD, 3 + 2n)][module][name][is_exported][f0 .. f(n-1)][v0 .. v(n-1)]`,
//! field atoms and values in definition order and `is_exported` the atom `true` or `false`.
//! The term carries the whole OTP definition identity (module, name, is_exported, field atoms
//! in definition order; `erl_record.h` `ErtsRecordDefinition` with its `field_order`), so a
//! record needs no registry: records built at run time (`records:create/4`, ETF) live and die
//! with the heap like any other term. `is_tuple/1` is false and `is_record/1` true for these.
//!
//! The program's own declarations (`Recs` chunks, with defaults) are a separate static table
//! ([`Decl`], [`declaration`]) used to create records by name and by `records:get_definition/2`.

use crate::bif::{set_trap, take_trap, Exc, BIF_RECORD_UPDATE};
use crate::heap::{TermAlloc, TupleBuilder};
use crate::map;
use crate::process::Process;
use crate::scope::Walk;
use crate::term::{self, header, Eterm};
use beamc_core::abi;
use core::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};
use std::sync::RwLock;

const FIXED: usize = abi::NATIVE_RECORD_FIXED_WORDS as usize;
const _: () = assert!(
    abi::NATIVE_RECORD_MODULE_WORD == 0
        && abi::NATIVE_RECORD_NAME_WORD == 1
        && abi::NATIVE_RECORD_EXPORTED_WORD == 2
        && FIXED == 3
);

/// A record declaration of the linked program (`Recs` chunk row).
#[derive(Debug)]
pub struct Decl {
    pub module: Eterm,
    pub name: Eterm,
    pub exported: bool,
    /// The Island its module is of; 0: it is the Mainland's.
    pub island: u32,
    /// Field name atoms in definition order.
    pub fields: Vec<Eterm>,
    /// Default per field (`None`: no default).
    pub defaults: Vec<Option<Eterm>>,
}

impl Decl {
    pub fn field_index(&self, field: Eterm) -> Option<usize> {
        self.fields.iter().position(|&f| f == field)
    }
}

/// Declarations in table order and by `(module, name)`. Bounded by the program; replaced when a program is loaded.
#[derive(Default)]
struct Decls {
    rows: Vec<&'static Decl>,
    by_name: HashMap<(u64, u64), usize>,
}

static DECLS: RwLock<Option<Decls>> = RwLock::new(None);

/// Installs the program's record declarations (table order).
pub fn set_declarations(rows: Vec<Decl>) {
    let mut d = Decls::default();
    for row in rows {
        let row: &'static Decl = Box::leak(Box::new(row));
        d.by_name.insert((row.module.0, row.name.0), d.rows.len());
        d.rows.push(row);
    }
    *DECLS.write().unwrap_or_else(|e| e.into_inner()) = Some(d);
}

/// The program's declaration of `module`/`name`.
pub fn declaration(module: Eterm, name: Eterm) -> Option<&'static Decl> {
    let d = DECLS.read().unwrap_or_else(|e| e.into_inner());
    let d = d.as_ref()?;
    d.by_name.get(&(module.0, name.0)).map(|&i| d.rows[i])
}

/// `records:get_definition(Module, Name)`: `{#{is_exported => B}, [Field | {Field, Default}]}`.
pub fn get_definition(p: &mut crate::process::Process, args: &[Eterm]) -> crate::bif::BifResult {
    let d = declaration(args[0], args[1]).filter(|d| crate::program::is_open(d.island));
    let d = d.ok_or_else(crate::bif::Exc::badarg)?;
    let fields: Vec<_> = d
        .fields
        .iter()
        .zip(&d.defaults)
        .map(|(&name, value)| {
            value.map_or(name, |value| crate::heap::make_tuple(p, &[name, value]))
        })
        .collect();
    let opts = crate::map::from_pairs(
        p,
        &[(crate::atom!("is_exported"), Eterm::from_bool(d.exported))],
    );
    let fields = crate::heap::make_list(p, &fields);
    Ok(crate::heap::make_tuple(p, &[opts, fields]))
}

/// Number of fields of a native record term.
#[inline]
pub fn field_count(rec: Eterm) -> usize {
    (rec.arity() - FIXED) / 2
}

#[inline]
pub fn module(rec: Eterm) -> Eterm {
    rec.word_term(abi::NATIVE_RECORD_MODULE_WORD as usize)
}

#[inline]
pub fn name(rec: Eterm) -> Eterm {
    rec.word_term(abi::NATIVE_RECORD_NAME_WORD as usize)
}

#[inline]
pub fn exported(rec: Eterm) -> bool {
    rec.word_term(abi::NATIVE_RECORD_EXPORTED_WORD as usize) == Eterm::TRUE
}

/// Field atoms of a native record term (definition order).
pub fn field_atoms(rec: Eterm) -> &'static [u64] {
    let n = field_count(rec);
    &rec.payload()[FIXED..FIXED + n]
}

/// The same as terms.
pub(crate) fn names(rec: Eterm) -> &'static [Eterm] {
    let names = field_atoms(rec);
    // SAFETY: a term is one word.
    unsafe { core::slice::from_raw_parts(names.as_ptr().cast(), names.len()) }
}

/// Field atom `i` (definition order).
#[inline]
pub fn field(rec: Eterm, i: usize) -> Eterm {
    rec.word_term(FIXED + i)
}

/// Value of field `i` (definition order).
#[inline]
pub fn value(rec: Eterm, i: usize) -> Eterm {
    rec.word_term(FIXED + field_count(rec) + i)
}

/// The values of all fields.
#[inline]
pub(crate) fn values(rec: Eterm) -> &'static [u64] {
    &rec.payload()[FIXED + field_count(rec)..][..field_count(rec)]
}

/// Definition index of `field` (a linear scan, as OTP's own field lookups).
pub fn field_index(rec: Eterm, field: Eterm) -> Option<usize> {
    let names = field_atoms(rec);
    let found = names.iter().position(|&w| w == field.0);
    crate::scope::pass_wide(found.unwrap_or(names.len()));
    found
}

/// Builds a record from its definition identity and values (definition order).
pub fn make<A: TermAlloc + ?Sized>(
    a: &mut A,
    module: Eterm,
    name: Eterm,
    exported: bool,
    fields: &[Eterm],
    values: &[Eterm],
) -> Eterm {
    debug_assert_eq!(values.len(), fields.len());
    let n = values.len();
    let p = a.alloc_words(1 + FIXED + 2 * n);
    unsafe {
        *p = header(abi::HDR_NATIVE_RECORD, FIXED + 2 * n);
        *p.add(1) = module.0;
        *p.add(2) = name.0;
        *p.add(3) = Eterm::from_bool(exported).0;
        for (i, f) in fields.iter().enumerate() {
            *p.add(1 + FIXED + i) = f.0;
        }
        for (i, v) in values.iter().enumerate() {
            *p.add(1 + FIXED + n + i) = v.0;
        }
    }
    Eterm::make_boxed(p)
}

/// The same for a record of `n` fields: first their names go in, then their values.
pub(crate) fn begin(a: &mut impl TermAlloc, module: Eterm, name: Eterm, exported: bool, n: usize) -> TupleBuilder {
    let mut record = TupleBuilder::of(a, header(abi::HDR_NATIVE_RECORD, FIXED + 2 * n), FIXED + 2 * n);
    record.extend(&[module, name, Eterm::from_bool(exported)]);
    record
}

/// Builds a record of a program declaration.
pub fn make_declared<A: TermAlloc + ?Sized>(a: &mut A, d: &Decl, values: &[Eterm]) -> Eterm {
    make(a, d.module, d.name, d.exported, &d.fields, values)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecordError {
    /// Not a native record (`{badrecord, Term}`).
    BadRecord,
    /// Field not present (`{badfield, {{M, N}, F}}`).
    BadField(Eterm),
}

pub fn get(rec: Eterm, field: Eterm) -> Result<Eterm, RecordError> {
    if !rec.is_record() {
        return Err(RecordError::BadRecord);
    }
    match field_index(rec, field) {
        Some(i) => Ok(value(rec, i)),
        None => Err(RecordError::BadField(field)),
    }
}

/// Returns a copy of `rec` with the given fields replaced; the first unknown field (in
/// `updates` order) is the error.
pub fn update<A: TermAlloc + ?Sized>(
    a: &mut A,
    rec: Eterm,
    updates: &[(Eterm, Eterm)],
) -> Result<Eterm, RecordError> {
    if !rec.is_record() {
        return Err(RecordError::BadRecord);
    }
    let mut idx = Vec::with_capacity(updates.len());
    for (f, _) in updates {
        idx.push(field_index(rec, *f).ok_or(RecordError::BadField(*f))?);
    }
    let words = rec.arity();
    let nf = field_count(rec);
    let p = a.alloc_words(1 + words);
    unsafe {
        std::ptr::copy_nonoverlapping(rec.boxed_ptr(), p, 1 + words);
        for (i, (_, v)) in idx.iter().zip(updates) {
            *p.add(1 + FIXED + nf + i) = v.0;
        }
    }
    Ok(Eterm::make_boxed(p))
}

/// The new values of some fields of a record.
#[derive(Clone, Copy)]
pub(crate) enum Updates<'a> {
    Few(&'a [(Eterm, Eterm)]),
    Map(Eterm),
}

impl Updates<'_> {
    fn len(self) -> usize {
        match self {
            Self::Few(updates) => updates.len(),
            Self::Map(map) => map::size(map),
        }
    }

    fn of(self, field: Eterm) -> Option<Eterm> {
        match self {
            Self::Few(updates) => updates.iter().rev().find(|(name, _)| *name == field).map(|&(_, value)| value),
            Self::Map(map) => map::get(map, field),
        }
    }
}

/// A copy of a record that is written in turns.
struct Updating {
    record: TupleBuilder,
    /// How many of its fields have a new value.
    updated: usize,
    wrong: Option<Wrong>,
}

/// The search for the first of the updates that is of no field of the record.
struct Wrong {
    entries: map::Entries,
    /// The fields of the record, and how many were looked at.
    names: BTreeSet<u32>,
    named: usize,
    looked_at: usize,
    /// Of no field, and still to be compared with the first of these so far.
    key: Option<Eterm>,
    first: Option<Eterm>,
    open: Option<Box<term::Comparison>>,
}

/// [`update`] for any number of fields and updates, giving up the turn whenever it is over. The first unknown
/// field of a map is the first in the order of its keys.
#[cold]
#[inline(never)]
pub(crate) fn update_in_turns(p: &mut Process, rec: Eterm, updates: Updates) -> Result<Result<Eterm, RecordError>, Exc> {
    let (names, values) = (field_atoms(rec), values(rec));
    let mut state = match take_trap::<Updating>(p, BIF_RECORD_UPDATE) {
        Some(state) => state,
        None if !crate::scope::has_room(8 * rec.arity()) => return Err(Exc::system_limit()),
        None => Box::new(Updating {
            record: begin(p, module(rec), name(rec), exported(rec), names.len()),
            updated: 0,
            wrong: None,
        }),
    };
    let mut walk = term::Turn::new(p);
    let done = loop {
        if !walk.words(2) {
            break false;
        }
        let at = state.record.filled() - FIXED;
        if at < names.len() {
            state.record.push(Eterm(names[at]));
        } else if state.record.remaining() != 0 {
            let at = at - names.len();
            let value = updates.of(Eterm(names[at]));
            state.updated += value.is_some() as usize;
            state.record.push(value.unwrap_or(Eterm(values[at])));
        } else if state.updated == updates.len() {
            break true;
        } else {
            let wrong = state.wrong.get_or_insert_with(|| Wrong {
                entries: if let Updates::Map(map) = updates { map::Entries::new(map) } else { map::Entries::Empty },
                names: BTreeSet::new(),
                named: 0,
                looked_at: 0,
                key: None,
                first: None,
                open: None,
            });
            match wrong.look(names, updates, &mut walk) {
                Some(true) => break true,
                Some(false) => {}
                None => break false,
            }
        }
    };
    drop(walk);
    if !done {
        return Err(set_trap(p, BIF_RECORD_UPDATE, *state));
    }
    Ok(match state.wrong.and_then(|wrong| wrong.first) {
        Some(field) => Err(RecordError::BadField(field)),
        None => Ok(state.record.finish()),
    })
}

impl Wrong {
    /// Looks at one more name or update: whether that was all, or `None` if `walk` stops before that is known.
    fn look(&mut self, names: &[u64], updates: Updates, walk: &mut term::Turn) -> Option<bool> {
        if let Some(&name) = names.get(self.named) {
            self.names.insert(Eterm(name).atom_id());
            self.named += 1;
            return Some(false);
        }
        let key = match self.key {
            Some(key) => key,
            None => {
                let next = match updates {
                    Updates::Few(updates) => updates.get(self.looked_at).map(|update| update.0),
                    Updates::Map(_) => self.entries.next().map(|entry| entry.0),
                };
                let Some(key) = next else { return Some(true) };
                self.looked_at += 1;
                if key.is_atom() && self.names.contains(&key.atom_id()) {
                    return Some(false);
                }
                key
            }
        };
        let earlier = match (self.first, updates) {
            (None, _) => true,
            (Some(_), Updates::Few(_)) => return Some(true),
            (Some(first), Updates::Map(_)) => {
                self.key = Some(key);
                term::order_with(key, first, &mut self.open, walk)?.is_lt()
            }
        };
        self.key = None;
        if earlier {
            self.first = Some(key);
        }
        Some(false)
    }
}

/// EEP 79 order of two records' definitions (OTP 29.1.2 `utils.c` `erts_cmp_compound`):
/// module, name, `is_exported` (false first), field count, field names in definition order.
/// `Equal` means the same definition; the values are compared next, in definition order.
pub fn cmp_definitions(a: Eterm, b: Eterm, cmp_atoms: fn(Eterm, Eterm) -> Ordering) -> Ordering {
    let o = cmp_atoms(module(a), module(b))
        .then_with(|| cmp_atoms(name(a), name(b)))
        .then(exported(a).cmp(&exported(b)))
        .then(field_count(a).cmp(&field_count(b)));
    if o != Ordering::Equal {
        return o;
    }
    for i in 0..field_count(a) {
        let o = cmp_atoms(field(a, i), field(b, i));
        if o != Ordering::Equal {
            return o;
        }
    }
    Ordering::Equal
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    if change {
        set_declarations(Vec::new());
    }
    format!("{:?}", DECLS.read().unwrap_or_else(|e| e.into_inner()).as_ref().map(|d| d.rows.len()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atom::atom;
    use crate::heap::HeapFrag;

    #[test]
    fn native_record_access_update_order() {
        let mut f = HeapFrag::new();
        let (m, n, x, y) = (atom("native_rec"), atom("point"), atom("x"), atom("y"));
        let p = make(
            &mut f,
            m,
            n,
            true,
            &[x, y],
            &[Eterm::small(1), Eterm::small(2)],
        );
        assert!(p.is_record() && !p.is_tuple());
        assert_eq!(p.class(), term::TermClass::Record);
        assert_eq!((module(p), name(p), exported(p)), (m, n, true));
        assert_eq!(get(p, y), Ok(Eterm::small(2)));
        assert_eq!(get(p, atom("z")), Err(RecordError::BadField(atom("z"))));
        let q = update(&mut f, p, &[(x, Eterm::small(5))]).unwrap();
        assert_eq!(get(q, x), Ok(Eterm::small(5)));
        assert_eq!(get(p, x), Ok(Eterm::small(1)));
        assert!(exported(q));
        assert_eq!(term::cmp(p, q), Ordering::Less);
        let t = crate::heap::make_tuple(&mut f, &[Eterm::small(1)]);
        let e = crate::map::empty(&mut f);
        assert_eq!(term::cmp(t, p), Ordering::Less);
        assert_eq!(term::cmp(p, e), Ordering::Less);
        assert_eq!(format!("{p}"), "#native_rec:point{x = 1,y = 2}");
    }

    /// Two records differing only in `is_exported` are different terms, ordered false first.
    #[test]
    fn exported_is_part_of_the_identity() {
        let mut f = HeapFrag::new();
        let (m, n, x) = (atom("native_rec"), atom("q"), atom("x"));
        let v = [Eterm::small(1)];
        let t = make(&mut f, m, n, true, &[x], &v);
        let u = make(&mut f, m, n, false, &[x], &v);
        assert!(exported(t) && !exported(u));
        assert_ne!(term::cmp_exact(t, u), Ordering::Equal);
        assert_eq!(term::cmp(u, t), Ordering::Less);
    }
}
