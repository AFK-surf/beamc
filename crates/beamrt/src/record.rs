//! OTP 29 native records (EEP 79): `HDR_NATIVE_RECORD` objects with a captured
//! definition (`RecordDesc`) looked up by id from a global, append-only registry.
//!
//! Layout (shared with beamc's literal pool, `encode::build_literals`):
//! `[hdr(HDR_NATIVE_RECORD, 2 + 2n)][module atom][name atom][f0 .. f(n-1)][v0 .. v(n-1)]`,
//! field atoms and values in definition order, so a record is self-describing (literal
//! records compiled into the program and records built at run time are interchangeable).
//! The registered `RecordDesc` adds the `exported` flag, defaults and O(log n) field lookup.
//! `is_tuple/1` is false and `is_record/1` true for these terms.

use crate::heap::TermAlloc;
use crate::term::{self, header, Eterm};
use beamc_core::abi;
use core::cmp::Ordering;
use std::sync::RwLock;

#[derive(Debug)]
pub struct RecordDesc {
    pub id: u32,
    pub module: Eterm,
    pub name: Eterm,
    pub exported: bool,
    /// Field name atoms in definition order.
    pub fields: Vec<Eterm>,
    /// `(field atom id, definition index)` sorted by atom id for O(log n) lookup.
    sorted: Vec<(u32, usize)>,
}

impl RecordDesc {
    /// Definition indices of the fields, in field-name atom id order.
    pub fn indices_by_atom_id(&self) -> impl DoubleEndedIterator<Item = usize> + Clone + '_ {
        self.sorted.iter().map(|&(_, index)| index)
    }

    pub fn field_index(&self, field: Eterm) -> Option<usize> {
        if !field.is_atom() {
            return None;
        }
        self.sorted
            .binary_search_by_key(&field.atom_id(), |e| e.0)
            .ok()
            .map(|i| self.sorted[i].1)
    }
}

static DESCS: RwLock<Vec<&'static RecordDesc>> = RwLock::new(Vec::new());

/// Registers (or finds) a record definition; returns its id.
pub fn register(module: Eterm, name: Eterm, exported: bool, fields: &[Eterm]) -> u32 {
    {
        let d = DESCS.read().unwrap_or_else(|e| e.into_inner());
        if let Some(x) = d.iter().find(|x| {
            x.module == module && x.name == name && x.exported == exported && x.fields == fields
        }) {
            return x.id;
        }
    }
    let mut d = DESCS.write().unwrap_or_else(|e| e.into_inner());
    if let Some(x) = d.iter().find(|x| {
        x.module == module && x.name == name && x.exported == exported && x.fields == fields
    }) {
        return x.id;
    }
    let id = d.len() as u32;
    let mut sorted: Vec<(u32, usize)> = fields
        .iter()
        .enumerate()
        .map(|(i, f)| (f.atom_id(), i))
        .collect();
    sorted.sort_unstable();
    let desc: &'static RecordDesc = Box::leak(Box::new(RecordDesc {
        id,
        module,
        name,
        exported,
        fields: fields.to_vec(),
        sorted,
    }));
    d.push(desc);
    id
}

pub fn desc(id: u32) -> Option<&'static RecordDesc> {
    DESCS
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .get(id as usize)
        .copied()
}

/// Looks up a definition by `(module, name)` (latest registration wins).
pub fn find(module: Eterm, name: Eterm) -> Option<&'static RecordDesc> {
    DESCS
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .rev()
        .find(|x| x.module == module && x.name == name)
        .copied()
}

pub fn get_definition(p: &mut crate::process::Process, args: &[Eterm]) -> crate::bif::BifResult {
    let (desc, defaults) =
        crate::program::record_declaration(args[0], args[1]).ok_or_else(crate::bif::Exc::badarg)?;
    let fields: Vec<_> = desc
        .fields
        .iter()
        .zip(defaults)
        .map(|(&name, value)| {
            value.map_or(name, |value| crate::heap::make_tuple(p, &[name, value]))
        })
        .collect();
    let opts = crate::map::from_pairs(
        p,
        &[(crate::atom!("is_exported"), Eterm::from_bool(desc.exported))],
    );
    let fields = crate::heap::make_list(p, &fields);
    Ok(crate::heap::make_tuple(p, &[opts, fields]))
}

/// Number of fields of a native record term.
#[inline]
pub fn field_count(rec: Eterm) -> usize {
    (rec.arity() - 2) / 2
}

/// Field atoms of a native record term (definition order).
pub fn field_atoms(rec: Eterm) -> &'static [u64] {
    let n = field_count(rec);
    &rec.payload()[2..2 + n]
}

/// Value of field `i` (definition order).
#[inline]
pub fn value(rec: Eterm, i: usize) -> Eterm {
    rec.word_term(2 + field_count(rec) + i)
}

/// The registered definition matching the record's module, name and field list (registered
/// on first sight, not exported, if the program table did not declare it).
pub fn desc_of(rec: Eterm) -> &'static RecordDesc {
    let (m, n) = (rec.word_term(0), rec.word_term(1));
    let fields: Vec<Eterm> = field_atoms(rec).iter().map(|&w| Eterm(w)).collect();
    {
        let d = DESCS.read().unwrap_or_else(|e| e.into_inner());
        if let Some(x) = d
            .iter()
            .rev()
            .find(|x| x.module == m && x.name == n && x.fields == fields)
        {
            return x;
        }
    }
    let id = register(m, n, false, &fields);
    desc(id).expect("record descriptor registered")
}

pub fn make<A: TermAlloc + ?Sized>(a: &mut A, d: &RecordDesc, values: &[Eterm]) -> Eterm {
    debug_assert_eq!(values.len(), d.fields.len());
    let n = values.len();
    let p = a.alloc_words(3 + 2 * n);
    unsafe {
        *p = header(abi::HDR_NATIVE_RECORD, 2 + 2 * n);
        *p.add(1) = d.module.0;
        *p.add(2) = d.name.0;
        for (i, f) in d.fields.iter().enumerate() {
            *p.add(3 + i) = f.0;
        }
        for (i, v) in values.iter().enumerate() {
            *p.add(3 + n + i) = v.0;
        }
    }
    Eterm::make_boxed(p)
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
    let d = desc_of(rec);
    match d.field_index(field) {
        Some(i) => Ok(value(rec, i)),
        None => Err(RecordError::BadField(field)),
    }
}

/// Returns a copy of `rec` with the given fields replaced.
pub fn update<A: TermAlloc + ?Sized>(
    a: &mut A,
    rec: Eterm,
    updates: &[(Eterm, Eterm)],
) -> Result<Eterm, RecordError> {
    if !rec.is_record() {
        return Err(RecordError::BadRecord);
    }
    let d = desc_of(rec);
    let mut idx = Vec::with_capacity(updates.len());
    for (f, _) in updates {
        idx.push(d.field_index(*f).ok_or(RecordError::BadField(*f))?);
    }
    let words = rec.arity();
    let nf = field_count(rec);
    let p = a.alloc_words(1 + words);
    unsafe {
        std::ptr::copy_nonoverlapping(rec.boxed_ptr(), p, 1 + words);
        for (i, (_, v)) in idx.iter().zip(updates) {
            *p.add(3 + nf + i) = v.0;
        }
    }
    Ok(Eterm::make_boxed(p))
}

/// EEP 79 ordering: module, name, exported (false first), field count, field names, values.
pub fn cmp_records(a: Eterm, b: Eterm, exact: bool) -> Ordering {
    let da = desc_of(a);
    let db = desc_of(b);
    if da.id != db.id {
        let o = term::cmp(da.module, db.module)
            .then_with(|| term::cmp(da.name, db.name))
            .then(da.exported.cmp(&db.exported))
            .then(da.fields.len().cmp(&db.fields.len()));
        if o != Ordering::Equal {
            return o;
        }
        for (x, y) in da.fields.iter().zip(&db.fields) {
            let o = term::cmp(*x, *y);
            if o != Ordering::Equal {
                return o;
            }
        }
    }
    for i in 0..field_count(a).min(field_count(b)) {
        let (x, y) = (value(a, i), value(b, i));
        let o = if exact {
            term::cmp_exact(x, y)
        } else {
            term::cmp(x, y)
        };
        if o != Ordering::Equal {
            return o;
        }
    }
    Ordering::Equal
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::atom::atom;
    use crate::heap::HeapFrag;

    #[test]
    fn native_record_access_update_order() {
        let mut f = HeapFrag::new();
        let id = register(
            atom("native_rec"),
            atom("point"),
            true,
            &[atom("x"), atom("y")],
        );
        let d = desc(id).unwrap();
        let p = make(&mut f, d, &[Eterm::small(1), Eterm::small(2)]);
        assert!(p.is_record() && !p.is_tuple());
        assert_eq!(p.class(), term::TermClass::Record);
        assert_eq!(get(p, atom("y")), Ok(Eterm::small(2)));
        assert_eq!(get(p, atom("z")), Err(RecordError::BadField(atom("z"))));
        let q = update(&mut f, p, &[(atom("x"), Eterm::small(5))]).unwrap();
        assert_eq!(get(q, atom("x")), Ok(Eterm::small(5)));
        assert_eq!(get(p, atom("x")), Ok(Eterm::small(1)));
        assert_eq!(term::cmp(p, q), Ordering::Less);
        let t = crate::heap::make_tuple(&mut f, &[Eterm::small(1)]);
        let m = crate::map::empty(&mut f);
        assert_eq!(term::cmp(t, p), Ordering::Less);
        assert_eq!(term::cmp(p, m), Ordering::Less);
        assert_eq!(format!("{p}"), "#native_rec:point{x = 1,y = 2}");
    }
}
