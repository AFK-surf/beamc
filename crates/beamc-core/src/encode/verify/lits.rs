//! LitArea of `verify`: the literal objects the code references, decoded from `.rodata`
//! (immutable leaves and the packed image of pointer-bearing objects) and compared with the
//! Mach program's `LitNode`s using the term layout of `abi` (the checker's own code).
//!
//! - `beamc_literals` (`.relro`) holds the area header; `beamc_pure_literals` (`.rodata`) the
//!   immutable objects followed by the packed words of the storage image (a `u64` bitmap per
//!   64 words; a set bit stores a `u32` reference `offset | READONLY`, a clear bit a `u64`).
//! - Every literal a `LeaSym` materialises and that is a pointer has exactly one symbol
//!   `beamc_lit_<n>`, at the place where an object equal to `LitNode n` lives (children are
//!   checked at their places, once per node).

use alloc::vec::Vec;

use super::super::{CompiledProgram, RelocKind, SymSection};
use super::{rd32, verr};
use crate::abi::{
    self, encode_atom, encode_small, make_header, HDR_BIGNUM_NEG, HDR_BIGNUM_POS, HDR_EXPORT,
    HDR_FLOAT, HDR_HEAP_BIN, HDR_MAP, HDR_NATIVE_RECORD, HDR_TUPLE, TAG_PRIMARY_BOXED,
    TAG_PRIMARY_LIST, TERM_NIL, ATOM_FALSE, ATOM_TRUE, NATIVE_RECORD_EXPORTED_WORD,
    NATIVE_RECORD_FIXED_WORDS, NATIVE_RECORD_MODULE_WORD, NATIVE_RECORD_NAME_WORD,
};
use crate::abi_names::tables::{
    LITERAL_STORAGE_SYMBOL, PACKED_LITERAL_READONLY, PURE_LITERALS_SYMBOL,
};
use crate::mach::{MachOp, PhysMachProgram, SymRef};
use crate::ssa::LitNode;
use crate::CompileError;


/// A place of a literal object: read-only area or storage image, byte offset with the tag.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Place {
    pub readonly: bool,
    pub offset: u32,
}

const NOWHERE: Place = Place { readonly: false, offset: u32::MAX };

/// A decoded word of either area: an immediate or a reference.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Word {
    Imm(u64),
    Ref(Place),
}

/// Both literal areas as this checker decodes them (`LIT-AREA-LOADED`: the words beamrt holds
/// at the areas once loaded, references resolved to their places' addresses).
pub struct Areas {
    pub ro: Vec<u64>,
    pub storage: Vec<Word>,
}

/// The decoded literal areas of a program, with where its area header is: byte offset in
/// `.relro`, size (16: unpacked, 32: packed).
pub(super) struct Decoded {
    pub(super) areas: Areas,
    pub(super) header: usize,
    pub(super) header_size: usize,
}

pub(super) fn rd64(b: &[u8], p: usize) -> Option<u64> {
    match (rd32(b, p), rd32(b, p + 4)) {
        (Some(lo), Some(hi)) => Some(u64::from(lo) | (u64::from(hi) << 32)),
        _ => None,
    }
}

pub(super) fn find(out: &CompiledProgram, name: &str) -> Option<usize> {
    let mut found = usize::MAX;
    let mut i = 0;
    while i < out.symbols.len() && found == usize::MAX {
        if out.symbols[i].name == name {
            found = i;
        }
        i += 1;
    }
    if found == usize::MAX {
        None
    } else {
        Some(found)
    }
}

/// Decode both literal areas; `.relro`'s relocations are exactly the header's.
pub fn decode(out: &CompiledProgram) -> Result<Areas, CompileError> {
    let d = decode_areas(out)?;
    if !relro_relocs_ok(out, d.header, d.header_size == 32) {
        return Err(verr("literal area relocations differ"));
    }
    Ok(d.areas)
}

pub(super) fn find_pure(out: &CompiledProgram) -> Option<usize> {
    find(out, PURE_LITERALS_SYMBOL)
}

/// Decode both literal areas (their relocations unchecked).
pub(super) fn decode_areas(out: &CompiledProgram) -> Result<Decoded, CompileError> {
    let pure = match find_pure(out) {
        Some(i) => i,
        None => return Err(verr("missing literal area")),
    };
    let hdr = match find(out, abi::SYM_LITERALS) {
        Some(i) => i,
        None => return Err(verr("missing literal area header")),
    };
    let p = &out.symbols[pure];
    let h = &out.symbols[hdr];
    if p.section != SymSection::Rodata || h.section != SymSection::Relro {
        return Err(verr("literal area sections differ"));
    }
    let ro_base = p.offset as usize;
    let ro_len = p.size as usize;
    let hb = h.offset as usize;
    let ro = ro_words(&out.rodata, ro_base, ro_len)?;
    let mut storage = Vec::new();
    if h.size == 16 {
        // Unpacked: `{u64 ro_base, u32 ro_len, u32 relro_len}`, no storage.
        if rd32(&out.relro, hb + 8) != Some(ro_len as u32) || out.literal_bss_size != 0 {
            return Err(verr("literal area header differs"));
        }
    } else if h.size == 32 {
        let storage_len = match rd32(&out.relro, hb + 20) {
            Some(v) => v as usize,
            None => return Err(verr("literal area header truncated")),
        };
        let encoded_len = match rd32(&out.relro, hb + 24) {
            Some(v) => v as usize,
            None => return Err(verr("literal area header truncated")),
        };
        if rd32(&out.relro, hb + 16) != Some(ro_len as u32)
            || rd32(&out.relro, hb + 28) != Some(0)
            || storage_len % 8 != 0
            || out.literal_bss_size as usize != storage_len
        {
            return Err(verr("literal area header differs"));
        }
        storage = unpack(&out.rodata, ro_base + ro_len, encoded_len, storage_len / 8)?;
    } else {
        return Err(verr("literal area header size differs"));
    }
    Ok(Decoded { areas: Areas { ro, storage }, header: hb, header_size: h.size as usize })
}

/// The two decoded areas are equal word for word (places are area-relative).
pub(super) fn same_areas(a: &Areas, b: &Areas) -> bool {
    let mut ok = a.ro.len() == b.ro.len() && a.storage.len() == b.storage.len();
    let mut i = 0;
    while i < a.ro.len() && ok {
        ok = a.ro[i] == b.ro[i];
        i += 1;
    }
    let mut k = 0;
    while k < a.storage.len() && ok {
        ok = a.storage[k] == b.storage[k];
        k += 1;
    }
    ok
}

/// `.relro`'s relocations are exactly the literal area header's: `ro_base` (the header's first
/// word, written 0) to `beamc_pure_literals`, and for a packed area `storage_base` (the second,
/// written 0) to `beamc_literal_storage`, each `Abs64` with addend 0, in that order. Nothing else
/// in `.relro` is relocated, so no relocation can rewrite the checked header or descriptors.
/// Offset of `PackedLiteralAreaHeader::storage_base` (`ro_base` is at 0); the layout is
/// asserted by `tests::relocated_header_words`.
pub(super) const STORAGE_BASE: usize = 8;

fn relro_relocs_ok(out: &CompiledProgram, hb: usize, packed: bool) -> bool {
    let r = &out.relro_relocs;
    let want = if packed { 2 } else { 1 };
    let mut ok = r.len() == want && rd64(&out.relro, hb) == Some(0);
    if ok {
        ok = is_pure_reloc(&r[0], hb);
    }
    if ok && packed {
        ok = rd64(&out.relro, hb + STORAGE_BASE) == Some(0)
            && is_storage_reloc(&r[1], hb + STORAGE_BASE);
    }
    ok
}

pub(super) fn is_pure_reloc(r: &super::super::Relocation, at: usize) -> bool {
    reloc_is(r, at, PURE_LITERALS_SYMBOL)
}

pub(super) fn is_storage_reloc(r: &super::super::Relocation, at: usize) -> bool {
    reloc_is(r, at, LITERAL_STORAGE_SYMBOL)
}

pub(super) fn reloc_is(r: &super::super::Relocation, at: usize, symbol: &str) -> bool {
    (r.offset as usize == at) & (r.symbol == symbol) & (r.kind == RelocKind::Abs64) & (r.addend == 0)
}

fn ro_words(b: &[u8], base: usize, len: usize) -> Result<Vec<u64>, CompileError> {
    let mut ro = Vec::with_capacity(len / 8);
    let mut ok = base + len <= b.len();
    let mut k = 0;
    while k + 8 <= len && ok {
        match rd64(b, base + k) {
            Some(v) => ro.push(v),
            None => ok = false,
        }
        k += 8;
    }
    if ok {
        Ok(ro)
    } else {
        Err(verr("literal area truncated"))
    }
}

/// The packed storage image at `at` (`len` bytes, `words` words).
fn unpack(b: &[u8], at: usize, len: usize, words: usize) -> Result<Vec<Word>, CompileError> {
    let mut out = Vec::with_capacity(words);
    let mut p = at;
    let end = at + len;
    let mut bitmap = 0u64;
    let mut w = 0;
    let mut bad = false;
    while w < words && !bad {
        if w % 64 == 0 {
            match rd64(b, p) {
                Some(v) => bitmap = v,
                None => bad = true,
            }
            p += 8;
        }
        if !bad {
            if (bitmap >> (w % 64)) & 1 == 1 {
                match rd32(b, p) {
                    Some(v) => out.push(Word::Ref(Place {
                        readonly: (v & PACKED_LITERAL_READONLY) != 0,
                        offset: v & !PACKED_LITERAL_READONLY,
                    })),
                    None => bad = true,
                }
                p += 4;
            } else {
                match rd64(b, p) {
                    Some(v) => out.push(Word::Imm(v)),
                    None => bad = true,
                }
                p += 8;
            }
        }
        w += 1;
    }
    // Unused bitmap bits must be clear, and the stream must end exactly at `end`.
    if bad || p != end || (words % 64 != 0 && (bitmap >> (words % 64)) != 0) {
        return Err(verr("packed literal image differs"));
    }
    Ok(out)
}

/// The word of `place` + `k` words.
fn word_at(a: &Areas, place: Place, k: usize) -> Option<Word> {
    let w = (place.offset / 8) as usize + k;
    if place.readonly {
        if w < a.ro.len() {
            Some(Word::Imm(a.ro[w]))
        } else {
            None
        }
    } else if w < a.storage.len() {
        Some(a.storage[w])
    } else {
        None
    }
}

/// Immediate value of an immediate literal (`Small`, `Atom`, `Nil`).
fn immediate(n: &LitNode) -> Option<u64> {
    match n {
        LitNode::Small(v) => encode_small(*v),
        LitNode::Atom(x) => Some(encode_atom(*x)),
        LitNode::Nil => Some(TERM_NIL),
        _ => None,
    }
}

struct Check {
    areas: Areas,
    place: Vec<Place>,
    work: Vec<u32>,
}

/// Bind literal `c` to `p` (or check that it already lives there) and queue it. `NOWHERE` is
/// never a place: `place` uses it for "unbound", so binding to it would let a later bind move the
/// literal while a symbol or a parent already points at the first place.
fn bind(lits: &[LitNode], c: &mut Check, child: u32, p: Place) -> bool {
    let ci = child as usize;
    if ci >= lits.len() || p == NOWHERE || immediate(&lits[ci]).is_some() {
        return false;
    }
    if c.place[ci] == NOWHERE {
        c.place[ci] = p;
        c.work.push(child);
        true
    } else {
        c.place[ci] == p
    }
}

/// Slot `k` of the object at `at` holds literal `child`.
fn slot(lits: &[LitNode], c: &mut Check, at: Place, k: usize, child: u32) -> bool {
    let ci = child as usize;
    if ci >= lits.len() {
        return false;
    }
    let got = word_at(&c.areas, at, k);
    match immediate(&lits[ci]) {
        Some(v) => got == Some(Word::Imm(v)),
        None => match got {
            Some(Word::Ref(p)) => bind(lits, c, child, p),
            _ => false,
        },
    }
}

fn imm(c: &Check, at: Place, k: usize, v: u64) -> bool {
    word_at(&c.areas, at, k) == Some(Word::Imm(v))
}

/// Little-endian words of `bytes` from word `k` on.
fn bytes_words(c: &Check, at: Place, k: usize, bytes: &[u8]) -> bool {
    let nw = (bytes.len() + 7) / 8;
    let mut l = 0;
    let mut ok = true;
    while l < nw && ok {
        ok = imm(c, at, k + l, le_word(bytes, l));
        l += 1;
    }
    ok
}

/// Little-endian word `l` of `bytes` (zero-padded).
fn le_word(bytes: &[u8], l: usize) -> u64 {
    let mut w: u64 = 0;
    let mut b = 0;
    while b < 8 {
        let bi = l * 8 + b;
        if bi < bytes.len() {
            w |= (bytes[bi] as u64) << (8 * b);
        }
        b += 1;
    }
    w
}

/// A bignum literal's value is outside the fixnum range of `encode_small` (`-2^59 ..= 2^59 - 1`):
/// a fixnum is never boxed, so a boxed bignum object of a fixnum value is not that term.
fn big_not_small(negative: bool, magnitude_le: &[u8]) -> bool {
    let mut high = false;
    let mut k = 8;
    while k < magnitude_le.len() {
        high = high | (magnitude_le[k] != 0);
        k += 1;
    }
    let low = le_word(magnitude_le, 0);
    // A negative magnitude of exactly 2^59 is the fixnum -2^59.
    let least: u64 = if negative { (1 << 59) + 1 } else { 1 << 59 };
    high | (low >= least)
}

/// The object of literal `n` at its bound place.
fn object(lits: &[LitNode], c: &mut Check, n: u32) -> bool {
    let at = c.place[n as usize];
    let tag = (at.offset % 8) as u64;
    let lit = lits[n as usize].clone();
    let base = Place { readonly: at.readonly, offset: at.offset - (at.offset % 8) };
    match lit {
        LitNode::Cons { head, tail } => tag == TAG_PRIMARY_LIST && slot(lits, c, base, 0, head) && slot(lits, c, base, 1, tail),
        LitNode::FloatBits(b) => tag == TAG_PRIMARY_BOXED && imm(c, base, 0, make_header(HDR_FLOAT, 1)) && imm(c, base, 1, b),
        LitNode::BigInt { negative, magnitude_le } => {
            let st = if negative { HDR_BIGNUM_NEG } else { HDR_BIGNUM_POS };
            tag == TAG_PRIMARY_BOXED
                && big_not_small(negative, &magnitude_le)
                && imm(c, base, 0, make_header(st, ((magnitude_le.len() + 7) / 8) as u64))
                && bytes_words(c, base, 1, &magnitude_le)
        }
        LitNode::Binary { bytes, bit_size } => {
            tag == TAG_PRIMARY_BOXED
                && imm(c, base, 0, make_header(HDR_HEAP_BIN, 1 + ((bytes.len() + 7) / 8) as u64))
                && imm(c, base, 1, bit_size)
                && bytes_words(c, base, 2, &bytes)
        }
        LitNode::Tuple(es) => {
            let mut ok = tag == TAG_PRIMARY_BOXED && imm(c, base, 0, make_header(HDR_TUPLE, es.len() as u64));
            let mut k = 0;
            while k < es.len() && ok {
                ok = slot(lits, c, base, 1 + k, es[k]);
                k += 1;
            }
            ok
        }
        LitNode::Map { keys, values } => {
            let kind = encode_small((keys.len() as i64) << crate::abi_names::term_layout::MAP_KIND_SHIFT);
            let mut ok = tag == TAG_PRIMARY_BOXED
                && keys.len() == values.len()
                && imm(c, base, 0, make_header(HDR_MAP, 1 + 2 * keys.len() as u64));
            match kind {
                Some(v) => ok = ok && imm(c, base, 1, v),
                None => ok = false,
            }
            let mut k = 0;
            while k < keys.len() && ok {
                ok = slot(lits, c, base, 2 + k, keys[k]);
                k += 1;
            }
            k = 0;
            while k < values.len() && ok {
                ok = slot(lits, c, base, 2 + keys.len() + k, values[k]);
                k += 1;
            }
            ok
        }
        LitNode::ExternalFun { mod_atom, fun_atom, arity } => {
            let a = encode_small(arity as i64);
            tag == TAG_PRIMARY_BOXED
                && imm(c, base, 0, make_header(HDR_EXPORT, 3))
                && imm(c, base, 1, encode_atom(mod_atom))
                && imm(c, base, 2, encode_atom(fun_atom))
                && match a {
                    Some(v) => imm(c, base, 3, v),
                    None => false,
                }
        }
        LitNode::NativeRecord { mod_atom, name_atom, exported, field_atoms, values } => {
            let exported_atom = if exported { ATOM_TRUE } else { ATOM_FALSE };
            let mut ok = tag == TAG_PRIMARY_BOXED
                && field_atoms.len() == values.len()
                && imm(
                    c,
                    base,
                    0,
                    make_header(
                        HDR_NATIVE_RECORD,
                        NATIVE_RECORD_FIXED_WORDS + 2 * field_atoms.len() as u64,
                    ),
                )
                && imm(c, base, 1 + NATIVE_RECORD_MODULE_WORD as usize, encode_atom(mod_atom))
                && imm(c, base, 1 + NATIVE_RECORD_NAME_WORD as usize, encode_atom(name_atom))
                && imm(c, base, 1 + NATIVE_RECORD_EXPORTED_WORD as usize, encode_atom(exported_atom));
            // Word 0 is the header; the fields follow the fixed words, then the values.
            let fields_at = 1 + NATIVE_RECORD_FIXED_WORDS as usize;
            let mut k = 0;
            while k < field_atoms.len() && ok {
                ok = imm(c, base, fields_at + k, encode_atom(field_atoms[k]));
                k += 1;
            }
            k = 0;
            while k < values.len() && ok {
                ok = slot(lits, c, base, fields_at + field_atoms.len() + k, values[k]);
                k += 1;
            }
            ok
        }
        _ => false,
    }
}

fn has_prefix(b: &[u8]) -> bool {
    let p: &[u8] = b"beamc_lit_";
    let mut ok = b.len() >= p.len();
    let mut k = 0;
    while k < p.len() && ok {
        ok = b[k] == p[k];
        k += 1;
    }
    ok
}

/// The export table's header (`beamc_export_table`, its `extra` word at `+4..+8`) ends at or before
/// the literal area: `finish_checked` links the reflection table after this check by rewriting that
/// word and appending to `.rodata` (`module_reflection::link_reflection`), so the final image's
/// literal areas are the bytes checked here. The encoder lays the literal area out after the atom
/// and export tables, so no real image is refused. `check_prims` asks the same of the primitive table,
/// which the encoder writes last.
fn export_header_before(out: &CompiledProgram, pure: u32) -> bool {
    match super::export_table_offset(out) {
        Some(eo) => eo <= pure as usize && pure as usize - eo >= 8,
        None => true,
    }
}

/// The name the encoder gives literal `l` (`sym_ref_name`, the name its relocations carry) is a
/// literal symbol name that `literal_index` reads back as `l`.
fn names_literal(prog: &PhysMachProgram, l: u32) -> bool {
    let name = super::super::sym_ref_name(prog, SymRef::Literal(l));
    match literal_index(&name) {
        Some(m) => m == l,
        None => false,
    }
}

/// Parse `beamc_lit_<n>`.
pub(super) fn literal_index(name: &str) -> Option<u32> {
    let b = name.as_bytes();
    if b.len() <= 10 || b.len() > 20 {
        return None;
    }
    let mut ok = has_prefix(b);
    let mut k = 10;
    // Decimal without leading zeros.
    let lead_zero = b[10] == b'0' && b.len() > 11;
    ok = ok & !lead_zero;
    let mut v: u64 = 0;
    while k < b.len() && ok {
        let d = b[k];
        ok = d >= b'0' && d <= b'9';
        v = v * 10 + u64::from(d.wrapping_sub(b'0'));
        k += 1;
    }
    if ok && v <= u64::from(u32::MAX) {
        Some(v as u32)
    } else {
        None
    }
}

/// Every literal symbol names an object equal to its `LitNode`; every literal the code
/// materialises (and that is a pointer) has one.
pub(super) fn check(prog: &PhysMachProgram, out: &CompiledProgram) -> Result<(), CompileError> {
    let n = prog.literals.len();
    let lits = &prog.literals;
    let mut c = Check { areas: decode(out)?, place: Vec::new(), work: Vec::new() };
    c.place.resize(n, NOWHERE);
    let mut seen = Vec::new();
    seen.resize(n, false);
    let pure = match find_pure(out) {
        Some(pi) => out.symbols[pi].offset,
        None => return Err(verr("missing literal area")),
    };
    let mut ok = export_header_before(out, pure);
    let mut i = 0;
    while i < out.symbols.len() && ok {
        ok = bind_symbol(lits, out, &mut c, &mut seen, i, pure);
        i += 1;
    }
    // Literals materialised by code must have their symbol.
    let mut fi = 0;
    while fi < prog.functions.len() && ok {
        let ops = &prog.functions[fi].ops;
        let mut k = 0;
        while k < ops.len() && ok {
            if let MachOp::LeaSym { sym: SymRef::Literal(l), .. } = ops[k] {
                let li = l as usize;
                ok = li < n && (seen[li] || immediate(&prog.literals[li]).is_some());
            }
            k += 1;
        }
        fi += 1;
    }
    // The name the encoder gives each literal reads back as that literal (`sym_ref_name`).
    let mut li = 0;
    while li < n && ok {
        ok = names_literal(prog, li as u32);
        li += 1;
    }
    if ok {
        ok = records(lits, prog, out, &mut c);
    }
    // Objects, children first-come (each node is checked once at its single place).
    let mut head = 0;
    while head < c.work.len() && ok {
        let node = c.work[head];
        ok = object(lits, &mut c, node);
        head += 1;
    }
    if !ok {
        return Err(verr("literal object or symbol differs"));
    }
    // Every literal name the code's relocations carry is a symbol of the image itself (the same
    // check `objlits` makes on the written object; the certified image's own symbols then name
    // every literal the code materialises, `litSees_of_run`).
    super::objlits::refs_defined(out, &super::objlits::image_refs(out), n)?;
    // The area symbols exist once, as `objlits` requires of the written object (the certified
    // entry's snapshot of the image requires it too).
    super::objlits::area_symbols(out)?;
    check_prims(prog, out)?;
    check_data_symbols(out)
}

/// Bind the literal named by symbol `i` (if any) to its place (`pure`: area start).
fn bind_symbol(lits: &[LitNode], out: &CompiledProgram, c: &mut Check, seen: &mut [bool], i: usize, pure: u32) -> bool {
    let s = &out.symbols[i];
    let section = s.section;
    let offset = s.offset;
    let fine = s.size == 0 && !s.global;
    match literal_index(&s.name) {
        None => true,
        Some(lit) => {
            let li = lit as usize;
            let readonly = section == SymSection::Rodata;
            let base_ok = (readonly && offset >= pure) || section == SymSection::Bss;
            if base_ok && fine && li < seen.len() && !seen[li] {
                seen[li] = true;
                let rel = if readonly { offset - pure } else { offset };
                bind(lits, c, lit, Place { readonly, offset: rel })
            } else {
                false
            }
        }
    }
}

/// `beamc_record_table`: one entry per record definition, its fields, and each default (an
/// immediate, or a literal at its place).
fn records(lits: &[LitNode], prog: &PhysMachProgram, out: &CompiledProgram, c: &mut Check) -> bool {
    let (a, b) = match table_range(out, abi::SYM_RECORD_TABLE) {
        Some(r) => r,
        None => return false,
    };
    let t = &out.rodata[a..b];
    let n = prog.records.len();
    let nf = field_total(prog);
    let format = if out.literal_bss_size == 0 {
        crate::abi_names::tables::LITERAL_OFFSET_TABLE
    } else {
        crate::abi_names::tables::PACKED_LITERAL_OFFSET_TABLE
    };
    let mut ok = t.len() == 8 + 24 * n + 16 * nf && rd32(t, 0) == Some(n as u32) && rd32(t, 4) == Some(format);
    if ok {
        ok = record_rows(lits, c, t, prog);
    }
    ok
}

/// The entries of the record table `t`.
fn record_rows(lits: &[LitNode], c: &mut Check, t: &[u8], prog: &PhysMachProgram) -> bool {
    let n = prog.records.len();
    let mut ok = true;
    let mut first = 0usize;
    let mut i = 0;
    while i < n && ok {
        ok = record_head_ok(t, 8 + 24 * i, &prog.records[i], first);
        if ok {
            ok = record_fields(lits, c, t, 8 + 24 * n + 16 * first, &prog.records[i]);
        }
        first += prog.records[i].field_atoms.len();
        i += 1;
    }
    ok
}

/// The table entry at `e` describes record `d` whose fields start at row `first`.
fn record_head_ok(t: &[u8], e: usize, d: &crate::ssa::SsaRecordDef, first: usize) -> bool {
    (rd32(t, e) == Some(d.mod_atom))
        & (rd32(t, e + 4) == Some(d.name_atom))
        & (rd32(t, e + 8) == Some(u32::from(d.exported)))
        & (rd32(t, e + 12) == Some(d.field_atoms.len() as u32))
        & (rd32(t, e + 16) == Some(first as u32))
        & (rd32(t, e + 20) == Some(0))
        & (d.field_defaults.len() == d.field_atoms.len())
}

/// The fields of record `d` from byte `base` of the table.
fn record_fields(lits: &[LitNode], c: &mut Check, t: &[u8], base: usize, d: &crate::ssa::SsaRecordDef) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < d.field_atoms.len() && ok {
        let f = base + 16 * k;
        ok = rd32(t, f) == Some(d.field_atoms[k]);
        if ok {
            ok = record_default(lits, c, t, f, d.field_defaults[k]);
        }
        k += 1;
    }
    ok
}

fn field_total(prog: &PhysMachProgram) -> usize {
    let mut nf = 0usize;
    let mut i = 0;
    while i < prog.records.len() {
        nf += prog.records[i].field_atoms.len();
        i += 1;
    }
    nf
}

fn record_default(lits: &[LitNode], c: &mut Check, t: &[u8], f: usize, def: Option<u32>) -> bool {
    let kind = rd32(t, f + 4);
    let v = rd64(t, f + 8);
    match def {
        None => kind == Some(0) && v == Some(crate::abi::TERM_THE_NON_VALUE),
        Some(node) => {
            let ni = node as usize;
            if ni >= lits.len() {
                return false;
            }
            match immediate(&lits[ni]) {
                Some(imm) => kind == Some(crate::abi_names::tables::RECORD_DEFAULT_IMMEDIATE) && v == Some(imm),
                None => match (kind, v) {
                    (Some(k), Some(off)) => {
                        let readonly = k == crate::abi_names::tables::RECORD_DEFAULT_RODATA;
                        let known = if readonly || k == crate::abi_names::tables::RECORD_DEFAULT_RELRO { true } else { false };
                        known && off <= u64::from(u32::MAX) && bind(lits, c, node, Place { readonly, offset: off as u32 })
                    }
                    _ => false,
                },
            }
        }
    }
}

pub(super) fn table_range(out: &CompiledProgram, name: &str) -> Option<(usize, usize)> {
    match find(out, name) {
        Some(i) => {
            let s = &out.symbols[i];
            let a = s.offset as usize;
            let b = a + s.size as usize;
            if s.section == SymSection::Rodata && b <= out.rodata.len() {
                Some((a, b))
            } else {
                None
            }
        }
        None => None,
    }
}

/// `beamc_prim_table`: exactly the distinct `(opcode, payload)` descriptors of the program in
/// order of first use (function order, then local order), and the blob is exactly the distinct
/// payloads ordered by `(length, bytes)`, each row pointing at its payload's place there. So every
/// byte of the table is determined by the program (an offset to another copy of the same bytes,
/// or of an empty payload, is rejected too). The table starts after the export table's header, so the
/// final image's primitive table is the one checked here (`export_header_before`).
pub(super) fn check_prims(prog: &PhysMachProgram, out: &CompiledProgram) -> Result<(), CompileError> {
    // Every descriptor of the program, serialized.
    let mut ops: Vec<u32> = Vec::new();
    let mut payloads: Vec<Vec<u8>> = Vec::new();
    let mut fi = 0;
    while fi < prog.functions.len() {
        push_prims(&prog.functions[fi], &mut ops, &mut payloads);
        fi += 1;
    }
    let (a, b) = match table_range(out, abi::SYM_PRIM_TABLE) {
        Some(r) => r,
        None => return Err(verr("missing primitive table")),
    };
    let t = &out.rodata[a..b];
    let rows = match rd32(t, 0) {
        Some(v) => v as usize,
        None => return Err(verr("primitive table truncated")),
    };
    let blob = 8 + 16 * rows;
    let mut ok = rd32(t, 4) == Some(0) && blob <= t.len();
    ok = ok && export_header_before(out, a as u32);
    // Expected rows: first occurrences of each distinct descriptor (sorted grouping).
    let order = sort_desc(&ops, &payloads, false);
    let first = group_firsts(&ops, &payloads, &order);
    let want = indices_of(&first);
    // Expected blob: distinct payloads by (length, bytes), each at the running offset.
    let porder = sort_desc(&ops, &payloads, true);
    let (offs, total) = payload_offsets(&payloads, &porder);
    ok = ok && want.len() == rows && blob + total == t.len();
    if ok {
        ok = prim_rows_ok(t, blob, &want, &ops, &payloads, &offs);
    }
    if ok {
        Ok(())
    } else {
        Err(verr("primitive table differs"))
    }
}

/// Row `r` of the primitive table `t` holds descriptor `want[r]`.
fn prim_rows_ok(t: &[u8], blob: usize, want: &[usize], ops: &[u32], payloads: &[Vec<u8>], offs: &[usize]) -> bool {
    let mut ok = true;
    let mut r = 0;
    while r < want.len() && ok {
        ok = prim_row_ok(t, blob, 8 + 16 * r, ops[want[r]], &payloads[want[r]], offs[want[r]]);
        r += 1;
    }
    ok
}

fn prim_row_ok(t: &[u8], blob: usize, e: usize, op: u32, payload: &[u8], off: usize) -> bool {
    let head = (rd32(t, e) == Some(op)) & (rd32(t, e + 12) == Some(0));
    match (rd32(t, e + 4), rd32(t, e + 8)) {
        (Some(o), Some(l)) => {
            let p = blob + o as usize;
            let fits = (o as usize == off) & (l as usize == payload.len()) & (p + payload.len() <= t.len());
            if head & fits {
                same(&t[p..p + payload.len()], payload)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// The indices of the set flags.
fn indices_of(flags: &[bool]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < flags.len() {
        if flags[i] {
            out.push(i);
        }
        i += 1;
    }
    out
}

/// `first[i]`: descriptor `i` opens its group in `order`.
fn group_firsts(ops: &[u32], payloads: &[Vec<u8>], order: &[usize]) -> Vec<bool> {
    let mut first = Vec::new();
    first.resize(ops.len(), false);
    let mut g = 0;
    while g < order.len() {
        let here = order[g];
        let new_group = if g == 0 { true } else { desc_cmp(ops, payloads, order[g - 1], here) != 0 };
        if new_group {
            first[here] = true;
        }
        g += 1;
    }
    first
}

fn push_prims(f: &crate::mach::PhysMachFunction, ops: &mut Vec<u32>, payloads: &mut Vec<Vec<u8>>) {
    let mut k = 0;
    while k < f.prims.len() {
        let mut b = Vec::new();
        ops.push(super::super::serialize_prim(&f.prims[k], &mut b));
        payloads.push(b);
        k += 1;
    }
}

/// `offs[i]`: the offset of payload `i` in the blob of the distinct payloads taken in `porder`
/// (descriptors sorted by payload), and the blob's length.
fn payload_offsets(payloads: &[Vec<u8>], porder: &[usize]) -> (Vec<usize>, usize) {
    let opens = payload_firsts(payloads, porder);
    let mut offs = Vec::new();
    offs.resize(payloads.len(), 0);
    let mut total = 0;
    let mut g = 0;
    while g < porder.len() {
        let here = porder[g];
        // `opens[0]` holds, so a payload that repeats has a predecessor in `porder`.
        if opens[g] {
            offs[here] = total;
            total += payloads[here].len();
        } else {
            offs[here] = offs[porder[g - 1]];
        }
        g += 1;
    }
    (offs, total)
}

/// `opens[g]`: the payload at position `g` of `porder` differs from the one before it.
fn payload_firsts(payloads: &[Vec<u8>], porder: &[usize]) -> Vec<bool> {
    let mut opens = Vec::new();
    opens.resize(porder.len(), false);
    let mut g = 0;
    while g < porder.len() {
        let new_payload = if g == 0 { true } else { bytes_cmp(&payloads[porder[g - 1]], &payloads[porder[g]]) != 0 };
        if new_payload {
            opens[g] = true;
        }
        g += 1;
    }
    opens
}

/// Order of descriptors `(opcode, payload)` (or, `by_payload`, of their payloads by `(length,
/// bytes)`), then original index (stable merge sort).
fn sort_desc(ops: &[u32], payloads: &[Vec<u8>], by_payload: bool) -> Vec<usize> {
    let n = ops.len();
    let mut a: Vec<usize> = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        a.push(i);
        i += 1;
    }
    let mut b: Vec<usize> = Vec::new();
    b.resize(n, 0);
    let mut width = 1;
    while width < n {
        let mut lo = 0;
        while lo < n {
            desc_merge(ops, payloads, &a, &mut b, lo, width, n, by_payload);
            lo += 2 * width;
        }
        let t = a;
        a = b;
        b = t;
        width *= 2;
    }
    a
}

#[allow(clippy::too_many_arguments)]
fn desc_merge(
    ops: &[u32],
    payloads: &[Vec<u8>],
    a: &[usize],
    b: &mut [usize],
    lo: usize,
    width: usize,
    n: usize,
    by_payload: bool,
) {
    let mid = if lo + width < n { lo + width } else { n };
    let hi = if lo + 2 * width < n { lo + 2 * width } else { n };
    let mut x = lo;
    let mut y = mid;
    let mut o = lo;
    while o < hi {
        // Literal `true` / `false` arms: Aeneas would otherwise bind a `Prop` here.
        let take_x = if x < mid && y < hi {
            let c = if by_payload {
                bytes_cmp(&payloads[a[x]], &payloads[a[y]])
            } else {
                desc_cmp(ops, payloads, a[x], a[y])
            };
            if c <= 0 { true } else { false }
        } else if x < mid {
            true
        } else {
            false
        };
        if take_x {
            b[o] = a[x];
            x += 1;
        } else {
            b[o] = a[y];
            y += 1;
        }
        o += 1;
    }
}

/// `-1`, `0` or `1` comparing descriptors `i` and `j` by opcode, then payload.
fn desc_cmp(ops: &[u32], payloads: &[Vec<u8>], i: usize, j: usize) -> i32 {
    if ops[i] != ops[j] {
        return if ops[i] < ops[j] { -1 } else { 1 };
    }
    let p = &payloads[i];
    let q = &payloads[j];
    let mut r = 0i32;
    let mut k = 0;
    while k < p.len() && k < q.len() && r == 0 {
        if p[k] != q[k] {
            r = if p[k] < q[k] { -1 } else { 1 };
        }
        k += 1;
    }
    if r == 0 && p.len() != q.len() {
        r = if p.len() < q.len() { -1 } else { 1 };
    }
    r
}

/// `-1`, `0` or `1` comparing byte strings by length, then bytes (the encoder's blob order).
fn bytes_cmp(p: &[u8], q: &[u8]) -> i32 {
    if p.len() != q.len() {
        return if p.len() < q.len() { -1 } else { 1 };
    }
    let mut r = 0i32;
    let mut k = 0;
    while k < p.len() && r == 0 {
        if p[k] != q[k] {
            r = if p[k] < q[k] { -1 } else { 1 };
        }
        k += 1;
    }
    r
}

fn same(a: &[u8], b: &[u8]) -> bool {
    let mut ok = a.len() == b.len();
    let mut i = 0;
    while i < a.len() && ok {
        ok = a[i] == b[i];
        i += 1;
    }
    ok
}

/// Every symbol outside `.text` is a known table, a literal area or a literal.
pub(super) fn check_data_symbols(out: &CompiledProgram) -> Result<(), CompileError> {
    let mut ok = true;
    let mut i = 0;
    while i < out.symbols.len() && ok {
        ok = symbol_known(out, i);
        i += 1;
    }
    if ok {
        Ok(())
    } else {
        Err(verr("unknown data symbol"))
    }
}

fn is_table(name: &str) -> bool {
    name == abi::SYM_ATOM_TABLE
        || name == abi::SYM_EXPORT_TABLE
        || name == abi::SYM_RECORD_TABLE
        || name == abi::SYM_STACKMAP_TABLE
        || name == abi::SYM_PCLN_TABLE
        || name == abi::SYM_ON_LOAD_TABLE
        || name == abi::SYM_PRIM_TABLE
        || name == PURE_LITERALS_SYMBOL
}

fn symbol_known(out: &CompiledProgram, i: usize) -> bool {
    let s = &out.symbols[i];
    let lit = literal_index(&s.name).is_some();
    match s.section {
        SymSection::Text => true,
        SymSection::Rodata => lit || is_table(&s.name),
        SymSection::Relro => s.name == abi::SYM_LITERALS,
        SymSection::Bss => lit || (s.name == LITERAL_STORAGE_SYMBOL && s.offset == 0 && s.size == out.literal_bss_size),
    }
}

#[cfg(test)]
mod tests {
    use crate::abi_names::tables::{LiteralAreaHeader, PackedLiteralAreaHeader};
    use core::mem::offset_of;

    /// Bignum literals in the fixnum range are refused; the range ends are exact.
    #[test]
    fn big_not_small_range() {
        use super::big_not_small;
        let le = |v: u64| v.to_le_bytes().to_vec();
        assert!(!big_not_small(false, &le((1 << 59) - 1)));
        assert!(big_not_small(false, &le(1 << 59)));
        assert!(!big_not_small(true, &le(1 << 59)));
        assert!(big_not_small(true, &le((1 << 59) + 1)));
        assert!(!big_not_small(true, &[]));
        assert!(!big_not_small(false, &[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]));
        assert!(big_not_small(false, &[0, 0, 0, 0, 0, 0, 0, 0, 1]));
        assert!(big_not_small(true, &[0, 0, 0, 0, 0, 0, 0, 0, 1]));
    }

    /// The header words `relro_relocs_ok` expects relocated are where the encoder writes them.
    #[test]
    fn relocated_header_words() {
        assert_eq!(offset_of!(LiteralAreaHeader, ro_base), 0);
        assert_eq!(offset_of!(PackedLiteralAreaHeader, ro_base), 0);
        assert_eq!(offset_of!(PackedLiteralAreaHeader, storage_base), super::STORAGE_BASE);
    }

    /// A primitive table that does not start after the export table's header is refused:
    /// `link_reflection` rewrites that header's second word after the check.
    #[test]
    fn prim_table_after_export_header() {
        use super::*;
        use crate::encode::{DefinedSymbol, SymSection};
        let prog = PhysMachProgram {
            atom_table: Vec::new(),
            functions: Vec::new(),
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        fn sym(name: &str, offset: u32) -> DefinedSymbol {
            let section = SymSection::Rodata;
            DefinedSymbol { name: name.into(), section, offset, size: 8, global: true, is_func: false }
        }
        // No descriptor: the table is its zero header.
        fn out(export: u32, prim: u32) -> CompiledProgram {
            CompiledProgram {
                target: crate::Target::LinuxX86_64,
                atom_table: Vec::new(),
                text: Vec::new(),
                relocs: Vec::new(),
                funcs: Vec::new(),
                rodata: alloc::vec![0; 24],
                relro: Vec::new(),
                literal_bss_size: 0,
                relro_relocs: Vec::new(),
                symbols: alloc::vec![sym(abi::SYM_EXPORT_TABLE, export), sym(abi::SYM_PRIM_TABLE, prim)],
                stack_maps: Vec::new(),
                pcln: Vec::new(),
                reflection_atoms: Vec::new(),
                reds_sites: Vec::new(),
                step_addrs: Vec::new(),
                safepoint_rets: Vec::new(),
            }
        }
        assert!(check_prims(&prog, &out(0, 8)).is_ok());
        assert!(check_prims(&prog, &out(8, 8)).is_err());
        assert!(check_prims(&prog, &out(4, 8)).is_err());
        assert!(check_prims(&prog, &out(16, 8)).is_err());
    }
}
