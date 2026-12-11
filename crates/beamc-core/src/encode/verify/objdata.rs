//! V1.7d-b: the data of the written object is the validated program's data. Read back from the
//! object bytes alone (with `objcode::read_section`):
//!
//! * every table the program defines in `.rodata` (the atom, export, on-load, record and
//!   primitive tables and the read-only literal leaves), found by its symbol, holds the
//!   validated bytes. The stack-map and line tables are repacked by the writer and checked
//!   decoded (`objtab`). Two header words may differ, as the writer rewrites them: the record
//!   table's format word names a compressed literal stream (`PACKED_LITERAL_DEFLATE_TABLE` /
//!   `PACKED_LITERAL_COLUMN_DEFLATE_TABLE`), and the export table's module-reflection
//!   displacement (same flags) follows the shrunk stream;
//! * the packed literal stream (after the leaves, read by the runtime at
//!   `ro_base + ro_len`) decodes, in the format the record table names, to the validated stream:
//!   stored, zlib, or zlib of the column layout (`uncolumn`);
//! * `.data.rel.ro` / `__data` is the validated relro (Mach-O: with the implicit `Abs64` addends),
//!   except the literal header's `encoded_len`, which is the stored stream's length; its
//!   relocations are the validated ones, one for one.
//!
//! The two rewritable header words are checked to their computed values: the record table's
//! format word by decoding the stored stream in the format it names (`check_literals`), the
//! export table's reflection displacement by finding the validated module reflection data, byte
//! for byte, where it points (`check_reflection`). Fail-closed; written in the Aeneas subset.

use alloc::vec::Vec;

use super::inflate::inflate_zlib;
use super::objcode::{bytes_eq, first_diff, read_section, reloc_rows, sym_index, sym_unique, with_addends, CodeMismatch, ObjCode};
use super::objfile::rd32;
use crate::abi_names::tables::{
    CODE_EXPORT_FLAGS, CODE_EXPORT_REFLECTION, PACKED_ATOMS, PACKED_ATOMS_DEFLATED_DIR,
    PACKED_LITERAL_COLUMN_DEFLATE_TABLE, PACKED_LITERAL_COLUMN_WORDS, PACKED_LITERAL_DEFLATE_TABLE,
    PACKED_LITERAL_OFFSET_TABLE, PACKED_PRIM_TABLE, REFLECTION_RAW_BLOCK,
};
use crate::encode::{CompiledProgram, SymSection};

/// Why the object's data is not the validated program's: the first mismatch found.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DataMismatch {
    /// The data sections, their relocations or their symbols do not parse.
    Malformed,
    /// The validated data symbol `out.symbols[n]` is not defined exactly once in the object.
    Missing(usize),
    /// The table at the validated symbol `out.symbols[n]` differs at this byte of it.
    Table(usize, usize),
    /// A header word the writer may rewrite holds a value it does not write (symbol `n`).
    Header(usize),
    /// The startup glue's packed form of the validated table `out.symbols[n]` does not decode to it.
    Packed(usize),
    /// The literal stream does not decode in the format the record table names.
    LiteralStream,
    /// The decoded literal stream differs from the validated one at this byte.
    Literal(usize),
    /// The relro section differs at this byte (its length: `usize::MAX`).
    Relro(usize),
    /// The relro relocations: a different count (`None`) or the first differing row.
    RelroReloc(Option<usize>),
}

const LIT_RO_LEN: usize = 16;
const LIT_STORAGE_LEN: usize = 20;
const LIT_ENCODED_LEN: usize = 24;

/// `at <= k < at + n`.
fn in_range(k: usize, at: usize, n: usize) -> bool {
    if k >= at && k - at < n {
        true
    } else {
        false
    }
}

/// `o == Some(i)`.
fn is(o: Option<usize>, i: usize) -> bool {
    match o {
        Some(j) => j == i,
        None => false,
    }
}

/// `out.symbols[i]` is named `name` and in `section`.
fn symbol_is(out: &CompiledProgram, i: usize, name: &[u8], section: SymSection) -> bool {
    let d = &out.symbols[i];
    if d.section == section {
        bytes_eq(d.name.as_bytes(), name)
    } else {
        false
    }
}

/// The validated symbol named `name` in `section`, as an index into `out.symbols`.
fn validated(out: &CompiledProgram, name: &[u8], section: SymSection) -> Option<usize> {
    let mut found = out.symbols.len();
    let mut i = 0;
    while i < out.symbols.len() {
        if symbol_is(out, i, name, section) {
            found = i;
        }
        i += 1;
    }
    if found < out.symbols.len() {
        Some(found)
    } else {
        None
    }
}

/// The object offset of the validated symbol `out.symbols[i]` in `sec`.
fn placed(out: &CompiledProgram, sec: &ObjCode, order: &[u32], sorted: &[u64], i: usize) -> Result<usize, DataMismatch> {
    let name = super::objcode::obj_name(out.target, out.symbols[i].name.as_bytes());
    match sym_unique(sec, order, sorted, &name) {
        Some(v) => Ok(v),
        None => Err(DataMismatch::Missing(i)),
    }
}

/// Is `name` one of the tables the writer repacks (checked decoded by `objtab`)?
fn repacked(name: &[u8]) -> bool {
    if bytes_eq(name, crate::abi::SYM_STACKMAP_TABLE.as_bytes()) {
        true
    } else {
        bytes_eq(name, crate::abi::SYM_PCLN_TABLE.as_bytes())
    }
}

/// `want` and `got` have the same length and `want[from..]` equals `got[from..]`, as `Table(i, k)`.
fn same_from(want: &[u8], got: &[u8], from: usize, i: usize) -> Result<(), DataMismatch> {
    if want.len() != got.len() {
        return Err(DataMismatch::Table(i, want.len()));
    }
    if want.len() <= from {
        return Ok(());
    }
    match first_diff(&want[from..want.len()], &got[from..got.len()]) {
        Some(k) => Err(DataMismatch::Table(i, from + k)),
        None => Ok(()),
    }
}

/// The validated symbols of the tables `check_rodata` treats specially.
struct Special {
    record: Option<usize>,
    export: Option<usize>,
    atoms: Option<usize>,
    prims: Option<usize>,
}

/// One `check_rodata` step: the table at `out.symbols[i]` (if a checked rodata table), and the
/// literal format so far.
#[allow(clippy::too_many_arguments)]
fn rodata_step(
    out: &CompiledProgram,
    ro: &ObjCode,
    order: &[u32],
    sorted: &[u64],
    sp: &Special,
    i: usize,
    appended: bool,
    format: u32,
) -> Result<u32, DataMismatch> {
    let checked = if out.symbols[i].section == SymSection::Rodata {
        !repacked(out.symbols[i].name.as_bytes())
    } else {
        false
    };
    if !checked {
        return Ok(format);
    }
    match check_table(out, ro, order, sorted, sp, i, appended) {
        Ok(Some(f)) => Ok(f),
        Ok(None) => Ok(format),
        Err(e) => Err(e),
    }
}

/// The checked rodata tables; returns the literal format the object's record table names.
fn check_rodata(out: &CompiledProgram, ro: &ObjCode, appended: bool) -> Result<u32, DataMismatch> {
    let (order, sorted) = sym_index(ro);
    let sp = Special {
        record: validated(out, crate::abi::SYM_RECORD_TABLE.as_bytes(), SymSection::Rodata),
        export: validated(out, crate::abi::SYM_EXPORT_TABLE.as_bytes(), SymSection::Rodata),
        atoms: validated(out, crate::abi::SYM_ATOM_TABLE.as_bytes(), SymSection::Rodata),
        prims: validated(out, crate::abi::SYM_PRIM_TABLE.as_bytes(), SymSection::Rodata),
    };
    check_tables(out, ro, &order, &sorted, &sp, appended)
}

/// The `check_rodata` loop over the validated symbols. A separate function so the loop borrows
/// only its inputs (Aeneas cannot join loop states that hold loans of the caller's locals).
fn check_tables(
    out: &CompiledProgram,
    ro: &ObjCode,
    order: &[u32],
    sorted: &[u64],
    sp: &Special,
    appended: bool,
) -> Result<u32, DataMismatch> {
    let mut format = PACKED_LITERAL_OFFSET_TABLE;
    let mut err: Option<DataMismatch> = None;
    let mut i = 0;
    while i < out.symbols.len() && err.is_none() {
        match rodata_step(out, ro, order, sorted, sp, i, appended, format) {
            Ok(f) => format = f,
            Err(e) => err = Some(e),
        }
        i += 1;
    }
    match err {
        Some(e) => Err(e),
        None => Ok(format),
    }
}

/// The table at the validated rodata symbol `out.symbols[i]` (`Some(format)`: the record table
/// names a compressed literal stream).
fn check_table(
    out: &CompiledProgram,
    ro: &ObjCode,
    order: &[u32],
    sorted: &[u64],
    sp: &Special,
    i: usize,
    appended: bool,
) -> Result<Option<u32>, DataMismatch> {
    let d = &out.symbols[i];
    let at = placed(out, ro, order, sorted, i)?;
    let (start, size) = (d.offset as usize, d.size as usize);
    if start + size > out.rodata.len() || at > ro.text.len() {
        return Err(DataMismatch::Table(i, size));
    }
    let want = &out.rodata[start..start + size];
    let rest = &ro.text[at..ro.text.len()];
    // The startup glue's packing (executables only): the packed table decodes to the validated
    // one.
    let packable = if appended { if is(sp.atoms, i) { true } else { is(sp.prims, i) } } else { false };
    if packable {
        let extra = match rd32(rest, 4) {
            Some(e) => e as u32,
            None => return Err(DataMismatch::Table(i, 4)),
        };
        if is(sp.atoms, i) && (extra == PACKED_ATOMS || extra == PACKED_ATOMS_DEFLATED_DIR) {
            return if same_atoms(want, rest) { Ok(None) } else { Err(DataMismatch::Packed(i)) };
        }
        if is(sp.prims, i) && extra == PACKED_PRIM_TABLE {
            return if same_prims(want, rest) { Ok(None) } else { Err(DataMismatch::Packed(i)) };
        }
    }
    if size > rest.len() {
        return Err(DataMismatch::Table(i, rest.len()));
    }
    let got = &rest[0..size];
    let is_record = is(sp.record, i);
    let rewritable = if is_record { true } else { is(sp.export, i) };
    if !rewritable || size < 8 {
        same_from(want, got, 0, i)?;
        return Ok(None);
    }
    // Count word, rewritable header word, rest.
    if let Some(k) = first_diff(&want[0..4], &got[0..4]) {
        return Err(DataMismatch::Table(i, k));
    }
    let (w, g) = match (rd32(want, 4), rd32(got, 4)) {
        (Some(w), Some(g)) => (w as u32, g as u32),
        _ => return Err(DataMismatch::Table(i, 4)),
    };
    let mut format = None;
    if is_record {
        // The format word: kept, or the offset table's turned into a compressed format, which
        // `check_literals` then decodes the stored stream in.
        if w != g {
            if w == PACKED_LITERAL_OFFSET_TABLE && (g == PACKED_LITERAL_DEFLATE_TABLE || g == PACKED_LITERAL_COLUMN_DEFLATE_TABLE) {
                format = Some(g);
            } else {
                return Err(DataMismatch::Header(i));
            }
        }
    } else if w & CODE_EXPORT_REFLECTION != 0 {
        check_reflection(out, ro, start, at, w, g, i)?;
    } else if w != g {
        return Err(DataMismatch::Header(i));
    }
    same_from(want, got, 8, i)?;
    Ok(format)
}

/// The export header word `g` the object stores for the validated `w`, which links the module
/// reflection table: the same flags, and a displacement that, from the object's export table at
/// `at`, reaches the validated reflection data. That data (the validated rodata from the
/// validated target `start + disp(w)` to its end: `module_reflection::attach` appends it last)
/// is in the object, unchanged, at `at + disp(g)`; the writer shrinks the displacement by what
/// it saved before it (`obj_literals`, `obj_startup`), and only so.
fn check_reflection(out: &CompiledProgram, ro: &ObjCode, start: usize, at: usize, w: u32, g: u32, i: usize) -> Result<(), DataMismatch> {
    if w & CODE_EXPORT_FLAGS != g & CODE_EXPORT_FLAGS {
        return Err(DataMismatch::Header(i));
    }
    let target = start + (w & !CODE_EXPORT_FLAGS) as usize;
    let placed_at = at + (g & !CODE_EXPORT_FLAGS) as usize;
    if target > out.rodata.len() {
        return Err(DataMismatch::Header(i));
    }
    let tail = &out.rodata[target..out.rodata.len()];
    if placed_at > ro.text.len() || tail.len() > ro.text.len() - placed_at {
        return Err(DataMismatch::Header(i));
    }
    if bytes_eq(tail, &ro.text[placed_at..placed_at + tail.len()]) {
        Ok(())
    } else {
        Err(DataMismatch::Header(i))
    }
}

/// The column layout (`PACKED_LITERAL_COLUMN_DEFLATE_TABLE`) of `words` packed words back in
/// the packed layout: per block of `PACKED_LITERAL_COLUMN_WORDS` words, the bitmaps of its groups
/// of 64, the immediate byte lanes 1–7, the pointer byte lanes 1–3, the low bytes in word order.
pub fn uncolumn(cols: &[u8], words: usize) -> Option<Vec<u8>> {
    let mut out: Vec<u8> = Vec::new();
    let mut at = 0;
    let mut remaining = words;
    let mut ok = true;
    while remaining != 0 && ok {
        let block = if remaining < PACKED_LITERAL_COLUMN_WORDS { remaining } else { PACKED_LITERAL_COLUMN_WORDS };
        let groups = (block + 63) / 64;
        // Bitmaps, and the immediate / pointer counts they give.
        let maps = at;
        let mut ptr = 0;
        let mut g = 0;
        while g < groups && ok {
            match (rd32(cols, maps + g * 8), rd32(cols, maps + g * 8 + 4)) {
                (Some(lo), Some(hi)) => {
                    let bitmap = (hi as u64) << 32 | lo as u64;
                    let n = if block - g * 64 < 64 { block - g * 64 } else { 64 };
                    let mut b = 0;
                    while b < 64 {
                        if (bitmap >> b) & 1 == 1 {
                            if b < n {
                                ptr += 1;
                            } else {
                                ok = false;
                            }
                        }
                        b += 1;
                    }
                }
                _ => ok = false,
            }
            g += 1;
        }
        let imm = block - ptr;
        let imm_lanes = maps + groups * 8;
        let ptr_lanes = imm_lanes + 7 * imm;
        let lows = ptr_lanes + 3 * ptr;
        let end = lows + block;
        if end > cols.len() {
            ok = false;
        }
        // Rebuild: per group its bitmap, then each word (8 bytes immediate, 4 bytes pointer).
        let mut wi = 0;
        let mut ii = 0;
        let mut pi = 0;
        g = 0;
        while g < groups && ok {
            let mut b = 0;
            while b < 8 {
                out.push(cols[maps + g * 8 + b]);
                b += 1;
            }
            let mut bitmap: u64 = 0;
            b = 0;
            while b < 8 {
                bitmap |= (cols[maps + g * 8 + b] as u64) << (8 * b);
                b += 1;
            }
            let n = if block - g * 64 < 64 { block - g * 64 } else { 64 };
            let mut j = 0;
            while j < n {
                out.push(cols[lows + wi]);
                if (bitmap >> j) & 1 == 1 {
                    let mut lane = 1;
                    while lane < 4 {
                        out.push(cols[ptr_lanes + (lane - 1) * ptr + pi]);
                        lane += 1;
                    }
                    pi += 1;
                } else {
                    let mut lane = 1;
                    while lane < 8 {
                        out.push(cols[imm_lanes + (lane - 1) * imm + ii]);
                        lane += 1;
                    }
                    ii += 1;
                }
                wi += 1;
                j += 1;
            }
            g += 1;
        }
        at = end;
        remaining -= block;
    }
    if ok && at == cols.len() {
        Some(out)
    } else {
        None
    }
}

/// The literal stream the object stores decodes, in `format`, to the validated stream.
fn check_literals(
    out: &CompiledProgram,
    ro: &ObjCode,
    relro: &ObjCode,
    format: u32,
) -> Result<(), DataMismatch> {
    if out.literal_bss_size == 0 {
        return if format == PACKED_LITERAL_OFFSET_TABLE { Ok(()) } else { Err(DataMismatch::LiteralStream) };
    }
    let header = match validated(out, crate::abi::SYM_LITERALS.as_bytes(), SymSection::Relro) {
        Some(h) => h,
        None => return Err(DataMismatch::LiteralStream),
    };
    let leaves = match validated(out, crate::encode::literals::PURE_LITERALS.as_bytes(), SymSection::Rodata) {
        Some(l) => l,
        None => return Err(DataMismatch::LiteralStream),
    };
    let h = out.symbols[header].offset as usize;
    let (ro_len, storage_len, encoded_len) =
        match (rd32(&out.relro, h + LIT_RO_LEN), rd32(&out.relro, h + LIT_STORAGE_LEN), rd32(&out.relro, h + LIT_ENCODED_LEN)) {
            (Some(a), Some(b), Some(c)) => (a, b, c),
            _ => return Err(DataMismatch::LiteralStream),
        };
    let start = out.symbols[leaves].offset as usize + ro_len;
    if start + encoded_len > out.rodata.len() {
        return Err(DataMismatch::LiteralStream);
    }
    let want = &out.rodata[start..start + encoded_len];
    // The object's stream: after its leaves, of the length its header stores.
    let (r_order, r_sorted) = sym_index(relro);
    let (o_order, o_sorted) = sym_index(ro);
    let oh = placed(out, relro, &r_order, &r_sorted, header)?;
    let ol = placed(out, ro, &o_order, &o_sorted, leaves)?;
    let stored = match rd32(&relro.text, oh + LIT_ENCODED_LEN) {
        Some(n) => n,
        None => return Err(DataMismatch::LiteralStream),
    };
    let ostart = ol + ro_len;
    if ostart + stored > ro.text.len() {
        return Err(DataMismatch::LiteralStream);
    }
    let got = &ro.text[ostart..ostart + stored];
    let decoded = if format == PACKED_LITERAL_OFFSET_TABLE {
        Some(got.to_vec())
    } else if format == PACKED_LITERAL_DEFLATE_TABLE {
        inflate_zlib(got, encoded_len)
    } else if storage_len % 8 != 0 {
        None
    } else {
        // The column layout has the packed layout's length.
        match inflate_zlib(got, encoded_len) {
            Some(cols) => uncolumn(&cols, storage_len / 8),
            None => None,
        }
    };
    match decoded {
        Some(d) => match first_diff(want, &d) {
            Some(k) => Err(DataMismatch::Literal(k)),
            None => Ok(()),
        },
        None => Err(DataMismatch::LiteralStream),
    }
}

/// The first byte where `got` differs from `want` outside the literal header's `encoded_len`
/// (at `skip`) and the descriptor magic (at `magic`); `want.len()`: none. `got` is at least as long.
fn first_relro_diff(want: &[u8], got: &[u8], skip: usize, magic: usize) -> usize {
    let mut bad = want.len();
    let mut k = 0;
    while k < want.len() && bad == want.len() {
        let skipped = if in_range(k, skip, 4) { true } else { in_range(k, magic, 8) };
        if !skipped && want[k] != got[k] {
            bad = k;
        }
        k += 1;
    }
    bad
}

/// The relro section is the validated relro (implicit addends on Mach-O), but for the literal
/// header's `encoded_len`; its relocations are the validated ones (`appended`: a prefix of both).
fn check_relro(out: &CompiledProgram, relro: &ObjCode, appended: bool) -> Result<(), DataMismatch> {
    let want = match with_addends(out.target, &out.relro, &out.relro_relocs) {
        Ok(w) => w,
        Err(_) => return Err(DataMismatch::Relro(usize::MAX)),
    };
    if appended {
        if relro.text.len() < want.len() {
            return Err(DataMismatch::Relro(usize::MAX));
        }
    } else if relro.text.len() != want.len() {
        return Err(DataMismatch::Relro(usize::MAX));
    }
    let skip = match validated(out, crate::abi::SYM_LITERALS.as_bytes(), SymSection::Relro) {
        Some(h) => {
            if out.literal_bss_size != 0 {
                out.symbols[h].offset as usize + LIT_ENCODED_LEN
            } else {
                usize::MAX
            }
        }
        None => usize::MAX,
    };
    // The descriptor magic (glued programs) is versioned by the writer; `objtab` checks it.
    let magic = match validated(out, crate::abi_names::PROGRAM_DESC_SYMBOL.as_bytes(), SymSection::Relro) {
        Some(d) => out.symbols[d].offset as usize,
        None => usize::MAX,
    };
    let bad = first_relro_diff(&want, &relro.text, skip, magic);
    if bad != want.len() {
        return Err(DataMismatch::Relro(bad));
    }
    match reloc_rows(out.target, &out.relro_relocs, &relro.relocs, appended) {
        Ok(()) => Ok(()),
        Err(CodeMismatch::Reloc(i)) => Err(DataMismatch::RelroReloc(Some(i))),
        Err(_) => Err(DataMismatch::RelroReloc(None)),
    }
}

/// `verify_object_data`: the written object's `.rodata` tables, literal stream, relro data and
/// relro relocations are the validated program's (module doc).
pub fn verify_object_data(out: &CompiledProgram, obj: &[u8]) -> Result<(), DataMismatch> {
    check_data(out, obj, false)
}

/// `verify_object_data` for an object the driver's startup glue appended to and packed:
/// `validated` is the program before the glue. Its relro is a prefix of the object's (the glue
/// appends the descriptor and bundle tables) and so are its relro relocations; the atom and
/// primitive tables may be in the glue's packed forms, which must decode to the validated
/// tables. Every other table is checked as in `verify_object_data`.
pub fn verify_object_data_appended(validated: &CompiledProgram, obj: &[u8]) -> Result<(), DataMismatch> {
    check_data(validated, obj, true)
}

pub(super) fn check_data(out: &CompiledProgram, obj: &[u8], appended: bool) -> Result<(), DataMismatch> {
    let ro = match read_section(obj, crate::abi::SYM_ATOM_TABLE.as_bytes()) {
        Some(s) => s,
        None => return Err(DataMismatch::Malformed),
    };
    let format = check_rodata(out, &ro, appended)?;
    if out.relro.is_empty() {
        return if format == PACKED_LITERAL_OFFSET_TABLE { Ok(()) } else { Err(DataMismatch::LiteralStream) };
    }
    let relro = match read_section(obj, crate::abi::SYM_LITERALS.as_bytes()) {
        Some(s) => s,
        None => return Err(DataMismatch::Malformed),
    };
    check_literals(out, &ro, &relro, format)?;
    check_relro(out, &relro, appended)
}

// ---- The startup glue's packed tables (`beamc-driver` `obj_startup`) ------------------------

/// The unsigned LEB128 at `at` (at most 32 bits, as the runtime reads it): `(value, next)`.
fn uleb(b: &[u8], at: usize) -> Option<(usize, usize)> {
    let mut value = 0;
    let mut k = 0;
    let mut done = false;
    let mut ok = true;
    while k < 5 && !done && ok {
        if at + k >= b.len() {
            ok = false;
        } else {
            let byte = b[at + k] as usize;
            if k == 4 && byte > 15 {
                ok = false;
            } else {
                value |= (byte & 127) << (7 * k);
                if byte < 128 {
                    done = true;
                }
            }
        }
        k += 1;
    }
    if ok && done {
        Some((value, at + k))
    } else {
        None
    }
}

/// The names of a plain atom table (`TableHeader`, `AtomTableEntry` rows, name bytes).
fn plain_atoms(t: &[u8]) -> Option<Vec<Vec<u8>>> {
    let count = rd32(t, 0)?;
    let names = 8 + count * 8;
    if names > t.len() {
        return None;
    }
    let mut out: Vec<Vec<u8>> = Vec::with_capacity(count);
    let mut ok = true;
    let mut i = 0;
    while i < count && ok {
        match (rd32(t, 8 + i * 8), rd32(t, 12 + i * 8)) {
            (Some(off), Some(len)) => {
                if names + off + len > t.len() {
                    ok = false;
                } else {
                    out.push(t[names + off..names + off + len].to_vec());
                }
            }
            _ => ok = false,
        }
        i += 1;
    }
    if ok {
        Some(out)
    } else {
        None
    }
}

/// The names of a packed atom table as the runtime reads them (`beamrt` `packed_atoms`): even
/// directory codes take the next `len` pool bytes, odd ones `len` bytes at an explicit offset;
/// the sequential names cover the pool exactly and the directory is consumed exactly.
fn packed_atoms(t: &[u8]) -> Option<Vec<Vec<u8>>> {
    let count = rd32(t, 0)?;
    let extra = rd32(t, 4)? as u32;
    let dir_len = rd32(t, 8)?;
    let name_bytes = rd32(t, 12)?;
    let (dir, pool_at) = if extra == PACKED_ATOMS_DEFLATED_DIR {
        let raw_len = rd32(t, 16)?;
        if 20 + dir_len > t.len() {
            return None;
        }
        (inflate_zlib(&t[20..20 + dir_len], raw_len)?, 20 + dir_len)
    } else {
        if 16 + dir_len > t.len() {
            return None;
        }
        (t[16..16 + dir_len].to_vec(), 16 + dir_len)
    };
    if pool_at + name_bytes > t.len() {
        return None;
    }
    let pool = &t[pool_at..pool_at + name_bytes];
    let mut out: Vec<Vec<u8>> = Vec::with_capacity(count);
    let mut at = 0;
    let mut next = 0;
    let mut ok = true;
    let mut i = 0;
    while i < count && ok {
        match uleb(&dir, at) {
            Some((code, after)) => {
                let len = code >> 1;
                let (start, cont) = if code & 1 == 1 {
                    match uleb(&dir, after) {
                        Some((s, a)) => (s, a),
                        None => (pool.len() + 1, after),
                    }
                } else {
                    let s = next;
                    next = s + len;
                    (s, after)
                };
                at = cont;
                if start + len > pool.len() {
                    ok = false;
                } else {
                    out.push(pool[start..start + len].to_vec());
                }
            }
            None => ok = false,
        }
        i += 1;
    }
    if ok && next == pool.len() && at == dir.len() {
        Some(out)
    } else {
        None
    }
}

/// The packed atom table `got` holds the names of the plain table `want`, in order.
fn same_atoms(want: &[u8], got: &[u8]) -> bool {
    match (plain_atoms(want), packed_atoms(got)) {
        (Some(a), Some(b)) => {
            if a.len() != b.len() {
                false
            } else {
                let mut same = true;
                let mut i = 0;
                while i < a.len() && same {
                    same = bytes_eq(&a[i], &b[i]);
                    i += 1;
                }
                same
            }
        }
        _ => false,
    }
}

/// The block `rec_at` of a `ReflectionBlock` directory over `payload`, decoded (`raw_len` bytes).
fn block(t: &[u8], rec_at: usize, payload: &[u8]) -> Option<Vec<u8>> {
    let raw_len = rd32(t, rec_at)?;
    let off = rd32(t, rec_at + 4)?;
    let len_word = rd32(t, rec_at + 8)? as u32;
    let len = (len_word & !REFLECTION_RAW_BLOCK) as usize;
    if off + len > payload.len() {
        return None;
    }
    let bytes = &payload[off..off + len];
    let raw = if len_word & REFLECTION_RAW_BLOCK != 0 { Some(bytes.to_vec()) } else { inflate_zlib(bytes, raw_len) };
    match raw {
        Some(r) => {
            if r.len() == raw_len {
                Some(r)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The end of a `ReflectionBlock` directory's payload: its last block's `offset + len`.
fn payload_len(t: &[u8], recs: usize, n: usize) -> Option<usize> {
    if n == 0 {
        return Some(0);
    }
    let at = recs + (n - 1) * 12;
    let off = rd32(t, at + 4)?;
    let len = rd32(t, at + 8)? & !(REFLECTION_RAW_BLOCK as usize);
    Some(off + len)
}

/// The packed primitive table `got` (`PackedPrimHeader`, entry and blob block directories, blob
/// starts, payloads) decodes to the plain table `want` (`TableHeader`, 16-byte entries, blob):
/// the entry blocks concatenate to the entries, and blob block `i` is the blob from
/// `blob_starts[i]`, the blocks contiguous from 0 to the blob's end.
fn same_prims(want: &[u8], got: &[u8]) -> bool {
    match prims_decoded(got) {
        Some((count, entries, blob)) => match rd32(want, 0) {
            Some(n) => {
                let entries_end = 8 + n * 16;
                if n != count || entries_end > want.len() {
                    false
                } else if bytes_eq(&entries, &want[8..entries_end]) {
                    bytes_eq(&blob, &want[entries_end..want.len()])
                } else {
                    false
                }
            }
            None => false,
        },
        None => false,
    }
}

/// `(count, entries, blob)` of a packed primitive table, or `None` if it does not decode.
fn prims_decoded(t: &[u8]) -> Option<(usize, Vec<u8>, Vec<u8>)> {
    let count = rd32(t, 0)?;
    let entry_blocks = rd32(t, 8)?;
    let blob_blocks = rd32(t, 12)?;
    let total_entries = rd32(t, 16)?;
    let total_blob = rd32(t, 20)?;
    let entry_recs = 24;
    let blob_starts = entry_recs + entry_blocks * 12;
    let blob_recs = blob_starts + blob_blocks * 4;
    let entry_payload = blob_recs + blob_blocks * 12;
    let entry_len = payload_len(t, entry_recs, entry_blocks)?;
    let blob_payload = entry_payload + entry_len;
    let blob_len = payload_len(t, blob_recs, blob_blocks)?;
    if blob_payload + blob_len > t.len() {
        return None;
    }
    let ep = &t[entry_payload..blob_payload];
    let bp = &t[blob_payload..blob_payload + blob_len];
    let mut entries: Vec<u8> = Vec::new();
    let mut blob: Vec<u8> = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < entry_blocks && ok {
        match block(t, entry_recs + i * 12, ep) {
            Some(b) => entries.extend_from_slice(&b),
            None => ok = false,
        }
        i += 1;
    }
    i = 0;
    while i < blob_blocks && ok {
        match (rd32(t, blob_starts + i * 4), block(t, blob_recs + i * 12, bp)) {
            (Some(start), Some(b)) => {
                if start != blob.len() {
                    ok = false;
                } else {
                    blob.extend_from_slice(&b);
                }
            }
            _ => ok = false,
        }
        i += 1;
    }
    if ok && entries.len() == total_entries && entries.len() == count * 16 && blob.len() == total_blob {
        Some((count, entries, blob))
    } else {
        None
    }
}
