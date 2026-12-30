//! V1: OTP 29 BEAM IFF file decoder & structural validator (Track 1: opus-frontend).
//!
//! `decode_module` parses the `FOR1`/`BEAM` container and every chunk the closed-world
//! compiler needs (`AtU8`/`Atom`, `Code`, `ImpT`, `ExpT`, `LocT`, `FunT`, `StrT`, `LitT`
//! (uncompressed OTP 28+ and zlib-compressed legacy), `Line`, `Recs` (EEP-79 native
//! records), `Meta`, `Attr`, `CInf`, `Type`) and then runs `validate::validate_module`,
//! which rejects structurally malformed modules with a `CompileError` (never a panic).
//!
//! **Index conventions** (all decoded indices are 0-based into this module's tables):
//! - every atom reference (`BeamArg::Atom`, `ExportEntry::fun_atom`, `ImportEntry::*_atom`,
//!   `FunEntry::fun_atom`, `NativeRecordDef::*`) is a 0-based index into `BeamModule::atoms`
//!   (BEAM's 1-based index minus one); BEAM atom operand 0 is `[]` and decodes as `BeamArg::Nil`;
//! - `atoms[0]` is always the module name;
//! - `lines[0]` is the "no location" sentinel, so a `line` operand indexes `lines` directly;
//! - `line_files[0]` is the module's own source file (`<module>.erl`, implicit in BEAM).

// Aeneas-subset style: explicit `Vec::resize` initialisation, explicit comparisons and
// index loops are preferred over iterator/range helpers that Charon/Aeneas do not model.
#![allow(
    clippy::slow_vector_initialization,
    clippy::manual_range_contains,
    clippy::manual_is_multiple_of
)]

pub mod etf;
pub mod inflate;
pub mod keys;
pub mod opcodes;
pub mod reader;
mod validate;

use crate::CompileError;
use alloc::string::String;
use alloc::vec::Vec;
use reader::{push_u64, rd_err, read_arg, Reader};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeamProgram {
    pub modules: Vec<BeamModule>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeamModule {
    pub name: String,
    pub atoms: Vec<String>,
    pub exports: Vec<ExportEntry>,
    pub imports: Vec<ImportEntry>,
    pub funs: Vec<FunEntry>,
    /// Raw literal-table entries: each is a complete `term_to_binary` encoding (starts with 131).
    pub literals: Vec<Vec<u8>>,
    pub records: Vec<NativeRecordDef>,
    pub lines: Vec<LineEntry>,
    /// Raw OTP `Type` chunk: an untrusted hint for `beamc-oracle` only, never trusted for soundness.
    pub type_chunk: Vec<u8>,
    pub code: Vec<BeamInstr>,
    pub max_opcode: u32,
    pub label_count: u32,
    pub function_count: u32,
    // ---- Additive fields (Track 1) ----
    /// Local (non-exported) function table (`LocT`); same layout as exports.
    pub locals: Vec<ExportEntry>,
    /// String table (`StrT`) referenced by `bs_match_string` and `bs_create_bin` `string` segments.
    pub strings: Vec<u8>,
    /// Source file names of the `Line` chunk; index 0 is the module's own `<module>.erl`.
    pub line_files: Vec<String>,
    /// Raw `Meta` chunk (EEP-60 enabled features, ETF-encoded and validated).
    pub meta_chunk: Vec<u8>,
    /// Raw `Attr` chunk (module attributes, ETF-encoded and validated).
    pub attr_chunk: Vec<u8>,
    /// Raw `CInf` chunk (compile info, ETF-encoded and validated).
    pub cinf_chunk: Vec<u8>,
    /// `-on_load(F/A)` function from `Attr` or `Code` (`F` = 0-based atom index).
    pub on_load: Option<(u32, u32)>,
    /// `-nifs([F/A])` functions from `Attr` (`F` = 0-based atom index).
    pub nifs: Vec<(u32, u32)>,
    /// `Code` chunk format number (always 0 for OTP 29).
    pub code_format: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExportEntry {
    pub fun_atom: u32,
    pub arity: u32,
    pub label: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ImportEntry {
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u32,
}

/// `FunT` entry (OTP 25+ layout). `arity` is the total arity (user arguments + free variables).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunEntry {
    pub fun_atom: u32,
    pub arity: u32,
    pub label: u32,
    pub index: u32,
    pub num_free: u32,
    pub old_uniq: u32,
}

/// One native record definition from the OTP 29 `Recs` chunk (EEP-79).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeRecordDef {
    pub name_atom: u32,
    pub exported: bool,
    pub field_atoms: Vec<u32>,
    /// Default value per field (`None` = no default). `Some` holds an immediate operand
    /// (`LiteralInt`, `BigInt`, `Atom`, `Nil`) or a `LiteralRef` into `BeamModule::literals`.
    pub field_defaults: Vec<Option<BeamArg>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LineEntry {
    pub file_idx: u32,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BeamArg {
    /// `i` tag: signed integer that fits in `i64`.
    LiteralInt(i64),
    /// Integer outside the compact `i64`/`u64` range, as minimal big-endian two's complement.
    BigInt(Vec<u8>),
    /// `a` tag (non-zero): 0-based index into `BeamModule::atoms`.
    Atom(u32),
    XReg(u32),
    YReg(u32),
    FReg(u32),
    /// `f` tag: label number; `Label(0)` means "no fail label" (raise instead).
    Label(u32),
    /// `z`/4: index into `BeamModule::literals`.
    LiteralRef(u32),
    /// `z`/0: inline IEEE-754 float (legacy encoding; OTP 29 uses literals).
    FloatBits(u64),
    /// `z`/1: extended list.
    List(Vec<BeamArg>),
    /// `z`/3: allocation list of `(kind, count)`; kind 0 = words, 1 = floats, 2 = funs.
    AllocList(Vec<(u32, u32)>),
    /// `z`/5: type-tagged register; `type_idx` indexes the (untrusted) `Type` chunk.
    TypedReg {
        reg: u32,
        is_y: bool,
        type_idx: u32,
    },
    // ---- Additive variants (Track 1) ----
    /// `u` tag: untagged unsigned immediate (arities, counts, table indices, flags).
    Unsigned(u64),
    /// `a` tag with index 0: the empty list `[]`.
    Nil,
    /// `h` tag: character literal (unused by OTP 29 compilers, still decodable).
    Char(u32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeamInstr {
    pub opcode: u16,
    pub args: Vec<BeamArg>,
}

/// Upper bound on X/Y/F register numbers (erts `MAX_REG`).
pub const MAX_REG: u32 = 1024;

pub(crate) fn derr(msg: &str) -> CompileError {
    CompileError::new("beam_decode", String::from(msg))
}

pub(crate) fn derr_n(msg: &str, n: u64) -> CompileError {
    let mut s = String::from(msg);
    s.push_str(" (");
    push_u64(&mut s, n);
    s.push(')');
    CompileError::new("beam_decode", s)
}

/// Byte ranges `(start, len)` of the chunks the compiler reads, inside the `.beam` file.
/// (Ranges instead of borrowed slices keep the chunk table free of borrows for Aeneas.)
struct RawChunks {
    atu8: Option<(usize, usize)>,
    atom: Option<(usize, usize)>,
    code: Option<(usize, usize)>,
    impt: Option<(usize, usize)>,
    expt: Option<(usize, usize)>,
    loct: Option<(usize, usize)>,
    funt: Option<(usize, usize)>,
    strt: Option<(usize, usize)>,
    litt: Option<(usize, usize)>,
    line: Option<(usize, usize)>,
    recs: Option<(usize, usize)>,
    meta: Option<(usize, usize)>,
    attr: Option<(usize, usize)>,
    cinf: Option<(usize, usize)>,
    type_: Option<(usize, usize)>,
}

/// The bytes of a chunk range recorded by `split_chunks` (always in bounds).
fn chunk_data(bytes: &[u8], c: Option<(usize, usize)>) -> Option<&[u8]> {
    match c {
        Some((start, len)) => Some(&bytes[start..start + len]),
        None => None,
    }
}

fn set_chunk(
    slot: &mut Option<(usize, usize)>,
    start: usize,
    len: usize,
) -> Result<(), CompileError> {
    if slot.is_some() {
        return Err(derr("duplicate chunk"));
    }
    *slot = Some((start, len));
    Ok(())
}

/// Big-endian `u32` at `bytes[pos..pos + 4]` (caller guarantees `pos + 4 <= bytes.len()`).
fn be32(bytes: &[u8], pos: usize) -> u32 {
    ((bytes[pos] as u32) << 24)
        | ((bytes[pos + 1] as u32) << 16)
        | ((bytes[pos + 2] as u32) << 8)
        | (bytes[pos + 3] as u32)
}

// IFF chunk identifiers as big-endian `u32`s.
const ID_FOR1: u32 = 0x464F_5231; // "FOR1"
const ID_BEAM: u32 = 0x4245_414D; // "BEAM"
const ID_ATU8: u32 = 0x4174_5538; // "AtU8"
const ID_ATOM: u32 = 0x4174_6F6D; // "Atom"
const ID_CODE: u32 = 0x436F_6465; // "Code"
const ID_IMPT: u32 = 0x496D_7054; // "ImpT"
const ID_EXPT: u32 = 0x4578_7054; // "ExpT"
const ID_LOCT: u32 = 0x4C6F_6354; // "LocT"
const ID_FUNT: u32 = 0x4675_6E54; // "FunT"
const ID_STRT: u32 = 0x5374_7254; // "StrT"
const ID_LITT: u32 = 0x4C69_7454; // "LitT"
const ID_LINE: u32 = 0x4C69_6E65; // "Line"
const ID_RECS: u32 = 0x5265_6373; // "Recs"
const ID_META: u32 = 0x4D65_7461; // "Meta"
const ID_ATTR: u32 = 0x4174_7472; // "Attr"
const ID_CINF: u32 = 0x4349_6E66; // "CInf"
const ID_TYPE: u32 = 0x5479_7065; // "Type"

/// Record the chunk whose header starts at `pos` (`pos < end`); returns the next position.
fn split_chunk_at(
    bytes: &[u8],
    end: usize,
    pos: usize,
    chunks: &mut RawChunks,
) -> Result<usize, CompileError> {
    if end - pos < 8 {
        return Err(rd_err("truncated chunk header", pos));
    }
    let id = be32(bytes, pos);
    let len = be32(bytes, pos + 4) as usize;
    let data_start = pos + 8;
    if len > end - data_start {
        return Err(rd_err("chunk size exceeds container", pos));
    }
    if id == ID_ATU8 {
        set_chunk(&mut chunks.atu8, data_start, len)?;
    } else if id == ID_ATOM {
        set_chunk(&mut chunks.atom, data_start, len)?;
    } else if id == ID_CODE {
        set_chunk(&mut chunks.code, data_start, len)?;
    } else if id == ID_IMPT {
        set_chunk(&mut chunks.impt, data_start, len)?;
    } else if id == ID_EXPT {
        set_chunk(&mut chunks.expt, data_start, len)?;
    } else if id == ID_LOCT {
        set_chunk(&mut chunks.loct, data_start, len)?;
    } else if id == ID_FUNT {
        set_chunk(&mut chunks.funt, data_start, len)?;
    } else if id == ID_STRT {
        set_chunk(&mut chunks.strt, data_start, len)?;
    } else if id == ID_LITT {
        set_chunk(&mut chunks.litt, data_start, len)?;
    } else if id == ID_LINE {
        set_chunk(&mut chunks.line, data_start, len)?;
    } else if id == ID_RECS {
        set_chunk(&mut chunks.recs, data_start, len)?;
    } else if id == ID_META {
        set_chunk(&mut chunks.meta, data_start, len)?;
    } else if id == ID_ATTR {
        set_chunk(&mut chunks.attr, data_start, len)?;
    } else if id == ID_CINF {
        set_chunk(&mut chunks.cinf, data_start, len)?;
    } else if id == ID_TYPE {
        set_chunk(&mut chunks.type_, data_start, len)?;
    }
    // Other chunks (Dbgi, DbgB, Docs, ExCk, ...) carry no semantics for AOT compilation.
    let padded = (len + 3) & !3usize;
    let next = data_start + padded;
    Ok(if next > end { end } else { next })
}

fn split_chunks(bytes: &[u8]) -> Result<RawChunks, CompileError> {
    if bytes.len() < 12 || be32(bytes, 0) != ID_FOR1 || be32(bytes, 8) != ID_BEAM {
        return Err(derr("invalid FOR1/BEAM header"));
    }
    let form_len = be32(bytes, 4) as usize;
    if form_len < 4 || form_len > bytes.len() - 8 {
        return Err(derr("FOR1 size field exceeds file size"));
    }
    let end = 8 + form_len;
    let mut chunks = RawChunks {
        atu8: None,
        atom: None,
        code: None,
        impt: None,
        expt: None,
        loct: None,
        funt: None,
        strt: None,
        litt: None,
        line: None,
        recs: None,
        meta: None,
        attr: None,
        cinf: None,
        type_: None,
    };
    // No `?` inside loops (Aeneas: no early return from loops): the first error is recorded
    // and ends the loop. The same pattern is used by every loop of this module.
    let mut err: Option<CompileError> = None;
    let mut pos = 12;
    while pos < end {
        match split_chunk_at(bytes, end, pos, &mut chunks) {
            Ok(next) => pos = next,
            Err(e) => {
                err = Some(e);
                pos = end;
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(chunks),
    }
}

/// One atom-table entry.
fn parse_atom(r: &mut Reader, compact: bool, utf8: bool) -> Result<String, CompileError> {
    let len = if compact {
        match read_arg(r, 0)? {
            BeamArg::Unsigned(n) => n as usize,
            _ => return Err(rd_err("atom length must be u-tagged", r.pos)),
        }
    } else {
        r.u8()? as usize
    };
    if len > 255 * 4 {
        return Err(rd_err("atom too long", r.pos));
    }
    let raw = r.take(len)?;
    if utf8 {
        let v = to_vec(Some(raw));
        match String::from_utf8(v) {
            Ok(s) => Ok(s),
            Err(_) => Err(rd_err("atom is not valid UTF-8", r.pos)),
        }
    } else {
        Ok(etf::latin1_to_string(raw))
    }
}

fn parse_atoms(bytes: &[u8], chunks: &RawChunks) -> Result<Vec<String>, CompileError> {
    let (data, utf8) = match (
        chunk_data(bytes, chunks.atu8),
        chunk_data(bytes, chunks.atom),
    ) {
        (Some(d), _) => (d, true),
        (None, Some(d)) => (d, false),
        (None, None) => return Err(derr("missing AtU8/Atom chunk")),
    };
    let mut r = Reader::new(data);
    let raw_count = r.u32()? as i32;
    // OTP 28+: a negative count announces compact `u`-tagged lengths.
    let compact = raw_count < 0;
    if compact && !utf8 {
        return Err(derr("compact atom table only valid in AtU8"));
    }
    let count: u64 = if compact {
        (-(raw_count as i64)) as u64
    } else {
        raw_count as u64
    };
    if count == 0 || count > r.remaining() as u64 {
        return Err(derr_n("invalid atom count", count));
    }
    let mut atoms = Vec::with_capacity(count as usize);
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while i < count {
        match parse_atom(&mut r, compact, utf8) {
            Ok(s) => {
                atoms.push(s);
                i += 1;
            }
            Err(e) => {
                err = Some(e);
                i = count;
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(atoms),
    }
}

fn atom_ref(raw: u32, atoms: &[String]) -> Result<u32, CompileError> {
    if raw == 0 || raw as usize > atoms.len() {
        return Err(derr_n("atom index out of range", raw as u64));
    }
    Ok(raw - 1)
}

fn read_triple(r: &mut Reader) -> Result<(u32, u32, u32), CompileError> {
    let a = r.u32()?;
    let b = r.u32()?;
    let c = r.u32()?;
    Ok((a, b, c))
}

fn parse_triples(data: &[u8]) -> Result<Vec<(u32, u32, u32)>, CompileError> {
    let mut r = Reader::new(data);
    let n = r.u32()? as usize;
    if n > r.remaining() / 12 {
        return Err(derr("table count exceeds chunk size"));
    }
    let mut out = Vec::with_capacity(n);
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while i < n {
        match read_triple(&mut r) {
            Ok(t) => {
                out.push(t);
                i += 1;
            }
            Err(e) => {
                err = Some(e);
                i = n;
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(out),
    }
}

fn export_entry(t: (u32, u32, u32), atoms: &[String]) -> Result<ExportEntry, CompileError> {
    Ok(ExportEntry {
        fun_atom: atom_ref(t.0, atoms)?,
        arity: t.1,
        label: t.2,
    })
}

fn parse_exports(data: Option<&[u8]>, atoms: &[String]) -> Result<Vec<ExportEntry>, CompileError> {
    let mut out = Vec::new();
    if let Some(d) = data {
        let t = parse_triples(d)?;
        let mut err: Option<CompileError> = None;
        let mut i = 0;
        while i < t.len() {
            match export_entry(t[i], atoms) {
                Ok(e) => {
                    out.push(e);
                    i += 1;
                }
                Err(e) => {
                    err = Some(e);
                    i = t.len();
                }
            }
        }
        if let Some(e) = err {
            return Err(e);
        }
    }
    Ok(out)
}

fn import_entry(t: (u32, u32, u32), atoms: &[String]) -> Result<ImportEntry, CompileError> {
    Ok(ImportEntry {
        mod_atom: atom_ref(t.0, atoms)?,
        fun_atom: atom_ref(t.1, atoms)?,
        arity: t.2,
    })
}

fn parse_imports(data: Option<&[u8]>, atoms: &[String]) -> Result<Vec<ImportEntry>, CompileError> {
    let mut out = Vec::new();
    if let Some(d) = data {
        let t = parse_triples(d)?;
        let mut err: Option<CompileError> = None;
        let mut i = 0;
        while i < t.len() {
            match import_entry(t[i], atoms) {
                Ok(e) => {
                    out.push(e);
                    i += 1;
                }
                Err(e) => {
                    err = Some(e);
                    i = t.len();
                }
            }
        }
        if let Some(e) = err {
            return Err(e);
        }
    }
    Ok(out)
}

fn read_fun_entry(r: &mut Reader, atoms: &[String]) -> Result<FunEntry, CompileError> {
    let f = r.u32()?;
    let arity = r.u32()?;
    let label = r.u32()?;
    let index = r.u32()?;
    let num_free = r.u32()?;
    let old_uniq = r.u32()?;
    if num_free > arity {
        return Err(derr("FunT entry has more free variables than arity"));
    }
    Ok(FunEntry {
        fun_atom: atom_ref(f, atoms)?,
        arity,
        label,
        index,
        num_free,
        old_uniq,
    })
}

fn parse_funs(data: Option<&[u8]>, atoms: &[String]) -> Result<Vec<FunEntry>, CompileError> {
    let mut out = Vec::new();
    if let Some(d) = data {
        let mut r = Reader::new(d);
        let n = r.u32()? as usize;
        if n > r.remaining() / 24 {
            return Err(derr("FunT count exceeds chunk size"));
        }
        let mut err: Option<CompileError> = None;
        let mut i = 0;
        while i < n {
            match read_fun_entry(&mut r, atoms) {
                Ok(f) => {
                    out.push(f);
                    i += 1;
                }
                Err(e) => {
                    err = Some(e);
                    i = n;
                }
            }
        }
        if let Some(e) = err {
            return Err(e);
        }
    }
    Ok(out)
}

fn read_literal(t: &mut Reader) -> Result<Vec<u8>, CompileError> {
    let sz = t.u32()? as usize;
    let bytes = t.take(sz)?;
    Ok(to_vec(Some(bytes)))
}

/// The (uncompressed) literal table: `u32` count, then `u32`-size-prefixed ETF terms.
fn parse_literal_table(table: &[u8]) -> Result<Vec<Vec<u8>>, CompileError> {
    let mut out = Vec::new();
    let mut t = Reader::new(table);
    let n = t.u32()? as usize;
    if n > t.remaining() / 4 {
        return Err(derr("LitT count exceeds chunk size"));
    }
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while i < n {
        match read_literal(&mut t) {
            Ok(v) => {
                out.push(v);
                i += 1;
            }
            Err(e) => {
                err = Some(e);
                i = n;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    if !t.at_end() {
        return Err(derr("trailing bytes in LitT"));
    }
    Ok(out)
}

fn parse_literals(data: Option<&[u8]>) -> Result<Vec<Vec<u8>>, CompileError> {
    let d = match data {
        Some(d) => d,
        None => return Ok(Vec::new()),
    };
    let mut r = Reader::new(d);
    let uncompressed_size = r.u32()? as usize;
    let rest = r.take(r.remaining())?;
    if uncompressed_size == 0 {
        parse_literal_table(rest)
    } else {
        if uncompressed_size > (1usize << 30) {
            return Err(derr("LitT declared size too large"));
        }
        let owned = inflate::zlib_decompress(rest, uncompressed_size)?;
        parse_literal_table(&owned)
    }
}

/// One `Line` chunk item: updates the current file, or appends a line entry (`Ok(true)`).
fn line_item(
    r: &mut Reader,
    cur_file: &mut u32,
    lines: &mut Vec<LineEntry>,
) -> Result<bool, CompileError> {
    let at = r.pos;
    match read_arg(r, 0)? {
        BeamArg::Atom(f) => {
            // `a`-tagged file index (1-based atom decoding turned it into f = idx - 1).
            *cur_file = f + 1;
            Ok(false)
        }
        BeamArg::Nil => {
            *cur_file = 0;
            Ok(false)
        }
        BeamArg::LiteralInt(l) => {
            if l < 0 || l > u32::MAX as i64 {
                return Err(rd_err("invalid line number", at));
            }
            lines.push(LineEntry {
                file_idx: *cur_file,
                line: l as u32,
            });
            Ok(true)
        }
        _ => Err(rd_err("invalid Line item", at)),
    }
}

fn line_file_name(r: &mut Reader) -> Result<String, CompileError> {
    let len = r.u16()? as usize;
    let raw = r.take(len)?;
    match String::from_utf8(to_vec(Some(raw))) {
        Ok(s) => Ok(s),
        Err(_) => Err(derr("Line file name is not valid UTF-8")),
    }
}

fn parse_lines(
    data: Option<&[u8]>,
    module: &str,
) -> Result<(Vec<LineEntry>, Vec<String>), CompileError> {
    let mut lines = Vec::new();
    let mut files = Vec::new();
    lines.push(LineEntry {
        file_idx: 0,
        line: 0,
    });
    let mut src = String::from(module);
    src.push_str(".erl");
    files.push(src);
    let d = match data {
        Some(d) => d,
        None => return Ok((lines, files)),
    };
    let mut r = Reader::new(d);
    let ver = r.u32()?;
    if ver != 0 {
        return Err(derr_n("unsupported Line chunk version", ver as u64));
    }
    let _flags = r.u32()?;
    let _num_line_instrs = r.u32()?;
    let num_lines = r.u32()? as u64;
    let num_fnames = r.u32()? as u64;
    if num_lines > r.remaining() as u64 || num_fnames > r.remaining() as u64 {
        return Err(derr("Line chunk counts exceed chunk size"));
    }
    let mut cur_file: u32 = 0;
    let mut err: Option<CompileError> = None;
    let mut got: u64 = 0;
    while got < num_lines {
        match line_item(&mut r, &mut cur_file, &mut lines) {
            Ok(true) => got += 1,
            Ok(false) => {}
            Err(e) => {
                err = Some(e);
                got = num_lines;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    let mut k = 0;
    while k < num_fnames {
        match line_file_name(&mut r) {
            Ok(s) => {
                files.push(s);
                k += 1;
            }
            Err(e) => {
                err = Some(e);
                k = num_fnames;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    let mut bad = false;
    let mut i = 0;
    while i < lines.len() {
        if lines[i].file_idx as usize >= files.len() {
            bad = true;
            i = lines.len();
        } else {
            i += 1;
        }
    }
    if bad {
        return Err(derr("Line item references unknown file"));
    }
    Ok((lines, files))
}

/// Field `j / 2` of a `Recs` entry: its name atom and optional default value.
// Match guards are avoided on purpose (Charon/Aeneas cannot expand them on borrowed enums).
#[allow(clippy::collapsible_match)]
fn record_field(
    list: &[BeamArg],
    j: usize,
    atoms: &[String],
    at: usize,
) -> Result<(u32, Option<BeamArg>), CompileError> {
    let name = match &list[j] {
        BeamArg::Atom(a) => {
            if (*a as usize) < atoms.len() {
                *a
            } else {
                return Err(rd_err("Recs field name must be an atom", at));
            }
        }
        _ => return Err(rd_err("Recs field name must be an atom", at)),
    };
    let dv = match &list[j + 1] {
        BeamArg::Unsigned(u) => {
            if *u == 0 {
                None
            } else {
                return Err(rd_err("invalid Recs default value", at));
            }
        }
        BeamArg::LiteralInt(v) => Some(BeamArg::LiteralInt(*v)),
        BeamArg::BigInt(b) => Some(BeamArg::BigInt(b.clone())),
        BeamArg::Atom(a) => {
            if *a as usize >= atoms.len() {
                return Err(rd_err("Recs default atom out of range", at));
            }
            Some(BeamArg::Atom(*a))
        }
        BeamArg::Nil => Some(BeamArg::Nil),
        BeamArg::LiteralRef(l) => Some(BeamArg::LiteralRef(*l)),
        BeamArg::FloatBits(f) => Some(BeamArg::FloatBits(*f)),
        _ => return Err(rd_err("invalid Recs default value", at)),
    };
    Ok((name, dv))
}

/// Field names and optional defaults of one `Recs` entry (`[Name, Default, ...]`).
fn parse_record_fields(
    list: &[BeamArg],
    atoms: &[String],
    at: usize,
) -> Result<(Vec<u32>, Vec<Option<BeamArg>>), CompileError> {
    let mut field_atoms = Vec::with_capacity(list.len() / 2);
    let mut field_defaults = Vec::with_capacity(list.len() / 2);
    let mut err: Option<CompileError> = None;
    let mut j = 0;
    while j + 1 < list.len() {
        match record_field(list, j, atoms, at) {
            Ok((name, dv)) => {
                field_atoms.push(name);
                field_defaults.push(dv);
                j += 2;
            }
            Err(e) => {
                err = Some(e);
                j = list.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok((field_atoms, field_defaults)),
    }
}

/// Is `a` an in-range atom naming `true` (`Ok(true)`) or `false` (`Ok(false)`)?
fn record_exported_flag(a: &BeamArg, atoms: &[String], at: usize) -> Result<bool, CompileError> {
    if let BeamArg::Atom(i) = a {
        if (*i as usize) < atoms.len() {
            if atoms[*i as usize] == "true" {
                return Ok(true);
            }
            if atoms[*i as usize] == "false" {
                return Ok(false);
            }
        }
    }
    Err(rd_err("Recs exported flag must be a boolean", at))
}

/// One `Recs` entry (encoded as a `call_last` instruction).
// Match guards are avoided on purpose (Charon/Aeneas cannot expand them on borrowed enums).
#[allow(clippy::collapsible_match)]
fn parse_record(r: &mut Reader, atoms: &[String]) -> Result<NativeRecordDef, CompileError> {
    let at = r.pos;
    let opc = r.u8()?;
    if opc as u16 != opcodes::OP_CALL_LAST {
        return Err(rd_err("Recs entry must be encoded as call_last", at));
    }
    let name = read_arg(r, 0)?;
    let exp = read_arg(r, 0)?;
    let fields = read_arg(r, 0)?;
    let name_atom = match name {
        BeamArg::Atom(a) => {
            if (a as usize) < atoms.len() {
                a
            } else {
                return Err(rd_err("Recs record name must be an atom", at));
            }
        }
        _ => return Err(rd_err("Recs record name must be an atom", at)),
    };
    let exported = record_exported_flag(&exp, atoms, at)?;
    let list = match fields {
        BeamArg::List(l) => l,
        _ => return Err(rd_err("Recs field list missing", at)),
    };
    if list.len() % 2 != 0 {
        return Err(rd_err("Recs field list must have key/value pairs", at));
    }
    let (field_atoms, field_defaults) = parse_record_fields(&list, atoms, at)?;
    Ok(NativeRecordDef {
        name_atom,
        exported,
        field_atoms,
        field_defaults,
    })
}

fn parse_records(
    data: Option<&[u8]>,
    atoms: &[String],
) -> Result<Vec<NativeRecordDef>, CompileError> {
    let mut out = Vec::new();
    let d = match data {
        Some(d) => d,
        None => return Ok(out),
    };
    let mut r = Reader::new(d);
    let ver = r.u32()?;
    if ver != 0 {
        return Err(derr_n("unsupported Recs chunk version", ver as u64));
    }
    let n = r.u32()? as u64;
    let total_fields = r.u32()? as u64;
    if n > r.remaining() as u64 || total_fields > r.remaining() as u64 {
        return Err(derr("Recs counts exceed chunk size"));
    }
    let mut seen_fields: u64 = 0;
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while i < n {
        match parse_record(&mut r, atoms) {
            Ok(record) => {
                seen_fields += record.field_atoms.len() as u64;
                out.push(record);
                i += 1;
            }
            Err(e) => {
                err = Some(e);
                i = n;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    if seen_fields != total_fields {
        return Err(derr("Recs field count mismatch"));
    }
    Ok(out)
}

/// Read `n` compact-term operands.
fn read_args(r: &mut Reader, n: u8) -> Result<Vec<BeamArg>, CompileError> {
    let mut args = Vec::with_capacity(n as usize);
    let mut err: Option<CompileError> = None;
    let mut k = 0;
    while k < n {
        match read_arg(r, 0) {
            Ok(a) => {
                args.push(a);
                k += 1;
            }
            Err(e) => {
                err = Some(e);
                k = n;
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(args),
    }
}

/// One generic instruction of the `Code` chunk.
fn parse_instr(
    r: &mut Reader,
    max_opcode: u32,
    has_line_table: bool,
) -> Result<BeamInstr, CompileError> {
    let at = r.pos;
    let opc = r.u8()? as u32;
    let info = match opcodes::op_info(opc) {
        Some(i) => i,
        None => return Err(rd_err("unknown opcode", at)),
    };
    if opc > max_opcode {
        return Err(rd_err("opcode exceeds Code header max_opcode", at));
    }
    let mut args = read_args(r, info.arity)?;
    // OTP stripping can remove the Line chunk while leaving its indices in Code.
    if !has_line_table {
        let spec = info.spec.as_bytes();
        let mut i = 0;
        while i < spec.len() {
            if spec[i] == b'N' && matches!(args[i], BeamArg::Unsigned(_)) {
                args[i] = BeamArg::Unsigned(0);
            }
            i += 1;
        }
    }
    Ok(BeamInstr {
        opcode: opc as u16,
        args,
    })
}

/// Append the next instruction of the `Code` chunk; `Ok(true)` after `int_code_end`.
fn parse_code_step(
    r: &mut Reader,
    max_opcode: u32,
    has_line_table: bool,
    code: &mut Vec<BeamInstr>,
) -> Result<bool, CompileError> {
    if r.at_end() {
        return Err(derr("Code chunk ends without int_code_end"));
    }
    let ins = parse_instr(r, max_opcode, has_line_table)?;
    let end = ins.opcode == opcodes::OP_INT_CODE_END;
    code.push(ins);
    Ok(end)
}

fn parse_code(
    data: &[u8],
    has_line_table: bool,
) -> Result<(Vec<BeamInstr>, u32, u32, u32, u32), CompileError> {
    let mut r = Reader::new(data);
    let header_size = r.u32()? as usize;
    if header_size < 16 || header_size > r.remaining() {
        return Err(derr("invalid Code header size"));
    }
    let format = r.u32()?;
    let max_opcode = r.u32()?;
    let label_count = r.u32()?;
    let function_count = r.u32()?;
    if format != 0 {
        return Err(derr_n("unsupported Code format", format as u64));
    }
    if max_opcode > opcodes::MAX_GENERIC_OPCODE {
        return Err(derr_n(
            "Code requires opcodes newer than OTP 29",
            max_opcode as u64,
        ));
    }
    r.pos = 4 + header_size;
    let mut code = Vec::new();
    let mut err: Option<CompileError> = None;
    let mut ended = false;
    while !ended {
        match parse_code_step(&mut r, max_opcode, has_line_table, &mut code) {
            Ok(end) => ended = end,
            Err(e) => {
                err = Some(e);
                ended = true;
            }
        }
    }
    if let Some(e) = err {
        return Err(e);
    }
    // Only alignment padding may follow int_code_end (`r` is not at its end inside the
    // loop, so the byte is read directly).
    let mut bad = false;
    while !bad && !r.at_end() {
        if r.data[r.pos] != 0 {
            bad = true;
        }
        r.pos += 1;
    }
    if bad {
        return Err(rd_err("non-padding bytes after int_code_end", r.pos - 1));
    }
    Ok((code, max_opcode, label_count, function_count, format))
}

fn find_atom(atoms: &[String], name: &str) -> Option<u32> {
    let mut found = None;
    let mut i = 0;
    while i < atoms.len() {
        if atoms[i] == name {
            found = Some(i as u32);
            i = atoms.len();
        } else {
            i += 1;
        }
    }
    found
}

/// `{F, A}` with `F` an atom of the module and `0 <= A <= 255`, as `(atom index, A)`.
fn fa_pair(t: &etf::EtfTerm, node: u32, atoms: &[String]) -> Option<(u32, u32)> {
    if let etf::EtfNode::Tuple(el) = &t.nodes[node as usize] {
        if el.len() == 2 {
            if let etf::EtfNode::Atom(f) = &t.nodes[el[0] as usize] {
                if let etf::EtfNode::Int(a) = &t.nodes[el[1] as usize] {
                    if *a >= 0 && *a <= 255 {
                        if let Some(fi) = find_atom(atoms, f) {
                            return Some((fi, *a as u32));
                        }
                    }
                }
            }
        }
    }
    None
}

/// Extract `{F, A}` pairs from a decoded list term (`[{f, 1}, ...]`).
fn fa_list(
    t: &etf::EtfTerm,
    list: u32,
    atoms: &[String],
    out: &mut Vec<(u32, u32)>,
) -> Result<(), CompileError> {
    let mut cur = list;
    let mut steps: usize = 0;
    let mut bad = false;
    let mut done = false;
    while !done {
        steps += 1;
        if steps > t.nodes.len() {
            bad = true;
            done = true;
        } else {
            match &t.nodes[cur as usize] {
                etf::EtfNode::Nil => done = true,
                etf::EtfNode::Cons { head, tail } => {
                    if let Some(p) = fa_pair(t, *head, atoms) {
                        out.push(p);
                    }
                    cur = *tail;
                }
                _ => {
                    bad = true;
                    done = true;
                }
            }
        }
    }
    if bad {
        return Err(derr("malformed attribute list"));
    }
    Ok(())
}

/// `(on_load, nifs)` extracted from the `Attr` chunk.
type AttrScan = (Option<(u32, u32)>, Vec<(u32, u32)>);

/// One `{Key, Value}` element of the `Attr` proplist: records `on_load` / `nifs`.
fn scan_attribute(
    t: &etf::EtfTerm,
    node: u32,
    atoms: &[String],
    on_load: &mut Option<(u32, u32)>,
    nifs: &mut Vec<(u32, u32)>,
) -> Result<(), CompileError> {
    if let etf::EtfNode::Tuple(el) = &t.nodes[node as usize] {
        if el.len() == 2 {
            if let etf::EtfNode::Atom(k) = &t.nodes[el[0] as usize] {
                if k == "on_load" {
                    let mut v = Vec::new();
                    fa_list(t, el[1], atoms, &mut v)?;
                    if !v.is_empty() {
                        *on_load = Some(v[0]);
                    }
                } else if k == "nifs" {
                    fa_list(t, el[1], atoms, nifs)?;
                }
            }
        }
    }
    Ok(())
}

/// Scan the `Attr` proplist for `on_load` and `nifs`.
fn scan_attributes(attr: &[u8], atoms: &[String]) -> Result<AttrScan, CompileError> {
    let mut on_load = None;
    let mut nifs = Vec::new();
    if attr.is_empty() {
        return Ok((on_load, nifs));
    }
    let t = etf::decode_etf(attr)?;
    let mut cur = t.root;
    let mut steps: usize = 0;
    let mut err: Option<CompileError> = None;
    let mut done = false;
    while !done {
        steps += 1;
        if steps > t.nodes.len() {
            err = Some(derr("malformed Attr chunk"));
            done = true;
        } else {
            match &t.nodes[cur as usize] {
                etf::EtfNode::Nil => done = true,
                etf::EtfNode::Cons { head, tail } => {
                    match scan_attribute(&t, *head, atoms, &mut on_load, &mut nifs) {
                        Ok(()) => cur = *tail,
                        Err(e) => {
                            err = Some(e);
                            done = true;
                        }
                    }
                }
                _ => {
                    err = Some(derr("malformed Attr chunk"));
                    done = true;
                }
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok((on_load, nifs)),
    }
}

fn to_vec(d: Option<&[u8]>) -> Vec<u8> {
    let mut v = Vec::new();
    if let Some(s) = d {
        let mut i = 0;
        while i < s.len() {
            v.push(s[i]);
            i += 1;
        }
    }
    v
}

/// Take the `Attr` and `CInf` chunks out of a decoded module (`compile_program` keeps them for
/// module reflection; nothing after decoding reads them from the module): the module afterwards
/// has both chunks empty and is otherwise unchanged (`proofs/BeamcProofs/Frontend/StripReflection.lean`).
#[allow(clippy::mem_replace_with_default)]
pub fn take_reflection_chunks(module: &mut BeamModule) -> (Vec<u8>, Vec<u8>) {
    let attr = core::mem::replace(&mut module.attr_chunk, Vec::new());
    let cinf = core::mem::replace(&mut module.cinf_chunk, Vec::new());
    (attr, cinf)
}

/// Decode an OTP 29 `.beam` IFF file into a validated `BeamModule`: `decode_module_raw`, then
/// `validate::validate_module` on its result. Kept as these two steps so that "decoded" implies
/// "validated" by one bind (the Lean proofs about `validate_module` rely on it).
pub fn decode_module(bytes: &[u8]) -> Result<BeamModule, CompileError> {
    let module = decode_module_raw(bytes)?;
    validate::validate_module(&module)?;
    Ok(module)
}

/// The fragment check of the certified build (`compile_program_with` calls it on the decoded
/// modules before lifting; it checks only when `certified`): structure the reference semantics
/// relies on that `decode_module` does not demand of every module (`validate::check_fragment`).
/// Fail-closed: a module outside the checked fragment is a `CompileError`, never a miscompile.
/// The flag is a parameter, not a branch in the caller, so that the caller's extraction keeps one
/// copy of the pipeline after it.
pub fn check_fragment(modules: &[BeamModule], certified: bool) -> Result<(), CompileError> {
    let mut err: Option<CompileError> = None;
    let mut i = 0;
    while certified && i < modules.len() {
        match validate::check_fragment(&modules[i]) {
            Ok(()) => i += 1,
            Err(e) => {
                err = Some(e);
                i = modules.len();
            }
        }
    }
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// Parse the chunks of a `.beam` file into a `BeamModule`, without `validate_module`.
fn decode_module_raw(bytes: &[u8]) -> Result<BeamModule, CompileError> {
    let chunks = split_chunks(bytes)?;
    let atoms = parse_atoms(bytes, &chunks)?;
    let code_data = match chunk_data(bytes, chunks.code) {
        Some(c) => c,
        None => return Err(derr("missing Code chunk")),
    };
    if chunks.impt.is_none() || chunks.expt.is_none() {
        return Err(derr("missing ImpT/ExpT chunk"));
    }
    let (code, max_opcode, label_count, function_count, code_format) =
        parse_code(code_data, chunks.line.is_some())?;
    let exports = parse_exports(chunk_data(bytes, chunks.expt), &atoms)?;
    let locals = parse_exports(chunk_data(bytes, chunks.loct), &atoms)?;
    let imports = parse_imports(chunk_data(bytes, chunks.impt), &atoms)?;
    let funs = parse_funs(chunk_data(bytes, chunks.funt), &atoms)?;
    let literals = parse_literals(chunk_data(bytes, chunks.litt))?;
    let (lines, line_files) = parse_lines(chunk_data(bytes, chunks.line), &atoms[0])?;
    let records = parse_records(chunk_data(bytes, chunks.recs), &atoms)?;
    let meta_chunk = to_vec(chunk_data(bytes, chunks.meta));
    let attr_chunk = to_vec(chunk_data(bytes, chunks.attr));
    let cinf_chunk = to_vec(chunk_data(bytes, chunks.cinf));
    if !meta_chunk.is_empty() {
        etf::decode_etf(&meta_chunk)?;
    }
    if !cinf_chunk.is_empty() {
        etf::decode_etf(&cinf_chunk)?;
    }
    let (on_load, nifs) = scan_attributes(&attr_chunk, &atoms)?;
    let on_load = match on_load {
        Some(entry) => Some(entry),
        None => code_on_load(&code),
    };
    let module = BeamModule {
        name: atoms[0].clone(),
        atoms,
        exports,
        imports,
        funs,
        literals,
        records,
        lines,
        type_chunk: to_vec(chunk_data(bytes, chunks.type_)),
        code,
        max_opcode,
        label_count,
        function_count,
        locals,
        strings: to_vec(chunk_data(bytes, chunks.strt)),
        line_files,
        meta_chunk,
        attr_chunk,
        cinf_chunk,
        on_load,
        nifs,
        code_format,
    };
    Ok(module)
}

/// OTP emits an on_load instruction in the function instead of a module attribute.
fn code_on_load(code: &[BeamInstr]) -> Option<(u32, u32)> {
    let mut func_info = code.len();
    let mut found = false;
    let mut i = 0;
    while i < code.len() && !found {
        let opcode = code[i].opcode;
        if opcode == opcodes::OP_FUNC_INFO {
            func_info = i;
        } else if opcode == opcodes::OP_ON_LOAD && func_info < i {
            found = true;
        }
        i += 1;
    }
    if !found {
        return None;
    }
    let args = &code[func_info].args;
    match (&args[1], &args[2]) {
        (BeamArg::Atom(fun), BeamArg::Unsigned(arity)) => Some((*fun, *arity as u32)),
        _ => None,
    }
}

/// Whether `a` is a valid BEAM source operand (register or literal value).
pub(crate) fn is_source_arg(a: &BeamArg) -> bool {
    matches!(
        a,
        BeamArg::XReg(_)
            | BeamArg::YReg(_)
            | BeamArg::TypedReg { .. }
            | BeamArg::Atom(_)
            | BeamArg::Nil
            | BeamArg::LiteralInt(_)
            | BeamArg::BigInt(_)
            | BeamArg::LiteralRef(_)
            | BeamArg::FloatBits(_)
            | BeamArg::Char(_)
    )
}

#[cfg(test)]
mod source_arg_tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn source_arg_classification_covers_all_variants() {
        let sources = [
            BeamArg::XReg(0),
            BeamArg::YReg(1),
            BeamArg::TypedReg { reg: 2, is_y: false, type_idx: 0 },
            BeamArg::Atom(1),
            BeamArg::Nil,
            BeamArg::LiteralInt(-7),
            BeamArg::BigInt(vec![1, 2]),
            BeamArg::LiteralRef(0),
            BeamArg::FloatBits(0x3ff0_0000_0000_0000),
            BeamArg::Char(b'a' as u32),
        ];
        for arg in &sources {
            assert!(is_source_arg(arg), "expected source: {arg:?}");
        }
        let non_sources = [
            BeamArg::FReg(0),
            BeamArg::Label(1),
            BeamArg::List(vec![]),
            BeamArg::AllocList(vec![(0, 2)]),
            BeamArg::Unsigned(3),
        ];
        for arg in &non_sources {
            assert!(!is_source_arg(arg), "expected non-source: {arg:?}");
        }
    }
}
