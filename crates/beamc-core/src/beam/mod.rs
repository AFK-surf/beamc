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
    /// `-on_load(F/A)` function from `Attr` (`F` = 0-based atom index).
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
    /// `i` tag: integer outside `i64`; minimal big-endian two's-complement bytes.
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

struct RawChunks<'a> {
    atu8: Option<&'a [u8]>,
    atom: Option<&'a [u8]>,
    code: Option<&'a [u8]>,
    impt: Option<&'a [u8]>,
    expt: Option<&'a [u8]>,
    loct: Option<&'a [u8]>,
    funt: Option<&'a [u8]>,
    strt: Option<&'a [u8]>,
    litt: Option<&'a [u8]>,
    line: Option<&'a [u8]>,
    recs: Option<&'a [u8]>,
    meta: Option<&'a [u8]>,
    attr: Option<&'a [u8]>,
    cinf: Option<&'a [u8]>,
    type_: Option<&'a [u8]>,
}

fn set_chunk<'a>(slot: &mut Option<&'a [u8]>, data: &'a [u8]) -> Result<(), CompileError> {
    if slot.is_some() {
        return Err(derr("duplicate chunk"));
    }
    *slot = Some(data);
    Ok(())
}

fn split_chunks(bytes: &[u8]) -> Result<RawChunks<'_>, CompileError> {
    if bytes.len() < 12 || &bytes[0..4] != b"FOR1" || &bytes[8..12] != b"BEAM" {
        return Err(derr("invalid FOR1/BEAM header"));
    }
    let form_len = ((bytes[4] as usize) << 24)
        | ((bytes[5] as usize) << 16)
        | ((bytes[6] as usize) << 8)
        | (bytes[7] as usize);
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
    let mut pos = 12;
    while pos < end {
        if end - pos < 8 {
            return Err(rd_err("truncated chunk header", pos));
        }
        let id = &bytes[pos..pos + 4];
        let len = ((bytes[pos + 4] as usize) << 24)
            | ((bytes[pos + 5] as usize) << 16)
            | ((bytes[pos + 6] as usize) << 8)
            | (bytes[pos + 7] as usize);
        let data_start = pos + 8;
        if len > end - data_start {
            return Err(rd_err("chunk size exceeds container", pos));
        }
        let data = &bytes[data_start..data_start + len];
        if id == b"AtU8" {
            set_chunk(&mut chunks.atu8, data)?;
        } else if id == b"Atom" {
            set_chunk(&mut chunks.atom, data)?;
        } else if id == b"Code" {
            set_chunk(&mut chunks.code, data)?;
        } else if id == b"ImpT" {
            set_chunk(&mut chunks.impt, data)?;
        } else if id == b"ExpT" {
            set_chunk(&mut chunks.expt, data)?;
        } else if id == b"LocT" {
            set_chunk(&mut chunks.loct, data)?;
        } else if id == b"FunT" {
            set_chunk(&mut chunks.funt, data)?;
        } else if id == b"StrT" {
            set_chunk(&mut chunks.strt, data)?;
        } else if id == b"LitT" {
            set_chunk(&mut chunks.litt, data)?;
        } else if id == b"Line" {
            set_chunk(&mut chunks.line, data)?;
        } else if id == b"Recs" {
            set_chunk(&mut chunks.recs, data)?;
        } else if id == b"Meta" {
            set_chunk(&mut chunks.meta, data)?;
        } else if id == b"Attr" {
            set_chunk(&mut chunks.attr, data)?;
        } else if id == b"CInf" {
            set_chunk(&mut chunks.cinf, data)?;
        } else if id == b"Type" {
            set_chunk(&mut chunks.type_, data)?;
        }
        // Other chunks (Dbgi, DbgB, Docs, ExCk, ...) carry no semantics for AOT compilation.
        let padded = (len + 3) & !3usize;
        let next = data_start + padded;
        pos = if next > end { end } else { next };
    }
    Ok(chunks)
}

fn parse_atoms(chunks: &RawChunks) -> Result<Vec<String>, CompileError> {
    let (data, utf8) = match (chunks.atu8, chunks.atom) {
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
    let mut i = 0;
    while i < count {
        let len = if compact {
            match read_arg(&mut r, 0)? {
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
        let s = if utf8 {
            let mut v = Vec::with_capacity(len);
            let mut k = 0;
            while k < raw.len() {
                v.push(raw[k]);
                k += 1;
            }
            match String::from_utf8(v) {
                Ok(s) => s,
                Err(_) => return Err(rd_err("atom is not valid UTF-8", r.pos)),
            }
        } else {
            etf::latin1_to_string(raw)
        };
        atoms.push(s);
        i += 1;
    }
    Ok(atoms)
}

fn atom_ref(raw: u32, atoms: &[String]) -> Result<u32, CompileError> {
    if raw == 0 || raw as usize > atoms.len() {
        return Err(derr_n("atom index out of range", raw as u64));
    }
    Ok(raw - 1)
}

fn parse_triples(data: &[u8], atoms: &[String]) -> Result<Vec<(u32, u32, u32)>, CompileError> {
    let mut r = Reader::new(data);
    let n = r.u32()? as usize;
    if n > r.remaining() / 12 {
        return Err(derr("table count exceeds chunk size"));
    }
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        let a = r.u32()?;
        let b = r.u32()?;
        let c = r.u32()?;
        out.push((a, b, c));
        i += 1;
    }
    let _ = atoms;
    Ok(out)
}

fn parse_exports(data: Option<&[u8]>, atoms: &[String]) -> Result<Vec<ExportEntry>, CompileError> {
    let mut out = Vec::new();
    if let Some(d) = data {
        let t = parse_triples(d, atoms)?;
        let mut i = 0;
        while i < t.len() {
            out.push(ExportEntry {
                fun_atom: atom_ref(t[i].0, atoms)?,
                arity: t[i].1,
                label: t[i].2,
            });
            i += 1;
        }
    }
    Ok(out)
}

fn parse_imports(data: Option<&[u8]>, atoms: &[String]) -> Result<Vec<ImportEntry>, CompileError> {
    let mut out = Vec::new();
    if let Some(d) = data {
        let t = parse_triples(d, atoms)?;
        let mut i = 0;
        while i < t.len() {
            out.push(ImportEntry {
                mod_atom: atom_ref(t[i].0, atoms)?,
                fun_atom: atom_ref(t[i].1, atoms)?,
                arity: t[i].2,
            });
            i += 1;
        }
    }
    Ok(out)
}

fn parse_funs(data: Option<&[u8]>, atoms: &[String]) -> Result<Vec<FunEntry>, CompileError> {
    let mut out = Vec::new();
    if let Some(d) = data {
        let mut r = Reader::new(d);
        let n = r.u32()? as usize;
        if n > r.remaining() / 24 {
            return Err(derr("FunT count exceeds chunk size"));
        }
        let mut i = 0;
        while i < n {
            let f = r.u32()?;
            let arity = r.u32()?;
            let label = r.u32()?;
            let index = r.u32()?;
            let num_free = r.u32()?;
            let old_uniq = r.u32()?;
            if num_free > arity {
                return Err(derr("FunT entry has more free variables than arity"));
            }
            out.push(FunEntry {
                fun_atom: atom_ref(f, atoms)?,
                arity,
                label,
                index,
                num_free,
                old_uniq,
            });
            i += 1;
        }
    }
    Ok(out)
}

fn parse_literals(data: Option<&[u8]>) -> Result<Vec<Vec<u8>>, CompileError> {
    let mut out = Vec::new();
    let d = match data {
        Some(d) => d,
        None => return Ok(out),
    };
    let mut r = Reader::new(d);
    let uncompressed_size = r.u32()? as usize;
    let rest = r.take(r.remaining())?;
    let owned: Vec<u8>;
    let table: &[u8] = if uncompressed_size == 0 {
        rest
    } else {
        if uncompressed_size > (1usize << 30) {
            return Err(derr("LitT declared size too large"));
        }
        owned = inflate::zlib_decompress(rest, uncompressed_size)?;
        &owned
    };
    let mut t = Reader::new(table);
    let n = t.u32()? as usize;
    if n > t.remaining() / 4 {
        return Err(derr("LitT count exceeds chunk size"));
    }
    let mut i = 0;
    while i < n {
        let sz = t.u32()? as usize;
        let bytes = t.take(sz)?;
        let mut v = Vec::with_capacity(sz);
        let mut k = 0;
        while k < bytes.len() {
            v.push(bytes[k]);
            k += 1;
        }
        out.push(v);
        i += 1;
    }
    if !t.at_end() {
        return Err(derr("trailing bytes in LitT"));
    }
    Ok(out)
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
    let mut got: u64 = 0;
    while got < num_lines {
        let at = r.pos;
        match read_arg(&mut r, 0)? {
            BeamArg::Atom(f) => {
                // `a`-tagged file index (1-based atom decoding turned it into f = idx - 1).
                cur_file = f + 1;
            }
            BeamArg::Nil => {
                cur_file = 0;
            }
            BeamArg::LiteralInt(l) => {
                if l < 0 || l > u32::MAX as i64 {
                    return Err(rd_err("invalid line number", at));
                }
                lines.push(LineEntry {
                    file_idx: cur_file,
                    line: l as u32,
                });
                got += 1;
            }
            _ => return Err(rd_err("invalid Line item", at)),
        }
    }
    let mut k = 0;
    while k < num_fnames {
        let len = r.u16()? as usize;
        let raw = r.take(len)?;
        let mut v = Vec::with_capacity(len);
        let mut j = 0;
        while j < raw.len() {
            v.push(raw[j]);
            j += 1;
        }
        match String::from_utf8(v) {
            Ok(s) => files.push(s),
            Err(_) => return Err(derr("Line file name is not valid UTF-8")),
        }
        k += 1;
    }
    let mut i = 0;
    while i < lines.len() {
        if lines[i].file_idx as usize >= files.len() {
            return Err(derr("Line item references unknown file"));
        }
        i += 1;
    }
    Ok((lines, files))
}

/// Field names and optional defaults of one `Recs` entry (`[Name, Default, ...]`).
fn parse_record_fields(
    list: &[BeamArg],
    atoms: &[String],
    at: usize,
) -> Result<(Vec<u32>, Vec<Option<BeamArg>>), CompileError> {
    let mut field_atoms = Vec::with_capacity(list.len() / 2);
    let mut field_defaults = Vec::with_capacity(list.len() / 2);
    let mut j = 0;
    while j + 1 < list.len() {
        match list[j] {
            BeamArg::Atom(a) if (a as usize) < atoms.len() => field_atoms.push(a),
            _ => return Err(rd_err("Recs field name must be an atom", at)),
        }
        let dv = match &list[j + 1] {
            BeamArg::Unsigned(0) => None,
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
        field_defaults.push(dv);
        j += 2;
    }
    Ok((field_atoms, field_defaults))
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
    let mut i = 0;
    while i < n {
        let at = r.pos;
        let opc = r.u8()?;
        if opc as u16 != opcodes::OP_CALL_LAST {
            return Err(rd_err("Recs entry must be encoded as call_last", at));
        }
        let name = read_arg(&mut r, 0)?;
        let exp = read_arg(&mut r, 0)?;
        let fields = read_arg(&mut r, 0)?;
        let name_atom = match name {
            BeamArg::Atom(a) if (a as usize) < atoms.len() => a,
            _ => return Err(rd_err("Recs record name must be an atom", at)),
        };
        let exported = match exp {
            BeamArg::Atom(a) if (a as usize) < atoms.len() => {
                if atoms[a as usize] == "true" {
                    true
                } else if atoms[a as usize] == "false" {
                    false
                } else {
                    return Err(rd_err("Recs exported flag must be a boolean", at));
                }
            }
            _ => return Err(rd_err("Recs exported flag must be a boolean", at)),
        };
        let list = match fields {
            BeamArg::List(l) => l,
            _ => return Err(rd_err("Recs field list missing", at)),
        };
        if list.len() % 2 != 0 {
            return Err(rd_err("Recs field list must have key/value pairs", at));
        }
        let (field_atoms, field_defaults) = parse_record_fields(&list, atoms, at)?;
        seen_fields += field_atoms.len() as u64;
        out.push(NativeRecordDef {
            name_atom,
            exported,
            field_atoms,
            field_defaults,
        });
        i += 1;
    }
    if seen_fields != total_fields {
        return Err(derr("Recs field count mismatch"));
    }
    Ok(out)
}

/// Read `n` compact-term operands.
fn read_args(r: &mut Reader, n: u8) -> Result<Vec<BeamArg>, CompileError> {
    let mut args = Vec::with_capacity(n as usize);
    let mut k = 0;
    while k < n {
        args.push(read_arg(r, 0)?);
        k += 1;
    }
    Ok(args)
}

fn parse_code(data: &[u8]) -> Result<(Vec<BeamInstr>, u32, u32, u32, u32), CompileError> {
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
    let mut ended = false;
    while !ended {
        if r.at_end() {
            return Err(derr("Code chunk ends without int_code_end"));
        }
        let at = r.pos;
        let opc = r.u8()? as u32;
        let info = match opcodes::op_info(opc) {
            Some(i) => i,
            None => return Err(rd_err("unknown opcode", at)),
        };
        if opc > max_opcode {
            return Err(rd_err("opcode exceeds Code header max_opcode", at));
        }
        let args = read_args(&mut r, info.arity)?;
        code.push(BeamInstr {
            opcode: opc as u16,
            args,
        });
        if opc as u16 == opcodes::OP_INT_CODE_END {
            ended = true;
        }
    }
    // Only alignment padding may follow int_code_end.
    while !r.at_end() {
        if r.u8()? != 0 {
            return Err(rd_err("non-padding bytes after int_code_end", r.pos - 1));
        }
    }
    Ok((code, max_opcode, label_count, function_count, format))
}

fn find_atom(atoms: &[String], name: &str) -> Option<u32> {
    let mut i = 0;
    while i < atoms.len() {
        if atoms[i] == name {
            return Some(i as u32);
        }
        i += 1;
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
    let mut done = false;
    while !done {
        steps += 1;
        if steps > t.nodes.len() {
            return Err(derr("malformed attribute list"));
        }
        match &t.nodes[cur as usize] {
            etf::EtfNode::Nil => done = true,
            etf::EtfNode::Cons { head, tail } => {
                if let etf::EtfNode::Tuple(el) = &t.nodes[*head as usize] {
                    if el.len() == 2 {
                        if let (etf::EtfNode::Atom(f), etf::EtfNode::Int(a)) =
                            (&t.nodes[el[0] as usize], &t.nodes[el[1] as usize])
                        {
                            if *a >= 0 && *a <= 255 {
                                if let Some(fi) = find_atom(atoms, f) {
                                    out.push((fi, *a as u32));
                                }
                            }
                        }
                    }
                }
                cur = *tail;
            }
            _ => return Err(derr("malformed attribute list")),
        }
    }
    Ok(())
}

/// `(on_load, nifs)` extracted from the `Attr` chunk.
type AttrScan = (Option<(u32, u32)>, Vec<(u32, u32)>);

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
    let mut done = false;
    while !done {
        steps += 1;
        if steps > t.nodes.len() {
            return Err(derr("malformed Attr chunk"));
        }
        match &t.nodes[cur as usize] {
            etf::EtfNode::Nil => done = true,
            etf::EtfNode::Cons { head, tail } => {
                if let etf::EtfNode::Tuple(el) = &t.nodes[*head as usize] {
                    if el.len() == 2 {
                        if let etf::EtfNode::Atom(k) = &t.nodes[el[0] as usize] {
                            if k == "on_load" {
                                let mut v = Vec::new();
                                fa_list(&t, el[1], atoms, &mut v)?;
                                if !v.is_empty() {
                                    on_load = Some(v[0]);
                                }
                            } else if k == "nifs" {
                                fa_list(&t, el[1], atoms, &mut nifs)?;
                            }
                        }
                    }
                }
                cur = *tail;
            }
            _ => return Err(derr("malformed Attr chunk")),
        }
    }
    Ok((on_load, nifs))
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

/// Decode an OTP 29 `.beam` IFF file into a validated `BeamModule`.
pub fn decode_module(bytes: &[u8]) -> Result<BeamModule, CompileError> {
    let chunks = split_chunks(bytes)?;
    let atoms = parse_atoms(&chunks)?;
    let code_data = match chunks.code {
        Some(c) => c,
        None => return Err(derr("missing Code chunk")),
    };
    if chunks.impt.is_none() || chunks.expt.is_none() {
        return Err(derr("missing ImpT/ExpT chunk"));
    }
    let (code, max_opcode, label_count, function_count, code_format) = parse_code(code_data)?;
    let exports = parse_exports(chunks.expt, &atoms)?;
    let locals = parse_exports(chunks.loct, &atoms)?;
    let imports = parse_imports(chunks.impt, &atoms)?;
    let funs = parse_funs(chunks.funt, &atoms)?;
    let literals = parse_literals(chunks.litt)?;
    let (lines, line_files) = parse_lines(chunks.line, &atoms[0])?;
    let records = parse_records(chunks.recs, &atoms)?;
    let meta_chunk = to_vec(chunks.meta);
    let attr_chunk = to_vec(chunks.attr);
    let cinf_chunk = to_vec(chunks.cinf);
    if !meta_chunk.is_empty() {
        etf::decode_etf(&meta_chunk)?;
    }
    if !cinf_chunk.is_empty() {
        etf::decode_etf(&cinf_chunk)?;
    }
    let (on_load, nifs) = scan_attributes(&attr_chunk, &atoms)?;
    let module = BeamModule {
        name: atoms[0].clone(),
        atoms,
        exports,
        imports,
        funs,
        literals,
        records,
        lines,
        type_chunk: to_vec(chunks.type_),
        code,
        max_opcode,
        label_count,
        function_count,
        locals,
        strings: to_vec(chunks.strt),
        line_files,
        meta_chunk,
        attr_chunk,
        cinf_chunk,
        on_load,
        nifs,
        code_format,
    };
    validate::validate_module(&module)?;
    Ok(module)
}
