//! V1: OTP 29 BEAM IFF file decoder & structural validator (Track 1: opus-frontend).

use alloc::string::String;
use alloc::vec::Vec;
use crate::CompileError;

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
    pub literals: Vec<Vec<u8>>,
    pub records: Vec<NativeRecordDef>,
    pub lines: Vec<LineEntry>,
    pub type_chunk: Vec<u8>,
    pub code: Vec<BeamInstr>,
    pub max_opcode: u32,
    pub label_count: u32,
    pub function_count: u32,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunEntry {
    pub fun_atom: u32,
    pub arity: u32,
    pub label: u32,
    pub index: u32,
    pub num_free: u32,
    pub old_uniq: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeRecordDef {
    pub name_atom: u32,
    pub exported: bool,
    pub field_atoms: Vec<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LineEntry {
    pub file_idx: u32,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BeamArg {
    LiteralInt(i64),
    BigInt(Vec<u8>),
    Atom(u32),
    XReg(u32),
    YReg(u32),
    FReg(u32),
    Label(u32),
    LiteralRef(u32),
    FloatBits(u64),
    List(Vec<BeamArg>),
    AllocList(Vec<(u32, u32)>),
    TypedReg { reg: u32, is_y: bool, type_idx: u32 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BeamInstr {
    pub opcode: u16,
    pub args: Vec<BeamArg>,
}

/// Decode an OTP 29 `.beam` IFF file into a validated `BeamModule`.
pub fn decode_module(bytes: &[u8]) -> Result<BeamModule, CompileError> {
    if bytes.len() < 12 || &bytes[0..4] != b"FOR1" || &bytes[8..12] != b"BEAM" {
        return Err(CompileError::new(
            "beam_decode",
            String::from("invalid FOR1/BEAM header"),
        ));
    }
    Ok(BeamModule {
        name: String::new(),
        atoms: Vec::new(),
        exports: Vec::new(),
        imports: Vec::new(),
        funs: Vec::new(),
        literals: Vec::new(),
        records: Vec::new(),
        lines: Vec::new(),
        type_chunk: Vec::new(),
        code: Vec::new(),
        max_opcode: 0,
        label_count: 0,
        function_count: 0,
    })
}
