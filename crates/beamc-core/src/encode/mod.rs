//! V7: Pure Rust x86-64 & AArch64 machine code encoders + metadata tables (Track 2: opus-backend).

pub mod aarch64;
pub mod x86_64;

use alloc::string::String;
use alloc::vec::Vec;
use crate::abi::{PclnEntry, StackMapEntry};
use crate::mach::PhysMachProgram;
use crate::{CompileError, Target};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelocKind {
    X86PcRel32,
    AArch64Call26,
    Abs64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Relocation {
    pub offset: u32,
    pub symbol: String,
    pub kind: RelocKind,
    pub addend: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledFunc {
    pub symbol: String,
    pub mod_atom: u32,
    pub fun_atom: u32,
    pub arity: u16,
    pub text_offset: u32,
    pub text_len: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledProgram {
    pub target: Target,
    pub atom_table: Vec<String>,
    pub text: Vec<u8>,
    pub relocs: Vec<Relocation>,
    pub funcs: Vec<CompiledFunc>,
    pub stack_maps: Vec<StackMapEntry>,
    pub pcln: Vec<PclnEntry>,
}

pub fn encode_program(
    prog: &PhysMachProgram,
    target: Target,
) -> Result<CompiledProgram, CompileError> {
    match target {
        Target::LinuxX86_64 => x86_64::encode(prog),
        Target::LinuxAArch64 | Target::MacOSAArch64 => aarch64::encode(prog, target),
    }
}
