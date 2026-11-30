//! Pure Rust AArch64 (Linux AAPCS64 & macOS Darwin AAPCS64) machine code encoder.

use alloc::vec::Vec;
use crate::encode::CompiledProgram;
use crate::mach::PhysMachProgram;
use crate::{CompileError, Target};

pub fn encode(prog: &PhysMachProgram, target: Target) -> Result<CompiledProgram, CompileError> {
    let mut text = Vec::new();
    let mut i = 0;
    while i < prog.functions.len() {
        // Minimal AArch64 `ret` (`0xD65F03C0` little-endian) stub for skeleton compilation.
        let ret_word: u32 = 0xD65F_03C0;
        let bytes = ret_word.to_le_bytes();
        text.extend_from_slice(&bytes);
        i += 1;
    }
    Ok(CompiledProgram {
        target,
        atom_table: prog.atom_table.clone(),
        text,
        relocs: Vec::new(),
        funcs: Vec::new(),
        stack_maps: Vec::new(),
        pcln: Vec::new(),
    })
}
