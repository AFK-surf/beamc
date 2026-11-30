//! Pure Rust Linux x86-64 (System V AMD64) machine code encoder.

use alloc::vec::Vec;
use crate::encode::CompiledProgram;
use crate::mach::PhysMachProgram;
use crate::{CompileError, Target};

pub fn encode(prog: &PhysMachProgram) -> Result<CompiledProgram, CompileError> {
    let mut text = Vec::new();
    let mut i = 0;
    while i < prog.functions.len() {
        // Minimal `ret` stub (`0xC3`) for skeleton compilation; Track 2 replaces with full encoder.
        text.push(0xC3);
        i += 1;
    }
    Ok(CompiledProgram {
        target: Target::LinuxX86_64,
        atom_table: prog.atom_table.clone(),
        text,
        relocs: Vec::new(),
        funcs: Vec::new(),
        stack_maps: Vec::new(),
        pcln: Vec::new(),
    })
}
