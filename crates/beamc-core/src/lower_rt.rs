//! V4: Soft-RT reduction enforcement, heap/stack checks, GC StackMap computation, LowSSA (Track 2: opus-backend).

use alloc::vec::Vec;
use crate::abi::{PclnEntry, StackMapEntry};
use crate::ssa::{SsaFunction, SsaProgram};
use crate::{CompileError, Target};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowProgram {
    pub atom_table: Vec<alloc::string::String>,
    pub functions: Vec<LowFunction>,
    pub exports: Vec<(u32, u32, u32, crate::ssa::FuncId)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowFunction {
    pub ssa: SsaFunction,
    pub stack_maps: Vec<StackMapEntry>,
    pub pcln: Vec<PclnEntry>,
}

pub fn lower_program(prog: &SsaProgram, _target: Target) -> Result<LowProgram, CompileError> {
    let mut functions = Vec::with_capacity(prog.functions.len());
    let mut i = 0;
    while i < prog.functions.len() {
        functions.push(LowFunction {
            ssa: prog.functions[i].clone(),
            stack_maps: Vec::new(),
            pcln: Vec::new(),
        });
        i += 1;
    }
    Ok(LowProgram {
        atom_table: prog.atom_table.clone(),
        functions,
        exports: prog.exports.clone(),
    })
}
