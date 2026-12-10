#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod abi;
pub mod beam;
pub mod beam_md5;
pub mod encode;
pub mod lower_rt;
pub mod mach;
pub mod mach_verify;
pub mod ssa_sym;
pub mod md5;
pub mod module_reflection;
pub mod opt;
pub mod opt_verify;
pub mod ssa;
pub mod witness;

use alloc::string::String;
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Target {
    LinuxX86_64,
    LinuxAArch64,
    MacOSAArch64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompileError {
    pub stage: &'static str,
    pub message: String,
}

impl CompileError {
    pub fn new(stage: &'static str, message: String) -> Self {
        Self { stage, message }
    }
}

/// Top-level verified compilation pipeline (V1 -> V7) for a closed-world program.
pub fn compile_program(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
) -> Result<encode::CompiledProgram, CompileError> {
    let mut modules = Vec::with_capacity(raw_modules.len());
    let mut reflection = Vec::with_capacity(raw_modules.len());
    let mut i = 0;
    while i < raw_modules.len() {
        let raw = raw_modules[i];
        let mut module = beam::decode_module(raw)?;
        // The only change reflection makes to the module (`stripReflection` in the proofs);
        // `from_parts` reads it only.
        let (attributes, compile) = beam::take_reflection_chunks(&mut module);
        reflection.push(module_reflection::ModuleReflection::from_parts(
            &module, attributes, compile, raw,
        ));
        modules.push(module);
        i += 1;
    }
    let beam_prog = beam::BeamProgram { modules };
    let core_ssa = ssa::lift_program(&beam_prog)?;
    let opt_ssa = opt::optimize_program(&core_ssa, program_witness)?;
    let low_ssa = lower_rt::lower_program(&opt_ssa, target)?;
    let extra_external = module_reflection::reflected_fun_ids_for_low(&low_ssa, &reflection);
    let mach_prog = mach::select_and_validate_with_external(
        &low_ssa,
        target,
        &program_witness.regalloc,
        &extra_external,
    )?;
    let mut program = encode::encode_program(&mach_prog, target)?;
    module_reflection::attach(&mut program, reflection)?;
    Ok(program)
}

pub mod abi_names;
