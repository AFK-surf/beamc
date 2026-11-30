//! `beamc-driver` library: object writers (ELF64 / Mach-O), CAS build cache and native linking.

pub mod cas;
pub mod link;
pub mod obj_elf;
pub mod obj_macho;

use beamc_core::encode::CompiledProgram;
use beamc_core::ssa::SsaProgram;
use beamc_core::witness::ProgramWitness;
use beamc_core::{CompileError, Target};

/// Serialize a compiled program in the target's native relocatable object format.
pub fn write_object(p: &CompiledProgram) -> Result<Vec<u8>, String> {
    match p.target {
        Target::LinuxX86_64 | Target::LinuxAArch64 => obj_elf::write_elf(p),
        Target::MacOSAArch64 => obj_macho::write_macho(p),
    }
}

/// Backend-only pipeline (V4 → V7) for an already lifted/optimized `SsaProgram`.
pub fn compile_ssa(
    prog: &SsaProgram,
    target: Target,
    witness: &ProgramWitness,
) -> Result<CompiledProgram, CompileError> {
    let low = beamc_core::lower_rt::lower_program(prog, target)?;
    let mach = beamc_core::mach::select_and_validate(&low, target, &witness.regalloc)?;
    beamc_core::encode::encode_program(&mach, target)
}

pub fn parse_target(s: &str) -> Option<Target> {
    match s {
        "linux-x86_64" | "x86_64-linux" => Some(Target::LinuxX86_64),
        "linux-aarch64" | "aarch64-linux" => Some(Target::LinuxAArch64),
        "macos-aarch64" | "aarch64-macos" | "arm64-macos" => Some(Target::MacOSAArch64),
        _ => None,
    }
}

pub fn object_extension(_t: Target) -> &'static str {
    "o"
}
