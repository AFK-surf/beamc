#![no_std]
#![forbid(unsafe_code)]

//! AOT Wasm backend for lowered BEAM SSA. Calls and suspensions keep BEAM
//! continuations in linear memory, while reducible regions use Wasm labels.

extern crate alloc;

mod cfg;
mod emit;
mod obj;
mod tables;

use alloc::vec::Vec;
use beamc_core::{lower_rt::LowProgram, CompileError};

pub use tables::{Bundle, CompileOptions, ModuleReflection, ReflectionFun, ReflectionMetadata, Tier};

pub fn compile_program(
    program: &LowProgram,
    modules: Vec<ModuleReflection>,
    options: &CompileOptions<'_>,
) -> Result<Vec<u8>, CompileError> {
    emit::compile(program, modules, options)
}
