//! What crossed the production ends in one certified run of `compile_program_with`, and its result:
//! the data `scripts/orch-diff.py` gives to the extracted orchestration
//! (`proofs/DiffFuzzMain/OrchRunner.lean`) to run on, and compares its answers with (`U-ORCH-GLUE`). A
//! tool's view: the certified build is `compile_program_certified`, and nothing here is on its path.

use crate::{
    beam, build_mode, certfmt, compile_program_with, encode, lower_rt, mach, module_reflection, ssa, witness, CompileError,
    PipelineEnds, ProductionEnds, SliceModules, Target,
};
use crate::abi_names::tables::LocalFunEntry;
use alloc::string::String;
use alloc::vec::Vec;
use core::mem::{offset_of, size_of};

/// A change to what the ends hand back, which a sound orchestration refuses (each check of
/// `finish_checked` it is meant for is named).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Change {
    None,
    /// A flipped bit in the first code byte (`verify_encoded_layout_certified`).
    Text,
    /// The last code relocation dropped (the same).
    Reloc,
    /// The first stack map's return address moved (the same).
    StackMap,
    /// An atom of the image renamed (`finish_checked`'s comparison with the selected program's).
    Atom,
    /// The encoder's error in place of its image.
    EncodeError,
    /// A byte of the reflection tail flipped at its end (`reflection_agrees`, when it is read).
    Tail,
    /// The reflection data's error in place of it.
    ReflectionError,
    /// The free count of the tail's last local fun row changed (`check_local_funs`). The tail has rows only with
    /// CUT-SWITCH: the strict linear check refuses a `MakeFun`.
    FunRow,
}

pub const CHANGES: [Change; 9] = [
    Change::None,
    Change::Text,
    Change::Reloc,
    Change::StackMap,
    Change::Atom,
    Change::EncodeError,
    Change::Tail,
    Change::ReflectionError,
    Change::FunRow,
];

type Encoded = Result<(encode::CompiledProgram, encode::EncodeWitness), CompileError>;
type Reflected = Result<(Vec<String>, Vec<u8>, bool), CompileError>;

/// One run: each end's inputs and answer in the order `compile_program_with` called them, and what
/// it returned.
#[derive(Debug, Clone)]
pub struct OrchTrace {
    /// Per module: the attribute and compile-info chunks `take_reflection_chunks` gave.
    pub recorded: Vec<(Vec<u8>, Vec<u8>)>,
    pub extra: Option<Vec<ssa::FuncId>>,
    pub mach: Option<mach::PhysMachProgram>,
    pub encoded: Option<Encoded>,
    /// The image the reflection end was asked about: the validated one.
    pub validated: Option<encode::CompiledProgram>,
    pub reflected: Option<Reflected>,
    pub result: Result<encode::CompiledProgram, CompileError>,
}

struct TraceEnds {
    ends: ProductionEnds,
    change: Change,
    recorded: Vec<(Vec<u8>, Vec<u8>)>,
    extra: core::cell::RefCell<Option<Vec<ssa::FuncId>>>,
    mach: Option<mach::PhysMachProgram>,
    encoded: Option<Encoded>,
    validated: Option<encode::CompiledProgram>,
    reflected: Option<Reflected>,
}

fn refused() -> CompileError {
    CompileError::new("trace", String::from("the end refuses"))
}

impl PipelineEnds for TraceEnds {
    fn record(&mut self, module: &beam::BeamModule, attributes: Vec<u8>, compile: Vec<u8>, raw: &[u8]) {
        self.recorded.push((attributes.clone(), compile.clone()));
        self.ends.record(module, attributes, compile, raw);
    }

    fn extra_external(&self, low: &lower_rt::LowProgram) -> Vec<ssa::FuncId> {
        let extra = self.ends.extra_external(low);
        *self.extra.borrow_mut() = Some(extra.clone());
        extra
    }

    fn encode(&mut self, mach: &mach::PhysMachProgram, target: Target) -> Encoded {
        self.mach = Some(mach.clone());
        let mut encoded = self.ends.encode(mach, target);
        if self.change == Change::EncodeError {
            encoded = Err(refused());
        }
        if let Ok((out, _)) = &mut encoded {
            match self.change {
                Change::Text => out.text[0] ^= 1,
                Change::Reloc => {
                    let kept = out.relocs.len().saturating_sub(1);
                    out.relocs = out.relocs[..kept].to_vec();
                }
                Change::StackMap => {
                    if let Some(row) = out.stack_maps.first_mut() {
                        row.pc_offset += 1;
                    }
                }
                Change::Atom => {
                    if let Some(name) = out.atom_table.last_mut() {
                        name.push('x');
                    }
                }
                _ => {}
            }
        }
        self.encoded = Some(encoded.clone());
        encoded
    }

    fn reflection(&mut self, out: &encode::CompiledProgram) -> Reflected {
        self.validated = Some(out.clone());
        let mut reflected = self.ends.reflection(out);
        if self.change == Change::ReflectionError {
            reflected = Err(refused());
        }
        if let (Change::Tail, Ok((_, tail, _))) = (self.change, &mut reflected) {
            if let Some(byte) = tail.last_mut() {
                *byte ^= 1;
            }
        }
        if let (Change::FunRow, Ok((_, tail, true))) = (self.change, &mut reflected) {
            let free = tail.len() - size_of::<LocalFunEntry>() + offset_of!(LocalFunEntry, num_free);
            tail[free] ^= 1;
        }
        self.reflected = Some(reflected.clone());
        reflected
    }
}

/// The certified build of `raw_modules` with the production ends' answers recorded, `change` made to
/// them first; with `cut_certs`, the one with CUT-SWITCH on these certificates.
pub fn trace_certified(raw_modules: &[&[u8]], cut_certs: Option<&[certfmt::Cert]>, change: Change) -> OrchTrace {
    let mode = match cut_certs {
        None => build_mode::CERTIFIED_BUILD,
        Some(_) => build_mode::with_cut_switch(build_mode::CERTIFIED_BUILD),
    };
    let cut_certs = cut_certs.unwrap_or_default().to_vec();
    let mut ends = TraceEnds {
        ends: ProductionEnds { reflection: Vec::<module_reflection::ModuleReflection>::new(), plain: true },
        change,
        recorded: Vec::new(),
        extra: core::cell::RefCell::new(None),
        mach: None,
        encoded: None,
        validated: None,
        reflected: None,
    };
    let result = compile_program_with(
        &SliceModules(raw_modules),
        Target::LinuxX86_64,
        &witness::ProgramWitness { cut_certs, ..Default::default() },
        mode,
        &mut ends,
    );
    OrchTrace {
        recorded: ends.recorded,
        extra: ends.extra.into_inner(),
        mach: ends.mach,
        encoded: ends.encoded,
        validated: ends.validated,
        reflected: ends.reflected,
        result,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Unchanged, the trace's result is the certified build's image; every change to the encoder's
    /// image or either end's refusal is refused.
    #[test]
    fn the_trace_is_the_certified_build_and_changes_are_refused() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let image = crate::compile_program_certified(&[raw], Target::LinuxX86_64, &witness::ProgramWitness::default())
            .expect("certified")
            .program;
        for change in CHANGES {
            let trace = trace_certified(&[raw], None, change);
            assert_eq!(trace.recorded.len(), 1);
            assert!(trace.mach.is_some() && trace.encoded.is_some());
            match change {
                Change::None => assert_eq!(trace.result.as_ref(), Ok(&image)),
                // the tail's last byte may be data no check reads
                Change::Tail => {}
                // nor has it a local fun row
                Change::FunRow => assert_eq!(trace.result.as_ref(), Ok(&image)),
                _ => assert!(trace.result.is_err(), "{change:?} accepted"),
            }
        }
    }
}
