#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod build_mode;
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

/// The raw `.beam` modules of one compilation, by index (`compile_program_with`'s input: a
/// slice of slices is outside the Aeneas subset, so the orchestration reads them through this).
pub(crate) trait RawModules {
    fn count(&self) -> usize;
    fn module(&self, i: usize) -> &[u8];
}

/// The non-extracted ends of the pipeline (`compile_program_with`): module reflection is kept
/// per module (`record`, given the chunks `beam::take_reflection_chunks` took out of it), names
/// the extra external functions instruction selection must keep (`extra_external`), and the
/// encoder plus `module_reflection::attach` produce the output (`finish`).
pub(crate) trait PipelineEnds<O> {
    fn record(&mut self, module: &beam::BeamModule, attributes: Vec<u8>, compile: Vec<u8>, raw: &[u8]);
    fn extra_external(&self, low: &lower_rt::LowProgram) -> Vec<ssa::FuncId>;
    fn finish(&mut self, mach: &mach::PhysMachProgram, target: Target) -> Result<O, CompileError>;
}

/// The orchestration of `compile_program` (extracted: the `orch` slice): decode every module,
/// take its reflection chunks (the only change to a decoded module), lift, optimize, lower,
/// select and validate, then the ends' `finish`. `mode` is the build mode (`build_mode`:
/// `0` production, `CERTIFIED_BUILD` the certified build the top theorems speak about).
/// In the certified build the optimizer does not run: the lifted program, checked by the
/// read-only `opt::wf::check_program`, goes to `lower_rt` unchanged. Lowering reads the mode
/// (`lower_rt::lower_program_mode`), and a certified build checks the lowered program again
/// (`recheck_lowered`).
pub(crate) fn compile_program_with<I: RawModules, E: PipelineEnds<O>, O>(
    inputs: &I,
    target: Target,
    program_witness: &witness::ProgramWitness,
    mode: u64,
    ends: &mut E,
) -> Result<O, CompileError> {
    let n = inputs.count();
    let mut modules = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        let raw = inputs.module(i);
        let mut module = beam::decode_module(raw)?;
        let (attributes, compile) = beam::take_reflection_chunks(&mut module);
        ends.record(&module, attributes, compile, raw);
        modules.push(module);
        i += 1;
    }
    beam::check_fragment(&modules, mode & build_mode::CERTIFIED != 0)?;
    let beam_prog = beam::BeamProgram { modules };
    let core_ssa = ssa::program::lift_program(&beam_prog)?;
    ssa::program::check_narrow(&beam_prog, &core_ssa, mode & build_mode::CERTIFIED != 0)?;
    // Certified build v0: the optimizer does not run (no pass hands over a hop yet). The
    // read-only IR contract check the optimizer starts with still runs, so the certified build
    // accepts no program the default build rejects there.
    let opt_ssa = if mode & build_mode::CERTIFIED != 0 {
        opt::wf::check_program(&core_ssa)?;
        core_ssa
    } else {
        opt::optimize_program(&core_ssa, program_witness)?
    };
    let low_ssa = lower_rt::lower_program_mode(&opt_ssa, target, mode)?;
    if mode & build_mode::CERTIFIED != 0 {
        recheck_lowered(&low_ssa)?;
    }
    let extra_external = ends.extra_external(&low_ssa);
    let mach_prog = mach::select_and_validate_with_external(
        &low_ssa,
        target,
        &program_witness.regalloc,
        &extra_external,
    )?;
    // Certified build: every function must be accepted by the strict linear checker
    // (`mach_verify::linear`), whose acceptance the F0 template lemmas assume (`Cert.WellFormed`,
    // the `*RowOk` mirrors; scoreboard SCOPE-VERIFY-LINEAR / VERIFY-LINEAR-ROWS).
    if mode & build_mode::CERTIFIED != 0 {
        let mc = mach::compute_match_ctx_params_with_external(&low_ssa, &extra_external);
        mach_verify::linear::check_program_strict(&low_ssa, target, &mach_prog, &mc)?;
    }
    ends.finish(&mach_prog, target)
}

/// Certified build: the lowered program passes the optimizer's checks again, per function
/// `opt::wf::check_function` (typing and dominance) and `ssa::verify::verify_code`, on a copy of
/// the lowered functions in `SsaProgram` form. The copy leaves the lowered program itself
/// untouched, so the stages after this one read exactly what `lower_program_mode` returned.
fn recheck_lowered(low: &lower_rt::LowProgram) -> Result<(), CompileError> {
    let n = low.functions.len();
    let mut functions = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        functions.push(low.functions[i].ssa.clone());
        i += 1;
    }
    let program = ssa::SsaProgram {
        atom_table: low.atom_table.clone(),
        functions,
        exports: low.exports.clone(),
        literals: low.literals.clone(),
        on_load: low.on_load.clone(),
        records: low.records.clone(),
    };
    recheck_program(&program)
}

fn recheck_program(p: &ssa::SsaProgram) -> Result<(), CompileError> {
    let mut k = 0;
    while k < p.functions.len() {
        opt::wf::check_function(p, k)?;
        if ssa::verify::verify_code(&p.functions[k]) != ssa::verify::VERIFY_OK {
            return Err(CompileError::new(
                "certified",
                String::from("lowered function fails ssa::verify"),
            ));
        }
        k += 1;
    }
    Ok(())
}

struct SliceModules<'a>(&'a [&'a [u8]]);

impl RawModules for SliceModules<'_> {
    fn count(&self) -> usize {
        self.0.len()
    }
    fn module(&self, i: usize) -> &[u8] {
        self.0[i]
    }
}

/// The production ends: `ModuleReflection`, `reflected_fun_ids_for_low`, `encode_program` and
/// `module_reflection::attach`.
struct ProductionEnds {
    reflection: Vec<module_reflection::ModuleReflection>,
}

impl PipelineEnds<encode::CompiledProgram> for ProductionEnds {
    fn record(&mut self, module: &beam::BeamModule, attributes: Vec<u8>, compile: Vec<u8>, raw: &[u8]) {
        self.reflection.push(module_reflection::ModuleReflection::from_parts(
            module, attributes, compile, raw,
        ));
    }
    fn extra_external(&self, low: &lower_rt::LowProgram) -> Vec<ssa::FuncId> {
        module_reflection::reflected_fun_ids_for_low(low, &self.reflection)
    }
    fn finish(
        &mut self,
        mach: &mach::PhysMachProgram,
        target: Target,
    ) -> Result<encode::CompiledProgram, CompileError> {
        let mut program = encode::encode_program(mach, target)?;
        module_reflection::attach(&mut program, core::mem::take(&mut self.reflection))?;
        Ok(program)
    }
}

/// Top-level verified compilation pipeline (V1 -> V7) for a closed-world program:
/// `compile_program_with` with the production ends, in production mode (`mode = 0`).
pub fn compile_program(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
) -> Result<encode::CompiledProgram, CompileError> {
    let mut ends = ProductionEnds { reflection: Vec::with_capacity(raw_modules.len()) };
    compile_program_with(&SliceModules(raw_modules), target, program_witness, 0, &mut ends)
}

/// The certified build (the mode the top theorems are stated at, `certifiedMode` in
/// `proofs/BeamcProofs/Top/Pipeline.lean`): `compile_program_with` with the production ends in
/// mode `CERTIFIED_BUILD`: the one public entry of the certified build, which the driver's
/// certified path (`--certified`) calls. The orchestration and its
/// ends are crate-private, so no caller can substitute other ends.
pub fn compile_program_certified(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
) -> Result<encode::CompiledProgram, CompileError> {
    let mut ends = ProductionEnds { reflection: Vec::with_capacity(raw_modules.len()) };
    compile_program_with(
        &SliceModules(raw_modules),
        target,
        program_witness,
        build_mode::CERTIFIED_BUILD,
        &mut ends,
    )
}

pub mod abi_names;

// The SSA->SSA certificate format and checker. Declared after every extracted item so that
// the extracted call graph and its line-numbered comments stay as they are.
pub mod certcheck;
pub mod certcheck_mach;
pub mod certcheck_word;
pub mod certfmt;

#[cfg(test)]
mod certified_build_tests {
    use super::*;

    /// Ends that keep the selected machine program instead of encoding it.
    struct MachEnds;

    impl PipelineEnds<mach::PhysMachProgram> for MachEnds {
        fn record(&mut self, _: &beam::BeamModule, _: Vec<u8>, _: Vec<u8>, _: &[u8]) {}
        fn extra_external(&self, _: &lower_rt::LowProgram) -> Vec<ssa::FuncId> {
            Vec::new()
        }
        fn finish(
            &mut self,
            mach: &mach::PhysMachProgram,
            _: Target,
        ) -> Result<mach::PhysMachProgram, CompileError> {
            Ok(mach.clone())
        }
    }

    /// The certified build is decode → take reflection chunks → lift → `wf` check → `lower_rt`
    /// in the certified mode (re-checked) → select → strict linear check: the optimizer is not on
    /// the path. The F0 sample is in the linear checker's fragment, so the result is the
    /// selection itself.
    #[test]
    fn certified_build_skips_the_optimizer() {
        // The narrow certified build accepts only the F0 fragment (`ssa::program::check_narrow`).
        let raws: [&[u8]; 1] = [include_bytes!("../../../tests/fixtures/f0/f0.beam")];
        let w = witness::ProgramWitness::default();
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let mut modules = Vec::new();
            for raw in raws {
                let mut m = beam::decode_module(raw).expect("decodes");
                let _ = beam::take_reflection_chunks(&mut m);
                modules.push(m);
            }
            let core_ssa = ssa::program::lift_program(&beam::BeamProgram { modules }).expect("lifts");
            opt::wf::check_program(&core_ssa).expect("wf");
            let low = lower_rt::lower_program_mode(&core_ssa, target, build_mode::CERTIFIED_BUILD)
                .expect("lowers");
            let expected =
                mach::select_and_validate_with_external(&low, target, &w.regalloc, &[]).expect("selects");
            let certified = compile_program_with(
                &SliceModules(&raws),
                target,
                &w,
                build_mode::CERTIFIED_BUILD,
                &mut MachEnds,
            )
            .expect("certified build compiles");
            assert_eq!(certified, expected);
        }
    }

    /// The narrow certified build refuses, fail-closed, a label reached by falling through
    /// (`NO-FALLTHROUGH`): f0 with the `return` before a label replaced by an allowlisted `line`.
    #[test]
    fn certified_build_refuses_a_fallthrough_into_a_label() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        ssa::program::check_narrow(&prog, &core_ssa, true).expect("f0 is narrow");
        let mut wide = prog.clone();
        let code = &mut wide.modules[0].code;
        let k = (1..code.len())
            .find(|&k| code[k].opcode == beam::opcodes::OP_LABEL && code[k - 1].opcode == beam::opcodes::OP_RETURN)
            .expect("a label after a return");
        code[k - 1] = beam::BeamInstr { opcode: beam::opcodes::OP_LINE, args: alloc::vec![beam::BeamArg::Unsigned(0)] };
        let refused = ssa::program::check_narrow(&wide, &core_ssa, true).expect_err("refused");
        assert!(refused.message.contains("fallthrough"), "{refused:?}");
    }

    /// The narrow certified build refuses, fail-closed, a module with an instruction outside its
    /// allowlist.
    #[test]
    fn certified_build_refuses_outside_the_allowlist() {
        let raws: [&[u8]; 1] = [include_bytes!("../tests/fixtures/features.beam")];
        let w = witness::ProgramWitness::default();
        let refused = compile_program_with(
            &SliceModules(&raws),
            Target::LinuxX86_64,
            &w,
            build_mode::CERTIFIED_BUILD,
            &mut MachEnds,
        );
        match refused {
            Err(e) => assert!(e.message.contains("allowlist"), "{e:?}"),
            Ok(_) => panic!("the certified build must refuse features.beam"),
        }
    }
}
