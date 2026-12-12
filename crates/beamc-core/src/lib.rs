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
/// In the certified build the lifted program is checked by the read-only
/// `opt::wf::check_program` and then goes to `lower_rt` unchanged, or, with `CERTIFIED_OPT`,
/// through `opt::optimize_certified` (the gated stages, every change validated). Lowering reads
/// the mode (`lower_rt::lower_program_mode`), and a certified build checks the lowered program
/// again (`recheck_lowered`).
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
    let beam_prog = beam::BeamProgram { modules };
    let core_ssa = ssa::program::lift_program(&beam_prog)?;
    // Certified build: the IR contract check first (the certified build accepts no program the
    // default build rejects there); the optimizer does not run, except, with `CERTIFIED_OPT`,
    // the certified optimizer (gated stages, each change validated: `opt::optimize_certified`).
    let opt_ssa = if mode & build_mode::CERTIFIED != 0 {
        opt::wf::check_program(&core_ssa)?;
        if mode & build_mode::CERTIFIED_OPT != 0 {
            opt::optimize_certified(&core_ssa, program_witness)?
        } else {
            core_ssa
        }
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

/// The certified build with the certified optimizer (`--certified-opt`): `compile_program_with`
/// with the production ends in mode `CERTIFIED_OPT_BUILD`. Its optimizer hop is the open
/// obligation `CERT-OPT`; the top theorems' build is `compile_program_certified`.
pub fn compile_program_certified_opt(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
) -> Result<encode::CompiledProgram, CompileError> {
    let mut ends = ProductionEnds { reflection: Vec::with_capacity(raw_modules.len()) };
    compile_program_with(
        &SliceModules(raw_modules),
        target,
        program_witness,
        build_mode::CERTIFIED_OPT_BUILD,
        &mut ends,
    )
}

pub mod abi_names;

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
    /// the path. With `CERTIFIED_OPT` the certified optimizer runs between the check and
    /// `lower_rt`, and it runs only the gated stages (schedule, remat): every output function is
    /// its input or a rewrite the validator accepts against it. The stage counts are taken on
    /// `features.beam` (it exercises the gated stages); the builds compare on the F0 sample, which
    /// is in the linear checker's fragment.
    #[test]
    fn certified_build_skips_the_optimizer_unless_certified_opt() {
        let raws: [&[u8]; 1] = [include_bytes!("../tests/fixtures/features.beam")];
        let f0: [&[u8]; 1] = [include_bytes!("../../../tests/fixtures/f0/f0.beam")];
        let w = witness::ProgramWitness::default();
        let mut modules = Vec::new();
        for raw in raws {
            let mut m = beam::decode_module(raw).expect("decodes");
            let _ = beam::take_reflection_chunks(&mut m);
            modules.push(m);
        }
        let core_ssa = ssa::program::lift_program(&beam::BeamProgram { modules }).expect("lifts");
        opt::wf::check_program(&core_ssa).expect("wf");
        let (opt_ssa, st, cs) = opt::optimize_certified_with_stats(&core_ssa);
        assert!(!cs.fell_back && !st.fell_back);
        assert_eq!(opt_ssa.functions.len(), core_ssa.functions.len());
        let mut s = 0;
        while s < build_mode::OPT_STAGE_END as usize {
            if s as u32 != build_mode::OPT_SCHEDULE && s as u32 != build_mode::OPT_REMAT {
                assert_eq!((cs.changed[s], cs.accepted[s], cs.rejected[s]), (0, 0, 0), "stage {s}");
            }
            assert!(cs.accepted[s] + cs.rejected[s] >= cs.changed[s] && cs.changed[s] >= cs.accepted[s]);
            s += 1;
        }
        let taken = cs.accepted[build_mode::OPT_SCHEDULE as usize] + cs.accepted[build_mode::OPT_REMAT as usize];
        assert!(taken > 0, "the fixture exercises the certified stages");
        let mut changed = 0;
        for (f, g) in core_ssa.functions.iter().zip(&opt_ssa.functions) {
            if f != g {
                changed += 1;
                assert_eq!(opt_verify::validate_same_cfg(f, g), opt_verify::VALID, "function {}", f.id.0);
            }
        }
        assert!(changed > 0 && changed <= taken);
        let mut f0_modules = Vec::new();
        for raw in f0 {
            let mut m = beam::decode_module(raw).expect("decodes");
            let _ = beam::take_reflection_chunks(&mut m);
            f0_modules.push(m);
        }
        let f0_ssa = ssa::program::lift_program(&beam::BeamProgram { modules: f0_modules }).expect("lifts");
        opt::wf::check_program(&f0_ssa).expect("wf");
        let f0_opt = opt::optimize_certified(&f0_ssa, &w).expect("certified optimizer");
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            for (mode, optimized) in
                [(build_mode::CERTIFIED_BUILD, &f0_ssa), (build_mode::CERTIFIED_OPT_BUILD, &f0_opt)]
            {
                let low = lower_rt::lower_program_mode(optimized, target, mode).expect("lowers");
                let expected =
                    mach::select_and_validate_with_external(&low, target, &w.regalloc, &[]).expect("selects");
                let certified = compile_program_with(&SliceModules(&f0), target, &w, mode, &mut MachEnds)
                    .expect("certified build compiles");
                assert_eq!(certified, expected, "mode {mode}");
            }
        }
    }

    /// The certified build rejects a program with a function outside the linear checker's
    /// fragment (strict mode), where the default build compiles it.
    #[test]
    fn certified_build_rejects_what_the_linear_check_does_not_accept() {
        let raws: [&[u8]; 1] = [include_bytes!("../tests/fixtures/features.beam")];
        let w = witness::ProgramWitness::default();
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let default = compile_program_with(&SliceModules(&raws), target, &w, 0, &mut MachEnds);
            assert!(default.is_ok(), "default build compiles features.beam");
            let certified = compile_program_with(
                &SliceModules(&raws),
                target,
                &w,
                build_mode::CERTIFIED_BUILD,
                &mut MachEnds,
            );
            let e = certified.expect_err("certified build rejects features.beam");
            assert_eq!(e.stage, "linear_check");
        }
    }
}
