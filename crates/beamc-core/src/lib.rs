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

/// The non-extracted, untrusted ends of the pipeline (`compile_program_with`): module reflection
/// is kept per module (`record`, given the chunks `beam::take_reflection_chunks` took out of it),
/// names the extra external functions instruction selection must keep (`extra_external`), the
/// encoder with its witness (`encode`), and the reflection table's contents (`reflection`).
/// Nothing they return is trusted: `compile_program_with` validates the encoding itself
/// (`encode::verify::verify_encoded_layout`) and links the reflection table itself
/// (`module_reflection::link_reflection`).
pub(crate) trait PipelineEnds {
    fn record(&mut self, module: &beam::BeamModule, attributes: Vec<u8>, compile: Vec<u8>, raw: &[u8]);
    fn extra_external(&self, low: &lower_rt::LowProgram) -> Vec<ssa::FuncId>;
    fn encode(
        &mut self,
        mach: &mach::PhysMachProgram,
        target: Target,
    ) -> Result<(encode::CompiledProgram, encode::EncodeWitness), CompileError>;
    /// For the validated `out`: the atoms its reflection data yields at run time
    /// (`reflection_atoms`), the reflection table to append to `.rodata`, and whether it holds a
    /// local fun table (`module_reflection::reflection_parts`).
    fn reflection(&mut self, out: &encode::CompiledProgram)
        -> Result<(Vec<String>, Vec<u8>, bool), CompileError>;
}

/// The certified build accepts only linux-x86_64 (fail-stop): its AArch64 proofs are not in
/// place yet, and the AArch64 half of the headline is vacuous by this refusal.
fn certified_target(mode: u64, target: Target) -> Result<(), CompileError> {
    if (mode & build_mode::CERTIFIED != 0) & (target != Target::LinuxX86_64) {
        Err(CompileError::new("certified", String::from("the certified build accepts only linux-x86_64")))
    } else {
        Ok(())
    }
}

/// The certified build refuses, fail-closed, a module with an `-on_load` hook (`on_load` set),
/// with either entry: outside the OTP boot the runtime runs the hook through `call_xentry` before
/// the program's entry, and the hook is not one of the image's entries (`img.entries`), so that
/// code is outside the top theorems; with the `init:boot/1` entry the runtime calls it back
/// later (`call_on_load_function`), a dynamic call (SCOPE_REJECT `CERTIFIED-NO-ON-LOAD`).
fn certified_no_on_load(modules: &[beam::BeamModule], mode: u64) -> Result<(), CompileError> {
    let mut hooked = false;
    let mut i = 0;
    while (mode & build_mode::CERTIFIED != 0) & !hooked & (i < modules.len()) {
        hooked = modules[i].on_load.is_some();
        i += 1;
    }
    if hooked {
        Err(CompileError::new(
            "certified",
            String::from("the certified build refuses a module with an on_load hook"),
        ))
    } else {
        Ok(())
    }
}

/// The certified build refuses, fail-closed, a module whose `Attr` or `CInf` ETF holds a term
/// outside `reflection_etf::allowed` (a local or external fun, a map, a pid / port / ref, a record, a
/// compressed term): the runtime decodes those bytes as `get_module_info/2`'s result, which must
/// have a `FullRepr` (META-RT `RT-MODULE-INFO-ETF`; SCOPE `ATTR-MAP`).
fn certified_reflection_etf(attributes: &[u8], compile: &[u8], mode: u64) -> Result<(), CompileError> {
    if (mode & build_mode::CERTIFIED != 0)
        & !(reflection_etf::allowed(attributes) & reflection_etf::allowed(compile))
    {
        Err(CompileError::new(
            "certified",
            String::from("the certified build refuses an Attr / CInf term outside the allowed ETF tags"),
        ))
    } else {
        Ok(())
    }
}

/// The orchestration of `compile_program` (extracted: the `orch` slice): decode every module,
/// take its reflection chunks (the only change to a decoded module), lift, optimize, lower,
/// select and validate, then the ends' `encode`, validated here (`verify_encoded_layout`, fail
/// closed), and the ends' reflection table, linked here behind the validated export table
/// (`link_reflection`). `mode` is the build mode (`build_mode`:
/// `0` production, `CERTIFIED_BUILD` the certified build the top theorems speak about).
/// In the certified build the optimizer does not run: the lifted program, checked by the
/// read-only `opt::wf::check_program`, goes to `lower_rt` unchanged. Lowering reads the mode
/// (`lower_rt::lower_program_mode`), and a certified build checks the lowered program again
/// (`recheck_lowered`).
pub(crate) fn compile_program_with<I: RawModules, E: PipelineEnds>(
    inputs: &I,
    target: Target,
    program_witness: &witness::ProgramWitness,
    mode: u64,
    ends: &mut E,
) -> Result<encode::CompiledProgram, CompileError> {
    certified_target(mode, target)?;
    let n = inputs.count();
    let mut modules = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        let raw = inputs.module(i);
        let mut module = beam::decode_module(raw)?;
        let (attributes, compile) = beam::take_reflection_chunks(&mut module);
        certified_reflection_etf(&attributes, &compile, mode)?;
        ends.record(&module, attributes, compile, raw);
        modules.push(module);
        i += 1;
    }
    beam::check_fragment(&modules, mode & build_mode::CERTIFIED != 0)?;
    certified_no_on_load(&modules, mode)?;
    let beam_prog = beam::BeamProgram { modules };
    let core_ssa = ssa::program::lift_program_mode(&beam_prog, mode)?;
    let core_atoms = core_ssa.atom_table.clone();
    ssa::program::check_narrow(&beam_prog, &core_ssa, mode & build_mode::CERTIFIED != 0)?;
    let core_exports = core_ssa.exports.clone();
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
    let mach_prog = mach::select_and_validate_mode(
        &low_ssa,
        target,
        &program_witness.regalloc,
        &extra_external,
        mode & build_mode::CERTIFIED != 0,
    )?;
    // Certified build, CUT-SWITCH on: every function must be accepted by Route B (E2's segments
    // of the selected code, made here, and `check_mach` on the witness's certificate).
    // Otherwise every function must be accepted by the strict linear checker
    // (`mach_verify::linear`), whose acceptance the F0 template lemmas assume (`Cert.WellFormed`,
    // the `*RowOk` mirrors; scoreboard SCOPE-VERIFY-LINEAR / VERIFY-LINEAR-ROWS).
    if mode & build_mode::CERTIFIED != 0 {
        if mode & build_mode::CUT_SWITCH != 0 {
            let verdict = certcheck_mach::check_program_cut(&low_ssa, target, &mach_prog, &program_witness.cut_certs);
            if verdict.1 != opt_verify::VALID {
                return Err(CompileError::new(
                    "cut_check",
                    String::from("a function is refused by the Route B check (certcheck_mach::check_program_cut)"),
                ));
            }
        } else {
            let mc = mach::compute_match_ctx_params_with_external(&low_ssa, &extra_external);
            mach_verify::linear::check_program_strict(&low_ssa, target, &mach_prog, &mc)?;
        }
    }
    // The selected program's atom table is the lifted program's, name by name (fail closed):
    // the validator checks the encoding's atoms against `mach_prog`'s, this ties those to
    // the program's own.
    if !same_strings(&mach_prog.atom_table, &core_atoms) {
        return Err(CompileError::new(
            "select",
            String::from("atom table differs from the lifted program's"),
        ));
    }
    // The selected program's export rows are the lifted program's, row by row (fail closed):
    // the validator checks the encoding's export table against `mach_prog`'s, this ties those
    // to the program's own (IMAGE-EXPORTS-AGREE).
    if !same_exports(&mach_prog.exports, &core_exports) {
        return Err(CompileError::new(
            "select",
            String::from("export rows differ from the lifted program's"),
        ));
    }
    let out = finish_checked(ends, &mach_prog, target, mode & build_mode::CERTIFIED != 0)?;
    // The linked local fun rows' `new_index` and `num_free` are each function's FunT index and
    // free count, the identity and signature `beamrt_make_fun` gives its closures
    // (FUNINDEX-OF-IMAGE, IMAGE-FUNS, fail closed).
    let keys = fun_keys(&mach_prog);
    let (fun_index, fun_free) = ssa::program::fun_index_table(&beam_prog, &keys)?;
    if !closure_rows::check_linked_indices(&out, &fun_index, &fun_free) {
        return Err(CompileError::new(
            "module reflection",
            String::from("local fun table's FunT indices or free counts differ from the program's"),
        ));
    }
    // No two linked rows share a closure identity `(mod_atom, new_index)` (CLOSURE-KEY-UNIQUE,
    // fail closed): the runtime's row of a closure (by x-entry) is the row `programFuns` takes.
    if !closure_rows::check_linked_keys_unique(&out) {
        return Err(CompileError::new(
            "module reflection",
            String::from("local fun table repeats a closure identity (module, FunT index)"),
        ));
    }
    Ok(out)
}

/// `(module atom, lifted FuncId)` of each function of `mach_prog`, in order: the keys of
/// `ssa::program::fun_index_table`.
fn fun_keys(mach_prog: &mach::PhysMachProgram) -> Vec<(u32, u32)> {
    let n = mach_prog.functions.len();
    let mut keys = Vec::with_capacity(n);
    let mut g = 0;
    while g < n {
        keys.push((mach_prog.functions[g].mod_atom, mach_prog.functions[g].id.0));
        g += 1;
    }
    keys
}

/// Whether `a` and `b` are the same export rows `(module atom, function atom, arity, function)`
/// in the same order.
fn same_exports(a: &[(u32, u32, u32, ssa::FuncId)], b: &[(u32, u32, u32, ssa::FuncId)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut same = true;
    let mut i = 0;
    while i < a.len() {
        same &= (a[i].0 == b[i].0) & (a[i].1 == b[i].1) & (a[i].2 == b[i].2) & (a[i].3 .0 == b[i].3 .0);
        i += 1;
    }
    same
}

/// The end of `compile_program_with`: the ends' encoding of `mach`, validated against it
/// (`verify_encoded_layout`, fail closed), with the walk's reduction-check sites, step addresses
/// and safepoint return addresses recorded, and the ends' reflection table linked behind the
/// validated export table (`link_reflection`, fail closed). Nothing the ends return is trusted.
///
/// In the certified build (`certified`) the validator also refuses every step outside the
/// certified rules (`verify_encoded_layout_certified`).
fn finish_checked<E: PipelineEnds>(
    ends: &mut E,
    mach_prog: &mach::PhysMachProgram,
    target: Target,
    certified: bool,
) -> Result<encode::CompiledProgram, CompileError> {
    let (out, w) = ends.encode(mach_prog, target)?;
    // The validator reads the target from `out` itself: an encoding for another target (e.g.
    // macOS for Linux AArch64) would pass it.
    if out.target != target {
        return Err(CompileError::new("encode", String::from("encoding is for another target")));
    }
    let (sites, steps, rets) = if certified {
        encode::verify::verify_encoded_layout_certified(mach_prog, &out, &w)?
    } else {
        encode::verify::verify_encoded_layout(mach_prog, &out, &w)?
    };
    let mut out = out;
    out.reds_sites = sites;
    out.step_addrs = steps;
    out.safepoint_rets = rets;
    let (atoms, tail, local_funs) = ends.reflection(&out)?;
    // The ends may only add reflection atoms (the validated program's own stay first), and the
    // tail's local fun rows are the selected program's closures (`reflection_agrees`).
    if !reflection_agrees(mach_prog, &out, &atoms, &tail, local_funs, certified) {
        return Err(CompileError::new(
            "module reflection",
            String::from("reflection atoms or local fun table differ from the program's"),
        ));
    }
    // `.rodata` with the export header's room and the tail must stay addressable (fail closed;
    // `link_reflection` grows it by at most 8 bytes of padding plus the tail).
    if out.rodata.len() > usize::MAX - 8 || tail.len() > usize::MAX - 8 - out.rodata.len() {
        return Err(CompileError::new(
            "module reflection",
            String::from("reflection table too large"),
        ));
    }
    match encode::verify::export_table_offset(&out) {
        Some(export_offset) => {
            out.reflection_atoms = atoms;
            // `link_reflection` fails closed before changing anything: the export header
            // outside `.rodata` or not 8-aligned, or the table out of reach.
            match module_reflection::link_reflection(&mut out.rodata, export_offset, &tail, local_funs) {
                Ok(()) => Ok(out),
                Err(_) => Err(CompileError::new(
                    "module reflection",
                    String::from("reflection table cannot be linked behind the export table"),
                )),
            }
        }
        None => Err(CompileError::new("module reflection", String::from("missing export table"))),
    }
}

/// The ends' reflection output agrees with the validated `out` of `mach_prog`: its atoms extend
/// `out`'s reflection atoms (`extends_strings`), and the local fun rows of its tail are
/// `mach_prog`'s closures (`closure_rows::check_local_funs`, fail closed).
fn reflection_agrees(
    mach_prog: &mach::PhysMachProgram,
    out: &encode::CompiledProgram,
    atoms: &[String],
    tail: &[u8],
    local_funs: bool,
    certified: bool,
) -> bool {
    extends_strings(atoms, &out.reflection_atoms)
        & closure_rows::check_local_funs(mach_prog, out, tail, local_funs, certified)
}

/// Whether `a` and `b` are the same strings in the same order.
fn same_strings(a: &[String], b: &[String]) -> bool {
    (a.len() == b.len()) & extends_strings(a, b)
}

/// Whether `prefix` is a prefix of `v`.
fn extends_strings(v: &[String], prefix: &[String]) -> bool {
    if v.len() < prefix.len() {
        return false;
    }
    let mut same = true;
    let mut i = 0;
    while i < prefix.len() {
        same &= v[i] == prefix[i];
        i += 1;
    }
    same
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

/// The production ends: `ModuleReflection`, `reflected_fun_ids_for_low`,
/// `encode_program_witness` and `module_reflection::reflection_parts`.
struct ProductionEnds {
    reflection: Vec<module_reflection::ModuleReflection>,
    /// The plain encoding (`encode_program_witness_plain`): the certified build's.
    plain: bool,
}

impl PipelineEnds for ProductionEnds {
    fn record(&mut self, module: &beam::BeamModule, attributes: Vec<u8>, compile: Vec<u8>, raw: &[u8]) {
        self.reflection.push(module_reflection::ModuleReflection::from_parts(
            module, attributes, compile, raw,
        ));
    }
    fn extra_external(&self, low: &lower_rt::LowProgram) -> Vec<ssa::FuncId> {
        module_reflection::reflected_fun_ids_for_low(low, &self.reflection)
    }
    fn encode(
        &mut self,
        mach: &mach::PhysMachProgram,
        target: Target,
    ) -> Result<(encode::CompiledProgram, encode::EncodeWitness), CompileError> {
        if self.plain {
            encode::encode_program_witness_plain(mach, target)
        } else {
            encode::encode_program_witness(mach, target)
        }
    }
    fn reflection(
        &mut self,
        out: &encode::CompiledProgram,
    ) -> Result<(Vec<String>, Vec<u8>, bool), CompileError> {
        module_reflection::reflection_parts(out, core::mem::take(&mut self.reflection))
    }
}

/// Top-level verified compilation pipeline (V1 -> V7) for a closed-world program:
/// `compile_program_with` with the production ends, in production mode (`mode = 0`).
pub fn compile_program(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
) -> Result<encode::CompiledProgram, CompileError> {
    let mut ends = ProductionEnds { reflection: Vec::with_capacity(raw_modules.len()), plain: false };
    compile_program_with(&SliceModules(raw_modules), target, program_witness, 0, &mut ends)
}

/// What the certified build returns: the image `compile_program_with` returned, and the literal
/// snapshot of that image (`objlits::snapshot`, `LIT-SYMS-POST-GLUE`), taken here before any
/// caller can change the image. The driver adds startup glue and prunes symbols after this and
/// hands `literals` on unchanged to the check of the written object bytes
/// (`objlits::verify_object_literals`). `LitSnapshot` has private fields and `snapshot` is
/// crate-private, so this is the only snapshot a caller can hold.
pub struct CertifiedProgram {
    pub program: encode::CompiledProgram,
    pub literals: encode::verify::objlits::LitSnapshot,
}

/// The certified build (the mode the top theorems are stated at, `certifiedMode` in
/// `proofs/BeamcProofs/Top/Pipeline.lean`): `compile_program_with` with the production ends in
/// mode `CERTIFIED_BUILD`: the entry the driver's certified path (`--certified`) calls, unless
/// `--cut-switch` selects `compile_program_certified_cut`. The orchestration and its
/// ends are crate-private, so no caller can substitute other ends. With the image it returns the
/// image's literal snapshot (`CertifiedProgram`); a snapshot that cannot be taken fails the build.
pub fn compile_program_certified(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
) -> Result<CertifiedProgram, CompileError> {
    certified_program(raw_modules, target, program_witness, build_mode::CERTIFIED_BUILD)
}

/// `compile_program_with` at the production ends in the certified mode `mode`, with the literal
/// snapshot of the image it returned: the body of both certified entries.
fn certified_program(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
    mode: u64,
) -> Result<CertifiedProgram, CompileError> {
    let mut ends = ProductionEnds { reflection: Vec::with_capacity(raw_modules.len()), plain: true };
    match compile_program_with(&SliceModules(raw_modules), target, program_witness, mode, &mut ends) {
        Ok(program) => {
            let literals = encode::verify::objlits::snapshot(&program)?;
            Ok(CertifiedProgram { program, literals })
        }
        // The refusals of `CERTIFIED-NO-ON-LOAD` and of the instruction allowlist name their site.
        Err(error) => Err(certified_site::locate(raw_modules, error)),
    }
}

/// The certified build with CUT-SWITCH on (`CERTIFIED_BUILD | CUT_SWITCH`): selection is
/// accepted by Route B (`certcheck_mach::check_program_cut` on `program_witness.cut_certs`)
/// instead of the strict linear checker. A feature switch until the Lean composition states the
/// top theorems at this mode (CUT-SWITCH page §1); then it becomes `compile_program_certified`.
/// The driver calls it only for `--certified --cut-switch`. As the strict entry, it returns the
/// image with its literal snapshot, so the driver checks the written object the same way.
pub fn compile_program_certified_cut(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
) -> Result<CertifiedProgram, CompileError> {
    certified_program(
        raw_modules,
        target,
        program_witness,
        build_mode::with_cut_switch(build_mode::CERTIFIED_BUILD),
    )
}

/// The certified build after selection, for tools that run the earlier stages themselves (the
/// headline census, the F0 data): `finish_checked` in the certified mode at the certified ends
/// (the plain encoding, `verify_encoded_layout_certified`, the reflection table linked), the
/// same code `compile_program_certified` runs, so a tool cannot drift from it.
#[doc(hidden)]
pub fn finish_certified(
    mach_prog: &mach::PhysMachProgram,
    target: Target,
    reflection: Vec<module_reflection::ModuleReflection>,
) -> Result<encode::CompiledProgram, CompileError> {
    let mut ends = ProductionEnds { reflection, plain: true };
    finish_checked(&mut ends, mach_prog, target, true)
}

/// The certified build up to selection, for the oracle's Route B certificate producer
/// (`beamc-oracle::cut_cert`, CUT-SWITCH): the lowered program and the selected program exactly as
/// `compile_program_with` makes them in mode `CERTIFIED_BUILD` (the same stage calls, in order,
/// with the production ends' extra externals). Untrusted use only: a certificate made from a
/// different selection is refused by `check_program_cut`, never trusted.
#[doc(hidden)]
pub fn certified_selection(
    raw_modules: &[&[u8]],
    target: Target,
    program_witness: &witness::ProgramWitness,
) -> Result<(lower_rt::LowProgram, mach::PhysMachProgram), CompileError> {
    let mode = build_mode::CERTIFIED_BUILD;
    let mut ends = ProductionEnds { reflection: Vec::with_capacity(raw_modules.len()), plain: true };
    certified_target(mode, target)?;
    let mut modules = Vec::with_capacity(raw_modules.len());
    for raw in raw_modules {
        let mut module = beam::decode_module(raw)?;
        let (attributes, compile) = beam::take_reflection_chunks(&mut module);
        ends.record(&module, attributes, compile, raw);
        modules.push(module);
    }
    beam::check_fragment(&modules, true)?;
    certified_no_on_load(&modules, mode)?;
    let beam_prog = beam::BeamProgram { modules };
    let core_ssa = ssa::program::lift_program_mode(&beam_prog, mode)?;
    ssa::program::check_narrow(&beam_prog, &core_ssa, true)?;
    opt::wf::check_program(&core_ssa)?;
    let low_ssa = lower_rt::lower_program_mode(&core_ssa, target, mode)?;
    recheck_lowered(&low_ssa)?;
    let extra_external = ends.extra_external(&low_ssa);
    let mach_prog =
        mach::select_and_validate_mode(&low_ssa, target, &program_witness.regalloc, &extra_external, true)?;
    Ok((low_ssa, mach_prog))
}

pub mod abi_names;

// The SSA->SSA certificate format and checker. Declared after every extracted item so that
// the extracted call graph and its line-numbered comments stay as they are.
pub mod certcheck;
pub(crate) mod closure_rows;
pub mod certcheck_derive;
pub(crate) mod reflection_etf;
pub mod certcheck_mach;
pub mod certcheck_word;
pub mod certfmt;

/// Where the certified build refused (`compile_program_certified`'s error messages).
mod certified_site;

/// A certified run's data at the production ends, for `scripts/orch-diff.py`.
#[doc(hidden)]
pub mod orch_trace;

#[cfg(test)]
mod certified_build_tests {
    use super::*;

    /// The certified F0 image relocates only against modelled runtime callees; a relocation
    /// against any other runtime symbol (text or relro) is refused, a program symbol is not.
    #[test]
    fn certified_runtime_relocs_are_modeled() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let out = compile_program_certified(&[raw], Target::LinuxX86_64, &witness::ProgramWitness::default())
            .expect("certified build")
            .program;
        assert!(encode::verify::runtime_relocs_modeled(&out));
        // Past every window (relocations stay in offset order and disjoint).
        let end = out.text.len() as u32;
        let extra = |symbol: &str| encode::Relocation {
            offset: end,
            symbol: String::from(symbol),
            kind: encode::RelocKind::X86PcRel32,
            addend: -4,
        };
        for unmodeled in ["beamrt_apply_fun_thunk", "beamrt_yield", "memcpy"] {
            let mut text = out.clone();
            text.relocs.push(extra(unmodeled));
            assert!(!encode::verify::runtime_relocs_modeled(&text), "{unmodeled} in .text");
            let mut relro = out.clone();
            relro.relro_relocs.push(extra(unmodeled));
            assert!(!encode::verify::runtime_relocs_modeled(&relro), "{unmodeled} in relro");
        }
        for modeled in ["beamrt_yield_thunk", "beamrt_gc_alloc_thunk", "beamrt_raise_thunk", "beamrt_call_bif_direct", "beamrt_apply_mfa_packed_thunk", "beamrt_grow_stack_thunk", "beamrt_make_fun_thunk", "beamrt_apply_mfa_thunk", "beamrt_bif_cmp_thunk", "beamrt_bif_add_thunk", "beamrt_bif_sub_thunk"] {
            let mut text = out.clone();
            text.relocs.push(extra(modeled));
            assert!(encode::verify::runtime_relocs_modeled(&text), "{modeled}");
        }
        let own = out.symbols[0].name.clone();
        let mut text = out.clone();
        text.relocs.push(extra(&own));
        assert!(encode::verify::runtime_relocs_modeled(&text));
        // A program symbol named like a native thunk (certified or not) is refused.
        for thunk in ["beamrt_yield_thunk", "beamrt_gc_alloc_thunk", "beamrt_flatmap_get1_thunk"] {
            let mut named = out.clone();
            named.symbols[0].name = String::from(thunk);
            assert!(!encode::verify::runtime_relocs_modeled(&named), "{thunk} defined");
        }
        // Relocation windows in offset order and disjoint (`relocs_disjoint`).
        assert!(!out.relocs.is_empty());
        assert!(encode::verify::relocs_disjoint(&out));
        let last = out.relocs[out.relocs.len() - 1].clone();
        for (offset, ok) in [(last.offset + 4, true), (last.offset + 3, false), (last.offset, false)] {
            let mut text = out.clone();
            text.relocs.push(encode::Relocation { offset, ..last.clone() });
            assert_eq!(encode::verify::relocs_disjoint(&text), ok, "{offset}");
            assert_eq!(encode::verify::runtime_relocs_modeled(&text), ok, "{offset}");
        }
        if out.relocs.len() >= 2 {
            let mut swapped = out.clone();
            swapped.relocs.swap(0, 1);
            assert!(!encode::verify::relocs_disjoint(&swapped), "out of order");
        }
    }

    /// Ends that keep the selected machine program and stop before encoding.
    struct MachEnds(Option<mach::PhysMachProgram>);

    impl PipelineEnds for MachEnds {
        fn record(&mut self, _: &beam::BeamModule, _: Vec<u8>, _: Vec<u8>, _: &[u8]) {}
        fn extra_external(&self, _: &lower_rt::LowProgram) -> Vec<ssa::FuncId> {
            Vec::new()
        }
        fn encode(
            &mut self,
            mach: &mach::PhysMachProgram,
            _: Target,
        ) -> Result<(encode::CompiledProgram, encode::EncodeWitness), CompileError> {
            self.0 = Some(mach.clone());
            Err(CompileError::new("test", String::from("stop after selection")))
        }
        fn reflection(
            &mut self,
            _: &encode::CompiledProgram,
        ) -> Result<(Vec<String>, Vec<u8>, bool), CompileError> {
            unreachable!("encode stops the pipeline")
        }
    }

    /// The production ends, keeping the selected machine program and stopping before encoding.
    struct SelEnds {
        inner: ProductionEnds,
        mach: Option<mach::PhysMachProgram>,
    }

    impl PipelineEnds for SelEnds {
        fn record(&mut self, module: &beam::BeamModule, attributes: Vec<u8>, compile: Vec<u8>, raw: &[u8]) {
            self.inner.record(module, attributes, compile, raw)
        }
        fn extra_external(&self, low: &lower_rt::LowProgram) -> Vec<ssa::FuncId> {
            self.inner.extra_external(low)
        }
        fn encode(
            &mut self,
            mach: &mach::PhysMachProgram,
            _: Target,
        ) -> Result<(encode::CompiledProgram, encode::EncodeWitness), CompileError> {
            self.mach = Some(mach.clone());
            Err(CompileError::new("test", String::from("stop after selection")))
        }
        fn reflection(
            &mut self,
            _: &encode::CompiledProgram,
        ) -> Result<(Vec<String>, Vec<u8>, bool), CompileError> {
            unreachable!("encode stops the pipeline")
        }
    }

    /// `certified_selection` (the selection the oracle makes Route B certificates for) is the
    /// selection `compile_program_with` makes in mode `CERTIFIED_BUILD` with the production ends,
    /// so the two cannot drift apart unnoticed (V1b, #1977 P2-2).
    #[test]
    fn certified_selection_is_the_pipelines() {
        // `code:ensure_loaded/1` is an export only the certified build shadows: lifted in another
        // mode, the selection has a row more.
        let samples: [&[u8]; 2] = [
            include_bytes!("../../../tests/fixtures/f0/f0.beam"),
            include_bytes!("../../../tests/fixtures/certified_shadowed/code.beam"),
        ];
        let w = witness::ProgramWitness::default();
        for raw in samples {
            let raws = [raw];
            let (_, selected) = certified_selection(&raws, Target::LinuxX86_64, &w).expect("certified selection");
            let mut ends = SelEnds { inner: ProductionEnds { reflection: Vec::new(), plain: true }, mach: None };
            let stopped = compile_program_with(
                &SliceModules(&raws),
                Target::LinuxX86_64,
                &w,
                build_mode::CERTIFIED_BUILD,
                &mut ends,
            );
            assert!(stopped.is_err_and(|e| e.message == "stop after selection"));
            assert_eq!(ends.mach.expect("certified build selects"), selected);
        }
    }

    /// CUT-SWITCH (#1651): the strict certified mode never has the bit; only
    /// `with_cut_switch` sets it, and then the selection must be accepted by Route B:
    /// with no certificates (the default witness) it is refused at `cut_check`, fail closed,
    /// where the strict route accepts the same program.
    #[test]
    fn cut_switch_is_off_in_the_strict_mode_and_fails_closed() {
        assert_eq!(build_mode::CERTIFIED_BUILD & build_mode::CUT_SWITCH, 0);
        let cut_mode = build_mode::with_cut_switch(build_mode::CERTIFIED_BUILD);
        assert_ne!(cut_mode & build_mode::CUT_SWITCH, 0);
        // The CUT build lifts as the certified build does: the same names are shadowed.
        for (m, f, a) in [("prim_inet", "send", 2), ("prim_inet", "send", 3), ("code", "ensure_loaded", 1)] {
            assert!(ssa::bifs::export_shadowed_mode(cut_mode, m, f, a), "{m}:{f}/{a}");
        }
        let raws: [&[u8]; 1] = [include_bytes!("../../../tests/fixtures/f0/f0.beam")];
        let w = witness::ProgramWitness::default();
        let cut = compile_program_certified_cut(&raws, Target::LinuxX86_64, &w);
        assert_eq!(cut.map(|_| ()).map_err(|e| e.stage), Err("cut_check"));
        assert!(compile_program_certified(&raws, Target::LinuxX86_64, &w).is_ok());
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
        {
            let target = Target::LinuxX86_64;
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
                mach::select_and_validate_mode(&low, target, &w.regalloc, &[], true).expect("selects");
            let mut ends = MachEnds(None);
            let stopped = compile_program_with(
                &SliceModules(&raws),
                target,
                &w,
                build_mode::CERTIFIED_BUILD,
                &mut ends,
            );
            assert!(stopped.is_err_and(|e| e.message == "stop after selection"));
            assert_eq!(ends.0.expect("certified build selects"), expected);
        }
    }

    /// The certified build refuses every target but linux-x86_64 before any work.
    #[test]
    fn certified_build_refuses_aarch64() {
        let raws: [&[u8]; 1] = [include_bytes!("../../../tests/fixtures/f0/f0.beam")];
        let w = witness::ProgramWitness::default();
        for target in [Target::LinuxAArch64, Target::MacOSAArch64] {
            let mut ends = MachEnds(None);
            let r = compile_program_with(&SliceModules(&raws), target, &w, build_mode::CERTIFIED_BUILD, &mut ends);
            let e = r.expect_err("certified build refuses AArch64");
            assert_eq!(e.stage, "certified");
            assert_eq!(e.message, "the certified build accepts only linux-x86_64");
            assert!(ends.0.is_none(), "refused before selection");
        }
    }

    /// The narrow certified build accepts a label reached by falling through (the lift hop covers
    /// it, `FALLTHROUGH-SITE-F0`): f0 with a fresh label inserted before a `return` whose
    /// predecessor does not close its block.
    #[test]
    fn certified_build_accepts_a_fallthrough_into_a_label() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        ssa::program::check_narrow(&prog, &core_ssa, true).expect("f0 is narrow");
        let mut wide = prog.clone();
        let module = &mut wide.modules[0];
        let fresh = module.label_count;
        module.label_count += 1;
        let k = (1..module.code.len())
            .find(|&k| {
                module.code[k].opcode == 19
                    && !matches!(module.code[k - 1].opcode, 2 | 19 | 78 | beam::opcodes::OP_LABEL)
            })
            .expect("a return after an instruction that does not close its block");
        module.code.insert(
            k,
            beam::BeamInstr { opcode: beam::opcodes::OP_LABEL, args: alloc::vec![beam::BeamArg::Unsigned(u64::from(fresh))] },
        );
        let wide_ssa = ssa::program::lift_program(&wide).expect("lifts");
        ssa::program::check_narrow(&wide, &wide_ssa, true).expect("a fallthrough into a label is narrow");
    }

    /// `narrow_report` (reading (b2)'s attribution of `check_narrow`) is clear on f0, which
    /// `check_narrow` accepts, stays clear on the fallthrough of the test above (admitted), and puts
    /// a wide register on the function holding it.
    #[test]
    fn narrow_report_attributes_check_narrow() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        let r = ssa::narrow_report(&prog, &core_ssa);
        assert_eq!(r.module, alloc::vec![0u8]);
        assert!(r.functions[0].len() > 1 && r.functions[0].iter().all(|f| f.1 == 0), "{:?}", r.functions);
        assert!(r.lifted.iter().all(|b| !*b));
        assert!(!r.pool);
        let mut wide = prog.clone();
        let code = &mut wide.modules[0].code;
        let k = (1..code.len())
            .find(|&k| code[k].opcode == beam::opcodes::OP_LABEL && code[k - 1].opcode == 19)
            .expect("a label after a return");
        code[k - 1] = beam::BeamInstr { opcode: beam::opcodes::OP_LINE, args: alloc::vec![beam::BeamArg::Unsigned(0)] };
        let r = ssa::narrow_report(&wide, &core_ssa);
        assert_eq!(r.module, alloc::vec![0u8]);
        assert!(r.functions[0].iter().all(|f| f.1 & ssa::NARROW_FN_FALLTHROUGH == 0), "{:?}", r.functions);
        // An x register at `MAX_REG` in a `move`: `registers_narrow`, on the function holding it.
        let mut regs = prog.clone();
        let code = &mut regs.modules[0].code;
        let k = (0..code.len()).find(|&k| code[k].opcode == beam::opcodes::OP_MOVE).expect("a move");
        let n = code[k].args.len();
        code[k].args[n - 1] = beam::BeamArg::XReg(beam::MAX_REG);
        assert!(ssa::program::check_narrow(&regs, &core_ssa, true).is_err());
        let r = ssa::narrow_report(&regs, &core_ssa);
        assert_eq!(r.module, alloc::vec![0u8]);
        let hit: alloc::vec::Vec<u8> = r.functions[0].iter().filter(|f| f.1 != 0).map(|f| f.1).collect();
        assert_eq!(hit.len(), 1, "{:?}", r.functions);
        assert!(hit[0] & ssa::NARROW_FN_REGS != 0, "{:?}", r.functions);
        // A `try_case` that opens no landing (`TRY-CASE-AT-LANDING`, one of
        // `first_wide_literal_module`'s checks): `NARROW_FN_LITERAL`, on the function holding it.
        let mut tc = prog.clone();
        let code = &mut tc.modules[0].code;
        let k = (1..code.len())
            .find(|&k| code[k].opcode == beam::opcodes::OP_MOVE && code[k - 1].opcode != beam::opcodes::OP_LABEL)
            .expect("a move not after a label");
        code[k] = beam::BeamInstr { opcode: beam::opcodes::OP_TRY_CASE, args: alloc::vec![beam::BeamArg::YReg(0)] };
        assert!(ssa::program::check_narrow(&tc, &core_ssa, true).is_err());
        let r = ssa::narrow_report(&tc, &core_ssa);
        assert_eq!(r.module, alloc::vec![0u8]);
        let hit: alloc::vec::Vec<u8> = r.functions[0].iter().filter(|f| f.1 != 0).map(|f| f.1).collect();
        assert_eq!(hit.len(), 1, "{:?}", r.functions);
        assert!(hit[0] & ssa::NARROW_FN_LITERAL != 0, "{:?}", r.functions);
        // A `bif1` naming the module's own export (`BIF-IMPORT`): `NARROW_FN_BIF`. The lifted
        // program is f0's, so only the bytecode checks see it; the opcode is admitted, so
        // `check_narrow` refuses it for the import.
        let mut own = prog.clone();
        let own_import = own_export_import(&mut own.modules[0]);
        let code = &mut own.modules[0].code;
        code[k] = bif1(own_import);
        let refused = ssa::program::check_narrow(&own, &core_ssa, true).unwrap_err();
        assert!(alloc::format!("{refused:?}").contains("whose import is not a BIF"), "{refused:?}");
        let r = ssa::narrow_report(&own, &core_ssa);
        let hit: alloc::vec::Vec<u8> = r.functions[0].iter().filter(|f| f.1 != 0).map(|f| f.1).collect();
        assert_eq!(hit.len(), 1, "{:?}", r.functions);
        assert!(hit[0] & ssa::NARROW_FN_BIF != 0, "{:?}", r.functions);
    }

    /// The narrow build accepts `call_ext`, `call_ext_last` and `swap` of y registers. Where the import
    /// is neither a function of the program nor a BIF the lift is a fallback `apply`: accepted of a
    /// `call_ext_last` (a tail call), refused of a `call_ext` (`refused_instr`).
    #[test]
    fn certified_build_admits_remote_calls_and_swap() {
        use beam::opcodes::{OP_CALL_EXT, OP_CALL_EXT_LAST, OP_SWAP};
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/stage/cv_swap.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        for op in [OP_CALL_EXT, OP_CALL_EXT_LAST, OP_SWAP] {
            assert!(m.code.iter().any(|i| i.opcode == op), "opcode {op}");
        }
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let applies = |p: &ssa::SsaProgram| {
            p.functions.iter().flat_map(|f| f.blocks.iter()).flat_map(|b| b.instrs.iter())
                .filter(|i| matches!(i, ssa::SsaInstr::CallApply { .. })).count()
        };
        let tail_applies = |p: &ssa::SsaProgram| {
            p.functions.iter().flat_map(|f| f.blocks.iter())
                .filter(|b| matches!(b.term, ssa::SsaTerm::TailCallApply { .. })).count()
        };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        assert_eq!((applies(&core_ssa), tail_applies(&core_ssa)), (0, 0));
        ssa::program::check_narrow(&prog, &core_ssa, true).expect("narrow");
        // One of the two calls alone now names `maps:cv_swap/2`, which nothing defines.
        for (op, counts) in [(OP_CALL_EXT, (1, 0)), (OP_CALL_EXT_LAST, (0, 1))] {
            let mut prog = prog.clone();
            let m = &mut prog.modules[0];
            let name = m.atoms.iter().position(|a| *a == m.name).expect("the module's name") as u32;
            let call = m.code.iter().position(|i| i.opcode == op).expect("the call");
            let beam::BeamArg::Unsigned(import) = m.code[call].args[1] else { panic!("an import") };
            let unknown = beam::ImportEntry { mod_atom: m.imports[import as usize].mod_atom, fun_atom: name, arity: 2 };
            m.imports.push(unknown);
            m.code[call].args[1] = beam::BeamArg::Unsigned((m.imports.len() - 1) as u64);
            let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
            assert_eq!((applies(&core_ssa), tail_applies(&core_ssa)), counts);
            let checked = ssa::program::check_narrow(&prog, &core_ssa, true);
            if op == OP_CALL_EXT_LAST {
                checked.expect("narrow");
            } else {
                let refused = checked.unwrap_err();
                assert!(refused.message.starts_with("fallback apply"), "{refused:?}");
            }
        }
    }

    /// A `call_ext_only` whose import nothing defines is a tail `apply` too, and accepted.
    #[test]
    fn certified_build_admits_a_call_ext_only_that_falls_back() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let name = m.atoms.iter().position(|a| *a == m.name).expect("the module's name") as u32;
        let call = m.code.iter().position(|i| i.opcode == beam::opcodes::OP_CALL_EXT_ONLY).expect("the call");
        let beam::BeamArg::Unsigned(import) = m.code[call].args[1] else { panic!("an import") };
        let old = &m.imports[import as usize];
        let unknown = beam::ImportEntry { mod_atom: old.mod_atom, fun_atom: name, arity: old.arity };
        m.imports.push(unknown);
        m.code[call].args[1] = beam::BeamArg::Unsigned((m.imports.len() - 1) as u64);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        assert_eq!(core_ssa.functions.iter().flat_map(|f| f.blocks.iter())
            .filter(|b| matches!(b.term, ssa::SsaTerm::TailCallApply { .. })).count(), 1);
        ssa::program::check_narrow(&prog, &core_ssa, true).expect("narrow");
    }

    /// The narrow build accepts `apply_last` with any number of arguments (the machine side bounds
    /// it, `segprod::apply_mfa_tail`).
    #[test]
    fn certified_build_admits_a_tail_apply() {
        for raw in [
            &include_bytes!("../../beamc-bench/tests/fixtures/tail_apply.beam")[..],
            include_bytes!("../../beamc-bench/tests/fixtures/tail_apply_two.beam"),
        ] {
            let mut m = beam::decode_module(raw).expect("decodes");
            let _ = beam::take_reflection_chunks(&mut m);
            assert!(m.code.iter().any(|i| i.opcode == beam::opcodes::OP_APPLY_LAST));
            let prog = beam::BeamProgram { modules: alloc::vec![m] };
            let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
            assert!(core_ssa.functions.iter().flat_map(|f| f.blocks.iter())
                .any(|b| matches!(b.term, ssa::SsaTerm::TailCallApply { .. })));
            ssa::program::check_narrow(&prog, &core_ssa, true).expect("narrow");
        }
    }

    /// Adds an import of `m`'s own one-argument export and returns its index.
    fn own_export_import(m: &mut beam::BeamModule) -> u64 {
        let own = m.atoms.iter().position(|a| *a == m.name).expect("the module's name") as u32;
        let e = m.exports.iter().find(|e| e.arity == 1).expect("an export of one argument");
        let import = beam::ImportEntry { mod_atom: own, fun_atom: e.fun_atom, arity: 1 };
        m.imports.push(import);
        (m.imports.len() - 1) as u64
    }

    /// `bif1 import x0 -> x0`, raising on failure.
    fn bif1(import: u64) -> beam::BeamInstr {
        beam::BeamInstr {
            opcode: beam::opcodes::OP_BIF1,
            args: alloc::vec![beam::BeamArg::Label(0), beam::BeamArg::Unsigned(import), beam::BeamArg::XReg(0), beam::BeamArg::XReg(0)],
        }
    }

    /// The certified build compiles a `test_heap`: `check_narrow` admits it (the lift hop covers
    /// it, `LiftF0Frame.frame_f0`), certified lowering drops the `HeapCheck` no allocation follows
    /// (`rebuild_heap_checks`), and the later certified stages (recheck, selection, the strict
    /// linear checker, the certified encoding check) accept the rest. Each stage runs here as
    /// `compile_program_with` runs it after decoding.
    /// The heap need is a number of words, or the alloc list `erlc` writes before a `make_fun3`.
    #[test]
    fn certified_build_compiles_test_heap() {
        compiles_test_heap(beam::BeamArg::Unsigned(2));
        compiles_test_heap(beam::BeamArg::AllocList(alloc::vec![(0, 0), (1, 0), (2, 1)]));
    }

    fn compiles_test_heap(need: beam::BeamArg) {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let k = (1..m.code.len())
            .find(|&k| m.code[k].opcode == 19 && m.code[k - 1].opcode != beam::opcodes::OP_LABEL)
            .expect("a return inside a block");
        m.code.insert(
            k,
            beam::BeamInstr {
                opcode: beam::opcodes::OP_TEST_HEAP,
                args: alloc::vec![need, beam::BeamArg::Unsigned(1)],
            },
        );
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let mode = build_mode::CERTIFIED_BUILD;
        let target = Target::LinuxX86_64;
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        ssa::program::check_narrow(&prog, &core_ssa, true).expect("test_heap is narrow");
        let downstream = (|| -> Result<(), CompileError> {
            opt::wf::check_program(&core_ssa)?;
            let low = lower_rt::lower_program_mode(&core_ssa, target, mode)?;
            let lifted_hc = core_ssa.functions.iter().flat_map(|f| f.blocks.iter()).flat_map(|b| b.instrs.iter())
                .filter(|i| matches!(i, ssa::SsaInstr::HeapCheck { .. })).count();
            let lowered_hc = low.functions.iter().flat_map(|f| f.ssa.blocks.iter()).flat_map(|b| b.instrs.iter())
                .filter(|i| matches!(i, ssa::SsaInstr::HeapCheck { .. })).count();
            // No allocation follows it, so `rebuild_heap_checks` (lowHop, L3) drops the check:
            // selection and the strict linear checker never see a `HeapCheck` on the narrow
            // fragment, which has no allocating opcode yet.
            assert_eq!((lifted_hc, lowered_hc), (1, 0));
            recheck_lowered(&low)?;
            let w = witness::ProgramWitness::default();
            let mach_prog = mach::select_and_validate_mode(&low, target, &w.regalloc, &[], true)?;
            let mc = mach::compute_match_ctx_params_with_external(&low, &[]);
            mach_verify::linear::check_program_strict(&low, target, &mach_prog, &mc)?;
            let mut ends = ProductionEnds { reflection: Vec::new(), plain: true };
            finish_checked(&mut ends, &mach_prog, target, true)?;
            Ok(())
        })();
        downstream.expect("the certified build compiles test_heap");
    }

    /// The F0 sample, decoded and stripped as `compile_program_with` sees it.
    fn f0_module() -> beam::BeamModule {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        m
    }

    /// A direct import must be the export row with its names, and no other row may carry them
    /// (`direct_imports_exported`, fail closed).
    #[test]
    fn direct_imports_must_be_the_unique_export_of_their_name() {
        use ssa::program::{direct_imports_exported, Callee, ModCtx};
        use ssa::FuncId;
        let m = f0_module();
        let im = m.imports[0];
        let mut atom_map = alloc::vec![0u32; m.atoms.len() + 1];
        let mut a = 0;
        while a < atom_map.len() {
            atom_map[a] = a as u32 + 10;
            a += 1;
        }
        let mut imports = alloc::vec![Callee::Apply { mod_atom: 0, fun_atom: 0 }; m.imports.len()];
        imports[0] = Callee::Direct(FuncId(7));
        let mods = alloc::vec![ModCtx {
            mod_atom: 0,
            atom_map,
            lit_map: alloc::vec::Vec::new(),
            label_func: alloc::vec::Vec::new(),
            imports,
        }];
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let row = (im.mod_atom + 10, im.fun_atom + 10, im.arity, FuncId(7));
        let other = (im.mod_atom + 10, im.fun_atom + 11, im.arity, FuncId(3));
        assert!(direct_imports_exported(&prog, &mods, &[other, row]));
        assert!(!direct_imports_exported(&prog, &mods, &[other]));
        assert!(!direct_imports_exported(&prog, &mods, &[(row.0, row.1, row.2, FuncId(8))]));
        assert!(!direct_imports_exported(&prog, &mods, &[row, (row.0, row.1, row.2, FuncId(3))]));
        assert!(!direct_imports_exported(&prog, &mods, &[row, row]));
        assert!(!direct_imports_exported(&prog, &mods, &[row, (1 << 28, 0, 0, FuncId(1))]));
    }

    /// The narrow certified build accepts a module's lambda table (`FunT` entry) and refuses,
    /// fail-closed, an entry capturing more than its arity.
    #[test]
    fn certified_build_checks_a_lambda_table() {
        let m = f0_module();
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        assert!(ssa::program::check_narrow(&prog, &core_ssa, true).is_ok());
        let mut wide = prog.clone();
        let e = wide.modules[0].exports[0];
        wide.modules[0].funs.push(beam::FunEntry {
            fun_atom: e.fun_atom,
            arity: e.arity,
            label: e.label,
            index: 0,
            num_free: 0,
            old_uniq: 0,
        });
        assert!(ssa::program::check_narrow(&wide, &core_ssa, true).is_ok());
        wide.modules[0].funs[0].num_free = e.arity + 1;
        let refused = ssa::program::check_narrow(&wide, &core_ssa, true).expect_err("refused");
        assert!(refused.message.contains("lambda, native record"), "{refused:?}");
    }

    /// The narrow certified build refuses, fail-closed, two modules with one name.
    #[test]
    fn certified_build_refuses_a_repeated_module_name() {
        let m = f0_module();
        let prog = beam::BeamProgram { modules: alloc::vec![m.clone()] };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        let twice = beam::BeamProgram { modules: alloc::vec![m.clone(), m] };
        let refused = ssa::program::check_narrow(&twice, &core_ssa, true).expect_err("refused");
        assert!(refused.message.contains("lambda, native record"), "{refused:?}");
    }

    /// `tables_narrow` refuses each table shape outside the narrow build, one at a time.
    #[test]
    fn tables_narrow_refuses_each_wide_table() {
        let m = f0_module();
        assert!(ssa::program::tables_narrow(&m));
        // A native record declaration the front end resolves is accepted.
        let mut r = m.clone();
        r.records.push(beam::NativeRecordDef {
            name_atom: 0,
            exported: false,
            field_atoms: alloc::vec![0],
            field_defaults: alloc::vec![Some(beam::BeamArg::Nil)],
        });
        assert!(ssa::program::tables_narrow(&r));
        // Two declarations of one name.
        let mut r2 = r.clone();
        r2.records.push(r.records[0].clone());
        assert!(!ssa::program::tables_narrow(&r2));
        // A field named twice.
        let mut r3 = r.clone();
        r3.records[0].field_atoms = alloc::vec![0, 0];
        r3.records[0].field_defaults = alloc::vec![None, None];
        assert!(!ssa::program::tables_narrow(&r3));
        // A default that is a literal.
        let mut r4 = r.clone();
        r4.records[0].field_defaults = alloc::vec![Some(beam::BeamArg::LiteralRef(0))];
        assert!(!ssa::program::tables_narrow(&r4));
        // A field past the atom table, and fields and defaults of different lengths.
        let mut r5 = r.clone();
        r5.records[0].field_atoms = alloc::vec![r.atoms.len() as u32];
        assert!(!ssa::program::tables_narrow(&r5));
        let mut r6 = r.clone();
        r6.records[0].field_defaults = alloc::vec![];
        assert!(!ssa::program::tables_narrow(&r6));
        // A lambda is accepted (the FunT switch): decoding checks its entry.
        let mut f = m.clone();
        f.funs.push(beam::FunEntry { fun_atom: 0, arity: 0, label: 1, index: 0, num_free: 0, old_uniq: 0 });
        assert!(ssa::program::tables_narrow(&f));
        // A lambda naming an atom past the table, an undefined label, or capturing past its arity.
        let mut fa = f.clone();
        fa.funs[0].fun_atom = fa.atoms.len() as u32;
        assert!(!ssa::program::tables_narrow(&fa));
        let mut fl = f.clone();
        fl.funs[0].label = 999_999;
        assert!(!ssa::program::tables_narrow(&fl));
        let mut ff = f.clone();
        ff.funs[0].num_free = 1;
        assert!(!ssa::program::tables_narrow(&ff));
        // The first atom is not the module name.
        let mut n = m.clone();
        n.name = alloc::string::String::from("not_the_first_atom");
        assert!(!ssa::program::tables_narrow(&n));
        // An import naming an atom past the table.
        let mut i = m.clone();
        let past = i.atoms.len() as u32;
        i.imports.push(beam::ImportEntry { mod_atom: past, fun_atom: 0, arity: 0 });
        assert!(!ssa::program::tables_narrow(&i));
        // A `call_ext_only` whose arity is not its import's.
        let mut c = m.clone();
        let k = c
            .code
            .iter()
            .position(|ins| ins.opcode == beam::opcodes::OP_CALL_EXT_ONLY)
            .expect("a call_ext_only");
        if let beam::BeamArg::Unsigned(a) = c.code[k].args[0] {
            c.code[k].args[0] = beam::BeamArg::Unsigned(a + 1);
        }
        assert!(!ssa::program::tables_narrow(&c));
        // A `bif0` of an import other than `erlang:self/0` and `erlang:node/0`.
        let mut b = m.clone();
        let atom = b.atoms.len() as u32;
        for text in ["erlang", "self", "node", "make_ref"] {
            b.atoms.push(alloc::string::String::from(text));
        }
        let import = b.imports.len() as u64;
        for (fun_atom, arity) in [(1, 0), (2, 0), (3, 0), (1, 1)] {
            b.imports.push(beam::ImportEntry { mod_atom: atom, fun_atom: atom + fun_atom, arity });
        }
        for (index, narrow) in [(0, true), (1, true), (2, false), (3, false), (4, false)] {
            let mut called = b.clone();
            called.code.push(beam::BeamInstr {
                opcode: beam::opcodes::OP_BIF0,
                args: alloc::vec![beam::BeamArg::Unsigned(import + index), beam::BeamArg::XReg(0)],
            });
            assert_eq!(ssa::program::tables_narrow(&called), narrow, "import {index}");
        }
        // An export naming an atom past the table.
        let mut x = m.clone();
        x.exports[0].fun_atom = x.atoms.len() as u32;
        assert!(!ssa::program::tables_narrow(&x));
        // An export naming a label no `label` instruction defines.
        let mut e = m.clone();
        e.exports[0].label = e.label_count + 7;
        assert!(!ssa::program::tables_narrow(&e));
        // A label defined twice.
        let mut l = m.clone();
        let first = l
            .code
            .iter()
            .position(|ins| ins.opcode == beam::opcodes::OP_LABEL)
            .expect("a label");
        let copy = l.code[first].clone();
        l.code.insert(first + 1, copy);
        assert!(!ssa::program::tables_narrow(&l));
    }

    /// The narrow certified build refuses, fail-closed, a module whose `func_info` is not
    /// followed by its entry label (`F0-FUNCTION`).
    #[test]
    fn certified_build_refuses_a_function_without_an_entry_label() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        let mut wide = prog.clone();
        let code = &mut wide.modules[0].code;
        let k = (0..code.len())
            .find(|&k| code[k].opcode == beam::opcodes::OP_FUNC_INFO)
            .expect("a func_info");
        code.insert(k + 1, beam::BeamInstr { opcode: 19, args: alloc::vec![] });
        let refused = ssa::program::check_narrow(&wide, &core_ssa, true).expect_err("refused");
        assert!(refused.message.contains("function range"), "{refused:?}");
    }

    /// The certified lift of a module exporting `prim_inet:send/2` (RESOLVE-CALL-FALLBACK (c)) drops the export row (`export_shadowed_mode`, `is_certified_shadowed`),
    /// the production lift keeps it (beamrt's builtin falls back to it outside a certified image).
    #[test]
    fn certified_build_shadows_a_fallback_override_export() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let mut renamed = prog.clone();
        let module = &mut renamed.modules[0];
        let (mname, fname, arity) = ("prim_inet", "send", 2);
        assert!(abi_names::is_closed_world_override(mname, fname, arity));
        module.atoms[0] = alloc::string::String::from(mname);
        let f = module.exports[0].fun_atom as usize;
        module.atoms[f] = alloc::string::String::from(fname);
        module.exports[0].arity = arity;
        let production = ssa::program::lift_program(&renamed).expect("lifts");
        let certified = ssa::program::lift_program_mode(&renamed, build_mode::CERTIFIED_BUILD).expect("lifts");
        assert_eq!(certified.exports.len() + 1, production.exports.len());
    }

    /// The certified build refuses, fail-closed, a module with an `-on_load` hook, and the
    /// default build does not.
    #[test]
    fn certified_build_refuses_an_on_load_module() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        assert!(m.on_load.is_none());
        let mut hooked = m.clone();
        hooked.on_load = Some((0, 0));
        let _ = beam::take_reflection_chunks(&mut m);
        let plain = alloc::vec![m];
        let with_hook = alloc::vec![plain[0].clone(), hooked];
        certified_no_on_load(&plain, build_mode::CERTIFIED_BUILD).expect("no hook");
        certified_no_on_load(&with_hook, 0).expect("default build");
        let refused = certified_no_on_load(&with_hook, build_mode::CERTIFIED_BUILD).expect_err("refused");
        assert!(refused.message.contains("on_load hook"), "{refused:?}");
    }

    /// The certified build refuses, fail-closed, a module whose `Attr` chunk holds a term
    /// outside the allowed ETF tags (here a map), and the default build does not.
    #[test]
    fn certified_build_refuses_a_map_attribute() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let map: &[u8] = &[131, 108, 0, 0, 0, 1, 116, 0, 0, 0, 0, 106];
        certified_reflection_etf(&[], &[], build_mode::CERTIFIED_BUILD).expect("empty");
        certified_reflection_etf(map, &[], 0).expect("default build");
        let refused = certified_reflection_etf(map, &[], build_mode::CERTIFIED_BUILD).expect_err("refused");
        assert!(refused.message.contains("Attr / CInf"), "{refused:?}");
        let refused = certified_reflection_etf(&[], map, build_mode::CERTIFIED_BUILD).expect_err("refused");
        assert!(refused.message.contains("Attr / CInf"), "{refused:?}");
        // The fixture's own chunks pass.
        let mut m = beam::decode_module(raw).expect("decodes");
        let (attributes, compile) = beam::take_reflection_chunks(&mut m);
        certified_reflection_etf(&attributes, &compile, build_mode::CERTIFIED_BUILD).expect("f0 passes");
    }

    /// The narrow certified build refuses, fail-closed, a module whose atom table names an atom
    /// twice (`U1`).
    #[test]
    fn certified_build_refuses_a_repeated_atom() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        ssa::program::check_narrow(&prog, &core_ssa, true).expect("f0 is narrow");
        let mut repeated = prog.clone();
        let last = repeated.modules[0].atoms.last().cloned().expect("an atom");
        repeated.modules[0].atoms.push(last);
        let refused = ssa::program::check_narrow(&repeated, &core_ssa, true).expect_err("refused");
        assert!(refused.message.contains("repeated atom"), "{refused:?}");
    }

    /// The narrow certified build refuses, fail-closed, a builtin tail call of `erlang:apply/3`.
    #[test]
    fn certified_build_refuses_an_apply_builtin_tail_call() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let mut core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        let erlang = core_ssa
            .atom_table
            .iter()
            .position(|a| a == "erlang")
            .expect("erlang atom") as u32;
        core_ssa.atom_table.push(alloc::string::String::from("apply"));
        let apply = (core_ssa.atom_table.len() - 1) as u32;
        let term = core_ssa
            .functions
            .iter_mut()
            .flat_map(|f| f.blocks.iter_mut())
            .map(|b| &mut b.term)
            .find(|t| matches!(t, ssa::SsaTerm::TailCallBif { .. }))
            .expect("a builtin tail call");
        *term = ssa::SsaTerm::TailCallBif {
            mod_atom: erlang,
            fun_atom: apply,
            args: alloc::vec![ssa::ValId(0), ssa::ValId(0), ssa::ValId(0)],
        };
        let refused = ssa::program::check_narrow(&prog, &core_ssa, true).expect_err("refused");
        assert!(refused.message.contains("apply builtin"), "{refused:?}");
    }

    /// The narrow certified build refuses, fail-closed, a non-tail builtin call of `erlang:apply/2`.
    #[test]
    fn certified_build_refuses_an_apply_builtin_call() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let mut core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        let erlang = core_ssa
            .atom_table
            .iter()
            .position(|a| a == "erlang")
            .expect("erlang atom") as u32;
        core_ssa.atom_table.push(alloc::string::String::from("apply"));
        let apply = (core_ssa.atom_table.len() - 1) as u32;
        let block = core_ssa
            .functions
            .iter_mut()
            .flat_map(|f| f.blocks.iter_mut())
            .next()
            .expect("a block");
        block.instrs.push(ssa::SsaInstr::CallBif {
            dst: ssa::ValId(0),
            mod_atom: erlang,
            fun_atom: apply,
            args: alloc::vec![ssa::ValId(0), ssa::ValId(0)],
            exc: None,
        });
        let refused = ssa::program::check_narrow(&prog, &core_ssa, true).expect_err("refused");
        assert!(refused.message.contains("apply builtin"), "{refused:?}");
    }

    /// The narrow certified build refuses, fail-closed, a `ConstSmall` whose value is not a `Term`.
    #[test]
    fn certified_build_refuses_a_non_term_constant() {
        let raw: &[u8] = include_bytes!("../../../tests/fixtures/f0/f0.beam");
        let mut m = beam::decode_module(raw).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        let prog = beam::BeamProgram { modules: alloc::vec![m] };
        let mut core_ssa = ssa::program::lift_program(&prog).expect("lifts");
        let (f, d) = core_ssa
            .functions
            .iter()
            .enumerate()
            .find_map(|(f, func)| {
                func.blocks.iter().flat_map(|b| b.instrs.iter()).find_map(|i| match i {
                    ssa::SsaInstr::ConstSmall { dst, .. } => Some((f, dst.0 as usize)),
                    _ => None,
                })
            })
            .expect("a ConstSmall");
        core_ssa.functions[f].val_types[d] = ssa::ValType::I64;
        let refused = ssa::program::check_narrow(&prog, &core_ssa, true).expect_err("refused");
        assert!(refused.message.contains("non-Term constant"), "{refused:?}");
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
            &mut MachEnds(None),
        );
        match refused {
            Err(e) => assert!(e.message.contains("allowlist"), "{e:?}"),
            Ok(_) => panic!("the certified build must refuse features.beam"),
        }
    }
}

#[cfg(test)]
mod local_funs_tests {
    use super::*;

    /// The production ends, with the reflection tail's local fun table changed by `tamper`.
    struct TamperEnds {
        inner: ProductionEnds,
        tamper: fn(&mut Vec<u8>, usize),
    }

    impl PipelineEnds for TamperEnds {
        fn record(&mut self, module: &beam::BeamModule, attributes: Vec<u8>, compile: Vec<u8>, raw: &[u8]) {
            self.inner.record(module, attributes, compile, raw)
        }
        fn extra_external(&self, low: &lower_rt::LowProgram) -> Vec<ssa::FuncId> {
            self.inner.extra_external(low)
        }
        fn encode(
            &mut self,
            mach: &mach::PhysMachProgram,
            target: Target,
        ) -> Result<(encode::CompiledProgram, encode::EncodeWitness), CompileError> {
            self.inner.encode(mach, target)
        }
        fn reflection(
            &mut self,
            out: &encode::CompiledProgram,
        ) -> Result<(Vec<String>, Vec<u8>, bool), CompileError> {
            let (atoms, mut tail, local_funs) = self.inner.reflection(out)?;
            assert!(local_funs, "the fixture has closures");
            let start = closure_rows::table_start(&tail).expect("tail header");
            let table = start + (8 - start % 8) % 8;
            (self.tamper)(&mut tail, table);
            Ok((atoms, tail, local_funs))
        }
    }

    const RING: &[u8] = include_bytes!("../../../tests/fixtures/proc_ring.beam");

    fn build(tamper: fn(&mut Vec<u8>, usize)) -> Result<encode::CompiledProgram, CompileError> {
        let raws: [&[u8]; 1] = [RING];
        let mut ends = TamperEnds { inner: ProductionEnds { reflection: Vec::new(), plain: false }, tamper };
        compile_program_with(&SliceModules(&raws), Target::LinuxX86_64, &witness::ProgramWitness::default(), 0, &mut ends)
    }

    fn refused(r: Result<encode::CompiledProgram, CompileError>) {
        match r {
            Err(e) => assert_eq!(e.message, "reflection atoms or local fun table differ from the program's", "{e:?}"),
            Ok(_) => panic!("a tampered local fun table must be refused"),
        }
    }

    #[test]
    fn untampered_local_funs_pass() {
        let out = build(|_, _| {}).expect("proc_ring compiles");
        assert!(!out.rodata.is_empty());
        for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
            compile_program(&[RING], target, &witness::ProgramWitness::default()).expect("compiles");
        }
    }

    #[test]
    fn tampered_free_count_is_refused() {
        refused(build(|tail, table| tail[table + 8 + 4] ^= 1));
    }

    #[test]
    fn tampered_module_or_name_is_refused() {
        refused(build(|tail, table| tail[table + 8 + 8] ^= 1));
        refused(build(|tail, table| tail[table + 8 + 12] ^= 1));
    }

    /// The local fun table's first row, in the linked `.rodata`: the tail starts at the export
    /// header's displacement (`check_linked_indices`).
    fn linked_row(out: &encode::CompiledProgram) -> usize {
        let off = encode::verify::export_table_offset(out).expect("export table");
        let fmt = u32::from_le_bytes(out.rodata[off + 4..off + 8].try_into().unwrap());
        let tail = &out.rodata[off + (fmt & 0x7fff_fff8) as usize..];
        off + (fmt & 0x7fff_fff8) as usize + closure_rows::table_rows(tail, true).expect("rows").0
    }

    #[test]
    fn tampered_new_index_is_refused() {
        match build(|tail, table| tail[table + 8 + 20] ^= 1) {
            Err(e) => assert_eq!(e.message, "local fun table's FunT indices or free counts differ from the program's", "{e:?}"),
            Ok(_) => panic!("a row with another FunT index must be refused"),
        }
    }

    #[test]
    fn tampered_num_free_is_refused() {
        // The end-to-end build refuses it already at the reflection check (the row key is
        // (xentry, num_free)); `linked_new_index_is_checked` covers check_linked_indices' own
        // num_free comparison on an image that passed the earlier checks.
        match build(|tail, table| tail[table + 8 + 4] ^= 1) {
            Err(e) => assert_eq!(e.message, "reflection atoms or local fun table differ from the program's", "{e:?}"),
            Ok(_) => panic!("a row with another free count must be refused"),
        }
    }

    #[test]
    fn linked_new_index_is_checked() {
        let mut out = build(|_, _| {}).expect("proc_ring compiles");
        let keys = fun_keys_of(&out);
        let (fun_index, fun_free) = ssa::program::fun_index_table(&ring_program(), &keys).expect("plan");
        assert!(closure_rows::check_linked_indices(&out, &fun_index, &fun_free));
        let row = linked_row(&out);
        out.rodata[row + 20] ^= 1;
        assert!(!closure_rows::check_linked_indices(&out, &fun_index, &fun_free));
        out.rodata[row + 20] ^= 1;
        out.rodata[row + 4] ^= 1;
        assert!(!closure_rows::check_linked_indices(&out, &fun_index, &fun_free), "a row's num_free is the FunT's");
        out.rodata[row + 4] ^= 1;
        out.rodata[row + 16] ^= 1;
        out.rodata[row + 24] ^= 1;
        assert!(closure_rows::check_linked_indices(&out, &fun_index, &fun_free), "old_index / old_uniq are not read");
        let none = alloc::vec![ssa::program::NO_FUN_INDEX; fun_index.len()];
        assert!(!closure_rows::check_linked_indices(&out, &none, &fun_free));
        assert!(!closure_rows::check_linked_indices(&out, &fun_index, &none));
    }

    #[test]
    fn repeated_closure_identity_is_refused() {
        let mut out = build(|_, _| {}).expect("proc_ring compiles");
        assert!(closure_rows::check_linked_keys_unique(&out));
        let row = linked_row(&out);
        let off = encode::verify::export_table_offset(&out).expect("export table");
        let fmt = u32::from_le_bytes(out.rodata[off + 4..off + 8].try_into().unwrap());
        let tail = &out.rodata[off + (fmt & 0x7fff_fff8) as usize..];
        assert!(closure_rows::table_rows(tail, true).expect("rows").1 >= 2, "two rows to repeat a key over");
        // Row 1 takes row 0's (mod_atom, new_index); its x-entry and free count stay its own.
        let (m0, i0) = (row + 8, row + 20);
        for k in 0..4 {
            out.rodata[row + 28 + 8 + k] = out.rodata[m0 + k];
            out.rodata[row + 28 + 20 + k] = out.rodata[i0 + k];
        }
        assert!(!closure_rows::check_linked_keys_unique(&out));
        // Another module atom with the same FunT index is another identity.
        out.rodata[row + 28 + 8] ^= 1;
        assert!(closure_rows::check_linked_keys_unique(&out));
    }

    fn ring_program() -> beam::BeamProgram {
        let mut m = beam::decode_module(RING).expect("decodes");
        let _ = beam::take_reflection_chunks(&mut m);
        beam::BeamProgram { modules: alloc::vec![m] }
    }

    /// The `(module atom, FuncId)` keys of the compiled functions (`fun_keys` reads the Mach
    /// program; the compiled functions are its functions in order, ids `0..n`).
    fn fun_keys_of(out: &encode::CompiledProgram) -> Vec<(u32, u32)> {
        out.funcs.iter().enumerate().map(|(g, f)| (f.mod_atom, g as u32)).collect()
    }

    #[test]
    fn dropped_row_is_refused() {
        refused(build(|tail, table| {
            let rows = u32::from_le_bytes(tail[table..table + 4].try_into().unwrap());
            tail[table..table + 4].copy_from_slice(&(rows - 1).to_le_bytes());
            let len = tail.len() - 28;
            tail.resize(len, 0);
        }));
    }

    #[test]
    fn duplicated_row_is_refused() {
        refused(build(|tail, table| {
            let rows = u32::from_le_bytes(tail[table..table + 4].try_into().unwrap());
            tail[table..table + 4].copy_from_slice(&(rows + 1).to_le_bytes());
            let row = tail[table + 8..table + 36].to_vec();
            tail.extend_from_slice(&row);
        }));
    }

    #[test]
    fn unsorted_rows_are_refused() {
        refused(build(|tail, table| {
            let rows = u32::from_le_bytes(tail[table..table + 4].try_into().unwrap()) as usize;
            assert!(rows >= 2, "the fixture has two closures");
            let a = table + 8;
            let first = tail[a..a + 28].to_vec();
            let second = tail[a + 28..a + 56].to_vec();
            tail[a..a + 28].copy_from_slice(&second);
            tail[a + 28..a + 56].copy_from_slice(&first);
        }));
    }

    #[test]
    fn trailing_bytes_are_refused() {
        refused(build(|tail, _| tail.push(0)));
    }
}
