//! Per-function census of the certified build's stage checkers (`scripts/headline`).
//!
//! The certified build (`beamc_core::compile_program_certified`) is all or nothing: one rejected
//! function fails the whole program. To see where the certified build stops, this census runs
//! the same stages one function at a time. Every stage is a public `beamc_core` function and
//! takes the same input as in `compile_program_with` in mode `CERTIFIED_BUILD`. That means the
//! same lowering mode, the same certified re-check and the same `extra_external`
//! (`reflected_fun_ids_for_low`). The test below checks this byte for byte against
//! `compile_program_certified`.
//!
//! There are two differences from the certified build, and both are why its numbers are a
//! counterfactual upper bound rather than what the certified build accepts:
//! - a function the certified `lower_rt` rejects is lowered in production mode, so the rest of
//!   the program can still be selected and encoded. It stays rejected at that stage and at every
//!   later stage;
//! - `verify_encoded` is run on the result, although the certified build does not call it today.
//!
//! The selection stage is the certified build's own gate: `linear_check_certified` per function
//! (`check_program_strict`), so a function is accepted only on `check_func_cert`'s verdict.

use beamc_core::beam::{decode_module, take_reflection_chunks, BeamProgram};
use beamc_core::mach_verify::linear::{linear_check_certified, LinearVerdict};
use beamc_core::module_reflection::{self, ModuleReflection};
use beamc_core::witness::ProgramWitness;
use beamc_core::{build_mode, encode, lower_rt, mach, opt, ssa, CompileError, Target};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Accept,
    Reject(String),
}

impl Verdict {
    pub fn accepted(&self) -> bool {
        matches!(self, Verdict::Accept)
    }
}

/// One stage of the census, with one verdict per function (a stage that decides the whole
/// program at once, `per_function == false`, repeats its verdict for every function).
pub struct Stage {
    pub name: &'static str,
    pub per_function: bool,
    pub verdicts: Vec<Verdict>,
}

pub struct Census {
    /// `module:function/arity`, `module`, and whether it is `module_info/0,1`, per function.
    pub names: Vec<String>,
    pub modules: Vec<String>,
    pub module_info: Vec<bool>,
    pub stages: Vec<Stage>,
    /// Every rejection class of each function, not only the first: `lower_rt:<class>` when the
    /// certified `lower_rt` (or its re-check) rejects it; every form of the function outside the
    /// selection checker's table as `selection:uncovered:<form>` (or, when all are inside,
    /// `selection:<verdict class>` if `linear_check` still rejects); `encode:` / `reflection:`
    /// when the program-level stage rejects. Empty when every stage accepts the function.
    pub classes: Vec<Vec<String>>,
    /// The production ends' object for the census's machine program (`None` when encoding or
    /// `attach` rejects it).
    pub object: Option<encode::CompiledProgram>,
    pub seconds: Seconds,
}

#[derive(Default, Clone, Copy)]
pub struct Seconds {
    pub front: f64,
    pub lower_rt: f64,
    pub selection: f64,
    pub encode_verify: f64,
}

/// Collapse a rejection message to its class: keep at most two colon-separated parts, digits as
/// `#` (`certified build: wide operations are not lowered (stage ###)`).
pub fn class(msg: &str) -> String {
    let head: String = msg.split(':').take(2).collect::<Vec<_>>().join(":");
    let mut o = String::new();
    for c in head.chars().take(90) {
        o.push(if c.is_ascii_digit() { '#' } else { c });
    }
    o.trim().to_string()
}

/// The program as the certified build selects it: certified `lower_rt` (with the production
/// fallback for the functions it rejects, see the module comment), then selection with the
/// production ends' extra externals. Shared by the census and `selection-mutants`.
pub struct Selected {
    pub low: lower_rt::LowProgram,
    pub mach: mach::PhysMachProgram,
    /// Interprocedural match-context parameter mask per function (`linear_check`'s last input).
    pub match_ctx: Vec<u64>,
    /// The certified `lower_rt` (and its re-check) verdict per function.
    pub lower: Vec<Verdict>,
    pub reflection: Vec<ModuleReflection>,
    pub front_s: f64,
    pub lower_s: f64,
    pub select_s: f64,
}

/// `Err` when the program as a whole does not get through the front end (a module that does
/// not decode, lift or the IR check failing) or selection.
pub fn selected_program(
    raws: &[&[u8]],
    target: Target,
    witness: impl FnOnce(&BeamProgram, &ssa::SsaProgram) -> ProgramWitness,
) -> Result<Selected, CompileError> {
    let t0 = std::time::Instant::now();
    let mut modules = Vec::with_capacity(raws.len());
    let mut reflection = Vec::with_capacity(raws.len());
    for raw in raws {
        let mut module = decode_module(raw)?;
        let (attributes, compile) = take_reflection_chunks(&mut module);
        reflection.push(ModuleReflection::from_parts(
            &module, attributes, compile, raw,
        ));
        modules.push(module);
    }
    let beam = BeamProgram { modules };
    let core = ssa::lift_program(&beam)?;
    opt::wf::check_program(&core)?;
    let witness = witness(&beam, &core);
    let front = t0.elapsed().as_secs_f64();

    // lower_rt in the certified mode, then the certified re-check (`recheck_lowered`).
    let t1 = std::time::Instant::now();
    let all = lower_rt::program_all_atom_id(&core);
    let mut lowered = Vec::with_capacity(core.functions.len());
    let mut v_lower = Vec::with_capacity(core.functions.len());
    for (i, f) in core.functions.iter().enumerate() {
        if f.id.0 as usize != i {
            return Err(CompileError::new(
                "headline",
                "function id does not match its index".into(),
            ));
        }
        match lower_rt::lower_function_with_atom_mode(f, all, build_mode::CERTIFIED_BUILD) {
            Ok(low) => {
                lowered.push(low);
                v_lower.push(Verdict::Accept);
            }
            Err(e) => {
                v_lower.push(Verdict::Reject(class(&e.message)));
                lowered.push(lower_rt::lower_function_with_atom_mode(f, all, 0)?);
            }
        }
    }
    let low = lower_rt::LowProgram {
        atom_table: core.atom_table.clone(),
        functions: lowered,
        exports: core.exports.clone(),
        literals: core.literals.clone(),
        on_load: core.on_load.clone(),
        records: core.records.clone(),
    };
    let recheck = ssa::SsaProgram {
        functions: low.functions.iter().map(|l| l.ssa.clone()).collect(),
        ..core.clone()
    };
    for (k, v) in v_lower.iter_mut().enumerate() {
        if v.accepted() {
            if opt::wf::check_function(&recheck, k).is_err() {
                *v = Verdict::Reject("certified re-check: wf::check_function".into());
            } else if ssa::verify::verify_code(&recheck.functions[k]) != ssa::verify::VERIFY_OK {
                *v = Verdict::Reject("certified re-check: verify_code".into());
            }
        }
    }
    let lower_s = t1.elapsed().as_secs_f64();

    // Selection with the production ends' extra externals.
    let t2 = std::time::Instant::now();
    let extra = module_reflection::reflected_fun_ids_for_low(&low, &reflection);
    let mprog = mach::select_and_validate_with_external(&low, target, &witness.regalloc, &extra)?;
    let mctx = mach::compute_match_ctx_params_with_external(&low, &extra);
    Ok(Selected {
        low,
        mach: mprog,
        match_ctx: mctx,
        lower: v_lower,
        reflection,
        front_s: front,
        lower_s,
        select_s: t2.elapsed().as_secs_f64(),
    })
}

/// Every reason `linear_check`'s coverage step finds `fi` uncovered, deduplicated in order: the
/// match-context checks it makes first, then `table_uncovered_all`.
pub fn uncovered_all(
    low: &lower_rt::LowProgram,
    fi: usize,
    target: Target,
    match_ctx: &[u64],
) -> Vec<&'static str> {
    let mut out: Vec<&'static str> = Vec::new();
    if fi >= match_ctx.len() || match_ctx.len() != low.functions.len() {
        out.push("match-context masks missing");
    } else if match_ctx[fi] != 0 {
        out.push("match-context parameters");
    }
    for w in table_uncovered_all(low, fi, target, match_ctx) {
        if !out.contains(&w) {
            out.push(w);
        }
    }
    out
}

/// Every form of function `fi` outside the selection checker's table, deduplicated, in the
/// order `matcher::uncovered_reason` meets them (it stops at the first: the test
/// `uncovered_all_starts_with_uncovered_reason` pins the two together).
pub fn table_uncovered_all(
    low: &lower_rt::LowProgram,
    fi: usize,
    target: Target,
    match_ctx: &[u64],
) -> Vec<&'static str> {
    use beamc_core::mach_verify::linear::matcher::{classify_instr, classify_term, instr_name, term_name};
    use beamc_core::ssa::ValType;
    let f = &low.functions[fi].ssa;
    let nargs = beamc_core::mach::reg_info(target).args.len();
    let mut out: Vec<&'static str> = Vec::new();
    let mut add = |w: &'static str| {
        if !out.contains(&w) {
            out.push(w);
        }
    };
    if f.blocks.is_empty() {
        add("no blocks");
        return out;
    }
    if f.ret_types.len() != 1 || f.ret_types[0] != ValType::Term {
        add("non-Term or multi-value return type");
    }
    if f.blocks[0].params.len() > nargs {
        add("parameters beyond the argument registers");
    }
    for blk in &f.blocks {
        for ins in &blk.instrs {
            if classify_instr(f, &low.atom_table, ins).is_none() {
                add(instr_name(ins));
            }
        }
        if classify_term(f, &low.atom_table, &low.functions, match_ctx, nargs, &blk.term).is_none() {
            add(term_name(&blk.term));
        }
    }
    if f.val_types.iter().any(|t| *t != ValType::Term && *t != ValType::I64) {
        add("value type outside Term/I64");
    }
    out
}

/// The census of one program. `Err` when the program as a whole does not get through the
/// front end (a module that does not decode, lift or the IR check failing): then nothing is
/// measured.
pub fn census(
    raws: &[&[u8]],
    target: Target,
    witness: impl FnOnce(&BeamProgram, &ssa::SsaProgram) -> ProgramWitness,
) -> Result<Census, CompileError> {
    let Selected {
        low,
        mach: mprog,
        match_ctx: mctx,
        lower: v_lower,
        reflection,
        front_s: front,
        lower_s,
        select_s,
    } = selected_program(raws, target, witness)?;
    // The selection checker.
    let t2 = std::time::Instant::now();
    let mut v_sel = Vec::with_capacity(low.functions.len());
    for (i, mf) in mprog.functions.iter().enumerate().take(low.functions.len()) {
        v_sel.push(
            match linear_check_certified(&low, i, target, mf, &mctx) {
                LinearVerdict::Accepted(_) => Verdict::Accept,
                LinearVerdict::Uncovered(why) => {
                    Verdict::Reject(format!("uncovered:{}", class(why)))
                }
                LinearVerdict::Mismatch { why, .. } => {
                    Verdict::Reject(format!("mismatch:{}", class(why)))
                }
            },
        );
    }
    let selection_s = select_s + t2.elapsed().as_secs_f64();

    // Encoding and `verify_encoded`: one verdict for the whole program.
    let t3 = std::time::Instant::now();
    let enc = match encode::encode_program_witness(&mprog, target) {
        Ok((out, wit)) => match encode::verify::verify_encoded_coverage(&mprog, &out, &wit) {
            Ok(_) => Verdict::Accept,
            Err(e) => Verdict::Reject(format!("verify_encoded: {}", class(&e.message))),
        },
        Err(e) => Verdict::Reject(format!("encode: {}", class(&e.message))),
    };
    // The production ends' object (`encode_program` + `module_reflection::attach`, as
    // `ProductionEnds::finish`): `attach` is the reflection stage's verdict.
    let (object, refl) = match encode::encode_program(&mprog, target) {
        Ok(mut program) => match module_reflection::attach(&mut program, reflection) {
            Ok(()) => (Some(program), Verdict::Accept),
            Err(e) => (
                None,
                Verdict::Reject(format!("attach: {}", class(&e.message))),
            ),
        },
        Err(e) => (
            None,
            Verdict::Reject(format!("encode: {}", class(&e.message))),
        ),
    };
    let encode_s = t3.elapsed().as_secs_f64();

    let n = low.functions.len();
    let mut classes: Vec<Vec<String>> = vec![Vec::new(); n];
    for (i, cl) in classes.iter_mut().enumerate() {
        if let Verdict::Reject(r) = &v_lower[i] {
            cl.push(format!("lower_rt:{r}"));
        }
        if let Verdict::Reject(r) = &v_sel[i] {
            let unc = uncovered_all(&low, i, target, &mctx);
            if unc.is_empty() {
                cl.push(format!("selection:{r}"));
            } else {
                for w in unc {
                    cl.push(format!("selection:uncovered:{}", class(w)));
                }
            }
        }
        for (name, v) in [("encode", &enc), ("reflection", &refl)] {
            if let Verdict::Reject(r) = v {
                cl.push(format!("{name}:{r}"));
            }
        }
    }
    let mut names = Vec::with_capacity(n);
    let mut mods = Vec::with_capacity(n);
    let mut module_info = Vec::with_capacity(n);
    for l in &low.functions {
        let f = &l.ssa;
        let m = low.atom_table[f.mod_atom as usize].clone();
        let fun = &low.atom_table[f.fun_atom as usize];
        names.push(format!("{}:{}/{}", m, fun, f.arity));
        module_info.push(fun == "module_info");
        mods.push(m);
    }
    // decode, lift and wf decide the whole program and the census only gets here when they all
    // accept it, so their verdicts are `Accept` for every function.
    let program = |name, v: Verdict| Stage {
        name,
        per_function: false,
        verdicts: vec![v; n],
    };
    Ok(Census {
        names,
        modules: mods,
        module_info,
        classes,
        stages: vec![
            program("decode", Verdict::Accept),
            program("lift", Verdict::Accept),
            program("wf", Verdict::Accept),
            Stage {
                name: "lower_rt",
                per_function: true,
                verdicts: v_lower,
            },
            Stage {
                name: "selection",
                per_function: true,
                verdicts: v_sel,
            },
            program("encode", enc),
            program("reflection", refl),
        ],
        object,
        seconds: Seconds {
            front,
            lower_rt: lower_s,
            selection: selection_s,
            encode_verify: encode_s,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `table_uncovered_all` lists every uncovered form; its first must be the one
    /// `matcher::uncovered_reason` (what `linear_check` reports) stops at, and it is empty
    /// exactly when that is `None`.
    #[test]
    fn uncovered_all_starts_with_uncovered_reason() {
        use beamc_core::mach_verify::linear::matcher::uncovered_reason;
        let fixtures: [&[u8]; 3] = [
            include_bytes!("../../beamc-core/tests/fixtures/features.beam"),
            include_bytes!("../../beamc-core/tests/fixtures/xa.beam"),
            include_bytes!("../../beamc-core/tests/fixtures/xb.beam"),
        ];
        for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
            let s = selected_program(&fixtures, target, |_, _| ProgramWitness::default()).expect("selected");
            let ri = beamc_core::mach::reg_info(target);
            let mut uncovered = 0;
            for i in 0..s.low.functions.len() {
                let all = table_uncovered_all(&s.low, i, target, &s.match_ctx);
                let first = uncovered_reason(&s.low.functions[i].ssa, &s.low.atom_table, &s.low.functions, &s.match_ctx, ri.args.len());
                assert_eq!(all.first().copied(), first, "fn {i} on {target:?}: {all:?}");
                uncovered += first.is_some() as usize;
            }
            assert!(uncovered > 0, "the fixtures must have an uncovered function for the test to mean something");
        }
    }

    /// Where the certified `lower_rt` accepts every function, the census runs exactly the
    /// certified build: same lowering, re-check, `extra_external`, selection, encoding and
    /// reflection. When the selection gate accepts every function too, its object is byte for
    /// byte `compile_program_certified`'s; otherwise the certified build fails at the gate
    /// (`linear_check`), as the census says.
    #[test]
    fn census_matches_the_certified_build() {
        let fixtures: [&[u8]; 3] = [
            include_bytes!("../../beamc-core/tests/fixtures/features.beam"),
            include_bytes!("../../beamc-core/tests/fixtures/xa.beam"),
            include_bytes!("../../beamc-core/tests/fixtures/xb.beam"),
        ];
        // The F0 sample, which the gate accepts: the byte comparison runs on it.
        let f0: [&[u8]; 1] = [include_bytes!("../../../tests/fixtures/f0/f0.beam")];
        let mut matched = 0usize;
        for (fixtures, target) in [
            (&fixtures[..], Target::LinuxX86_64),
            (&fixtures[..], Target::LinuxAArch64),
            (&f0[..], Target::LinuxX86_64),
            (&f0[..], Target::LinuxAArch64),
        ] {
            let w = ProgramWitness::default();
            let c = census(fixtures, target, |_, _| ProgramWitness::default()).expect("census");
            assert!(
                c.stages[0].verdicts.iter().all(Verdict::accepted),
                "the fixture must be accepted by the certified lower_rt for the comparison to hold"
            );
            let ours = c.object.expect("census object");
            let selected = c
                .stages
                .iter()
                .find(|s| s.name == "selection")
                .expect("selection stage");
            match beamc_core::compile_program_certified(fixtures, target, &w) {
                Ok(certified) => {
                    matched += 1;
                    assert!(
                        selected.verdicts.iter().all(Verdict::accepted),
                        "the certified build accepted what the census's gate refuses ({target:?})"
                    );
                    assert_eq!(
                        ours, certified,
                        "census object differs from compile_program_certified ({target:?})"
                    );
                }
                Err(e) => {
                    assert_eq!(e.stage, "linear_check", "{target:?}: {e:?}");
                    assert!(
                        !selected.verdicts.iter().all(Verdict::accepted),
                        "the census's gate accepts what the certified build refuses ({target:?})"
                    );
                }
            }
        }
        assert!(matched > 0, "the byte comparison never ran");
    }
}
