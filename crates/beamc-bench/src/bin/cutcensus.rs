//! `cutcensus`: the headline census (`beamc_bench::headline`, SF #1305's unit) with one more
//! per-function stage, `cut`: the census-only SSA → Mach certificate emitter
//! (`beamc_bench::machcut`) and `certcheck_mach::check_mach` in place of `linear_check`.
//! Not a trusted path (the trusted Mach producer is E2).
//!
//! usage: cutcensus <file.beam>...   (one program; run once per module for the per-module unit)
//! prints one TSV row per function:
//!   name, module, module_info, lower_rt, selection, encode, reflection, cut, ssa_uncovered,
//!   features, check_func_cert (the certified gate: `linear_check_certified`)
//! (`ssa_uncovered`: every SSA row / terminator kind `check_mach` cannot relate, `;`-separated;
//! when non-empty, `cut` is `reject:check_mach:UNDEF:<first>` without running the emitter)
//! each verdict `accept` or `reject:<class>`; `cut` is `accept`, `reject:emitter:<reason>` or
//! `reject:check_mach:<code>`. Exit 1 (nothing printed) when the front end refuses the program.

use beamc_bench::headline::{census, selected_program, Verdict};
use beamc_bench::machcut::{check_function, checker_uncovered, features, Outcome};
use beamc_core::beam::BeamProgram;
use beamc_core::ssa::SsaProgram;
use beamc_core::witness::ProgramWitness;
use beamc_core::Target;

fn witness(beam: &BeamProgram, ssa: &SsaProgram) -> ProgramWitness {
    beamc_oracle::analyze_program_for(beam, ssa, Target::LinuxX86_64)
}

fn v(x: &Verdict) -> String {
    match x {
        Verdict::Accept => "accept".into(),
        Verdict::Reject(r) => format!("reject:{}", r.replace(['\t', '\n'], " ")),
    }
}

fn main() {
    let files: Vec<String> = std::env::args().skip(1).collect();
    let target = Target::LinuxX86_64;
    let raw: Vec<Vec<u8>> = files
        .iter()
        .map(|p| {
            std::fs::read(p).unwrap_or_else(|e| {
                eprintln!("cutcensus: read {p}: {e}");
                std::process::exit(1)
            })
        })
        .collect();
    let raws: Vec<&[u8]> = raw.iter().map(|r| r.as_slice()).collect();
    let c = match census(&raws, target, witness) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("cutcensus: front end: {}: {}", e.stage, e.message);
            std::process::exit(1)
        }
    };
    let s = match selected_program(&raws, target, witness) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cutcensus: selection: {}: {}", e.stage, e.message);
            std::process::exit(1)
        }
    };
    if let Ok(path) = std::env::var("CUT_CALLGRAPH") {
        // One row per function: index, name, exported (0/1), static callees (indices),
        // BIF / remote calls left unresolved (`mod:fun/arity`), dynamic call kinds.
        use beamc_core::ssa::{SsaInstr, SsaTerm};
        use std::fmt::Write as _;
        let low = &s.low;
        let atom = |a: u32| low.atom_table.get(a as usize).cloned().unwrap_or_default();
        let mut out = String::new();
        for (i, l) in low.functions.iter().enumerate() {
            let f = &l.ssa;
            let exported = low.exports.iter().any(|e| e.3 .0 as usize == i);
            let (mut callees, mut bifs, mut dynk): (Vec<u32>, Vec<String>, Vec<&str>) =
                (Vec::new(), Vec::new(), Vec::new());
            for b in &f.blocks {
                for ins in &b.instrs {
                    match ins {
                        SsaInstr::CallDirect { callee, .. } => callees.push(callee.0),
                        SsaInstr::MakeFun { callee, .. } => callees.push(callee.0),
                        SsaInstr::CallBif {
                            mod_atom,
                            fun_atom,
                            args,
                            ..
                        } => bifs.push(format!(
                            "{}:{}/{}",
                            atom(*mod_atom),
                            atom(*fun_atom),
                            args.len()
                        )),
                        SsaInstr::CallApply { .. } => dynk.push("CallApply"),
                        SsaInstr::CallFun { .. } => dynk.push("CallFun"),
                        _ => {}
                    }
                }
                match &b.term {
                    SsaTerm::TailCallDirect { callee, .. } => callees.push(callee.0),
                    SsaTerm::TailCallBif {
                        mod_atom,
                        fun_atom,
                        args,
                    } => bifs.push(format!(
                        "{}:{}/{}",
                        atom(*mod_atom),
                        atom(*fun_atom),
                        args.len()
                    )),
                    SsaTerm::TailCallApply { .. } => dynk.push("TailCallApply"),
                    SsaTerm::TailCallFun { .. } => dynk.push("TailCallFun"),
                    _ => {}
                }
            }
            callees.sort_unstable();
            callees.dedup();
            bifs.sort();
            bifs.dedup();
            dynk.sort_unstable();
            dynk.dedup();
            let _ = writeln!(
                out,
                "{}\t{}\t{}\t{}\t{}\t{}",
                i,
                c.names.get(i).cloned().unwrap_or_default(),
                exported as u8,
                callees
                    .iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(","),
                bifs.join(","),
                dynk.join(",")
            );
        }
        let _ = std::fs::write(&path, out);
    }
    let sigs: Vec<(u32, u32)> = s
        .mach
        .functions
        .iter()
        .map(|m| (m.nparams, m.nrets))
        .collect();
    let stage = |name: &str| {
        c.stages
            .iter()
            .find(|st| st.name == name)
            .map(|st| &st.verdicts)
    };
    let (lower, sel, enc, refl) = (
        stage("lower_rt"),
        stage("selection"),
        stage("encode"),
        stage("reflection"),
    );
    for i in 0..c.names.len() {
        let cut = if i < s.mach.functions.len() {
            let mf = &s.mach.functions[i];
            let dump = std::env::var("CUT_DUMP").ok().as_deref() == Some(c.names[i].as_str());
            beamc_bench::machcut::TRACE.store(dump, std::sync::atomic::Ordering::Relaxed);
            if dump {
                for (bi, b) in s.low.functions[i].ssa.blocks.iter().enumerate() {
                    eprintln!("B{bi} params={:?}", b.params);
                    for ins in &b.instrs {
                        eprintln!("    {ins:?}");
                    }
                    eprintln!("    => {:?}", b.term);
                }
                for (k, op) in mf.ops.iter().enumerate() {
                    eprintln!("{k:4} {op:?}");
                }
                eprintln!("regalloc {:?}", mf.regalloc.assignments);
                eprintln!("nfuncs {}", s.mach.functions.len());
            }
            let unc = checker_uncovered(&s.low.functions[i].ssa, &s.low.atom_table);
            if !unc.is_empty() {
                format!("reject:check_mach:UNDEF:{}\t{}", unc[0], unc.join(";"))
            } else {
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    check_function(&s.low, i, mf, &sigs)
                }));
                match r {
                    Ok(Outcome::Accept) => "accept\t-".to_string(),
                    Ok(o) => format!("reject:{}\t-", o.class()),
                    Err(_) => "reject:emitter:panic\t-".to_string(),
                }
            }
        } else {
            "reject:emitter:no-mach-function\t-".to_string()
        };
        let col = |x: Option<&Vec<Verdict>>| x.map(|vs| v(&vs[i])).unwrap_or_else(|| "-".into());
        let feats = if i < s.low.functions.len() {
            features(&s.low.functions[i].ssa).join(";")
        } else {
            String::new()
        };
        // The certified build's selection gate: `linear_check` + `check_func_cert`.
        let cfc = if i < s.mach.functions.len() {
            match beamc_core::mach_verify::linear::linear_check_certified(
                &s.low,
                i,
                target,
                &s.mach.functions[i],
                &s.match_ctx,
            ) {
                beamc_core::mach_verify::linear::LinearVerdict::Accepted(_) => "accept".to_string(),
                beamc_core::mach_verify::linear::LinearVerdict::Uncovered(w) => {
                    format!("reject:uncovered:{w}")
                }
                beamc_core::mach_verify::linear::LinearVerdict::Mismatch { why, .. } => {
                    format!("reject:mismatch:{why}")
                }
            }
        } else {
            "reject:no-mach-function".to_string()
        };
        let nw = beamc_bench::machcut::NARROW_WRITES.swap(0, std::sync::atomic::Ordering::Relaxed);
        let mw = beamc_bench::machcut::MEM_WRITES.swap(0, std::sync::atomic::Ordering::Relaxed);
        println!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            c.names[i],
            c.modules[i],
            c.module_info[i] as u8,
            col(lower),
            col(sel),
            col(enc),
            col(refl),
            cut,
            if feats.is_empty() {
                "-".to_string()
            } else {
                feats
            },
            cfc.replace(['\t', '\n'], " "),
            mw,
            nw
        );
    }
}
