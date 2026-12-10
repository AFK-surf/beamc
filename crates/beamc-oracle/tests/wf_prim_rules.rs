//! wf's per-`PrimOp` result rules on real programs: every stage boundary of the optimizer
//! (`opt_begin` input, each checkpoint, the final output) passes `wf::check_program`.
//!
//! The repo corpus (each tracked `.beam` alone) runs by default. `WF_RULES_LISTS` adds more
//! programs: a `:`-separated list of files, each a whitespace-separated list of `.beam`
//! paths (absolute, or relative to the repo root) compiled as one program (W1, W2, the OTP set).

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt::{self, wf};
use beamc_core::ssa::{lift_program, SsaProgram};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[derive(Default)]
struct Count {
    checks: u64,
    rejected: BTreeMap<String, u64>,
}

fn check(c: &mut Count, stage: &str, p: &SsaProgram) {
    c.checks += 1;
    if let Err(e) = wf::check_program(p) {
        // Name the function (`(func N)` in the message) for the report.
        let who = e
            .message
            .rsplit("func ")
            .next()
            .and_then(|r| r.trim_end_matches(')').parse::<usize>().ok())
            .and_then(|i| p.functions.get(i))
            .map(|f| format!(" = {}:{}/{}", p.atom_table[f.mod_atom as usize], p.atom_table[f.fun_atom as usize], f.arity))
            .unwrap_or_default();
        *c.rejected.entry(format!("{stage}: {}{who}", e.message)).or_default() += 1;
    }
}

/// `optimize_program_with_stats`'s stages, checking the program at every boundary.
fn run(c: &mut Count, prog: &SsaProgram, w: &beamc_core::witness::ProgramWitness) {
    check(c, "opt_begin", prog);
    let Ok(mut run) = opt::opt_begin(prog, w) else { return };
    opt::opt_fold(&mut run);
    check(c, "after fold", &run.p);
    opt::opt_inline_tco(&mut run);
    check(c, "after inline/tco", &run.p);
    opt::opt_sroa_dualabi(&mut run, w);
    check(c, "after sroa/dualabi", &run.p);
    let (out, st) = opt::optimize_program_with_stats(prog, w).expect("optimizer");
    if !st.fell_back {
        check(c, "final", &out);
    } else {
        *c.rejected.entry("optimizer fell back".to_string()).or_default() += 1;
    }
}

fn load(paths: &[PathBuf]) -> Option<(SsaProgram, beamc_core::witness::ProgramWitness)> {
    let mut modules = Vec::new();
    for p in paths {
        let bytes = std::fs::read(p).ok()?;
        modules.push(decode_module(&bytes).ok()?);
    }
    let beam = BeamProgram { modules };
    let ssa = lift_program(&beam).ok()?;
    let w = beamc_oracle::plan_program(&beam, &ssa);
    Some((ssa, w))
}

#[test]
fn prim_result_rules_accept_every_stage() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut total = Count::default();
    let out = std::process::Command::new("git").args(["ls-files", "*.beam"]).current_dir(&root).output().unwrap();
    let mut repo = 0;
    for l in String::from_utf8(out.stdout).unwrap().lines() {
        if let Some((ssa, w)) = load(&[root.join(l)]) {
            run(&mut total, &ssa, &w);
            repo += 1;
        }
    }
    eprintln!("repo corpus: {repo} programs, {} checks, {} rejections", total.checks, total.rejected.values().sum::<u64>());
    if let Ok(lists) = std::env::var("WF_RULES_LISTS") {
        for list in lists.split(':') {
            let text = std::fs::read_to_string(list).expect("list");
            let paths: Vec<PathBuf> = text.split_whitespace().map(|l| root.join(l)).collect();
            let before = (total.checks, total.rejected.values().sum::<u64>());
            match load(&paths) {
                Some((ssa, w)) => run(&mut total, &ssa, &w),
                None => panic!("{list}: could not load"),
            }
            eprintln!(
                "{list}: {} modules, {} checks, {} rejections",
                paths.len(),
                total.checks - before.0,
                total.rejected.values().sum::<u64>() - before.1
            );
        }
    }
    for (k, n) in &total.rejected {
        eprintln!("  REJECT x{n}: {k}");
    }
    assert!(total.rejected.is_empty(), "wf rejected programs (see REJECT lines)");
}
