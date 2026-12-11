//! `opt::ctx_params` (a match context may only be passed to a parameter that accepts one) on real
//! programs: no context-passing call site is rejected at the optimizer's input or output.
//!
//! The repo corpus (each tracked `.beam` alone) runs by default; `WF_CTX_LISTS` adds programs: a
//! `:`-separated list of files, each a whitespace-separated list of `.beam` paths (absolute, or
//! relative to the repo root) compiled as one program (W1, W2, the OTP set).

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt::{self, ctx_params};
use beamc_core::ssa::{lift_program, SsaProgram};
use std::path::{Path, PathBuf};
use std::time::Instant;

fn load(paths: &[PathBuf]) -> Option<(SsaProgram, beamc_core::witness::ProgramWitness)> {
    let mut modules = Vec::new();
    for p in paths {
        modules.push(decode_module(&std::fs::read(p).ok()?).ok()?);
    }
    let beam = BeamProgram { modules };
    let ssa = lift_program(&beam).ok()?;
    let w = beamc_oracle::plan_program(&beam, &ssa);
    Some((ssa, w))
}

fn name(p: &SsaProgram, i: usize) -> String {
    let f = &p.functions[i];
    format!("{}:{}/{}", p.atom_table[f.mod_atom as usize], p.atom_table[f.fun_atom as usize], f.arity)
}

fn program_name(p: &SsaProgram) -> String {
    match p.functions.first() {
        Some(_) => name(p, 0),
        None => String::from("(empty)"),
    }
}

/// (checks, rejections, microseconds of the check).
fn run(p: &SsaProgram, w: &beamc_core::witness::ProgramWitness, bad: &mut Vec<String>) -> (u32, u32, u128) {
    let (mut checks, mut rejected, mut us) = (0, 0, 0);
    let mut one = |q: &SsaProgram, stage: &str| {
        checks += 1;
        let t = Instant::now();
        let r = ctx_params::first_bad_ctx_call(q);
        us += t.elapsed().as_micros();
        if let Some(i) = r {
            rejected += 1;
            bad.push(format!("{stage}: {}", name(q, i)));
        }
    };
    one(p, "input");
    match opt::optimize_program_with_stats(p, w) {
        Ok((out, st)) => {
            if st.fell_back {
                // A fallback hides the output from this check; the optimizer falls back when an
                // inter-stage `wf` check (this one included) rejects, so it counts as a rejection.
                rejected += 1;
                bad.push(format!("fallback: {}", program_name(p)));
            } else {
                one(&out, "output");
            }
        }
        Err(e) => eprintln!("  optimizer input rejected: {}", e.message),
    }
    (checks, rejected, us)
}

#[test]
fn context_passing_sites_target_accepting_parameters() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = std::process::Command::new("git").args(["ls-files", "*.beam"]).current_dir(&root).output().unwrap();
    let mut bad = Vec::new();
    let (mut checks, mut rejected, mut us, mut programs) = (0, 0, 0, 0);
    for l in String::from_utf8(out.stdout).unwrap().lines() {
        if let Some((p, w)) = load(&[root.join(l)]) {
            let (c, r, t) = run(&p, &w, &mut bad);
            checks += c;
            rejected += r;
            us += t;
            programs += 1;
        }
    }
    eprintln!("repo corpus: {programs} programs, {checks} checks, {rejected} rejections, {us} us");
    if let Ok(lists) = std::env::var("WF_CTX_LISTS") {
        for list in lists.split(':') {
            let paths: Vec<PathBuf> =
                std::fs::read_to_string(list).unwrap().split_whitespace().map(|l| root.join(l)).collect();
            let (p, w) = load(&paths).expect("load list");
            let (c, r, t) = run(&p, &w, &mut bad);
            checks += c;
            rejected += r;
            eprintln!("{list}: {} modules, {c} checks, {r} rejections, {t} us", paths.len());
        }
    }
    eprintln!("total: {checks} checks, {rejected} rejections");
    for b in &bad {
        eprintln!("  REJECT {b}");
    }
    assert_eq!(rejected, 0, "context-passing sites rejected");
}
