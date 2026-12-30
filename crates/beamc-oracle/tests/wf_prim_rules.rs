//! wf's per-`PrimOp` result rules on real programs: every stage boundary of the optimizer
//! (`opt_begin` input, each checkpoint, the final output) passes `wf::check_program`
//! (`wf_stages`).
//!
//! The repo corpus (each tracked `.beam` alone) runs in `opt_cut_sim`'s corpus walk, which loads
//! and optimizes each module once for all its checks. `WF_RULES_LISTS` runs more programs
//! here: a `:`-separated list of files, each a whitespace-separated list of `.beam` paths
//! (absolute, or relative to the repo root) compiled as one program (W1, W2, the OTP set).

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::ssa::{lift_program, SsaProgram};
use std::path::{Path, PathBuf};

mod wf_stages;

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
fn prim_result_rules_accept_every_stage_of_the_listed_programs() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut total = wf_stages::Count::default();
    if let Ok(lists) = std::env::var("WF_RULES_LISTS") {
        for list in lists.split(':') {
            let text = std::fs::read_to_string(list).expect("list");
            let paths: Vec<PathBuf> = text.split_whitespace().map(|l| root.join(l)).collect();
            let before = (total.checks, total.rejections());
            match load(&paths) {
                Some((ssa, w)) => {
                    wf_stages::run(&mut total, &ssa, &w);
                }
                None => panic!("{list}: could not load"),
            }
            eprintln!(
                "{list}: {} modules, {} checks, {} rejections",
                paths.len(),
                total.checks - before.0,
                total.rejections() - before.1
            );
        }
    }
    total.report_and_assert();
}
