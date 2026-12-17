//! wf's per-`PrimOp` result rules on real programs: every stage boundary of the optimizer
//! (`opt_begin` input, each checkpoint, the final output) passes `wf::check_program`.
//!
//! [`run`] is the optimizer itself (`opt::optimize_program_with_verify` with `verify` off, step
//! for step) with the check at every boundary, so a caller gets the optimized program from the
//! same run (`opt_cut_sim`'s corpus walk; `wf_prim_rules` for the `WF_RULES_LISTS` programs).

use beamc_core::opt::{self, wf};
use beamc_core::ssa::SsaProgram;
use std::collections::BTreeMap;

#[derive(Default)]
pub struct Count {
    pub checks: u64,
    pub rejected: BTreeMap<String, u64>,
}

impl Count {
    pub fn rejections(&self) -> u64 {
        self.rejected.values().sum()
    }

    /// The `REJECT` lines, then fails when there is any.
    pub fn report_and_assert(&self) {
        for (k, n) in &self.rejected {
            eprintln!("  REJECT x{n}: {k}");
        }
        assert!(self.rejected.is_empty(), "wf rejected programs (see REJECT lines)");
    }
}

/// `wf::check_program` on `p`, counted; `false` on a rejection.
fn check(c: &mut Count, stage: &str, p: &SsaProgram) -> bool {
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
        return false;
    }
    true
}

/// `optimize_program_with_stats(prog, w)`, checking the program at every stage boundary. Each
/// checkpoint (`opt_checkpoint`, the same `wf::check_program`) takes its result from the
/// boundary check. Returns what `optimize_program_with_stats` returns (`None` for its `Err`:
/// the input fails `wf`).
pub fn run(c: &mut Count, prog: &SsaProgram, w: &beamc_core::witness::ProgramWitness) -> Option<SsaProgram> {
    check(c, "opt_begin", prog);
    let Ok(mut run) = opt::opt_begin(prog, w) else { return None };
    let checkpoint = |c: &mut Count, stage: &str, run: &mut opt::OptRun| {
        let skipped = run.fell_back || run.empty;
        if !check(c, stage, &run.p) && !skipped {
            opt::opt_fail(run);
        }
    };
    opt::opt_fold(&mut run);
    checkpoint(c, "after fold", &mut run);
    opt::opt_inline_tco(&mut run);
    checkpoint(c, "after inline/tco", &mut run);
    opt::opt_sroa_dualabi(&mut run, w);
    checkpoint(c, "after sroa/dualabi", &mut run);
    opt::opt_prepare_rounds(&mut run);
    if opt::rounds_enabled(&run) {
        for round in 0..opt::SCALAR_ROUNDS {
            // `scalar_spec` appends functions: they get the rest of the round too.
            let mut i = 0;
            while i < run.p.functions.len() {
                opt::scalar_pre(&mut run.p, &mut run.fx, i, &mut run.st);
                if round == 1 {
                    opt::scalar_spec(&mut run, i);
                }
                opt::scalar_post(&mut run.p, &mut run.fx, i, &mut run.st);
                i += 1;
            }
            opt::opt_end_round(&mut run, round);
        }
    }
    let (out, st) = opt::opt_finish(run, prog, w);
    if !st.fell_back {
        check(c, "final", &out);
    } else {
        *c.rejected.entry("optimizer fell back".to_string()).or_default() += 1;
    }
    Some(out)
}
