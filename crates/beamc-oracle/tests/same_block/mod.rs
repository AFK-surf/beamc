//! `opt_verify::shape::same_block` is exactly the derived `==` on `SsaBlock`: checked on every
//! block pair of the repo corpus (each lifted function against its optimized version, block by
//! block, and against itself) and on single-field mutants of each block. The corpus walk is
//! `opt_cut_sim`'s (one load and one optimizer run of each module for all its checks).

use beamc_core::opt_verify::shape::same_block;
use beamc_core::ssa::{BlockId, SsaBlock, SsaFunction, ValId};

#[derive(Default)]
pub struct Count {
    pub pairs: u64,
    pub equal: u64,
}

impl Count {
    /// The count line, then the coverage requirement.
    pub fn report_and_assert(&self) {
        eprintln!("block pairs {}, of which equal {}", self.pairs, self.equal);
        assert!(self.pairs > 10_000 && self.equal > 0 && self.equal < self.pairs);
    }
}

/// `v -> v + 1` for every value id the corpus uses (built once, shared by every block).
pub fn bump() -> Vec<ValId> {
    (0..1_000_000u32).map(|v| ValId(v + 1)).collect()
}

/// Every block pair of `lifted` / `optimized` (function by function, block by block, both ways
/// against themselves) and the mutants of each optimized block. `module` names the file.
pub fn check(c: &mut Count, module: &str, lifted: &[SsaFunction], optimized: &[SsaFunction], bump: &[ValId]) {
    for (fa, fb) in lifted.iter().zip(optimized) {
        for (a, b) in fa.blocks.iter().zip(&fb.blocks) {
            for (x, y) in [(a, b), (a, a), (b, b)] {
                c.pairs += 1;
                c.equal += u64::from(x == y);
                assert_eq!(same_block(x, y), x == y, "{module}: same_block differs from ==");
            }
            for m in mutants(b, bump) {
                c.pairs += 1;
                c.equal += u64::from(&m == b);
                assert_eq!(same_block(&m, b), &m == b, "{module}: same_block differs from == on a mutant");
            }
        }
    }
}

/// `bump` maps every value `v` to `v + 1` (built once by the caller, see the test).
fn mutants(b: &SsaBlock, bump: &[ValId]) -> Vec<SsaBlock> {
    let mut out = Vec::new();
    let mut m = b.clone();
    m.id = BlockId(b.id.0 + 1);
    out.push(m);
    let mut m = b.clone();
    m.params.push(ValId(7));
    out.push(m);
    for i in 0..b.instrs.len().min(4) {
        let mut m = b.clone();
        beamc_core::opt::ir::instr_subst_uses(&mut m.instrs[i], bump);
        out.push(m);
        let mut m = b.clone();
        beamc_core::opt::ir::instr_subst_defs(&mut m.instrs[i], bump);
        out.push(m);
        let mut m = b.clone();
        if beamc_core::opt::ir::instr_side_exit(&m.instrs[i]).is_some() {
            beamc_core::opt::ir::set_side_exit(&mut m.instrs[i], BlockId(999_999));
        }
        out.push(m);
    }
    let mut m = b.clone();
    beamc_core::opt::ir::term_subst_uses(&mut m.term, bump);
    out.push(m);
    let mut m = b.clone();
    let mut succ = Vec::new();
    beamc_core::opt::ir::term_succs(&m.term, &mut succ);
    if let Some(&t) = succ.first() {
        beamc_core::opt::ir::term_retarget(&mut m.term, t, BlockId(999_999));
    }
    out.push(m);
    out
}
