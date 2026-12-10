//! `opt_verify::shape::same_block` is exactly the derived `==` on `SsaBlock`: checked on every
//! block pair of the repo corpus (each lifted function against its optimized version, block by
//! block, and against itself) and on single-field mutants of each block.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt_verify::shape::same_block;
use beamc_core::ssa::{lift_program, BlockId, SsaBlock, ValId};
use std::path::Path;

fn mutants(b: &SsaBlock) -> Vec<SsaBlock> {
    let mut out = Vec::new();
    let mut m = b.clone();
    m.id = BlockId(b.id.0 + 1);
    out.push(m);
    let mut m = b.clone();
    m.params.push(ValId(7));
    out.push(m);
    let bump: Vec<ValId> = (0..1_000_000u32).map(|v| ValId(v + 1)).collect();
    for i in 0..b.instrs.len().min(4) {
        let mut m = b.clone();
        beamc_core::opt::ir::instr_subst_uses(&mut m.instrs[i], &bump);
        out.push(m);
        let mut m = b.clone();
        beamc_core::opt::ir::instr_subst_defs(&mut m.instrs[i], &bump);
        out.push(m);
        let mut m = b.clone();
        if beamc_core::opt::ir::instr_side_exit(&m.instrs[i]).is_some() {
            beamc_core::opt::ir::set_side_exit(&mut m.instrs[i], BlockId(999_999));
        }
        out.push(m);
    }
    let mut m = b.clone();
    beamc_core::opt::ir::term_subst_uses(&mut m.term, &bump);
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

#[test]
fn same_block_is_derived_eq_on_the_corpus() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = std::process::Command::new("git").args(["ls-files", "*.beam"]).current_dir(&root).output().unwrap();
    let (mut pairs, mut equal) = (0u64, 0u64);
    for l in String::from_utf8(out.stdout).unwrap().lines() {
        let Ok(bytes) = std::fs::read(root.join(l)) else { continue };
        let Ok(m) = decode_module(&bytes) else { continue };
        let beam = BeamProgram { modules: vec![m] };
        let Ok(ssa) = lift_program(&beam) else { continue };
        let w = beamc_oracle::plan_program(&beam, &ssa);
        let Ok(opt) = beamc_core::opt::optimize_program(&ssa, &w) else { continue };
        for (fa, fb) in ssa.functions.iter().zip(&opt.functions) {
            for (a, b) in fa.blocks.iter().zip(&fb.blocks) {
                for (x, y) in [(a, b), (a, a), (b, b)] {
                    pairs += 1;
                    equal += u64::from(x == y);
                    assert_eq!(same_block(x, y), x == y, "{l}: same_block differs from ==");
                }
                for m in mutants(b) {
                    pairs += 1;
                    equal += u64::from(&m == b);
                    assert_eq!(same_block(&m, b), &m == b, "{l}: same_block differs from == on a mutant");
                }
            }
        }
    }
    eprintln!("block pairs {pairs}, of which equal {equal}");
    assert!(pairs > 10_000 && equal > 0 && equal < pairs);
}
