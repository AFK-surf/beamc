// Temporary profiling harness (not committed).
use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::ssa::lift_program;
use beamc_core::{lower_rt, mach, Target};
use std::time::Instant;

fn t<R>(name: &str, reps: u32, mut f: impl FnMut() -> R) -> R {
    let mut best = f64::MAX;
    let mut r = None;
    for _ in 0..reps.max(5) { let st = Instant::now(); let x = f(); best = best.min(st.elapsed().as_secs_f64() * 1e3); r = Some(x); }
    println!("  {name:28} {:8.2} ms", best);
    r.unwrap()
}

fn main() {
    let path = std::env::args().nth(1).unwrap();
    let opt = std::env::args().any(|a| a == "--opt");
    let m = decode_module(&std::fs::read(&path).unwrap()).unwrap();
    let beam = BeamProgram { modules: vec![m] };
    let ssa = lift_program(&beam).unwrap();
    let target = Target::LinuxX86_64;
    let w = beamc_oracle::analyze_program_for(&beam, &ssa, target);
    let empty = std::env::args().any(|a| a == "--empty");
    let prog = if empty { beamc_core::opt::optimize_program_with_stats(&ssa, &Default::default()).unwrap().0 } else if opt { beamc_core::opt::optimize_program_with_stats(&ssa, &w).unwrap().0 } else { ssa.clone() };
    let fi = prog.functions.iter().enumerate().max_by_key(|(_, f)| f.blocks.len()).unwrap().0;
    let f = &prog.functions[fi];
    let ni: usize = f.blocks.iter().map(|b| b.instrs.len()).sum();
    println!("B={} I={} V={}", f.blocks.len(), ni, f.val_types.len());
    let low = t("lower_function", 3, || lower_rt::lower_function(f).unwrap());
    let lf = &low.ssa;
    let ni: usize = lf.blocks.iter().map(|b| b.instrs.len()).sum();
    println!("low B={} I={} V={}", lf.blocks.len(), ni, lf.val_types.len());
    {
        let mut c = vec![0u32; lf.val_types.len()];
        for b in &lf.blocks { for p in &b.params { c[p.0 as usize] += 1; } for i in &b.instrs { let mut d = Vec::new(); lower_rt::instr_defs(i, &mut d); for x in d { c[x.0 as usize] += 1; } } }
        let multi: Vec<usize> = (0..c.len()).filter(|&i| c[i] > 1).collect();
        println!("  multi-def values: {} {:?}", multi.len(), &multi[..multi.len().min(5)]);
    }
    let lv = t("compute_liveness", 3, || lower_rt::compute_liveness(lf));
    let lr = t("compute_liveness_reference", 1, || lower_rt::compute_liveness_reference(lf));
    assert_eq!(lv, lr);
    println!("  live-in volume: {}", lv.vals.len());
    t("bs_webs_lv", 3, || lower_rt::bs_webs_lv(lf, &lv));
    t("compute_safepoints", 3, || lower_rt::compute_safepoints(lf, &lv));
    let wb = t("baseline_regalloc", 3, || mach::baseline_regalloc(lf, &lv, target));
    t("validate_regalloc", 3, || mach::validate_regalloc(lf, &lv, target, &wb).unwrap());
    let wo = t("oracle regalloc", 1, || beamc_oracle::regalloc::allocate_function(lf, target).0);
    println!("  oracle valid: {:?}", mach::validate_regalloc(lf, &lv, target, &wo).err());
    let lp = lower_rt::low_program_from(&prog, (0..prog.functions.len()).map(|i| if i == fi { low.clone() } else { lower_rt::lower_function(&prog.functions[i]).unwrap() }).collect()).unwrap();
    let nt = mach::compute_nothrow(&lp);
    t("select_function(baseline)", 3, || mach::select_function(&lp, fi, target, &[], &nt).unwrap());
    t("select_function(oracle)", 3, || mach::select_function(&lp, fi, target, std::slice::from_ref(&wo), &nt).unwrap());
}
