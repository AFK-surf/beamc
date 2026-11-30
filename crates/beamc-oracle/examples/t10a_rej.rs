// Temporary: count oracle regalloc witness rejections per module (not committed).
use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::ssa::lift_program;
use beamc_core::{lower_rt, mach, Target};
use std::collections::BTreeMap;

fn main() {
    let target = Target::LinuxX86_64;
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    let (mut total, mut rej, mut errs) = (0, 0, 0);
    for path in std::env::args().skip(1) {
        let Ok(m) = decode_module(&std::fs::read(&path).unwrap()) else { errs += 1; continue };
        let beam = BeamProgram { modules: vec![m] };
        let Ok(ssa) = lift_program(&beam) else { errs += 1; continue };
        let w = beamc_oracle::analyze_program_for(&beam, &ssa, target);
        let Ok((opt, _)) = beamc_core::opt::optimize_program_with_stats(&ssa, &w) else { errs += 1; continue };
        let Ok(low) = lower_rt::lower_program(&opt, target) else { errs += 1; continue };
        for lf in &low.functions {
            total += 1;
            let f = &lf.ssa;
            if let Some(ow) = w.regalloc.iter().find(|r| r.func == f.id) {
                let lv = lower_rt::compute_liveness(f);
                if let Err(e) = mach::validate_regalloc(f, &lv, target, ow) {
                    rej += 1;
                    *reasons.entry(e.message.clone()).or_default() += 1;
                    if std::env::var("V").is_ok() { eprintln!("{path}: {}/{}: {}", opt.atom_table[f.fun_atom as usize], f.arity, e.message); }
                }
            }
        }
    }
    println!("functions={total} rejected={rej} module_errors={errs}");
    for (r, n) in reasons { println!("  {n:5} {r}"); }
}
