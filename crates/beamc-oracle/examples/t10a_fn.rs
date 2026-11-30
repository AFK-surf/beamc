// Temporary analysis harness (not committed).
use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::ssa::lift_program;
use beamc_core::{lower_rt, mach, Target};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let path = &args[1];
    let want = &args[2];
    let empty = args.iter().any(|a| a == "--empty");
    let m = decode_module(&std::fs::read(path).unwrap()).unwrap();
    let beam = BeamProgram { modules: vec![m] };
    let ssa = lift_program(&beam).unwrap();
    let target = Target::LinuxX86_64;
    let w = beamc_oracle::analyze_program_for(&beam, &ssa, target);
    let prog = if empty { beamc_core::opt::optimize_program_with_stats(&ssa, &Default::default()).unwrap().0 } else { beamc_core::opt::optimize_program_with_stats(&ssa, &w).unwrap().0 };
    for (fi, f) in prog.functions.iter().enumerate() {
        let name = format!("{}/{}", prog.atom_table[f.fun_atom as usize], f.arity);
        if !name.contains(want.as_str()) { continue; }
        let low = lower_rt::lower_function(f).unwrap();
        let lf = &low.ssa;
        let ni: usize = lf.blocks.iter().map(|b| b.instrs.len()).sum();
        let lv = lower_rt::compute_liveness(lf);
        let mut maxlive = 0; let mut maxacross = 0;
        for b in 0..lf.blocks.len() {
            let det = lower_rt::block_live_detail(lf, &lv, b);
            for k in 0..lf.blocks[b].instrs.len() {
                maxlive = maxlive.max(det.before(k).len());
                maxacross = maxacross.max(lower_rt::across_set(lf, &det, b, k).len());
            }
        }
        let wb = mach::baseline_regalloc(lf, &lv, target);
        let (wo, st) = beamc_oracle::regalloc::allocate_function(lf, target);
        let nslots_b = wb.assignments.iter().filter(|a| matches!(a.1, beamc_core::witness::PhysLoc::SpillSlot(_))).count();
        println!("{name}: B={} I={} V={} maxlive={} maxacross={} | baseline frame={} spilled={} ({:?}) | oracle frame={} spilled={} ({:?})",
            lf.blocks.len(), ni, lf.val_types.len(), maxlive, maxacross,
            wb.frame_size, nslots_b, mach::validate_regalloc(lf, &lv, target, &wb).err().map(|e| e.message),
            wo.frame_size, st.spilled, mach::validate_regalloc(lf, &lv, target, &wo).err().map(|e| e.message));
        let _ = fi;
        if let Some(ow) = w.regalloc.iter().find(|r| r.func == lf.id) {
            println!("  pipeline oracle witness: frame={} n={} -> {:?}", ow.frame_size, ow.assignments.len(), mach::validate_regalloc(lf, &lv, target, ow).err().map(|e| e.message));
        } else { println!("  no pipeline witness"); }
    }
}
