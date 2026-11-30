//! Debug helper: run the full oracle-driven pipeline (V1 -> V6) on `.beam` files and print the
//! optimized / lowered CoreSSA of selected functions plus regalloc witness acceptance.
//!
//! `cargo run -p beamc-oracle --example opt_dump -- [--fn NAME]... [--mach] mod.beam...`
use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::mach::RegAllocSource;
use beamc_core::ssa::{lift_program, SsaFunction, SsaProgram};
use beamc_core::Target;

fn name(p: &SsaProgram, f: &SsaFunction) -> String {
    format!(
        "{}:{}/{}",
        p.atom_table[f.mod_atom as usize], p.atom_table[f.fun_atom as usize], f.arity
    )
}

fn dump(f: &SsaFunction) {
    println!("  params {:?} -> rets {:?}", f.param_types, f.ret_types);
    for b in &f.blocks {
        let ps: Vec<String> = b
            .params
            .iter()
            .map(|v| format!("{:?}:{:?}", v.0, f.val_types[v.0 as usize]))
            .collect();
        println!("  {:?} [{}]", b.id.0, ps.join(", "));
        for i in &b.instrs {
            println!("    {i:?}");
        }
        println!("    -> {:?}", b.term);
    }
}

fn main() {
    let mut fns = Vec::new();
    let mut files = Vec::new();
    let mut mach = false;
    let mut target = Target::LinuxX86_64;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--fn" => fns.push(args.next().unwrap()),
            "--mach" => mach = true,
            "--a64" => target = Target::MacOSAArch64,
            _ => files.push(a),
        }
    }
    let mods = files
        .iter()
        .map(|p| decode_module(&std::fs::read(p).expect("read")).expect("decode"))
        .collect();
    let beam = BeamProgram { modules: mods };
    let ssa = lift_program(&beam).expect("lift");
    let w = beamc_oracle::analyze_program_for(&beam, &ssa, target);
    let (opt, st) = beamc_core::opt::optimize_program_with_stats(&ssa, &w).expect("opt");
    println!("stats: {st:?}");
    let low = beamc_core::lower_rt::lower_program(&opt, target).expect("lower");
    let m = beamc_core::mach::select_and_validate(&low, target, &w.regalloc).expect("mach");
    let (mut acc, mut rej, mut base) = (0, 0, 0);
    for f in &m.functions {
        match f.regalloc_source {
            RegAllocSource::Witness => acc += 1,
            RegAllocSource::BaselineAfterRejectedWitness => rej += 1,
            RegAllocSource::Baseline => base += 1,
        }
    }
    println!("regalloc: accepted={acc} rejected={rej} no_witness={base}");
    for (i, f) in opt.functions.iter().enumerate() {
        let n = name(&opt, f);
        let mf = &m.functions[i];
        if !matches!(mf.regalloc_source, RegAllocSource::Witness) {
            let lf = &low.functions[i].ssa;
            let lv = beamc_core::lower_rt::compute_liveness(lf);
            let why = w
                .regalloc
                .iter()
                .find(|r| r.func == lf.id)
                .map(|r| beamc_core::mach::validate_regalloc(lf, &lv, target, r).err());
            println!("  regalloc {:?}: {n}: {why:?}", mf.regalloc_source);
        }
        if !fns.iter().any(|x| n.contains(x.as_str())) {
            continue;
        }
        let webs = beamc_core::lower_rt::bs_webs(&low.functions[i].ssa);
        println!("== {n} ({:?}) frame={} bs_webs={} {:?}", f.id, mf.frame_size, webs.count,
            webs.web.iter().enumerate().filter(|(_, w)| **w != u32::MAX).map(|(v, w)| (v, *w)).collect::<Vec<_>>());
        dump(&low.functions[i].ssa);
        if mach {
            for op in &mf.ops {
                println!("      {op:?}");
            }
        }
    }
}
