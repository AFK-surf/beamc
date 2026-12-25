//! Temporary measurement (G7, reason 73): per-function `check_function_cut` codes. Not for merge.
//! Columns: fi, name, cut code, struct reason, literal leas, first refused `lit_admitted` reason.
use beamc_core::certcheck_mach::check_function_cut;
use beamc_core::mach_verify::cert::{check_func_struct, lit_admitted, literal_leas};
use beamc_core::Target;

fn main() {
    let raws: Vec<Vec<u8>> = std::env::args().skip(1).map(|p| std::fs::read(p).expect("read")).collect();
    let slices: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let target = Target::LinuxX86_64;
    let s = beamc_bench::headline::selected_program(&slices, target, |beam, ssa| {
        beamc_oracle::analyze_program_for(beam, ssa, target)
    })
    .unwrap_or_else(|e| panic!("front end ({}): {}", e.stage, e.message));
    let (certs, _why) = beamc_oracle::cut_cert::cut_certs_any(&s.low, &s.mach);
    let n = s.mach.functions.len();
    let mut sigs = Vec::new();
    for k in 0..n {
        let f = &s.low.functions[k].ssa;
        let np = if f.blocks.is_empty() { 0 } else { f.blocks[0].params.len() };
        sigs.push((np as u32, s.mach.functions[k].nrets));
    }
    let mut acc = 0usize;
    for fi in 0..n {
        let code = check_function_cut(&s.low, target, &s.mach, &certs, &sigs, fi);
        acc += (code == 0) as usize;
        let st = match check_func_struct(&s.low, fi, target, &s.mach.functions[fi]) {
            Ok(()) => 0,
            Err(e) => e.why,
        };
        let leas = literal_leas(&s.mach.functions[fi]);
        let kind = leas.iter().map(|l| lit_admitted(&s.low.literals, &s.low.atom_table, *l)).find(|w| *w != 0).unwrap_or(0);
        let f = &s.low.functions[fi].ssa;
        println!("{}\t{}:{}/{}\t{}\t{}\t{}\t{}", fi, s.low.atom_table[f.mod_atom as usize], s.low.atom_table[f.fun_atom as usize], f.arity, code, st, leas.len(), kind);
    }
    println!("# accepted {} / {}", acc, n);
}
