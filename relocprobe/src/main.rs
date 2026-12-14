// Census: each module alone through the certified build (x86-64); for accepted ones, the
// relocation symbols (text + relro) that the program does not define.
use beamc_core::{compile_program_certified, witness::ProgramWitness, Target};
use std::collections::BTreeMap;
fn main() {
    let w = ProgramWitness::default();
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(|a| a == "--time-lift").unwrap_or(false) {
        let mut mods = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        for p in &args[1..] {
            let b = std::fs::read(p).unwrap();
            if let Ok(m) = beamc_core::beam::decode_module(&b) {
                if seen.insert(m.atoms[0].clone()) { mods.push(m); }
            }
        }
        let n = mods.len();
        let prog = beamc_core::beam::BeamProgram { modules: mods };
        for round in 0..3 {
            let t = std::time::Instant::now();
            let r = beamc_core::ssa::lift_program(&prog);
            println!("LIFT round {round} modules {n} ok {} {:?}", r.is_ok(), t.elapsed());
            if let Err(e) = r { println!("  err {e:?}"); }
        }
        return;
    }
    if args.first().map(|a| a == "--together").unwrap_or(false) {
        let bytes: Vec<Vec<u8>> = args[1..].iter().map(|p| std::fs::read(p).unwrap()).collect();
        let raws: Vec<&[u8]> = bytes.iter().map(|b| b.as_slice()).collect();
        match compile_program_certified(&raws, Target::LinuxX86_64, &w) {
            Ok(_) => println!("TOGETHER {:?}: accepted", &args[1..]),
            Err(e) => println!("TOGETHER {:?}: refused {e:?}", &args[1..]),
        }
        return;
    }
    let (mut total, mut acc, mut refused_rt) = (0, 0, 0);
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for p in std::env::args().skip(1) {
        let bytes = std::fs::read(&p).unwrap();
        total += 1;
        match compile_program_certified(&[&bytes], Target::LinuxX86_64, &w) {
            Ok(out) => {
                acc += 1;
                let defined: std::collections::BTreeSet<&str> = out.symbols.iter().map(|s| s.name.as_str()).collect();
                let mut mine = std::collections::BTreeSet::new();
                for r in out.relocs.iter().chain(out.relro_relocs.iter()) {
                    if !defined.contains(r.symbol.as_str()) { mine.insert(r.symbol.clone()); }
                }
                println!("ACC {} {:?}", p.rsplit('/').next().unwrap(), mine);
                for s in mine { *seen.entry(s).or_default() += 1; }
            }
            Err(e) => {
                let s = format!("{e:?}");
                if s.contains("runtime relocation") { refused_rt += 1; println!("RT {p}: {s}"); }
            }
        }
    }
    println!("modules {total} accepted {acc} refused_by_rt_check {refused_rt}");
    println!("external symbols: {seen:?}");
}
