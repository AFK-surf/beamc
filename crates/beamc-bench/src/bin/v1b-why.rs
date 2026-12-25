//! Throwaway (never committed): the cut route's verdict per function, with the checker's last refusal site.
use beamc_bench::headline::selected_program;
use beamc_core::Target;
use std::sync::{atomic::{AtomicUsize, Ordering}, Mutex};
use std::io::Write;
fn main() {
    if let Ok(m) = std::env::var("P2_MODE") { beamc_core::mach_verify::segprod::CUTMODE.store(m.parse().unwrap(), Ordering::Relaxed); }
    let a: Vec<String> = std::env::args().skip(1).collect();
    let threads: usize = a[0].parse().unwrap();
    let raws: Vec<Vec<u8>> = a[2..].iter().map(|p| std::fs::read(p).unwrap()).collect();
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let t = Target::LinuxX86_64;
    let s = selected_program(&refs, t, |b, c| beamc_oracle::analyze_program_for(b, c, t)).map_err(|e| format!("{e:?}")).unwrap();
    let sigs: Vec<(u32, u32)> = s.mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect();
    let mut todo: Vec<(usize, usize)> = s.mach.functions.iter().enumerate().map(|(i, m)| (m.ops.len(), i)).collect();
    if let Ok(o) = std::env::var("V1B_ONLY") { let o: Vec<usize> = o.split(',').map(|x| x.parse().unwrap()).collect(); todo.retain(|t| o.contains(&t.1));
        for &i in &o { eprintln!("== {i}"); for (k, x) in s.mach.functions[i].ops.iter().enumerate() { eprintln!("{k:4} {x:?}"); } for (k, b) in s.low.functions[i].ssa.blocks.iter().enumerate() { eprintln!("B{k} {:?}", b.params); for x in &b.instrs { eprintln!("   {x:?}"); } eprintln!("   => {:?}", b.term); } } }
    todo.sort(); todo.reverse();
    let next = AtomicUsize::new(0);
    let out = Mutex::new(std::fs::File::create(&a[1]).unwrap());
    std::panic::set_hook(Box::new(|_| {}));
    let at = &s.low.atom_table;
    std::thread::scope(|sc| { for _ in 0..threads { std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(sc, || loop {
        let k = next.fetch_add(1, Ordering::Relaxed);
        if k >= todo.len() { break; }
        if todo[k].0 > std::env::var("P2_MAX").map_or(2500, |x| x.parse().unwrap()) { continue; }
        let (n, i) = todo[k];
        let f = &s.low.functions[i].ssa;
        let mf = &s.mach.functions[i];
        let st = match beamc_core::mach_verify::cert::check_func_struct(&s.low, i, t, mf) { Ok(()) => "-".to_string(), Err(e) => format!("{}", e.why) };
        let vals = vec![beamc_core::witness::ValFact::Any; f.val_types.len()];
        let t0 = std::time::Instant::now();
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| beamc_oracle::cut_cert::cert_for(&s.low, i, mf, &sigs, &vals)));
        let v = match r { Ok(Ok(_)) => "OK".to_string(), Ok(Err(e)) => e, Err(_) => "panic".into() };
        let why = format!("lea={}", !beamc_core::mach_verify::cert::no_literal_lea(mf));
        writeln!(out.lock().unwrap(), "{i}\t{}:{}/{}\t{n}\t{st}\t{v}\t{:.1}\t{}", at[f.mod_atom as usize], at[f.fun_atom as usize], f.arity, t0.elapsed().as_secs_f64(), why.replace(['\t', '\n'], " ")).unwrap();
    }).unwrap(); } });
}
