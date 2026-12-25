//! Throwaway (never merged): `check_function_cut` of every function of a selected program.
use beamc_bench::headline::selected_program;
use beamc_core::certcheck_mach::check_function_cut;
use beamc_core::{opt_verify::VALID, Target};
use std::io::Write;
use std::sync::{atomic::{AtomicUsize, Ordering}, Mutex};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let threads: usize = a[0].parse().unwrap();
    let cap: usize = std::env::var("P2_MAX").map_or(usize::MAX, |x| x.parse().unwrap());
    let raws: Vec<Vec<u8>> = a[2..].iter().map(|p| std::fs::read(p).unwrap()).collect();
    let refs: Vec<&[u8]> = raws.iter().map(|r| r.as_slice()).collect();
    let t = Target::LinuxX86_64;
    let s = selected_program(&refs, t, |b, c| beamc_oracle::analyze_program_for(b, c, t)).map_err(|e| format!("{e:?}")).unwrap();
    let sigs: Vec<(u32, u32)> = s.mach.functions.iter().map(|m| (m.nparams, m.nrets)).collect();
    let mut todo: Vec<(usize, usize)> = s.mach.functions.iter().enumerate().map(|(i, m)| (m.ops.len(), i)).collect();
    todo.sort();
    todo.reverse();
    let next = AtomicUsize::new(0);
    let out = Mutex::new(std::fs::File::create(&a[1]).unwrap());
    std::panic::set_hook(Box::new(|_| {}));
    let at = &s.low.atom_table;
    std::thread::scope(|sc| {
        for _ in 0..threads {
            std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(sc, || loop {
                let k = next.fetch_add(1, Ordering::Relaxed);
                if k >= todo.len() { break; }
                let (n, i) = todo[k];
                if n > cap { continue; }
                let f = &s.low.functions[i].ssa;
                let mf = &s.mach.functions[i];
                let vals = vec![beamc_core::witness::ValFact::Any; f.val_types.len()];
                let t0 = std::time::Instant::now();
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| beamc_oracle::cut_cert::cert_for(&s.low, i, mf, &sigs, &vals)));
                let (code, cuts, v) = match r {
                    Ok(Ok(c)) => {
                        let mut certs: Vec<_> = Vec::with_capacity(i + 1);
                        let cuts = c.cut.cuts.len();
                        let mut none = c.clone();
                        none.cut.cuts.clear();
                        none.cut.paths.clear();
                        none.cut.inv.clear();
                        none.contracts.clear();
                        none.paths.clear();
                        none.cut_rank.clear();
                        certs.resize(i, none);
                        certs.push(c);
                        let code = check_function_cut(&s.low, t, &s.mach, &certs, &sigs, i);
                        (code as i32, cuts, "cert".to_string())
                    }
                    Ok(Err(e)) => (-1, 0, e),
                    Err(_) => (-2, 0, "panic".into()),
                };
                let ok = if code == VALID as i32 { "accept" } else { "refuse" };
                writeln!(out.lock().unwrap(), "{i}\t{}:{}/{}\t{n}\t{ok}\t{code}\t{cuts}\t{:.1}\t{}", at[f.mod_atom as usize], at[f.fun_atom as usize], f.arity, t0.elapsed().as_secs_f64(), v.replace(['\t', '\n'], " ")).unwrap();
            }).unwrap();
        }
    });
}
