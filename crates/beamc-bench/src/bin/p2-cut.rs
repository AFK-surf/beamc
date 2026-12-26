//! Throwaway (never merged): `check_function_cut` of every function of a selected program.
use beamc_bench::headline::selected_program;
use beamc_core::certcheck_mach::check_function_cut;
use beamc_core::{opt_verify::VALID, Target};
use std::io::Write;
use std::sync::{atomic::{AtomicUsize, Ordering}, Mutex};
thread_local! { static M: std::cell::Cell<(isize, isize)> = const { std::cell::Cell::new((0, 0)) }; }
struct Counting;
// SAFETY: forwards to the system allocator; only counts bytes, per thread.
unsafe impl std::alloc::GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 {
        let _ = M.try_with(|m| { let (n, p) = m.get(); let n = n + l.size() as isize; m.set((n, p.max(n))) });
        std::alloc::System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) {
        let _ = M.try_with(|m| { let (n, k) = m.get(); m.set((n - l.size() as isize, k)) });
        std::alloc::System.dealloc(p, l)
    }
}
#[global_allocator]
static GLOBAL: Counting = Counting;
fn peak<R>(f: impl FnOnce() -> R) -> (R, isize) {
    let base = M.with(|m| { let n = m.get().0; m.set((n, n)); n });
    let r = f();
    (r, M.with(|m| m.get().1) - base)
}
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
                let (r, search) = peak(|| std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| beamc_oracle::cut_cert::cert_for(&s.low, i, mf, &sigs, &vals))));
                let mut check = -1;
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
                        let (code, m) = peak(|| check_function_cut(&s.low, t, &s.mach, &certs, &sigs, i));
                        check = m;
                        (code as i32, cuts, "cert".to_string())
                    }
                    Ok(Err(e)) => (-1, 0, e),
                    Err(_) => (-2, 0, "panic".into()),
                };
                let flow = if code == VALID as i32 { raw_flow(f) } else { "-".into() };
                let ok = if flow.starts_with("accept") { "accept" } else { "refuse" };
                writeln!(out.lock().unwrap(), "{i}\t{}:{}/{}\t{n}\t{ok}\t{code}\t{cuts}\t{:.1}\t{}\t{search}\t{check}\t{flow}", at[f.mod_atom as usize], at[f.fun_atom as usize], f.arity, t0.elapsed().as_secs_f64(), v.replace(['\t', '\n'], " ")).unwrap();
            }).unwrap();
        }
    });
}

/// Where the raw stack trace (the third result of `GetException`) of `f` goes: "accept" when only
/// `ReRaise` reads it, and `ReRaise` reads nothing else as its trace.
fn raw_flow(f: &beamc_core::ssa::SsaFunction) -> String {
    use beamc_core::ssa::{PrimOp, SsaInstr, SsaTerm};
    let mut edges: Vec<(usize, &Vec<beamc_core::ssa::ValId>)> = Vec::new();
    let mut raw: std::collections::HashSet<u32> = std::collections::HashSet::new();
    for b in &f.blocks {
        for i in &b.instrs {
            if let SsaInstr::Prim { op: PrimOp::GetException, dsts, .. } = i {
                raw.insert(dsts[2].0);
            }
        }
        match &b.term {
            SsaTerm::Jump { target, args } => edges.push((target.0 as usize, args)),
            SsaTerm::Branch { then_bb, then_args, else_bb, else_args, .. } => {
                edges.push((then_bb.0 as usize, then_args));
                edges.push((else_bb.0 as usize, else_args));
            }
            SsaTerm::Switch { cases, default, default_args, .. } => {
                for c in cases {
                    edges.push((c.target.0 as usize, &c.args));
                }
                edges.push((default.0 as usize, default_args));
            }
            _ => {}
        }
    }
    let mut grew = true;
    while grew {
        grew = false;
        for (t, args) in &edges {
            for (p, a) in f.blocks[*t].params.iter().zip(args.iter()) {
                grew |= raw.contains(&a.0) && raw.insert(p.0);
            }
        }
    }
    for (t, args) in &edges {
        for (p, a) in f.blocks[*t].params.iter().zip(args.iter()) {
            if raw.contains(&p.0) && !raw.contains(&a.0) {
                return "raw:mixed-param".into();
            }
        }
    }
    let mut reraise = false;
    for b in &f.blocks {
        for i in &b.instrs {
            let mut uses = Vec::new();
            beamc_core::ssa::verify::instr_uses(i, &mut uses);
            let from = match i {
                SsaInstr::Prim { op: PrimOp::ReRaise, args, .. } => {
                    reraise = true;
                    if !raw.contains(&args[0].0) {
                        return "raw:reraise-of-other".into();
                    }
                    1
                }
                _ => 0,
            };
            if uses[from..].iter().any(|u| raw.contains(&u.0)) {
                let k = format!("{i:?}");
                return format!("raw:used-by-{}", k.split([' ', '{', '(']).next().unwrap_or("?"));
            }
        }
        let mut uses = Vec::new();
        match &b.term {
            SsaTerm::Jump { .. } => {}
            SsaTerm::Branch { cond, .. } => uses.push(*cond),
            SsaTerm::Switch { val, .. } => uses.push(*val),
            t => beamc_core::ssa::verify::term_uses(t, &mut uses),
        }
        if uses.iter().any(|u| raw.contains(&u.0)) {
            return "raw:leaves-by-terminator".into();
        }
    }
    if !raw.is_empty() {
        return format!("accept:{}", if reraise { "reraise" } else { "dead" });
    }
    "accept".into()
}
