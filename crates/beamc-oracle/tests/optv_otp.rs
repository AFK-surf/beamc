//! SCRATCH (Front K, not for merge): Route B validator outcomes per pass and reason code on a
//! list of modules, each compiled alone with `optimize_program_with_verify(.., true)`.
//! OPTV_LIST = file of .beam paths (relative to the repo root); OPTV_OUT = TSV of raw records.

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt;
use beamc_core::ssa::lift_program;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::Mutex;

struct ModRes {
    path: String,
    status: &'static str, // ok | fell_back | decode_err | lift_err | opt_err
    nfuncs: usize,
    log: Vec<(u32, u8, u8)>,
}

fn one(path: &Path, rel: &str) -> ModRes {
    let mut r = ModRes { path: rel.to_string(), status: "ok", nfuncs: 0, log: Vec::new() };
    let Ok(bytes) = std::fs::read(path) else { r.status = "decode_err"; return r };
    let Ok(m) = decode_module(&bytes) else { r.status = "decode_err"; return r };
    let beam = BeamProgram { modules: vec![m] };
    let Ok(ssa) = lift_program(&beam) else { r.status = "lift_err"; return r };
    r.nfuncs = ssa.functions.len();
    let w = beamc_oracle::plan_program(&beam, &ssa);
    beamc_core::OPTV_LOG.with(|l| l.borrow_mut().clear());
    match opt::optimize_program_with_verify(&ssa, &w, true) {
        Ok((_, st)) => {
            if st.fell_back {
                r.status = "fell_back";
            }
        }
        Err(_) => r.status = "opt_err",
    }
    r.log = beamc_core::OPTV_LOG.with(|l| std::mem::take(&mut *l.borrow_mut()));
    r
}

#[test]
#[ignore]
fn optv_otp() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let list = std::env::var("OPTV_LIST").expect("OPTV_LIST");
    let paths: Vec<String> = std::fs::read_to_string(&list).unwrap().split_whitespace().map(String::from).collect();
    let next = Mutex::new(0usize);
    let out: Mutex<Vec<ModRes>> = Mutex::new(Vec::new());
    let nt = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4);
    std::thread::scope(|s| {
        for _ in 0..nt {
            s.spawn(|| loop {
                let i = {
                    let mut g = next.lock().unwrap();
                    let i = *g;
                    *g += 1;
                    i
                };
                if i >= paths.len() {
                    break;
                }
                let p = &paths[i];
                let r = std::thread::Builder::new()
                    .stack_size(256 << 20)
                    .spawn({
                        let full = root.join(p);
                        let p = p.clone();
                        move || one(&full, &p)
                    })
                    .unwrap()
                    .join()
                    .unwrap_or_else(|_| ModRes { path: p.clone(), status: "panic", nfuncs: 0, log: Vec::new() });
                out.lock().unwrap().push(r);
            });
        }
    });
    let mut res = out.into_inner().unwrap();
    res.sort_by(|a, b| a.path.cmp(&b.path));

    let pass_name = |p: u8| match p { 1 => "schedule", 2 => "remat", _ => "?" };
    let code_name = |c: u8| match c {
        0 => "VALID", 1 => "HEADER", 2 => "BLOCKS", 3 => "BARRIER", 4 => "FLOATING", 5 => "TERM",
        6 => "VALUES", 7 => "VERIFY", 8 => "SIZE", _ => "?",
    };
    let mut status: BTreeMap<&str, usize> = BTreeMap::new();
    let mut nf_total = 0usize;
    let mut nf_ok = 0usize; // functions in modules that did not fall back / fail
    // per pass: invocations by code; functions changed; functions with all accepted; with >=1 reject
    let mut inv: BTreeMap<(u8, u8), u64> = BTreeMap::new();
    let mut fchanged: BTreeMap<u8, u64> = BTreeMap::new();
    let mut fall_acc: BTreeMap<u8, u64> = BTreeMap::new();
    let mut frej: BTreeMap<u8, u64> = BTreeMap::new();
    let mut fb_changed: BTreeMap<u8, u64> = BTreeMap::new(); // changed fns in fell_back modules
    let mut any_changed = 0u64;
    let mut any_all_acc = 0u64;
    let mut rej_examples: BTreeMap<(u8, u8), Vec<String>> = BTreeMap::new();
    let mut raw = String::new();
    for r in &res {
        *status.entry(r.status).or_default() += 1;
        nf_total += r.nfuncs;
        if r.status == "ok" {
            nf_ok += r.nfuncs;
        }
        let mut per: BTreeMap<(u32, u8), (u64, u64)> = BTreeMap::new(); // (fn,pass) -> (acc, rej)
        for &(f, p, c) in &r.log {
            *inv.entry((p, c)).or_default() += 1;
            let e = per.entry((f, p)).or_default();
            if c == 0 { e.0 += 1 } else { e.1 += 1 }
            if c != 0 {
                let v = rej_examples.entry((p, c)).or_default();
                if v.len() < 5 { v.push(format!("{}#f{}", r.path, f)); }
            }
            raw.push_str(&format!("{}\t{}\t{}\t{}\t{}\n", r.path, r.status, f, pass_name(p), code_name(c)));
        }
        let mut fns: BTreeMap<u32, bool> = BTreeMap::new();
        for (&(f, p), &(_a, j)) in &per {
            *fchanged.entry(p).or_default() += 1;
            if r.status == "fell_back" { *fb_changed.entry(p).or_default() += 1; }
            if j == 0 { *fall_acc.entry(p).or_default() += 1 } else { *frej.entry(p).or_default() += 1 }
            let e = fns.entry(f).or_insert(true);
            *e &= j == 0;
        }
        any_changed += fns.len() as u64;
        any_all_acc += fns.values().filter(|&&b| b).count() as u64;
    }
    if let Ok(o) = std::env::var("OPTV_OUT") { std::fs::write(o, raw).unwrap(); }
    let pct = |a: u64, b: u64| if b == 0 { 0.0 } else { 100.0 * a as f64 / b as f64 };
    eprintln!("OPTV modules: {} {:?}", res.len(), status);
    eprintln!("OPTV functions (lifted, all modules): {nf_total}; in modules with status ok: {nf_ok}");
    let passes: BTreeSet<u8> = inv.keys().map(|k| k.0).collect();
    for p in passes {
        let tot: u64 = inv.iter().filter(|(k, _)| k.0 == p).map(|(_, v)| *v).sum();
        let acc = inv.get(&(p, 0)).copied().unwrap_or(0);
        eprintln!(
            "OPTV pass {}: invocations changed {tot}, accepted {acc} ({:.2}%), rejected {} ; functions changed {}, all-accepted {}, >=1 rejected (input kept) {} ; changed fns in fell_back modules {}",
            pass_name(p), pct(acc, tot), tot - acc,
            fchanged.get(&p).unwrap_or(&0), fall_acc.get(&p).unwrap_or(&0), frej.get(&p).unwrap_or(&0), fb_changed.get(&p).unwrap_or(&0)
        );
        for ((pp, c), n) in &inv {
            if *pp == p && *c != 0 {
                eprintln!("OPTV   reject {} x{n} e.g. {:?}", code_name(*c), rej_examples.get(&(p, *c)));
            }
        }
    }
    eprintln!(
        "OPTV functions changed by any validated pass {any_changed}; every validated stage accepted {any_all_acc} ({:.2}%)",
        pct(any_all_acc, any_changed)
    );
    for r in &res {
        if r.status != "ok" { eprintln!("OPTV status {} {}", r.status, r.path); }
    }
}
