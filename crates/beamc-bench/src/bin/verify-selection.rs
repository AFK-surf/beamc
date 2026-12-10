//! V2 `verify_selection` corpus runner: compiles the given `.beam` files as one closed-world
//! program for the three native targets, runs instruction selection and the selection
//! validator per function, and reports coverage, mismatches, mutation detection and cost.
//!
//! usage: verify-selection [--mutate N] [--threads T] <file.beam>...

#![allow(clippy::all)] // corpus tool; formatting-oriented code

use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::mach::{self, MachOp, PhysMachFunction};
use beamc_core::mach_verify::{form_name, verify_selection_fn, FORM_COUNT, RULE_COUNT};
use beamc_core::Target;
use std::collections::BTreeMap;
use std::time::Instant;

static SEL_NS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

const TARGETS: [Target; 3] = [
    Target::LinuxX86_64,
    Target::LinuxAArch64,
    Target::MacOSAArch64,
];

fn tname(t: Target) -> &'static str {
    match t {
        Target::LinuxX86_64 => "x86_64-linux",
        Target::LinuxAArch64 => "aarch64-linux",
        Target::MacOSAArch64 => "aarch64-macos",
    }
}

/// Deterministic mutation of one function: change one op, operand or jump target.
fn mutate(f: &PhysMachFunction, seed: u64) -> Option<(PhysMachFunction, &'static str, usize)> {
    let n = f.ops.len();
    if n == 0 {
        return None;
    }
    let mut x = seed
        .wrapping_mul(0x9E3779B97F4A7C15)
        .wrapping_add(0x632BE59BD9B4E019);
    x ^= x >> 29;
    let i = (x as usize) % n;
    let kind = (x >> 40) % 6;
    let mut g = f.clone();
    let what: &'static str;
    match (&mut g.ops[i], kind) {
        (MachOp::MovRR { src, .. }, 0) => {
            *src = if *src == 0 { 1 } else { 0 };
            what = "movrr.src";
        }
        (MachOp::MovRI { imm, .. }, _) => {
            *imm ^= 0x10;
            what = "movri.imm";
        }
        (MachOp::Load { off, .. }, _) => {
            *off += 8;
            what = "load.off";
        }
        (MachOp::Store { off, .. }, _) => {
            *off += 8;
            what = "store.off";
        }
        (MachOp::AluRI { imm, .. }, _) => {
            *imm ^= 1;
            what = "aluri.imm";
        }
        (MachOp::AluRR { src, .. }, _) => {
            *src = if *src == 0 { 1 } else { 0 };
            what = "alurr.src";
        }
        (MachOp::CmpRI { imm, .. }, _) => {
            *imm ^= 1;
            what = "cmpri.imm";
        }
        (MachOp::Jcc { cond, .. }, 1) => {
            *cond = mach::negate_cond(*cond);
            what = "jcc.cond";
        }
        (MachOp::Jcc { label, .. }, _) | (MachOp::Jmp { label }, _) => {
            if f.num_labels < 2 {
                return None;
            }
            *label = (*label + 1 + (x as u32 >> 3) % (f.num_labels - 1)) % f.num_labels;
            what = "jump.target";
        }
        (MachOp::CallFunc { safepoint, .. }, _) | (MachOp::CallRt { safepoint, .. }, _) => {
            if f.safepoints.len() < 2 || *safepoint == mach::NO_SAFEPOINT {
                return None;
            }
            *safepoint = (*safepoint + 1) % f.safepoints.len() as u32;
            what = "safepoint.index";
        }
        _ => {
            // Drop the op.
            let op = g.ops.remove(i);
            if matches!(op, MachOp::Label(_)) {
                return None;
            }
            what = "op.delete";
        }
    }
    if g == *f {
        return None;
    }
    Some((g, what, i))
}

fn main() {
    let mut files = Vec::new();
    let mut mutate_n = 0u64;
    let mut threads = 4usize;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        if a == "--mutate" {
            mutate_n = args.next().unwrap().parse().unwrap();
        } else if a == "--threads" {
            threads = args.next().unwrap().parse().unwrap();
        } else {
            files.push(a);
        }
    }
    let mut modules = Vec::new();
    for p in &files {
        let raw = std::fs::read(p).unwrap();
        modules.push(decode_module(&raw).expect("decode"));
    }
    let beam = BeamProgram { modules };
    let ssa = beamc_core::ssa::lift_program(&beam).expect("lift");
    let witness = beamc_oracle::analyze_program_for(&beam, &ssa, Target::LinuxX86_64);
    let opt = beamc_core::opt::optimize_program(&ssa, &witness).expect("opt");
    for target in TARGETS {
        let regalloc: Vec<_> = if target == Target::LinuxX86_64 {
            witness.regalloc.clone()
        } else {
            opt.functions
                .iter()
                .map(|f| beamc_oracle::regalloc::allocate_function(f, target).0)
                .collect()
        };
        let low = beamc_core::lower_rt::lower_program(&opt, target).expect("lower");
        let nothrow = mach::compute_nothrow(&low);
        let compact = mach::compute_compact_cold(&low);
        let mctx = mach::compute_match_ctx_params_with_external(&low, &[]);
        let nf = low.functions.len();
        // Selection and verification, per function, on `threads` workers.
        let t_sel = Instant::now();
        let selected: Vec<PhysMachFunction> = {
            let chunks: Vec<Vec<usize>> = (0..threads)
                .map(|t| (t..nf).step_by(threads).collect())
                .collect();
            let mut out: Vec<Option<PhysMachFunction>> = (0..nf).map(|_| None).collect();
            std::thread::scope(|s| {
                let hs: Vec<_> = chunks
                    .iter()
                    .map(|c| {
                        let low = &low;
                        let regalloc = &regalloc;
                        let nothrow = &nothrow;
                        let compact = &compact;
                        let mctx = &mctx;
                        s.spawn(move || {
                            c.iter()
                                .map(|&i| {
                                    let t0 = Instant::now();
                                    let f = mach::select_function_with_match_ctx(
                                        low, i, target, regalloc, nothrow, compact[i], mctx[i],
                                    )
                                    .expect("select");
                                    SEL_NS.fetch_add(
                                        t0.elapsed().as_nanos() as u64,
                                        std::sync::atomic::Ordering::Relaxed,
                                    );
                                    (i, f)
                                })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                for h in hs {
                    for (i, f) in h.join().unwrap() {
                        out[i] = Some(f);
                    }
                }
            });
            out.into_iter().map(|x| x.unwrap()).collect()
        };
        let sel_wall = t_sel.elapsed();
        let sel_cpu = SEL_NS.swap(0, std::sync::atomic::Ordering::Relaxed) as f64 / 1e9;
        if std::env::var("PRIM_HIST").is_ok() && target == Target::LinuxX86_64 {
            let mut h: BTreeMap<String, (u32, u32)> = BTreeMap::new();
            for lf in &low.functions {
                let mut seen = std::collections::BTreeSet::new();
                for b in &lf.ssa.blocks {
                    for ins in &b.instrs {
                        if let beamc_core::ssa::SsaInstr::Prim { op, .. } = ins {
                            let k = format!("{:?}", op)
                                .split(|c: char| c == '(' || c == ' ' || c == '{')
                                .next()
                                .unwrap()
                                .to_string();
                            let k = if k == "TypeTest" || k == "Cmp" || k == "Bif" {
                                format!("{:?}", op).chars().take(40).collect()
                            } else {
                                k
                            };
                            let e = h.entry(k.clone()).or_default();
                            e.0 += 1;
                            if seen.insert(k) {
                                e.1 += 1;
                            }
                        }
                    }
                }
            }
            let mut v: Vec<_> = h.into_iter().collect();
            v.sort_by(|a, b| b.1 .1.cmp(&a.1 .1));
            for (k, (n, f)) in v.iter().take(45) {
                println!("PRIM {:>6} fns {:>6} {}", f, n, k);
            }
        }
        if std::env::var("LOOP_SCAN").is_ok() {
            // Cycles in the op graph that avoid every SSA block label (inline loops).
            let mut with_loop = 0;
            let mut samples: Vec<u32> = Vec::new();
            let mut sigs: BTreeMap<String, (u32, usize, usize, usize)> = BTreeMap::new();
            for (fi, f) in selected.iter().enumerate() {
                let nb = low.functions[fi].ssa.blocks.len() as u32;
                let n = f.ops.len();
                let mut lab = vec![usize::MAX; f.num_labels as usize];
                for (i, op) in f.ops.iter().enumerate() {
                    if let MachOp::Label(l) = op {
                        lab[*l as usize] = i;
                    }
                }
                let succ = |i: usize| -> Vec<usize> {
                    let mut v = Vec::new();
                    let push = |v: &mut Vec<usize>, t: usize| {
                        if t < n {
                            if let MachOp::Label(l) = f.ops[t] {
                                if l < nb {
                                    return;
                                }
                            }
                            v.push(t);
                        }
                    };
                    match &f.ops[i] {
                        MachOp::Jmp { label } => push(&mut v, lab[*label as usize]),
                        MachOp::Jcc { label, .. } => {
                            push(&mut v, i + 1);
                            push(&mut v, lab[*label as usize]);
                        }
                        MachOp::Ret
                        | MachOp::TailJmpFunc { .. }
                        | MachOp::TailJmpInd { .. }
                        | MachOp::Trap => {}
                        _ => push(&mut v, i + 1),
                    }
                    v
                };
                // iterative DFS colouring
                let mut color = vec![0u8; n];
                let mut found = None;
                for root in 0..n {
                    if color[root] != 0 || found.is_some() {
                        continue;
                    }
                    let mut st = vec![(root, 0usize)];
                    color[root] = 1;
                    while let Some(&(u, ci)) = st.last() {
                        let ss = succ(u);
                        if ci < ss.len() {
                            st.last_mut().unwrap().1 += 1;
                            let w = ss[ci];
                            if color[w] == 1 {
                                found = Some((w, u));
                                break;
                            }
                            if color[w] == 0 {
                                color[w] = 1;
                                st.push((w, 0));
                            }
                        } else {
                            color[u] = 2;
                            st.pop();
                        }
                    }
                }
                if let Some((h, t)) = found {
                    with_loop += 1;
                    let sig: String = (h..=t.min(h + 40))
                        .map(|j| {
                            format!("{:?}", selected[fi].ops[j])
                                .split(|c: char| c == ' ' || c == '(' || c == '{')
                                .next()
                                .unwrap()
                                .to_string()
                        })
                        .collect::<Vec<_>>()
                        .join(",");
                    let e = sigs.entry(sig).or_insert((0u32, fi, h, t));
                    e.0 += 1;
                }
            }
            println!(
                "LOOPS {}: functions with an inline loop = {}",
                tname(target),
                with_loop
            );
            for (sig, (n, fi, h, t)) in &sigs {
                println!("  x{} fn {} ops {}..{} : {}", n, fi, h, t, sig);
                let _ = &mut samples;
            }
        }
        if let Ok(dl) = std::env::var("DUMP_FN") {
            let want_t = std::env::var("DUMP_TGT").unwrap_or_else(|_| "x86_64-linux".into());
            for d in dl.split(',') {
                let i: usize = d.parse().unwrap();
                if tname(target) == want_t {
                    println!("### DUMP fn {} target {}", i, tname(target));
                    println!("{:#?}", low.functions[i].ssa.blocks);
                    println!("types {:?}", low.functions[i].ssa.val_types);
                    for (j, op) in selected[i].ops.iter().enumerate() {
                        println!("  {} {:?}", j, op);
                    }
                    match verify_selection_fn(&low, i, target, &selected[i], &nothrow, mctx[i]) {
                        Err(e) => println!("{}", e.message),
                        Ok(v) => println!("{:?}", v),
                    }
                }
            }
        }
        let t_ver = Instant::now();
        let results: Vec<(
            usize,
            Result<beamc_core::mach_verify::FnVerdict, beamc_core::CompileError>,
            f64,
        )> = {
            let chunks: Vec<Vec<usize>> = (0..threads)
                .map(|t| (t..nf).step_by(threads).collect())
                .collect();
            let mut out = Vec::new();
            std::thread::scope(|s| {
                let hs: Vec<_> = chunks
                    .iter()
                    .map(|c| {
                        let low = &low;
                        let selected = &selected;
                        let nothrow = &nothrow;
                        let mctx = &mctx;
                        s.spawn(move || {
                            c.iter()
                                .map(|&i| {
                                    let t0 = Instant::now();
                                    let r = verify_selection_fn(
                                        low,
                                        i,
                                        target,
                                        &selected[i],
                                        nothrow,
                                        mctx[i],
                                    );
                                    (i, r, t0.elapsed().as_secs_f64())
                                })
                                .collect::<Vec<_>>()
                        })
                    })
                    .collect();
                for h in hs {
                    out.extend(h.join().unwrap());
                }
            });
            out
        };
        let ver_wall = t_ver.elapsed();
        let mut covered = 0;
        let mut uncovered = [0u32; FORM_COUNT];
        let mut rules = [0u64; RULE_COUNT];
        let mut errs: BTreeMap<String, (u32, String)> = BTreeMap::new();
        let mut ver_cpu = 0.0;
        let mut ops_cov = 0u64;
        let mut ops_all = 0u64;
        let mut covered_ids = Vec::new();
        let mut present = [0u32; FORM_COUNT];
        let mut only = [0u32; FORM_COUNT];
        for (i, r, dt) in &results {
            ver_cpu += dt;
            ops_all += selected[*i].ops.len() as u64;
            match r {
                Ok(v) if v.covered => {
                    covered += 1;
                    ops_cov += v.ops as u64;
                    covered_ids.push(*i);
                    for k in 0..RULE_COUNT {
                        rules[k] += v.rules[k] as u64;
                    }
                }
                Ok(v) => {
                    uncovered[v.form as usize] += 1;
                    for k in 0..FORM_COUNT {
                        if v.missing & (1u64 << k) != 0 {
                            present[k] += 1;
                            if v.missing == 1u64 << k {
                                only[k] += 1;
                            }
                        }
                    }
                }
                Err(e) => {
                    let key = e.message.split(" (fun").next().unwrap_or("").to_string();
                    let ent = errs.entry(key).or_insert((0, e.message.clone()));
                    ent.0 += 1;
                }
            }
        }
        let nerr: u32 = errs.values().map(|v| v.0).sum();
        println!(
            "== {} functions={} covered={} ({:.1}%) mismatch(false-reject candidates)={} uncovered={} ops_covered={}/{} ({:.1}%)",
            tname(target),
            nf,
            covered,
            100.0 * covered as f64 / nf as f64,
            nerr,
            nf as u32 - covered - nerr,
            ops_cov,
            ops_all,
            100.0 * ops_cov as f64 / ops_all.max(1) as f64
        );
        println!(
            "   cost: select wall {:.3}s cpu {:.3}s, verify wall {:.3}s cpu {:.3}s ({:.1}% of select cpu)",
            sel_wall.as_secs_f64(),
            sel_cpu,
            ver_wall.as_secs_f64(),
            ver_cpu,
            100.0 * ver_cpu / sel_cpu
        );
        let mut forms: Vec<(u32, usize)> = (0..FORM_COUNT)
            .map(|i| (uncovered[i], i))
            .filter(|x| x.0 > 0)
            .collect();
        forms.sort_by(|a, b| b.cmp(a));
        print!("   uncovered by first form:");
        for (n, i) in &forms {
            print!(" {}={}", form_name(*i as u16), n);
        }
        println!();
        let mut pf: Vec<(u32, usize)> = (0..FORM_COUNT)
            .map(|i| (present[i], i))
            .filter(|x| x.0 > 0)
            .collect();
        pf.sort_by(|a, b| b.cmp(a));
        print!("   uncovered forms (fns containing / fns blocked only by it):");
        for (n, i) in &pf {
            print!(" {}={}/{}", form_name(*i as u16), n, only[*i]);
        }
        println!();
        print!("   rule uses:");
        for k in 0..RULE_COUNT {
            print!(" r{}={}", k, rules[k]);
        }
        println!();
        for (k, (n, ex)) in &errs {
            println!("   MISMATCH x{}: {} | e.g. {}", n, k, ex);
        }
        if mutate_n > 0 && !covered_ids.is_empty() {
            let mut tried = 0u64;
            let mut caught = 0u64;
            let mut missed: BTreeMap<&str, u64> = BTreeMap::new();
            let mut kinds: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
            let mut seed = 1u64;
            while tried < mutate_n && seed < mutate_n * 20 {
                let fi = covered_ids[(seed as usize * 7919) % covered_ids.len()];
                seed += 1;
                if let Some((g, what, at)) = mutate(&selected[fi], seed) {
                    tried += 1;
                    let e = kinds.entry(what).or_insert((0, 0));
                    e.0 += 1;
                    match verify_selection_fn(&low, fi, target, &g, &nothrow, mctx[fi]) {
                        Err(_) => {
                            caught += 1;
                            e.1 += 1;
                        }
                        Ok(v) if !v.covered => {
                            caught += 1;
                            e.1 += 1;
                        }
                        Ok(_) => {
                            *missed.entry(what).or_default() += 1;
                            if std::env::var("SHOW_ACCEPTED").is_ok() {
                                let w: usize = std::env::var("MUT_CTX")
                                    .ok()
                                    .and_then(|x| x.parse().ok())
                                    .unwrap_or(4);
                                let lo = at.saturating_sub(w);
                                let hi = (at + w).min(selected[fi].ops.len());
                                println!(
                                    "     ACCEPTED {} fn={} op={} orig={:?} mut={:?}",
                                    what,
                                    fi,
                                    at,
                                    selected[fi].ops.get(at),
                                    g.ops.get(at)
                                );
                                for j in lo..hi {
                                    println!("        {} {:?}", j, selected[fi].ops[j]);
                                }
                            }
                        }
                    }
                }
            }
            println!(
                "   mutations: {} tried, {} rejected, {} accepted",
                tried,
                caught,
                tried - caught
            );
            for (k, (t, c)) in &kinds {
                println!("     {}: {}/{} rejected", k, c, t);
            }
        }
    }
}
