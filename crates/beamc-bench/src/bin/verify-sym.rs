//! V2 `verify_selection` corpus runner: compiles the given `.beam` files as one closed-world
//! program for the three native targets, runs instruction selection and the selection
//! validator per function, and reports coverage, mismatches, mutation detection and cost.
//!
//! usage: verify-selection [--linear] [--mutate N] [--threads T] <file.beam>...
//!
//! `--linear` runs the single-pass F0 checker (`mach_verify::linear`) instead of the
//! symbolic validator. `DUMP_NAME=mod:fun/arity[,..]` selects functions to dump by name.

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


/// V2 (15:40) GC-exactness mutants: for every reload `Load{dst, [sp+off]}` in the straight-line
/// window after a call with a safepoint, `gc.drop` deletes the reload and `gc.oldreg` replaces
/// it with `MovRR{dst, r}` where `Store{r, [sp+off]}` spilled the same slot before the call
/// (the pre-GC copy, never updated by the collector unless `r` is itself a root).
fn gc_mutants(f: &PhysMachFunction, t: Target) -> Vec<(PhysMachFunction, &'static str, usize)> {
    let sp = mach::reg_info(t).sp;
    let mut out = Vec::new();
    let n = f.ops.len();
    for c in 0..n {
        let sp_ok = match &f.ops[c] {
            MachOp::CallFunc { safepoint, .. }
            | MachOp::CallRt { safepoint, .. }
            | MachOp::CallInd { safepoint, .. } => *safepoint != mach::NO_SAFEPOINT,
            _ => false,
        };
        if !sp_ok {
            continue;
        }
        let mut j = c + 1;
        while j < n {
            match &f.ops[j] {
                MachOp::Label(_)
                | MachOp::Jmp { .. }
                | MachOp::Jcc { .. }
                | MachOp::Ret
                | MachOp::CallFunc { .. }
                | MachOp::CallRt { .. }
                | MachOp::CallInd { .. }
                | MachOp::TailJmpFunc { .. }
                | MachOp::TailJmpInd { .. } => break,
                MachOp::Load { dst, base, off } if *base == sp => {
                    let (dst, off) = (*dst, *off);
                    let mut g = f.clone();
                    g.ops.remove(j);
                    out.push((g, "gc.drop", j));
                    let mut k = c;
                    while k > 0 {
                        k -= 1;
                        match &f.ops[k] {
                            MachOp::Label(_) => break,
                            MachOp::Store { src, base, off: o } if *base == sp && *o == off => {
                                if *src != dst {
                                    let mut g = f.clone();
                                    g.ops[j] = MachOp::MovRR { dst, src: *src };
                                    out.push((g, "gc.oldreg", j));
                                }
                                break;
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
            j += 1;
        }
    }
    out
}


/// Classification only (not trusted): on every path from op `j` (both sides of each `Jcc`,
/// through `Jmp`), `d` is overwritten before any read, so deleting the write at `j` is an
/// equivalent mutant. Binary arithmetic BIF thunks read only `args[0..3]` (ctx, a, b).
fn dead_after(f: &PhysMachFunction, j: usize, d: u8, t: Target) -> bool {
    let ri = mach::reg_info(t);
    let mut label_pc = vec![usize::MAX; f.num_labels as usize + 1];
    for (i, op) in f.ops.iter().enumerate() {
        if let MachOp::Label(l) = op {
            if (*l as usize) < label_pc.len() {
                label_pc[*l as usize] = i;
            }
        }
    }
    let mut seen = vec![false; f.ops.len()];
    let mut work = vec![j];
    while let Some(mut k) = work.pop() {
        loop {
            if k >= f.ops.len() {
                return false;
            }
            if seen[k] {
                break;
            }
            seen[k] = true;
            let r = |x: u8| x == d;
            let done: Option<bool> = match &f.ops[k] {
                MachOp::Label(_) => None,
                MachOp::MovRR { dst, src } => if r(*src) { Some(false) } else if r(*dst) { Some(true) } else { None },
                MachOp::MovRI { dst, .. } | MachOp::LeaSym { dst, .. } | MachOp::PrimDesc { dst, .. } => if r(*dst) { Some(true) } else { None },
                MachOp::Load { dst, base, .. } | MachOp::Lea { dst, base, .. } => if r(*base) { Some(false) } else if r(*dst) { Some(true) } else { None },
                MachOp::Store { src, base, .. } => if r(*src) || r(*base) { Some(false) } else { None },
                MachOp::AluRR { dst, src, .. } => if r(*dst) || r(*src) { Some(false) } else { None },
                MachOp::AluRI { dst, .. } | MachOp::Shift { dst, .. } => if r(*dst) { Some(false) } else { None },
                MachOp::CmpRR { a, b } => if r(*a) || r(*b) { Some(false) } else { None },
                MachOp::CmpRI { a, .. } => if r(*a) { Some(false) } else { None },
                MachOp::Jcc { label, .. } => {
                    let t = label_pc.get(*label as usize).copied().unwrap_or(usize::MAX);
                    if t == usize::MAX { Some(false) } else { work.push(t); None }
                }
                MachOp::Jmp { label } => {
                    let t = label_pc.get(*label as usize).copied().unwrap_or(usize::MAX);
                    if t == usize::MAX { Some(false) } else { work.push(t); Some(true) }
                }
                MachOp::CallRt { sym, .. } => {
                    let n = match sym {
                        mach::RtSym::BifAdd | mach::RtSym::BifSub | mach::RtSym::BifMul => 3,
                        _ => ri.args.len(),
                    };
                    if ri.args[..n].contains(&d) || d == ri.s0 || d == ri.s1 { Some(false) } else if d == ri.cret || ri.args.contains(&d) { Some(true) } else { Some(false) }
                }
                MachOp::FrameExit { .. } | MachOp::FrameEnter { .. } => None,
                MachOp::Ret => Some(!ri.rets.contains(&d)),
                MachOp::TailJmpFunc { .. } => Some(!ri.args.contains(&d)),
                MachOp::Trap => Some(true),
                _ => Some(false),
            };
            match done {
                Some(false) => return false,
                Some(true) => break,
                None => k += 1,
            }
        }
    }
    true
}

/// `--linear` mutations: the classic ones, plus adjacent-op swaps and register-operand
/// changes (the moves the linear checker executes abstractly).
fn mutate_linear(f: &PhysMachFunction, seed: u64, t: Target) -> Option<(PhysMachFunction, &'static str, usize)> {
    let n = f.ops.len();
    if n < 2 {
        return mutate(f, seed);
    }
    let mut x = seed.wrapping_mul(0xD6E8FEB86659FD93).wrapping_add(0x9E3779B97F4A7C15);
    x ^= x >> 31;
    let i = (x as usize) % n;
    let mut g = f.clone();
    let what: &'static str;
    match (x >> 52) % 5 {
        4 => {
            // Spill an unsaved callee-saved register to slot 0 around the first runtime
            // call and reload it (a stale caller root after a collection).
            if f.frame_size == 0 || f.saved_csr_mask != 0 {
                return mutate(f, seed);
            }
            let Some(call) = f.ops.iter().position(|op| matches!(op, MachOp::CallRt { .. } | MachOp::CallFunc { .. })) else {
                return mutate(f, seed);
            };
            let csr = mach::csr_regs(t)[0];
            let sp = mach::reg_info(t).sp;
            g.ops.insert(call + 1, MachOp::Load { dst: csr, base: sp, off: 0 });
            g.ops.insert(call, MachOp::Store { src: csr, base: sp, off: 0 });
            let _ = i;
            what = "csr.spill";
            return Some((g, what, call));
        }
        0 => {
            if i + 1 >= n
                || matches!(g.ops[i], MachOp::Label(_))
                || matches!(g.ops[i + 1], MachOp::Label(_))
            {
                return None;
            }
            g.ops.swap(i, i + 1);
            what = "swap.adjacent";
        }
        1 => {
            let flip = |r: &mut u8| *r = if *r == 0 { 1 } else if *r == 1 { 2 } else { 0 };
            match &mut g.ops[i] {
                MachOp::MovRI { dst, .. } | MachOp::Load { dst, .. } => {
                    flip(dst);
                    what = "reg.dst";
                }
                MachOp::MovRR { dst, .. } => {
                    flip(dst);
                    what = "reg.dst";
                }
                MachOp::Store { src, .. } => {
                    flip(src);
                    what = "store.src";
                }
                MachOp::TailJmpInd { reg } | MachOp::CmpRI { a: reg, .. } => {
                    flip(reg);
                    what = "reg.use";
                }
                MachOp::CallFunc { func, .. } => {
                    *func = func.wrapping_sub(1);
                    what = "callfunc.func";
                }
                MachOp::FrameExit { frame } | MachOp::FrameEnter { frame } => {
                    *frame += 16;
                    what = "frame.size";
                }
                _ => return mutate(f, seed),
            }
        }
        _ => return mutate(f, seed),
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
    let mut linear = false;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        if a == "--linear" {
            linear = true;
        } else if a == "--mutate" {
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
    let opt = if std::env::var("CERTIFIED").as_deref() == Ok("1") {
        beamc_core::opt::wf::check_program(&ssa).expect("wf");
        ssa.clone()
    } else {
        beamc_core::opt::optimize_program(&ssa, &witness).expect("opt")
    };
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
        let mut dump_list: Option<String> = std::env::var("DUMP_FN").ok();
        if let Ok(names) = std::env::var("DUMP_NAME") {
            let mut idx = Vec::new();
            for want in names.split(',') {
                for (i, lf) in low.functions.iter().enumerate() {
                    let f = &lf.ssa;
                    let name = format!(
                        "{}:{}/{}",
                        low.atom_table[f.mod_atom as usize], low.atom_table[f.fun_atom as usize], f.arity
                    );
                    if name == want {
                        idx.push(i.to_string());
                    }
                }
            }
            dump_list = Some(idx.join(","));
        }
        if linear {
            run_linear(&low, target, &selected, &mctx, sel_cpu, threads, mutate_n, dump_list.as_deref());
            continue;
        }
        if let Some(dl) = dump_list.as_deref().filter(|d| !d.is_empty()) {
            let want_t = std::env::var("DUMP_TGT").unwrap_or_else(|_| "x86_64-linux".into());
            for d in dl.split(',') {
                let i: usize = d.parse().unwrap();
                println!(
                    "linear: {:?}",
                    beamc_core::mach_verify::linear::linear_check(&low, i, target, &selected[i], mctx[i])
                );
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
        let mut covered_non_mi = 0u32;
        let mut non_mi = 0u32;
        let verdicts_out = std::env::var("SYM_VERDICTS").ok();
        let mut cat_cpu = [0f64; 3];
        let mut verdict_lines = String::new();
        for (i, r, dt) in &results {
            let is_mi = fn_name(&low, *i).contains(":module_info/");
            if !is_mi {
                non_mi += 1;
            }
            if verdicts_out.is_some() {
                let v = match r {
                    Ok(v) if v.covered => "covered".to_string(),
                    Ok(v) if std::env::var("SYM_MASK").is_ok() => format!("uncovered:{}\t{:x}", form_name(v.form), v.missing),
                    Ok(v) => format!("uncovered:{}", form_name(v.form)),
                    Err(e) => format!("mismatch:{}", e.message.replace(['\t', '\n'], " ")),
                };
                verdict_lines.push_str(&format!("{}\t{}\t{}\t{}\n", tname(target), i, fn_name(&low, *i), v));
            }
            if matches!(r, Ok(v) if v.covered) && !is_mi {
                covered_non_mi += 1;
            }
            ver_cpu += dt;
            // TEMP instrumentation (baseline report): verify CPU by verdict kind.
            match r {
                Ok(v) if v.covered => cat_cpu[0] += dt,
                Ok(_) => cat_cpu[1] += dt,
                Err(_) => cat_cpu[2] += dt,
            }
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
                    // TEMP instrumentation (baseline report): compact dump of every mismatch.
                    if let Ok(dir) = std::env::var("SYM_MISDUMP") {
                        use std::io::Write;
                        let p = format!("{}/mis-{}.txt", dir, tname(target));
                        let mut o = std::fs::OpenOptions::new().create(true).append(true).open(&p).unwrap();
                        let lf = &low.functions[*i];
                        let mf = &selected[*i];
                        let mut s = String::new();
                        s.push_str(&format!("### MIS fn {} {} {}\n", i, fn_name(&low, *i), e.message));
                        s.push_str(&format!("params {:?} rets {:?} conv {:?}\n", lf.ssa.param_types, lf.ssa.ret_types, lf.ssa.conv));
                        for b in &lf.ssa.blocks {
                            s.push_str(&format!("B {} {:?}\n", b.id.0, b.params));
                            for (k, ins) in b.instrs.iter().enumerate() {
                                s.push_str(&format!("  {} {:?}\n", k, ins));
                            }
                            s.push_str(&format!("  T {:?}\n", b.term));
                        }
                        s.push_str(&format!("types {:?}\n", lf.ssa.val_types));
                        for b in &lf.ssa.blocks {
                            for ins in &b.instrs {
                                if let beamc_core::ssa::SsaInstr::ConstLiteral { lit, .. } = ins {
                                    let n = &low.literals[*lit as usize];
                                    let kids: Vec<String> = match n {
                                        beamc_core::ssa::LitNode::Tuple(c) => c.iter().map(|k| format!("{:?}", low.literals[*k as usize])).collect(),
                                        _ => Vec::new(),
                                    };
                                    let d = format!("{:?}", n);
                                    s.push_str(&format!("LIT {} {} kids {:?}\n", lit, &d[..d.len().min(200)], kids));
                                }
                            }
                        }
                        for sp in &lf.safepoints {
                            s.push_str(&format!("SSASP b{} i{} {:?}\n", sp.block, sp.instr, sp.roots));
                        }
                        s.push_str(&format!("frame {} csr {} nparams {} nrets {}\n", mf.frame_size, mf.saved_csr_mask, mf.nparams, mf.nrets));
                        for (k, sp) in mf.safepoints.iter().enumerate() {
                            s.push_str(&format!("MSP {} {:?}\n", k, sp.roots));
                        }
                        for (j, op) in mf.ops.iter().enumerate() {
                            s.push_str(&format!("  {} {:?}\n", j, op));
                        }
                        for (j, jt) in mf.jump_tables.iter().enumerate() {
                            s.push_str(&format!("JT {} {:?}\n", j, jt));
                        }
                        for (j, p) in mf.prims.iter().enumerate() {
                            s.push_str(&format!("PRIM {} {:?}\n", j, p));
                        }
                        o.write_all(s.as_bytes()).unwrap();
                    }
                    let key = e.message.split(" (fun").next().unwrap_or("").to_string();
                    let ent = errs.entry(key).or_insert((0, e.message.clone()));
                    ent.0 += 1;
                }
            }
        }
        let nerr: u32 = errs.values().map(|v| v.0).sum();
        if let Some(path) = &verdicts_out {
            use std::io::Write;
            let mut f = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
            f.write_all(verdict_lines.as_bytes()).unwrap();
        }
        println!(
            "   covered non-module_info: {} of {} ({:.2}%)",
            covered_non_mi,
            non_mi,
            100.0 * covered_non_mi as f64 / non_mi.max(1) as f64
        );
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
        println!(
            "   verify cpu by verdict: covered {:.3}s uncovered {:.3}s mismatch {:.3}s",
            cat_cpu[0], cat_cpu[1], cat_cpu[2]
        );
        print!("   rule uses:");
        for k in 0..RULE_COUNT {
            print!(" r{}={}", k, rules[k]);
        }
        println!();
        for (k, (n, ex)) in &errs {
            println!("   MISMATCH x{}: {} | e.g. {}", n, k, ex);
        }
        if std::env::var("GC_MUT").is_ok() && !covered_ids.is_empty() {
            let mut kinds: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
            let mut deadn: BTreeMap<&str, u64> = BTreeMap::new();
            let mut shown = 0;
            for &fi in &covered_ids {
                for (g, what, at) in gc_mutants(&selected[fi], target) {
                    let e = kinds.entry(what).or_insert((0, 0));
                    e.0 += 1;
                    let rej = match verify_selection_fn(&low, fi, target, &g, &nothrow, mctx[fi]) {
                        Err(_) => true,
                        Ok(v) => !v.covered,
                    };
                    if rej {
                        e.1 += 1;
                    } else if let Some(MachOp::Load { dst, .. }) = selected[fi].ops.get(at).filter(|_| what == "gc.drop") {
                        if dead_after(&selected[fi], at + 1, *dst, target) {
                            *deadn.entry(what).or_default() += 1;
                            continue;
                        }
                    }
                    if !rej {
                        println!("     GC-UNDET {} {} {} op={} orig={:?}", tname(target), what, fn_name(&low, fi), at, selected[fi].ops.get(at));
                    }
                    if !rej && shown < 12 {
                        shown += 1;
                        println!("     GC-ACCEPTED {} {} op={} orig={:?} mut={:?}", what, fn_name(&low, fi), at, selected[fi].ops.get(at), g.ops.get(at));
                        let lo = at.saturating_sub(8);
                        let hi = (at + 6).min(selected[fi].ops.len());
                        for j in lo..hi {
                            println!("        {} {:?}", j, selected[fi].ops[j]);
                        }
                    }
                }
            }
            for (k, (t, c)) in &kinds {
                println!("   GC mutants {}: {} tried, {} rejected, {} accepted ({} of them: reload dead on the straight-line path)", k, t, c, t - c, deadn.get(k).copied().unwrap_or(0));
            }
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

fn fn_name(low: &beamc_core::lower_rt::LowProgram, i: usize) -> String {
    let f = &low.functions[i].ssa;
    format!(
        "{}:{}/{}",
        low.atom_table[f.mod_atom as usize], low.atom_table[f.fun_atom as usize], f.arity
    )
}

/// `--linear`: acceptance, cost and mutation detection of the single-pass F0 checker.
fn run_linear(
    low: &beamc_core::lower_rt::LowProgram,
    target: Target,
    selected: &[PhysMachFunction],
    mctx: &[u64],
    sel_cpu: f64,
    threads: usize,
    mutate_n: u64,
    dump: Option<&str>,
) {
    use beamc_core::mach_verify::linear::{form_label, linear_check, render_table, LinearVerdict};
    if std::env::var("PRINT_TABLE").is_ok() && target == Target::LinuxX86_64 {
        print!("{}", render_table());
    }
    let nf = low.functions.len();
    if let Some(dl) = dump.filter(|d| !d.is_empty()) {
        let want_t = std::env::var("DUMP_TGT").unwrap_or_else(|_| "x86_64-linux".into());
        if tname(target) == want_t {
            for d in dl.split(',') {
                let i: usize = d.parse().unwrap();
                println!("### DUMP fn {} {} target {}", i, fn_name(low, i), tname(target));
                println!("{:#?}", low.functions[i].ssa.blocks);
                println!("types {:?}", low.functions[i].ssa.val_types);
                println!(
                    "frame {} csr_mask {:#x} safepoints {:?}",
                    selected[i].frame_size, selected[i].saved_csr_mask, selected[i].safepoints
                );
                for (j, op) in selected[i].ops.iter().enumerate() {
                    println!("  {} {:?}", j, op);
                }
                println!("linear: {:?}", linear_check(low, i, target, &selected[i], mctx[i]));
            }
        }
    }
    let t0 = Instant::now();
    let results: Vec<(usize, LinearVerdict, f64)> = {
        let chunks: Vec<Vec<usize>> = (0..threads).map(|t| (t..nf).step_by(threads).collect()).collect();
        let mut out = Vec::new();
        std::thread::scope(|s| {
            let hs: Vec<_> = chunks
                .iter()
                .map(|c| {
                    s.spawn(move || {
                        c.iter()
                            .map(|&i| {
                                let t = Instant::now();
                                let v = linear_check(low, i, target, &selected[i], mctx[i]);
                                (i, v, t.elapsed().as_secs_f64())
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
    let wall = t0.elapsed().as_secs_f64();
    let mut cpu = 0.0;
    let mut accepted = Vec::new();
    let mut in_table = 0u32;
    let mut unc: BTreeMap<&str, u32> = BTreeMap::new();
    let mut mis: BTreeMap<&str, (u32, String)> = BTreeMap::new();
    let mut uses = [0u64; 12];
    let mut absent = [0u64; 2];
    let mut ops_acc = 0u64;
    let mut ops_all = 0u64;
    // Modules: (functions, accepted)
    let mut mods: BTreeMap<u32, (u32, u32, u32)> = BTreeMap::new();
    for (i, v, dt) in &results {
        cpu += dt;
        ops_all += selected[*i].ops.len() as u64;
        let m = mods.entry(low.functions[*i].ssa.mod_atom).or_default();
        m.0 += 1;
        match v {
            LinearVerdict::Accepted(st) => {
                accepted.push(*i);
                in_table += 1;
                m.1 += 1;
                m.2 += 1;
                ops_acc += selected[*i].ops.len() as u64;
                for k in 0..12 {
                    uses[k] += st.uses[k] as u64;
                }
                absent[0] += st.absent[0] as u64;
                absent[1] += st.absent[1] as u64;
            }
            LinearVerdict::Uncovered(why) => *unc.entry(why).or_default() += 1,
            LinearVerdict::Mismatch { why, pc, block, instr } => {
                in_table += 1;
                m.2 += 1;
                let e = mis.entry(why).or_insert((0, String::new()));
                e.0 += 1;
                if e.1.is_empty() {
                    e.1 = format!("fn {} {} block {} instr {} op {}", i, fn_name(low, *i), block, instr, pc);
                }
            }
        }
    }
    let f0_mods = mods.values().filter(|m| m.2 == m.0).count();
    let f0_mods_acc = mods.values().filter(|m| m.1 == m.0).count();
    println!(
        "== linear {} functions={} accepted={} ({:.2}%) in_table={} accepted_of_in_table={:.2}% mismatch={} uncovered={} ops_accepted={}/{}",
        tname(target),
        nf,
        accepted.len(),
        100.0 * accepted.len() as f64 / nf as f64,
        in_table,
        100.0 * accepted.len() as f64 / (in_table.max(1)) as f64,
        in_table - accepted.len() as u32,
        nf as u32 - in_table,
        ops_acc,
        ops_all
    );
    println!(
        "   modules={} all-in-table(F0)={} fully-accepted={}",
        mods.len(),
        f0_mods,
        f0_mods_acc
    );
    println!(
        "   cost: select cpu {:.3}s, linear wall {:.3}s cpu {:.4}s ({:.2}% of select cpu)",
        sel_cpu,
        wall,
        cpu,
        100.0 * cpu / sel_cpu
    );
    print!("   template uses:");
    for k in 0..12 {
        print!(" {}={}", form_label(k), uses[k]);
    }
    println!(" | absent groups: stack_probe={} entry_reds={}", absent[0], absent[1]);
    let mut u: Vec<_> = unc.into_iter().collect();
    u.sort_by(|a, b| b.1.cmp(&a.1));
    print!("   uncovered:");
    for (k, n) in u.iter().take(25) {
        print!(" [{}]={}", k, n);
    }
    println!();
    for (k, (n, ex)) in &mis {
        println!("   MISMATCH x{}: {} | e.g. {}", n, k, ex);
    }
    // Accepted functions other than `module_info/0,1`, by shape (terminators of the SSA).
    {
        use beamc_core::ssa::{SsaInstr, SsaTerm};
        let mut classes: BTreeMap<String, (u32, Vec<String>)> = BTreeMap::new();
        let mut others = 0u32;
        for &i in &accepted {
            let f = &low.functions[i].ssa;
            if low.atom_table[f.fun_atom as usize] == "module_info" {
                continue;
            }
            others += 1;
            let mut consts = std::collections::BTreeSet::new();
            for b in &f.blocks {
                for ins in &b.instrs {
                    if let SsaInstr::ConstSmall { dst, .. } | SsaInstr::ConstAtom { dst, .. } | SsaInstr::ConstNil { dst } = ins {
                        consts.insert(dst.0);
                    }
                }
            }
            let mut kinds = std::collections::BTreeSet::new();
            for b in &f.blocks {
                kinds.insert(match &b.term {
                    SsaTerm::Return(vs) => if consts.contains(&vs[0].0) { "return-const".to_string() } else { "return-param".to_string() },
                    SsaTerm::Raise { .. } => "raise".to_string(),
                    SsaTerm::TailCallBif { mod_atom, fun_atom, args } => format!(
                        "tail {}:{}/{}",
                        low.atom_table[*mod_atom as usize], low.atom_table[*fun_atom as usize], args.len()
                    ),
                    SsaTerm::Jump { .. } => continue,
                    other => format!("{:?}", other).chars().take(20).collect(),
                });
            }
            let k = kinds.into_iter().collect::<Vec<_>>().join(" + ");
            let e = classes.entry(k).or_insert((0, Vec::new()));
            e.0 += 1;
            if e.1.len() < 3 {
                e.1.push(fn_name(low, i));
            }
        }
        println!("   accepted non-module_info functions: {}", others);
        for (k, (n, ex)) in &classes {
            println!("     class [{}] x{} e.g. {}", k, n, ex.join(", "));
        }
    }
    if std::env::var("SHOW_ACCEPTED_FNS").is_ok() {
        for i in &accepted {
            println!("   ACCEPTED-FN {} {}", i, fn_name(low, *i));
        }
    }
    if mutate_n > 0 && !accepted.is_empty() {
        let mut tried = 0u64;
        let mut caught = 0u64;
        let mut kinds: BTreeMap<&str, (u64, u64)> = BTreeMap::new();
        let mut seed = 1u64;
        while tried < mutate_n && seed < mutate_n * 20 {
            let fi = accepted[(seed as usize * 7919) % accepted.len()];
            seed += 1;
            if let Some((g, what, at)) = mutate_linear(&selected[fi], seed, target) {
                tried += 1;
                let e = kinds.entry(what).or_insert((0, 0));
                e.0 += 1;
                let v = linear_check(low, fi, target, &g, mctx[fi]);
                if v.accepted() {
                    if std::env::var("SHOW_ACCEPTED").is_ok() {
                        let w: usize = std::env::var("MUT_CTX").ok().and_then(|x| x.parse().ok()).unwrap_or(4);
                        let lo = at.saturating_sub(w);
                        let hi = (at + w).min(selected[fi].ops.len());
                        println!(
                            "     ACCEPTED {} fn={} {} op={} orig={:?} mut={:?}",
                            what,
                            fi,
                            fn_name(low, fi),
                            at,
                            selected[fi].ops.get(at),
                            g.ops.get(at)
                        );
                        for j in lo..hi {
                            println!("        {} {:?}", j, selected[fi].ops[j]);
                        }
                    }
                } else {
                    caught += 1;
                    e.1 += 1;
                }
            }
        }
        println!("   mutations: {} tried, {} rejected, {} accepted", tried, caught, tried - caught);
        for (k, (t, c)) in &kinds {
            println!("     {}: {}/{} rejected", k, c, t);
        }
    }
}
