//! Measurement for a proposed fail-closed check (not part of wf yet): a match context passed
//! as a `CallDirect` / `TailCallDirect` argument is only sound if the callee uses that
//! parameter as a binary-or-context (a `BsStartMatch` operand, passed on to another
//! context-accepting parameter, or used only on the failure path of such a start, which a
//! context never takes). Counts the call sites that pass a context to a parameter that does
//! not satisfy this, on the lifted input and on the optimized output.
use beamc_core::beam::{decode_module, BeamProgram};
use beamc_core::opt::{self, bsm, ir};
use beamc_core::ssa::{lift_program, PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
use std::path::PathBuf;

/// Values that may hold parameter `k`'s value on paths that do not take the failure edge of a
/// start on it, and the blocks those paths reach: alternate the two until they agree
/// (bounded; a non-converging function gets the closure over all edges).
fn flow_and_live(f: &SsaFunction, k: usize) -> (Vec<bool>, Vec<bool>) {
    let all = vec![true; f.blocks.len()];
    let mut s = flow_set(f, k, &all);
    for _ in 0..16 {
        let live = reach_without_fail(f, &s);
        let next = flow_set(f, k, &live);
        if next == s {
            return (s, live);
        }
        s = next;
    }
    let s = flow_set(f, k, &all);
    let live = reach_without_fail(f, &s);
    (s, live)
}

/// Values that may hold parameter `k`'s value: the parameter and every block parameter some
/// edge from a block in `from` feeds from the set (closure).
fn flow_set(f: &SsaFunction, k: usize, from: &[bool]) -> Vec<bool> {
    let mut s = vec![false; f.val_types.len()];
    let Some(p) = f.blocks.first().and_then(|b| b.params.get(k)) else { return s };
    s[p.0 as usize] = true;
    let mut changed = true;
    while changed {
        changed = false;
        for (bi, blk) in f.blocks.iter().enumerate() {
            if !from[bi] {
                continue;
            }
            let mut arms = Vec::new();
            ir::term_arms(&blk.term, &mut arms);
            for (arm, t) in arms {
                if let Some(args) = ir::arm_args(&blk.term, arm) {
                    let ps = &f.blocks[t.0 as usize].params;
                    for (j, a) in args.iter().enumerate() {
                        if s[a.0 as usize] && j < ps.len() && !s[ps[j].0 as usize] {
                            s[ps[j].0 as usize] = true;
                            changed = true;
                        }
                    }
                }
            }
        }
    }
    s
}

/// Blocks reachable from the entry without taking the failure edge of a `BsStartMatch` on a
/// value of `s`.
fn reach_without_fail(f: &SsaFunction, s: &[bool]) -> Vec<bool> {
    let mut seen = vec![false; f.blocks.len()];
    let mut stack = vec![0usize];
    seen[0] = true;
    while let Some(b) = stack.pop() {
        let blk = &f.blocks[b];
        let mut next = Vec::new();
        for ins in &blk.instrs {
            if let Some(t) = ir::instr_side_exit(ins) {
                let skip = matches!(ins, SsaInstr::Prim { op: PrimOp::BsStartMatch, args, .. } if args.len() == 1 && s[args[0].0 as usize]);
                if !skip {
                    next.push(t.0 as usize);
                }
            }
        }
        let mut ts = Vec::new();
        ir::term_succs(&blk.term, &mut ts);
        next.extend(ts.iter().map(|t| t.0 as usize));
        for t in next {
            if t < seen.len() && !seen[t] {
                seen[t] = true;
                stack.push(t);
            }
        }
    }
    seen
}

/// Does parameter `k` of function `fi` accept a context, given `acc` for the callees?
fn accepts(p: &SsaProgram, fi: usize, k: usize, acc: &[Vec<bool>]) -> bool {
    let f = &p.functions[fi];
    let (s, live) = flow_and_live(f, k);
    let ok_call = |callee: u32, args: &[ValId]| {
        args.iter().enumerate().all(|(j, a)| !s[a.0 as usize] || acc.get(callee as usize).and_then(|v| v.get(j)).copied().unwrap_or(false))
    };
    for (b, blk) in f.blocks.iter().enumerate() {
        if !live[b] {
            continue;
        }
        for ins in &blk.instrs {
            let fine = match ins {
                SsaInstr::Prim { op: PrimOp::BsStartMatch, args, .. } => args.iter().skip(1).all(|a| !s[a.0 as usize]),
                SsaInstr::CallDirect { callee, args, .. } => ok_call(callee.0, args),
                _ => {
                    let mut us = Vec::new();
                    ir::instr_uses(ins, &mut us);
                    us.iter().all(|v| !s[v.0 as usize])
                }
            };
            if !fine {
                return false;
            }
        }
        let fine = match &blk.term {
            SsaTerm::Jump { .. } | SsaTerm::Unreachable => true,
            SsaTerm::Branch { cond, .. } => !s[cond.0 as usize],
            SsaTerm::Switch { val, .. } => !s[val.0 as usize],
            SsaTerm::TailCallDirect { callee, args } => ok_call(callee.0, args),
            t => {
                let mut us = Vec::new();
                ir::term_uses(t, &mut us);
                us.iter().all(|v| !s[v.0 as usize])
            }
        };
        if !fine {
            return false;
        }
    }
    true
}

/// (context-passing call sites, of which to a non-accepting parameter, examples).
fn census(p: &SsaProgram) -> (u64, u64, Vec<String>) {
    let n = p.functions.len();
    let mut acc: Vec<Vec<bool>> = p.functions.iter().map(|f| vec![true; f.blocks.first().map_or(0, |b| b.params.len())]).collect();
    let mut changed = true;
    while changed {
        changed = false;
        for fi in 0..n {
            for k in 0..acc[fi].len() {
                if acc[fi][k] && !accepts(p, fi, k, &acc) {
                    acc[fi][k] = false;
                    changed = true;
                }
            }
        }
    }
    let name = |i: usize| {
        let f = &p.functions[i];
        format!("{}:{}/{}", p.atom_table[f.mod_atom as usize], p.atom_table[f.fun_atom as usize], f.arity)
    };
    let (mut sites, mut bad, mut ex) = (0, 0, Vec::new());
    for (ci, f) in p.functions.iter().enumerate() {
        let ctx = bsm::ctx_values(f);
        let mut visit = |callee: u32, args: &[ValId]| {
            for (j, a) in args.iter().enumerate() {
                if ctx[a.0 as usize] {
                    sites += 1;
                    if !acc.get(callee as usize).and_then(|v| v.get(j)).copied().unwrap_or(false) {
                        bad += 1;
                        if ex.len() < 10 {
                            ex.push(format!("{} -> {} arg {j}", name(ci), name(callee as usize)));
                        }
                    }
                }
            }
        };
        for blk in &f.blocks {
            for ins in &blk.instrs {
                if let SsaInstr::CallDirect { callee, args, .. } = ins {
                    visit(callee.0, args);
                }
            }
            if let SsaTerm::TailCallDirect { callee, args } = &blk.term {
                visit(callee.0, args);
            }
        }
    }
    (sites, bad, ex)
}

#[test]
#[ignore]
fn ctx_param_census() {
    let sets = std::env::var("CENSUS_SETS").unwrap();
    for set in sets.split(';') {
        let (label, file) = set.split_once('=').unwrap();
        let paths: Vec<PathBuf> = std::fs::read_to_string(file).unwrap().split_whitespace().map(PathBuf::from).collect();
        let groups: Vec<Vec<PathBuf>> = if label.ends_with("/each") { paths.iter().map(|p| vec![p.clone()]).collect() } else { vec![paths] };
        let (mut a, mut b, mut c, mut d) = (0, 0, 0, 0);
        let mut exs = Vec::new();
        for g in groups {
            let Some(beam) = g.iter().map(|p| decode_module(&std::fs::read(p).ok()?).ok()).collect::<Option<Vec<_>>>().map(|modules| BeamProgram { modules }) else { continue };
            let Ok(ssa) = lift_program(&beam) else { continue };
            let (s1, b1, e1) = census(&ssa);
            let w = beamc_oracle::plan_program(&beam, &ssa);
            let out = opt::optimize_program(&ssa, &w).unwrap();
            let (s2, b2, e2) = census(&out);
            a += s1;
            b += b1;
            c += s2;
            d += b2;
            exs.extend(e1.into_iter().map(|e| format!("in: {e}")));
            exs.extend(e2.into_iter().map(|e| format!("out: {e}")));
        }
        println!("CTXCENSUS {label}: input {a} ctx-passing sites, {b} to non-accepting params; output {c} sites, {d} non-accepting");
        for e in exs.iter().take(12) {
            println!("   {e}");
        }
    }
}

