//! Binary-match loops: hoist `bs_start_match` out of the loop header.
//!
//! OTP compiles `f(<<X:32, Rest/binary>>, Acc) -> f(Rest, Acc + X)` so that the match
//! context itself is passed back to the function (`f(Ctx, ...)`), whose entry starts the
//! match again: `BsStartMatch` of a match context resumes it as-is (CoreSSA semantics).
//! After TCO this leaves a `BsStartMatch(C)` at the loop header `H`, where the header param
//! `C` receives the original binary on the loop entry edge and the context itself on every
//! back edge. For each incoming `Jump` edge whose argument is not already a match context,
//! this pass starts the match on that edge (end of the predecessor, with the same failure
//! target), and replaces the header's start by its operand: on every edge `C` is now a
//! match context, so the header start was the identity.
//!
//! Preconditions checked: the start is the first instruction of `H` besides `RedsCheck` /
//! `Line`; every edge into `H` either passes a match context (a `BsStartMatch` result, or a
//! param that only receives those) or is a `Jump` from a block other than `H`; the failure
//! block reads no value defined in `H` (its params), so it may be entered from the new
//! predecessors.

use super::facts::Facts;
use super::ir;
use super::rewrite;
use crate::ssa::{PrimOp, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
use crate::witness::ValFact;
use alloc::vec::Vec;

fn is_start(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::Prim {
            op: PrimOp::BsStartMatch,
            dsts,
            args,
            fail: Some(_),
        } => dsts.len() == 1 && args.len() == 1,
        _ => false,
    }
}

/// Values that are match contexts on every execution: `BsStartMatch` results and params that
/// only receive such values (greatest fixpoint).
pub fn ctx_values(f: &SsaFunction) -> Vec<bool> {
    let nv = f.val_types.len();
    let mut is_ctx: Vec<bool> = Vec::new();
    is_ctx.resize(nv, false);
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            if let SsaInstr::Prim {
                op: PrimOp::BsStartMatch,
                dsts,
                ..
            } = &blk.instrs[k]
            {
                if dsts.len() == 1 {
                    is_ctx[dsts[0].0 as usize] = true;
                }
            }
            k += 1;
        }
        if b > 0 {
            let mut p = 0;
            while p < blk.params.len() {
                if f.val_types[blk.params[p].0 as usize] == ValType::Term {
                    is_ctx[blk.params[p].0 as usize] = true;
                }
                p += 1;
            }
        }
        b += 1;
    }
    let edges = rewrite::in_edges(f);
    let mut changed = true;
    while changed {
        changed = false;
        b = 1;
        while b < f.blocks.len() {
            let ps = &f.blocks[b].params;
            let mut p = 0;
            while p < ps.len() {
                let pv = ps[p].0 as usize;
                if is_ctx[pv] {
                    let mut ok = !edges[b].is_empty();
                    let mut e = 0;
                    while e < edges[b].len() {
                        match rewrite::edge_arg(f, edges[b][e].0, edges[b][e].1, p) {
                            Some(a) => {
                                if !is_ctx[a.0 as usize] {
                                    ok = false;
                                }
                            }
                            None => ok = false,
                        }
                        e += 1;
                    }
                    if !ok {
                        is_ctx[pv] = false;
                        changed = true;
                    }
                }
                p += 1;
            }
            b += 1;
        }
    }
    is_ctx
}

/// Values read by block `b` before being defined there (cheap local check for the failure
/// block, which is a small exit block in practice; the full live-in is not needed: a side
/// exit target that reads a header param directly is rejected).
fn reads_any(f: &SsaFunction, b: usize, vals: &[ValId]) -> bool {
    let blk = &f.blocks[b];
    let mut us: Vec<ValId> = Vec::new();
    let mut k = 0;
    while k < blk.instrs.len() {
        ir::instr_uses(&blk.instrs[k], &mut us);
        k += 1;
    }
    ir::term_uses(&blk.term, &mut us);
    let mut hit = false;
    let mut i = 0;
    while i < us.len() {
        let mut j = 0;
        while j < vals.len() {
            if us[i] == vals[j] {
                hit = true;
            }
            j += 1;
        }
        i += 1;
    }
    hit
}

/// Is every block reachable from `start` free of reads of `vals`, without passing through
/// `stop`? (Bounded DFS over successors.)
fn fail_region_clean(f: &SsaFunction, start: usize, stop: usize, vals: &[ValId]) -> bool {
    let n = f.blocks.len();
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(n, false);
    let mut stack: Vec<usize> = Vec::new();
    stack.push(start);
    seen[start] = true;
    let mut clean = true;
    let mut top = 1;
    while top > 0 && clean {
        top -= 1;
        let b = stack[top];
        if reads_any(f, b, vals) {
            clean = false;
        }
        let succ = super::cfg::block_succs(f, b);
        let mut s = 0;
        while s < succ.len() {
            let t = succ[s] as usize;
            if t != stop && !seen[t] {
                seen[t] = true;
                if top < stack.len() {
                    stack[top] = t;
                } else {
                    stack.push(t);
                }
                top += 1;
            }
            s += 1;
        }
    }
    clean
}

/// Hoist the header starts of function `fi`. Returns the number of hoisted starts.
pub fn hoist_starts(f: &mut SsaFunction, fx: &mut Facts, fi: usize) -> u32 {
    let mut n = 0u32;
    let mut h = 1;
    while h < f.blocks.len() {
        if hoist_one(f, fx, fi, h) {
            n += 1;
        }
        h += 1;
    }
    n
}

fn hoist_one(f: &mut SsaFunction, fx: &mut Facts, fi: usize, h: usize) -> bool {
    // Locate the start.
    let blk = &f.blocks[h];
    let mut k = 0;
    let mut si = usize::MAX;
    let mut pre_ok = true;
    while k < blk.instrs.len() && si == usize::MAX {
        if is_start(&blk.instrs[k]) {
            si = k;
        } else {
            match blk.instrs[k] {
                SsaInstr::RedsCheck { .. } | SsaInstr::Line { .. } => {}
                _ => pre_ok = false,
            }
        }
        k += 1;
    }
    if si == usize::MAX || !pre_ok {
        return false;
    }
    let (m, c, fail) = match &blk.instrs[si] {
        SsaInstr::Prim {
            dsts,
            args,
            fail: Some(fb),
            ..
        } => (dsts[0], args[0], *fb),
        _ => return false,
    };
    let mut pidx = usize::MAX;
    let mut p = 0;
    while p < blk.params.len() {
        if blk.params[p] == c {
            pidx = p;
        }
        p += 1;
    }
    if pidx == usize::MAX || fail.0 as usize == h {
        return false;
    }
    let params = blk.params.clone();
    if !fail_region_clean(f, fail.0 as usize, h, &params) {
        return false;
    }
    let is_ctx = ctx_values(f);
    let edges = rewrite::in_edges(f);
    let es = edges[h].clone();
    if es.is_empty() {
        return false;
    }
    // Every edge: a context already, or a `Jump` from another block.
    let mut e = 0;
    let mut feasible = true;
    while e < es.len() {
        let (pred, arm) = es[e];
        match rewrite::edge_arg(f, pred, arm, pidx) {
            Some(a) => {
                if !is_ctx[a.0 as usize] {
                    let jump = match &f.blocks[pred as usize].term {
                        SsaTerm::Jump { .. } => true,
                        _ => false,
                    };
                    if !jump || pred as usize == h {
                        feasible = false;
                    }
                }
            }
            None => feasible = false,
        }
        e += 1;
    }
    // Side exits into H would bypass the new starts.
    let mut b = 0;
    while b < f.blocks.len() {
        let mut q = 0;
        while q < f.blocks[b].instrs.len() {
            if let Some(t) = ir::instr_side_exit(&f.blocks[b].instrs[q]) {
                if t.0 as usize == h {
                    feasible = false;
                }
            }
            q += 1;
        }
        b += 1;
    }
    if !feasible {
        return false;
    }
    // Rewrite the plain edges.
    e = 0;
    while e < es.len() {
        let (pred, arm) = es[e];
        let a = match rewrite::edge_arg(f, pred, arm, pidx) {
            Some(x) => x,
            None => ValId(0),
        };
        if !is_ctx[a.0 as usize] {
            let nm = rewrite::new_val(f, fx, fi, ValType::Term, ValFact::Any);
            f.blocks[pred as usize].instrs.push(SsaInstr::Prim {
                dsts: alloc::vec![nm],
                op: PrimOp::BsStartMatch,
                args: alloc::vec![a],
                fail: Some(fail),
            });
            if let Some(args) = ir::arm_args_mut(&mut f.blocks[pred as usize].term, arm) {
                args[pidx] = nm;
            }
        }
        e += 1;
    }
    // The header start is now the identity.
    let old = core::mem::take(&mut f.blocks[h].instrs);
    let mut ni: Vec<SsaInstr> = Vec::with_capacity(old.len());
    k = 0;
    while k < old.len() {
        if k != si {
            ni.push(old[k].clone());
        }
        k += 1;
    }
    f.blocks[h].instrs = ni;
    let mut subst = rewrite::identity_subst(f.val_types.len());
    subst[m.0 as usize] = c;
    rewrite::apply_subst(f, &mut subst);
    true
}
