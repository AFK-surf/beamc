//! Fail-closed check for match contexts passed between functions.
//!
//! `wf`'s no-escape rule lets a value that is a match context on every execution (`bsm::ctx_values`)
//! be passed as a `CallDirect` / `TailCallDirect` argument: BEAM passes a context to a function
//! whose parameter is only used as a binary-or-context. That premise is about the *callee* and was
//! not checked: a pass that rewrote a callee so that it used such a parameter as an ordinary term
//! would let the context escape at run time, past every other check. This module checks it.
//!
//! A parameter **accepts a context** when every value it can flow into (the parameter, and the block
//! parameters that edges feed from those values) is only:
//! * the operand of a `BsStartMatch` (a context operand is resumed as is);
//! * passed on as an argument at a position of a callee parameter that accepts a context;
//! * an edge argument (the target block parameter is then in the set and checked itself);
//! * used in a block reachable only through the failure edge of a `BsStartMatch` whose operand is a
//!   context on **every** run (a context never takes that edge: spec `Prim.eval .bsStartMatch`).
//! * the operand `x` of a `BsStartMatch`, used in a block reachable only through that start's
//!   failure edge (the start fails only when `x` is not a context, so there `x` is not the
//!   parameter's context: its uses pass and the edges there do not carry it into the set; other
//!   values stay checked there).
//!
//! "A context on every run" is the must-alias set: the parameter itself, the values
//! `bsm::ctx_values` marks (start results and the joins fed only those), and the block parameters
//! every incoming edge of which (over all edges of the function, live or not) passes a value of the
//! set. It is a greatest fixed point and does not depend on liveness. A block parameter that only
//! *some* edge feeds from the parameter may be an ordinary term on a run; a start on it can fail, so
//! its failure edge is followed. The live blocks are those reachable without the skipped edges; the
//! values to check are the ones the parameter flows into along edges from live blocks. Acceptance is
//! the greatest fixed point over the parameters that some call site passes a context to, and the ones
//! their checks consult. Every context-passing call site must target an accepting parameter.

use super::ir;
use super::util::BitSet;
use crate::ssa::{PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
use alloc::vec::Vec;

/// First slot of each function's entry parameters in a flat program-wide table, and the total.
fn param_slots(p: &SsaProgram) -> (Vec<usize>, usize) {
    let mut base: Vec<usize> = Vec::with_capacity(p.functions.len());
    let mut total = 0usize;
    let mut f = 0;
    while f < p.functions.len() {
        base.push(total);
        if !p.functions[f].blocks.is_empty() {
            total += p.functions[f].blocks[0].params.len();
        }
        f += 1;
    }
    (base, total)
}

fn in_set(s: &BitSet, v: ValId) -> bool {
    s.contains(v.0 as usize)
}

fn listed(vs: &[u32], v: ValId) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < vs.len() && !found {
        found = vs[i] == v.0;
        i += 1;
    }
    found
}

/// Add the target block parameters fed from `s` by the edges of block `b` (arguments in `exempt`,
/// not a context in `b`, feed nothing); `true` if one was added.
fn feed_params(f: &SsaFunction, b: usize, s: &mut BitSet, exempt: &[u32]) -> bool {
    let mut grew = false;
    let mut arms: Vec<(u32, crate::ssa::BlockId)> = Vec::new();
    ir::term_arms(&f.blocks[b].term, &mut arms);
    let mut a = 0;
    while a < arms.len() {
        let t = arms[a].1 .0 as usize;
        if t < f.blocks.len() {
            if let Some(args) = ir::arm_args(&f.blocks[b].term, arms[a].0) {
                let ps = &f.blocks[t].params;
                let mut j = 0;
                while j < args.len() && j < ps.len() {
                    if in_set(s, args[j]) && !listed(exempt, args[j]) && s.insert(ps[j].0 as usize) {
                        grew = true;
                    }
                    j += 1;
                }
            }
        }
        a += 1;
    }
    grew
}

/// Values parameter `k` can flow into, following edges only from blocks in `from`; in a block of
/// failure region `regions[r]`, `vals[r]` is not a context and feeds nothing.
fn flow_set(f: &SsaFunction, k: usize, from: &BitSet, vals: &[u32], regions: &[BitSet]) -> BitSet {
    let mut s = BitSet::new(f.val_types.len());
    if f.blocks.is_empty() || k >= f.blocks[0].params.len() {
        return s;
    }
    s.insert(f.blocks[0].params[k].0 as usize);
    let mut changed = true;
    let mut guard = 0;
    while changed && guard <= f.val_types.len() {
        changed = false;
        guard += 1;
        let mut b = 0;
        while b < f.blocks.len() {
            if from.contains(b) {
                let exempt = exempt_at(vals, regions, b);
                if feed_params(f, b, &mut s, &exempt) {
                    changed = true;
                }
            }
            b += 1;
        }
    }
    s
}

/// Argument `j` of arm `arm` of terminator `t` (`None`: no argument list, or too short).
fn edge_arg(t: &SsaTerm, arm: u32, j: usize) -> Option<ValId> {
    if let Some(args) = ir::arm_args(t, arm) {
        if j < args.len() {
            return Some(args[j]);
        }
    }
    None
}

/// Remove from `m` the parameters of block `t` that arm `arm` of `term` does not feed from `m`
/// (`side`: a side exit, which passes no arguments); `true` if one was removed.
fn drop_unfed(f: &SsaFunction, t: usize, term: &SsaTerm, arm: u32, side: bool, m: &mut BitSet) -> bool {
    let mut dropped = false;
    if t < f.blocks.len() {
        let ps = &f.blocks[t].params;
        let mut j = 0;
        while j < ps.len() {
            let fed = if side {
                false
            } else {
                match edge_arg(term, arm, j) {
                    Some(v) => in_set(m, v),
                    None => false,
                }
            };
            if !fed && in_set(m, ps[j]) {
                m.clear_bit(ps[j].0 as usize);
                dropped = true;
            }
            j += 1;
        }
    }
    dropped
}

/// The side exit of instruction `i` of block `b`, if any, for `must_set` (it passes no
/// arguments). Indexed rather than borrowed: Aeneas cannot match the loop contexts when a block
/// borrow and `m` meet inside `drop_block`'s loop.
fn drop_side(f: &SsaFunction, b: usize, i: usize, m: &mut BitSet) -> bool {
    let blk = &f.blocks[b];
    match ir::instr_side_exit(&blk.instrs[i]) {
        Some(t) => drop_unfed(f, t.0 as usize, &blk.term, 0, true, m),
        None => false,
    }
}

/// One block's outgoing edges for `must_set`: side exits pass no arguments, terminator arms pass
/// theirs.
fn drop_block(f: &SsaFunction, b: usize, m: &mut BitSet) -> bool {
    let mut dropped = false;
    let mut i = 0;
    while i < f.blocks[b].instrs.len() {
        let d = drop_side(f, b, i, m);
        if d {
            dropped = true;
        }
        i += 1;
    }
    let mut arms: Vec<(u32, crate::ssa::BlockId)> = Vec::new();
    ir::term_arms(&f.blocks[b].term, &mut arms);
    let mut a = 0;
    while a < arms.len() {
        let d = drop_unfed(f, arms[a].1 .0 as usize, &f.blocks[b].term, arms[a].0, false, m);
        if d {
            dropped = true;
        }
        a += 1;
    }
    dropped
}

/// Values that are a context on every run on which entry parameter `k` is one (module docs): the
/// greatest fixed point below the flow set over all edges. The function entry feeds parameter `k`
/// only; every other entry parameter is dropped.
fn must_set(f: &SsaFunction, k: usize, all: &BitSet) -> BitSet {
    let mut m = flow_set(f, k, all, &[], &[]);
    if f.blocks.is_empty() {
        return m;
    }
    // Values that are contexts on every execution whatever the parameter is (`BsStartMatch`
    // results, and block parameters fed only those): a loop that resumes the parameter's context
    // and jumps back with the start's result keeps its join in the set.
    let is_ctx = super::bsm::ctx_values(f);
    let mut v = 0;
    while v < is_ctx.len() {
        if is_ctx[v] {
            m.insert(v);
        }
        v += 1;
    }
    let ps = &f.blocks[0].params;
    let mut j = 0;
    while j < ps.len() {
        if j != k {
            m.clear_bit(ps[j].0 as usize);
        }
        j += 1;
    }
    // Each round that changes something removes at least one value.
    let mut changed = true;
    let mut guard = 0;
    while changed && guard <= f.val_types.len() {
        changed = false;
        guard += 1;
        let mut b = 0;
        while b < f.blocks.len() {
            if drop_block(f, b, &mut m) {
                changed = true;
            }
            b += 1;
        }
    }
    m
}

/// The failure edge of a `BsStartMatch` on a value of the must-alias set `m` (not followed: a
/// context never takes it).
fn skipped_exit(i: &SsaInstr, s: &BitSet) -> bool {
    match i {
        SsaInstr::Prim { op: PrimOp::BsStartMatch, args, .. } => !args.is_empty() && in_set(s, args[0]),
        _ => false,
    }
}

fn push_block(seen: &mut BitSet, stack: &mut Vec<usize>, sp: &mut usize, n: usize, t: usize) {
    if t < n && seen.insert(t) {
        if *sp < stack.len() {
            stack[*sp] = t;
        } else {
            stack.push(t);
        }
        *sp += 1;
    }
}

/// Blocks reachable from the entry without the failure edges of starts on values of `s` (the
/// must-alias set) and without the side exit of instruction `skip_i` of block `skip_b`.
fn reach_without_fail(f: &SsaFunction, s: &BitSet, skip_b: usize, skip_i: usize) -> BitSet {
    let n = f.blocks.len();
    let mut seen = BitSet::new(n);
    if n == 0 {
        return seen;
    }
    let mut stack: Vec<usize> = Vec::new();
    let mut sp = 0usize;
    push_block(&mut seen, &mut stack, &mut sp, n, 0);
    let mut succ: Vec<crate::ssa::BlockId> = Vec::new();
    while sp > 0 {
        sp -= 1;
        let b = stack[sp];
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            if let Some(t) = ir::instr_side_exit(&blk.instrs[i]) {
                let skipped = skipped_exit(&blk.instrs[i], s) || (b == skip_b && i == skip_i);
                if !skipped {
                    push_block(&mut seen, &mut stack, &mut sp, n, t.0 as usize);
                }
            }
            i += 1;
        }
        succ.clear();
        ir::term_succs(&blk.term, &mut succ);
        let mut k = 0;
        while k < succ.len() {
            push_block(&mut seen, &mut stack, &mut sp, n, succ[k].0 as usize);
            k += 1;
        }
    }
    seen
}

/// The failure-region operands (`vals[r]` where `regions[r]` contains `b`): not contexts in `b`.
fn exempt_at(vals: &[u32], regions: &[BitSet], b: usize) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut r = 0;
    while r < vals.len() && r < regions.len() {
        if regions[r].contains(b) {
            out.push(vals[r]);
        }
        r += 1;
    }
    out
}

/// Parameter `k` of `f` (module docs): the values it flows into, the live blocks, and the failure
/// regions (`vals[r]`, the operand of a start outside the must-alias set, is not a context in the
/// blocks of `regions[r]`).
struct Flow {
    s: BitSet,
    live: BitSet,
    vals: Vec<u32>,
    regions: Vec<BitSet>,
}

fn flow_live(f: &SsaFunction, k: usize) -> Flow {
    let n = f.blocks.len();
    let mut all = BitSet::new(n);
    let mut b = 0;
    while b < n {
        all.insert(b);
        b += 1;
    }
    let m = must_set(f, k, &all);
    let live = reach_without_fail(f, &m, usize::MAX, usize::MAX);
    // Regions of the starts on any value the parameter may flow into (a superset of the final
    // flow set, which is computed with the regions' exemptions).
    let s0 = flow_set(f, k, &live, &[], &[]);
    let mut vals: Vec<u32> = Vec::new();
    let mut regions: Vec<BitSet> = Vec::new();
    let mut b = 0;
    while b < n {
        if live.contains(b) {
            block_fail_regions(f, &s0, &m, &live, b, &mut vals, &mut regions);
        }
        b += 1;
    }
    let s = flow_set(f, k, &live, &vals, &regions);
    Flow { s, live, vals, regions }
}

/// Failure regions of the starts in block `b` on values of `s` outside `m`: for each, the operand
/// and the live blocks reached only through its failure edge.
fn block_fail_regions(
    f: &SsaFunction,
    s: &BitSet,
    m: &BitSet,
    live: &BitSet,
    b: usize,
    vals: &mut Vec<u32>,
    regions: &mut Vec<BitSet>,
) {
    let mut i = 0;
    while i < f.blocks[b].instrs.len() {
        if let SsaInstr::Prim { op: PrimOp::BsStartMatch, args, fail: Some(_), .. } = &f.blocks[b].instrs[i] {
            if !args.is_empty() && in_set(s, args[0]) && !in_set(m, args[0]) {
                let other = reach_without_fail(f, m, b, i);
                let mut r = BitSet::new(f.blocks.len());
                let mut t = 0;
                while t < f.blocks.len() {
                    if live.contains(t) && !other.contains(t) {
                        r.insert(t);
                    }
                    t += 1;
                }
                vals.push(args[0].0);
                regions.push(r);
            }
        }
        i += 1;
    }
}

/// `s` without the start operands whose failure region contains block `b` (a start fails only
/// on a value that is not a context, so there the operand is not the parameter's context).
fn block_set(s: &BitSet, vals: &[u32], regions: &[BitSet], b: usize) -> BitSet {
    let mut t = s.clone();
    let mut r = 0;
    while r < vals.len() && r < regions.len() {
        if regions[r].contains(b) {
            t.clear_bit(vals[r] as usize);
        }
        r += 1;
    }
    t
}

fn in_any_region(regions: &[BitSet], b: usize) -> bool {
    let mut found = false;
    let mut r = 0;
    while r < regions.len() && !found {
        found = regions[r].contains(b);
        r += 1;
    }
    found
}

/// Program-wide acceptance state: `accepted` over the flat parameter table, the parameters queued
/// for checking, and their slots.
struct Acceptance {
    base: Vec<usize>,
    accepted: BitSet,
    queued: BitSet,
    queue: Vec<(u32, u32)>,
}

impl Acceptance {
    fn slot(&self, p: &SsaProgram, callee: u32, j: usize) -> usize {
        let c = callee as usize;
        if c >= p.functions.len() || p.functions[c].blocks.is_empty() || j >= p.functions[c].blocks[0].params.len() {
            usize::MAX
        } else {
            self.base[c] + j
        }
    }

    /// Whether (callee, j) accepts a context now; queues it for checking. Out of range: no.
    fn accepts(&mut self, p: &SsaProgram, callee: u32, j: usize) -> bool {
        let slot = self.slot(p, callee, j);
        if slot == usize::MAX {
            return false;
        }
        if self.queued.insert(slot) {
            self.queue.push((callee, j as u32));
        }
        self.accepted.contains(slot)
    }
}

/// Arguments in `s` go to accepting callee parameters.
fn call_ok(p: &SsaProgram, acc: &mut Acceptance, s: &BitSet, callee: u32, args: &[ValId]) -> bool {
    let mut ok = true;
    let mut j = 0;
    while j < args.len() {
        if in_set(s, args[j]) && !acc.accepts(p, callee, j) {
            ok = false;
        }
        j += 1;
    }
    ok
}

fn uses_none(uses: &[ValId], s: &BitSet) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < uses.len() {
        if in_set(s, uses[k]) {
            ok = false;
        }
        k += 1;
    }
    ok
}

fn instr_ok(p: &SsaProgram, acc: &mut Acceptance, s: &BitSet, i: &SsaInstr, uses: &mut Vec<ValId>) -> bool {
    match i {
        SsaInstr::Prim { op: PrimOp::BsStartMatch, args, .. } => args.is_empty() || uses_none(&args[1..], s),
        SsaInstr::CallDirect { callee, args, .. } => call_ok(p, acc, s, callee.0, args),
        _ => {
            uses.clear();
            ir::instr_uses(i, uses);
            uses_none(uses, s)
        }
    }
}

fn term_ok(p: &SsaProgram, acc: &mut Acceptance, s: &BitSet, t: &SsaTerm, uses: &mut Vec<ValId>) -> bool {
    match t {
        SsaTerm::Jump { .. } | SsaTerm::Unreachable => true,
        SsaTerm::Branch { cond, .. } => !in_set(s, *cond),
        SsaTerm::Switch { val, .. } => !in_set(s, *val),
        SsaTerm::TailCallDirect { callee, args } => call_ok(p, acc, s, callee.0, args),
        _ => {
            uses.clear();
            ir::term_uses(t, uses);
            uses_none(uses, s)
        }
    }
}

/// Whether parameter `k` of function `fi` accepts a context, given the current acceptance.
fn param_accepts(p: &SsaProgram, acc: &mut Acceptance, fi: usize, k: usize) -> bool {
    let f = &p.functions[fi];
    let fl = flow_live(f, k);
    let mut uses: Vec<ValId> = Vec::new();
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() && ok {
        ok = region_block_ok(p, acc, &fl, fi, b, &mut uses);
        b += 1;
    }
    ok
}

/// Block `b` of function `fi` for `param_accepts`, checked against the flow set less the operands
/// exempt on the failure regions that hold `b` (a separate function: Aeneas cannot match the loop
/// contexts when the conditional set borrow and `acc` meet inside the loop).
fn region_block_ok(
    p: &SsaProgram,
    acc: &mut Acceptance,
    fl: &Flow,
    fi: usize,
    b: usize,
    uses: &mut Vec<ValId>,
) -> bool {
    let l = fl.live.contains(b);
    let sb = if l && in_any_region(&fl.regions, b) {
        block_set(&fl.s, &fl.vals, &fl.regions, b)
    } else {
        fl.s.clone()
    };
    block_ok(p, acc, &sb, &p.functions[fi].blocks[b], uses, l)
}

/// One block of `param_accepts` (blocks that are not `live` pass) (a separate function: Aeneas cannot match the loop
/// contexts when the block borrow and `acc` meet inside the nested loop).
fn block_ok(
    p: &SsaProgram,
    acc: &mut Acceptance,
    s: &BitSet,
    blk: &SsaBlock,
    uses: &mut Vec<ValId>,
    live: bool,
) -> bool {
    if !live {
        return true;
    }
    let mut ok = true;
    let mut i = 0;
    while i < blk.instrs.len() && ok {
        ok = instr_ok(p, acc, s, &blk.instrs[i], uses);
        i += 1;
    }
    if ok {
        ok = term_ok(p, acc, s, &blk.term, uses);
    }
    ok
}

/// Queue the callee parameters that a context-passing call site of `f` targets.
fn queue_sites(p: &SsaProgram, acc: &mut Acceptance, f: &SsaFunction) {
    if !has_start_match(f) {
        return;
    }
    let is_ctx = super::bsm::ctx_values(f);
    let mut b = 0;
    while b < f.blocks.len() {
        queue_block(p, acc, &is_ctx, &f.blocks[b]);
        b += 1;
    }
}

fn queue_block(p: &SsaProgram, acc: &mut Acceptance, is_ctx: &[bool], blk: &SsaBlock) {
    let mut i = 0;
    while i < blk.instrs.len() {
        queue_instr(p, acc, is_ctx, &blk.instrs[i]);
        i += 1;
    }
    if let SsaTerm::TailCallDirect { callee, args } = &blk.term {
        queue_args(p, acc, is_ctx, callee.0, args);
    }
}

fn queue_instr(p: &SsaProgram, acc: &mut Acceptance, is_ctx: &[bool], ins: &SsaInstr) {
    if let SsaInstr::CallDirect { callee, args, .. } = ins {
        queue_args(p, acc, is_ctx, callee.0, args);
    }
}

fn queue_args(p: &SsaProgram, acc: &mut Acceptance, is_ctx: &[bool], callee: u32, args: &[ValId]) {
    let mut j = 0;
    while j < args.len() {
        let a = args[j].0 as usize;
        if a < is_ctx.len() && is_ctx[a] {
            let _ = acc.accepts(p, callee, j);
        }
        j += 1;
    }
}

/// Only functions with a `BsStartMatch` have match contexts (as in `wf`'s no-escape check).
fn has_start_match(f: &SsaFunction) -> bool {
    let mut found = false;
    let mut b = 0;
    while b < f.blocks.len() && !found {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() && !found {
            found = matches!(&f.blocks[b].instrs[i], SsaInstr::Prim { op: PrimOp::BsStartMatch, .. });
            i += 1;
        }
        b += 1;
    }
    found
}

/// The first context-passing call site whose callee parameter does not accept a context:
/// `Some(caller index)`, or `None` when every site is fine.
pub fn first_bad_ctx_call(p: &SsaProgram) -> Option<usize> {
    let (base, total) = param_slots(p);
    let mut accepted = BitSet::new(total);
    let mut t = 0;
    while t < total {
        accepted.insert(t);
        t += 1;
    }
    let mut acc = Acceptance { base, accepted, queued: BitSet::new(total), queue: Vec::new() };
    let mut f = 0;
    while f < p.functions.len() {
        queue_sites(p, &mut acc, &p.functions[f]);
        f += 1;
    }
    // Greatest fixed point: a round re-checks every queued accepting parameter; each round that
    // changes something rejects at least one, so at most `total + 1` rounds.
    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds <= total {
        changed = false;
        rounds += 1;
        let mut q = 0;
        while q < acc.queue.len() {
            let (fi, k) = acc.queue[q];
            let slot = acc.base[fi as usize] + k as usize;
            if acc.accepted.contains(slot) && !param_accepts(p, &mut acc, fi as usize, k as usize) {
                acc.accepted.clear_bit(slot);
                changed = true;
            }
            q += 1;
        }
    }
    // Every context-passing site must target an accepting parameter.
    let mut bad = usize::MAX;
    f = 0;
    while f < p.functions.len() && bad == usize::MAX {
        if !sites_accepted(p, &mut acc, &p.functions[f]) {
            bad = f;
        }
        f += 1;
    }
    if bad == usize::MAX {
        None
    } else {
        Some(bad)
    }
}

fn sites_accepted(p: &SsaProgram, acc: &mut Acceptance, f: &SsaFunction) -> bool {
    if !has_start_match(f) {
        return true;
    }
    let is_ctx = super::bsm::ctx_values(f);
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() && ok {
        ok = block_accepted(p, acc, &is_ctx, &f.blocks[b]);
        b += 1;
    }
    ok
}

fn block_accepted(p: &SsaProgram, acc: &mut Acceptance, is_ctx: &[bool], blk: &SsaBlock) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < blk.instrs.len() && ok {
        ok = instr_accepted(p, acc, is_ctx, &blk.instrs[i]);
        i += 1;
    }
    if ok {
        if let SsaTerm::TailCallDirect { callee, args } = &blk.term {
            ok = args_accepted(p, acc, is_ctx, callee.0, args);
        }
    }
    ok
}

fn instr_accepted(p: &SsaProgram, acc: &mut Acceptance, is_ctx: &[bool], ins: &SsaInstr) -> bool {
    if let SsaInstr::CallDirect { callee, args, .. } = ins {
        return args_accepted(p, acc, is_ctx, callee.0, args);
    }
    true
}

fn args_accepted(p: &SsaProgram, acc: &mut Acceptance, is_ctx: &[bool], callee: u32, args: &[ValId]) -> bool {
    let mut ok = true;
    let mut j = 0;
    while j < args.len() {
        let a = args[j].0 as usize;
        if a < is_ctx.len() && is_ctx[a] && !acc.accepts(p, callee, j) {
            ok = false;
        }
        j += 1;
    }
    ok
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssa::{BlockId, CallConv, FuncId, SsaBlock, ValType};
    use alloc::vec;

    fn start(dst: u32, arg: u32, fail: u32) -> SsaInstr {
        SsaInstr::Prim { dsts: vec![ValId(dst)], op: PrimOp::BsStartMatch, args: vec![ValId(arg)], fail: Some(BlockId(fail)) }
    }

    /// Caller: starts a match on its argument and passes the context to function 1.
    fn caller() -> SsaFunction {
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock { id: BlockId(0), params: vec![ValId(0)], instrs: vec![start(1, 0, 1)], term: SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![ValId(1)] } },
                SsaBlock { id: BlockId(1), params: vec![], instrs: vec![], term: SsaTerm::Return(vec![ValId(0)]) },
            ],
            val_types: vec![ValType::Term; 2],
        }
    }

    /// Callee: `BsStartMatch(arg)`; its failure path conses `arg` (fine: a context never fails
    /// there); with `leak`, the success path also puts `arg` in a tuple (a real escape).
    fn callee(leak: bool) -> SsaFunction {
        let mut ok_instrs = vec![SsaInstr::Prim { dsts: vec![ValId(2)], op: PrimOp::BsGetTail, args: vec![ValId(1)], fail: None }];
        if leak {
            ok_instrs.push(SsaInstr::MakeTuple { dst: ValId(5), elems: vec![ValId(0)], stack_alloc: false });
        }
        SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock { id: BlockId(0), params: vec![ValId(0)], instrs: vec![start(1, 0, 2)], term: SsaTerm::Jump { target: BlockId(1), args: vec![] } },
                SsaBlock { id: BlockId(1), params: vec![], instrs: ok_instrs, term: SsaTerm::Return(vec![ValId(2)]) },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![SsaInstr::ConstNil { dst: ValId(3) }, SsaInstr::MakeCons { dst: ValId(4), head: ValId(0), tail: ValId(3) }],
                    term: SsaTerm::Return(vec![ValId(4)]),
                },
            ],
            val_types: vec![ValType::Term; 6],
        }
    }

    fn program(leak: bool) -> SsaProgram {
        SsaProgram { functions: vec![caller(), callee(leak)], ..SsaProgram::default() }
    }

    /// Callee whose block 1 starts a match on a join parameter `x`. With `may_be_term`, the else
    /// arm feeds `x` an ordinary term (`[]`), so the start on `x` can fail while the entry parameter
    /// is still a context, and the failure block puts that parameter in a tuple (an escape). Without
    /// it, both arms feed the parameter itself, `x` is a context on every run, and the failure block
    /// never runs.
    fn join_callee(may_be_term: bool) -> SsaFunction {
        let else_arg = if may_be_term { ValId(2) } else { ValId(0) };
        SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1)],
                    instrs: vec![SsaInstr::ConstNil { dst: ValId(2) }],
                    term: SsaTerm::Branch {
                        cond: ValId(1),
                        then_bb: BlockId(1),
                        then_args: vec![ValId(0)],
                        else_bb: BlockId(1),
                        else_args: vec![else_arg],
                    },
                },
                SsaBlock { id: BlockId(1), params: vec![ValId(3)], instrs: vec![start(4, 3, 3)], term: SsaTerm::Jump { target: BlockId(2), args: vec![] } },
                SsaBlock { id: BlockId(2), params: vec![], instrs: vec![], term: SsaTerm::Return(vec![ValId(2)]) },
                SsaBlock {
                    id: BlockId(3),
                    params: vec![],
                    instrs: vec![SsaInstr::MakeTuple { dst: ValId(5), elems: vec![ValId(0)], stack_alloc: false }],
                    term: SsaTerm::Return(vec![ValId(5)]),
                },
            ],
            val_types: vec![ValType::Term; 6],
        }
    }

    /// Caller passing a context at position 0 of `join_callee` and its own argument at position 1.
    fn join_caller() -> SsaFunction {
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1)],
                    instrs: vec![start(2, 0, 1)],
                    term: SsaTerm::TailCallDirect { callee: FuncId(1), args: vec![ValId(2), ValId(1)] },
                },
                SsaBlock { id: BlockId(1), params: vec![], instrs: vec![], term: SsaTerm::Return(vec![ValId(0)]) },
            ],
            val_types: vec![ValType::Term; 3],
        }
    }

    fn join_program(may_be_term: bool) -> SsaProgram {
        SsaProgram { functions: vec![join_caller(), join_callee(may_be_term)], ..SsaProgram::default() }
    }

    /// Callee looping over its context: `b1(x)` resumes `x` and jumps back with the start's
    /// result `y`; the failure block conses the parameter. `x` is a context on every run (fed the
    /// parameter and `y`, a start result), so the failure block never runs.
    fn resume_loop_callee() -> SsaFunction {
        SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 1,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock { id: BlockId(0), params: vec![ValId(0), ValId(1)], instrs: vec![], term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(0)] } },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(2)],
                    instrs: vec![start(3, 2, 3)],
                    term: SsaTerm::Branch { cond: ValId(1), then_bb: BlockId(1), then_args: vec![ValId(3)], else_bb: BlockId(2), else_args: vec![] },
                },
                SsaBlock { id: BlockId(2), params: vec![], instrs: vec![], term: SsaTerm::Return(vec![ValId(1)]) },
                SsaBlock {
                    id: BlockId(3),
                    params: vec![],
                    instrs: vec![SsaInstr::MakeTuple { dst: ValId(4), elems: vec![ValId(0)], stack_alloc: false }],
                    term: SsaTerm::Return(vec![ValId(4)]),
                },
            ],
            val_types: vec![ValType::Term; 5],
        }
    }

    #[test]
    fn failure_edge_of_a_start_on_a_resume_loop_join_is_skipped() {
        let p = SsaProgram { functions: vec![join_caller(), resume_loop_callee()], ..SsaProgram::default() };
        assert_eq!(first_bad_ctx_call(&p), None);
    }

    #[test]
    fn failure_edge_of_a_start_on_a_join_that_may_be_a_term_is_followed() {
        assert_eq!(first_bad_ctx_call(&join_program(true)), Some(0));
    }

    /// `string:length_b/3` after inline/tco: the join `x` may be a term, and its start's failure
    /// block uses `x` itself as a term. The start fails only when `x` is not a context, so that
    /// use never sees the parameter's context.
    #[test]
    fn join_that_may_be_a_term_used_only_on_its_own_failure_path_is_accepted() {
        let mut p = join_program(true);
        p.functions[1].blocks[3].instrs = vec![SsaInstr::MakeTuple { dst: ValId(5), elems: vec![ValId(3)], stack_alloc: false }];
        assert_eq!(first_bad_ctx_call(&p), None);
    }

    /// `unicode_util:cp/1` shape: the failure block passes the join `x` on to a block that uses it
    /// as a term (accepted: `x` is not a context there); passing the parameter itself is rejected.
    fn join_passed_on_from_its_failure_path(pass: u32) -> SsaProgram {
        let mut p = join_program(true);
        let f = &mut p.functions[1];
        f.blocks[3].instrs = vec![];
        f.blocks[3].term = SsaTerm::Jump { target: BlockId(4), args: vec![ValId(pass)] };
        f.blocks.push(SsaBlock {
            id: BlockId(4),
            params: vec![ValId(6)],
            instrs: vec![SsaInstr::MakeTuple { dst: ValId(5), elems: vec![ValId(6)], stack_alloc: false }],
            term: SsaTerm::Return(vec![ValId(5)]),
        });
        f.val_types = vec![ValType::Term; 7];
        p
    }

    #[test]
    fn join_passed_on_from_its_own_failure_path_is_accepted() {
        assert_eq!(first_bad_ctx_call(&join_passed_on_from_its_failure_path(3)), None);
        assert_eq!(first_bad_ctx_call(&join_passed_on_from_its_failure_path(0)), Some(0));
    }

    #[test]
    fn failure_edge_of_a_start_on_a_join_fed_only_the_context_is_skipped() {
        assert_eq!(first_bad_ctx_call(&join_program(false)), None);
    }

    #[test]
    fn context_parameter_used_on_the_failure_path_is_accepted() {
        assert_eq!(first_bad_ctx_call(&program(false)), None);
    }

    #[test]
    fn context_parameter_used_as_a_term_is_rejected() {
        assert_eq!(first_bad_ctx_call(&program(true)), Some(0));
        let e = crate::opt::wf::check_program_globals(&program(true)).unwrap_err();
        assert!(e.message.starts_with("binary match context passed to a parameter"), "{}", e.message);
    }
}
