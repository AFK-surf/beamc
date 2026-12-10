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
//! * used in a block reachable only through the failure edge of a `BsStartMatch` on such a value
//!   (a context never takes that edge: spec `Prim.eval .bsStartMatch`).
//!
//! The set of values and the blocks reachable without those failure edges are computed together
//! (edges are only followed from reachable blocks), alternating to agreement (bounded; when it does
//! not settle, the closure over all edges is used, which only rejects more). Acceptance is the
//! greatest fixed point over the parameters that some call site passes a context to, and the ones
//! their checks consult. Every context-passing call site must target an accepting parameter.

use super::ir;
use super::util::BitSet;
use crate::ssa::{PrimOp, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId};
use alloc::vec::Vec;

/// Rounds of the value-set / reachability alternation before falling back to all edges.
const FLOW_ROUNDS: usize = 16;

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

/// Add the target block parameters fed from `s` by the edges of block `b`; `true` if one was added.
fn feed_params(f: &SsaFunction, b: usize, s: &mut BitSet) -> bool {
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
                    if in_set(s, args[j]) && s.insert(ps[j].0 as usize) {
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

/// Values parameter `k` can flow into, following edges only from blocks in `from`.
fn flow_set(f: &SsaFunction, k: usize, from: &BitSet) -> BitSet {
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
            if from.contains(b) && feed_params(f, b, &mut s) {
                changed = true;
            }
            b += 1;
        }
    }
    s
}

/// The failure edge of a `BsStartMatch` on a value of `s` (not followed: a context never takes it).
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

/// Blocks reachable from the entry without the failure edges of starts on values of `s`.
fn reach_without_fail(f: &SsaFunction, s: &BitSet) -> BitSet {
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
                if !skipped_exit(&blk.instrs[i], s) {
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

fn same_bits(a: &BitSet, b: &BitSet, n: usize) -> bool {
    let mut same = true;
    let mut i = 0;
    while i < n && same {
        same = a.contains(i) == b.contains(i);
        i += 1;
    }
    same
}

/// `(values, live blocks)` for parameter `k` of `f` (module docs).
fn flow_and_live(f: &SsaFunction, k: usize) -> (BitSet, BitSet) {
    let n = f.blocks.len();
    let mut all = BitSet::new(n);
    let mut b = 0;
    while b < n {
        all.insert(b);
        b += 1;
    }
    let mut s = flow_set(f, k, &all);
    let mut round = 0;
    let mut settled = false;
    let mut live = reach_without_fail(f, &s);
    while round < FLOW_ROUNDS && !settled {
        let next = flow_set(f, k, &live);
        if same_bits(&next, &s, f.val_types.len()) {
            settled = true;
        } else {
            s = next;
            live = reach_without_fail(f, &s);
        }
        round += 1;
    }
    if settled {
        (s, live)
    } else {
        let s = flow_set(f, k, &all);
        let live = reach_without_fail(f, &s);
        (s, live)
    }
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
    let (s, live) = flow_and_live(f, k);
    let mut uses: Vec<ValId> = Vec::new();
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() && ok {
        if live.contains(b) {
            let blk = &f.blocks[b];
            let mut i = 0;
            while i < blk.instrs.len() && ok {
                ok = instr_ok(p, acc, &s, &blk.instrs[i], &mut uses);
                i += 1;
            }
            if ok {
                ok = term_ok(p, acc, &s, &blk.term, &mut uses);
            }
        }
        b += 1;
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
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            if let SsaInstr::CallDirect { callee, args, .. } = &blk.instrs[i] {
                queue_args(p, acc, &is_ctx, callee.0, args);
            }
            i += 1;
        }
        if let SsaTerm::TailCallDirect { callee, args } = &blk.term {
            queue_args(p, acc, &is_ctx, callee.0, args);
        }
        b += 1;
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
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() && ok {
            if let SsaInstr::CallDirect { callee, args, .. } = &blk.instrs[i] {
                ok = args_accepted(p, acc, &is_ctx, callee.0, args);
            }
            i += 1;
        }
        if ok {
            if let SsaTerm::TailCallDirect { callee, args } = &blk.term {
                ok = args_accepted(p, acc, &is_ctx, callee.0, args);
            }
        }
        b += 1;
    }
    ok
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
