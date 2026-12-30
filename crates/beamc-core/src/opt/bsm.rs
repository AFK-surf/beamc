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
use crate::ssa::{PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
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

pub(crate) fn start_destination(instr: &SsaInstr) -> Option<ValId> {
    match instr {
        SsaInstr::Prim {
            op: PrimOp::BsStartMatch,
            dsts,
            ..
        } => {
            if dsts.len() == 1 {
                Some(dsts[0])
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn is_term_parameter(value_types: &[ValType], param: ValId) -> bool {
    let slot = param.0 as usize;
    slot < value_types.len() && value_types[slot] == ValType::Term
}

fn mark_start_destination(instr: &SsaInstr, is_ctx: &mut [bool]) {
    if let Some(dst) = start_destination(instr) {
        is_ctx[dst.0 as usize] = true;
    }
}

fn mark_term_parameter(value_types: &[ValType], param: ValId, is_ctx: &mut [bool]) {
    if is_term_parameter(value_types, param) {
        is_ctx[param.0 as usize] = true;
    }
}

fn seed_block_contexts(f: &SsaFunction, block: usize, is_ctx: &mut [bool]) {
    let blk = &f.blocks[block];
    let mut k = 0;
    while k < blk.instrs.len() {
        mark_start_destination(&blk.instrs[k], is_ctx);
        k += 1;
    }
    if block > 0 {
        let mut p = 0;
        while p < blk.params.len() {
            mark_term_parameter(&f.val_types, blk.params[p], is_ctx);
            p += 1;
        }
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
        seed_block_contexts(f, b, &mut is_ctx);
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
/// The operand of a `BsStartMatch` that `is_ctx` proves to be a match context, else `None`.
fn known_start(instr: &SsaInstr, is_ctx: &[bool]) -> Option<(ValId, ValId)> {
    match instr {
        SsaInstr::Prim { op: PrimOp::BsStartMatch, dsts, args, .. } => {
            if dsts.len() == 1 && args.len() == 1 && (args[0].0 as usize) < is_ctx.len() && is_ctx[args[0].0 as usize] {
                Some((dsts[0], args[0]))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Drop the `BsStartMatch`es of block `b` whose operand is a match context, recording
/// `dst -> operand` in `subst`. Returns how many were dropped.
fn resume_block_starts(f: &mut SsaFunction, b: usize, is_ctx: &[bool], subst: &mut [ValId]) -> u32 {
    #[allow(clippy::mem_replace_with_default)]
    let old = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
    let mut keep: Vec<SsaInstr> = Vec::with_capacity(old.len());
    let mut n = 0u32;
    let mut k = 0;
    while k < old.len() {
        match known_start(&old[k], is_ctx) {
            Some((dst, ctx)) => {
                subst[dst.0 as usize] = ctx;
                n += 1;
            }
            None => keep.push(old[k].clone()),
        }
        k += 1;
    }
    f.blocks[b].instrs = keep;
    n
}

/// `BsStartMatch(c)` on a value `c` that is a match context on every execution
/// (`ctx_values`) resumes `c` as it is and never takes its failure edge (spec
/// `Prim.eval .bsStartMatch`: a context operand returns itself). Such a start is removed and
/// its result replaced by `c`, so its failure path becomes unreachable.
///
/// This arises after inlining: a callee that takes a binary or a match context starts with
/// `BsStartMatch(Arg)`, and its failure path (`Arg` is not a bitstring) uses `Arg` as an
/// ordinary term; inlined at a call site that passes a context, that path stays structurally
/// reachable and would let the context flow into a non-match use (`wf`'s no-escape check),
/// although it can never run. Returns the number of starts removed.
pub fn resume_known_starts(f: &mut SsaFunction) -> u32 {
    let is_ctx = ctx_values(f);
    let mut subst = rewrite::identity_subst(f.val_types.len());
    let mut n = 0u32;
    let mut b = 0;
    while b < f.blocks.len() {
        n += resume_block_starts(f, b, &is_ctx, &mut subst);
        b += 1;
    }
    if n > 0 {
        rewrite::apply_subst(f, &mut subst);
        // The removed starts' failure edges are gone: drop the blocks only they reached, so
        // the function stays verified (`verify_code`: every block is dominated by the entry).
        rewrite::remove_unreachable(f);
    }
    n
}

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

fn header_start(instrs: &[SsaInstr]) -> Option<usize> {
    let mut k = 0;
    let mut found = usize::MAX;
    let mut prefix_ok = true;
    while k < instrs.len() && found == usize::MAX {
        if is_start(&instrs[k]) {
            found = k;
        } else {
            prefix_ok &= can_precede_start(&instrs[k]);
        }
        k += 1;
    }
    if found != usize::MAX && prefix_ok {
        Some(found)
    } else {
        None
    }
}

fn can_precede_start(instr: &SsaInstr) -> bool {
    matches!(instr, SsaInstr::RedsCheck { .. } | SsaInstr::Line { .. })
}

fn last_parameter(params: &[ValId], value: ValId) -> usize {
    let mut index = 0;
    let mut found = usize::MAX;
    while index < params.len() {
        found = if params[index] == value { index } else { found };
        index += 1;
    }
    found
}

fn single_value(value: ValId) -> Vec<ValId> {
    let mut values = Vec::with_capacity(1);
    values.resize(1, value);
    values
}

fn contains_val(vals: &[ValId], target: ValId) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < vals.len() {
        if vals[i] == target {
            found = true;
        }
        i += 1;
    }
    found
}

fn instr_uses_val(instr: &SsaInstr, target: ValId) -> bool {
    let mut us: Vec<ValId> = Vec::new();
    ir::instr_uses(instr, &mut us);
    contains_val(&us, target)
}

fn term_uses_val(term: &SsaTerm, target: ValId) -> bool {
    let mut us: Vec<ValId> = Vec::new();
    ir::term_uses(term, &mut us);
    contains_val(&us, target)
}

fn block_has_other_use(blk: &SsaBlock, is_header: bool, si: usize, c: ValId) -> bool {
    let mut found = term_uses_val(&blk.term, c);
    let mut k = 0;
    while k < blk.instrs.len() {
        let used = instr_uses_val(&blk.instrs[k], c);
        if used && !(is_header && k == si) {
            found = true;
        }
        k += 1;
    }
    found
}

/// Is `f.blocks[h].instrs[si]` the only use of `c` in the entire function?
///
/// Hoisting `BsStartMatch(c)` onto incoming edges replaces `c`'s incoming value (the
/// original binary) with the mutable match context. If any other instruction or
/// terminator still reads `c`, that read would observe the mutated match context
/// instead of the original binary.
fn sole_use_at_start(f: &SsaFunction, h: usize, si: usize, c: ValId) -> bool {
    let mut ok = true;
    let mut b = 0;
    while b < f.blocks.len() {
        let other = block_has_other_use(&f.blocks[b], b == h, si, c);
        if other {
            ok = false;
        }
        b += 1;
    }
    ok
}

#[allow(clippy::mem_replace_with_default)]
fn hoist_one(f: &mut SsaFunction, fx: &mut Facts, fi: usize, h: usize) -> bool {
    let blk = &f.blocks[h];
    let si = match header_start(&blk.instrs) {
        Some(index) => index,
        None => return false,
    };
    let (m, c, fail) = match &blk.instrs[si] {
        SsaInstr::Prim {
            dsts,
            args,
            fail: Some(fb),
            ..
        } => (dsts[0], args[0], *fb),
        _ => return false,
    };
    let pidx = last_parameter(&blk.params, c);
    if pidx == usize::MAX || fail.0 as usize == h {
        return false;
    }
    if !sole_use_at_start(f, h, si, c) {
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
    // Every edge: a context already, or a `Jump` from another block; at least one edge must
    // already carry a context (otherwise hoisting only duplicates `BsStartMatch` on a join).
    let mut e = 0;
    let mut feasible = true;
    let mut has_ctx_edge = false;
    while e < es.len() {
        let (pred, arm) = es[e];
        match rewrite::edge_arg(f, pred, arm, pidx) {
            Some(a) => {
                if is_ctx[a.0 as usize] {
                    has_ctx_edge = true;
                } else {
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
    if !feasible || !has_ctx_edge {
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
                dsts: single_value(nm),
                op: PrimOp::BsStartMatch,
                args: single_value(a),
                fail: Some(fail),
            });
            if let Some(args) = ir::arm_args_mut(&mut f.blocks[pred as usize].term, arm) {
                args[pidx] = nm;
            }
        }
        e += 1;
    }
    if fi < fx.vals.len() && (c.0 as usize) < fx.vals[fi].len() {
        fx.vals[fi][c.0 as usize] = ValFact::Any;
    }
    // The header start is now the identity.
    let old = core::mem::replace(&mut f.blocks[h].instrs, Vec::new());
    let mut ni: Vec<SsaInstr> = Vec::with_capacity(old.len());
    let mut k = 0;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssa::{BlockId, CallConv, FuncId, InlineBif, SsaBlock, SsaProgram};
    use alloc::vec;

    fn make_prog(f: SsaFunction) -> SsaProgram {
        SsaProgram {
            functions: vec![f],
            ..SsaProgram::default()
        }
    }

    /// The shape inlining leaves behind (OTP `xmerl_sax_parser_latin1:parse_doctype_decl/2`
    /// after inlining `parse_pe_reference/2`): a context `v2` reaches an inlined
    /// `BsStartMatch(v2)` whose failure path conses `v2` into a list. `wf` rejects the escape;
    /// the start is an identity on a context, so removing it makes that path unreachable.
    #[test]
    fn resume_known_starts_removes_starts_on_contexts() {
        let start = |dst: u32, arg: u32, fail: u32| SsaInstr::Prim {
            dsts: vec![ValId(dst)],
            op: PrimOp::BsStartMatch,
            args: vec![ValId(arg)],
            fail: Some(BlockId(fail)),
        };
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![start(1, 0, 3)],
                    term: SsaTerm::Jump { target: BlockId(1), args: vec![ValId(1)] },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(2)],
                    instrs: vec![
                        start(3, 2, 2),
                        SsaInstr::Prim {
                            dsts: vec![ValId(4)],
                            op: PrimOp::BsGetTail,
                            args: vec![ValId(3)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Return(vec![ValId(4)]),
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![
                        SsaInstr::ConstNil { dst: ValId(5) },
                        SsaInstr::MakeCons { dst: ValId(6), head: ValId(2), tail: ValId(5) },
                    ],
                    term: SsaTerm::Return(vec![ValId(6)]),
                },
                SsaBlock {
                    id: BlockId(3),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Return(vec![ValId(0)]),
                },
            ],
            val_types: vec![ValType::Term; 7],
        };
        let mut p = make_prog(f);
        let before = crate::opt::wf::check_program(&p).unwrap_err();
        assert!(before.message.starts_with("binary match context escapes"), "{}", before.message);
        assert_eq!(resume_known_starts(&mut p.functions[0]), 1);
        crate::opt::wf::check_program(&p).unwrap();
        let b1 = &p.functions[0].blocks[1];
        assert_eq!(b1.instrs.len(), 1);
        assert!(matches!(&b1.instrs[0], SsaInstr::Prim { op: PrimOp::BsGetTail, args, .. } if args[0] == ValId(2)));
        // The entry start (on a parameter, not a context) stays.
        assert_eq!(p.functions[0].blocks[0].instrs.len(), 1);
        assert_eq!(resume_known_starts(&mut p.functions[0]), 0);
    }

    #[test]
    fn hoist_starts_refuses_when_param_has_other_use() {
        // Loop header bb1(v1) starts a match on v1, loops back with context v2,
        // AND returns/uses original binary v1 in bb2 (regression for bs_repro5).
        let mut f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(0)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(1)],
                    instrs: vec![
                        SsaInstr::RedsCheck { cost: 1 },
                        SsaInstr::Prim {
                            dsts: vec![ValId(2)],
                            op: PrimOp::BsStartMatch,
                            args: vec![ValId(1)],
                            fail: Some(BlockId(3)),
                        },
                        SsaInstr::Prim {
                            dsts: vec![ValId(3)],
                            op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 8 },
                            args: vec![ValId(2)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Branch {
                        cond: ValId(3),
                        then_bb: BlockId(1),
                        then_args: vec![ValId(2)],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![SsaInstr::Prim {
                        dsts: vec![ValId(4)],
                        op: PrimOp::Bif {
                            bif: InlineBif::ByteSize,
                            mod_atom: 0,
                            fun_atom: 0,
                        },
                        args: vec![ValId(1)],
                        fail: None,
                    }],
                    term: SsaTerm::Return(vec![ValId(4)]),
                },
                SsaBlock {
                    id: BlockId(3),
                    params: vec![],
                    instrs: vec![SsaInstr::ConstNil { dst: ValId(5) }],
                    term: SsaTerm::Return(vec![ValId(5)]),
                },
            ],
            val_types: vec![
                ValType::Term,
                ValType::Term,
                ValType::Term,
                ValType::Bool,
                ValType::Term,
                ValType::Term,
            ],
        };
        let p = make_prog(f.clone());
        let mut fx = Facts::all_any(&p);
        assert_eq!(hoist_starts(&mut f, &mut fx, 0), 0);
        // Header start must remain intact in bb1.
        assert!(matches!(
            f.blocks[1].instrs[1],
            SsaInstr::Prim {
                op: PrimOp::BsStartMatch,
                ..
            }
        ));
    }

    #[test]
    fn hoist_starts_refuses_join_without_context_edge() {
        // Non-loop join bb3(v2) receiving two plain binaries (no context edge).
        let mut f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term, ValType::Bool],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1)],
                    instrs: vec![],
                    term: SsaTerm::Branch {
                        cond: ValId(1),
                        then_bb: BlockId(1),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Jump {
                        target: BlockId(3),
                        args: vec![ValId(0)],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Jump {
                        target: BlockId(3),
                        args: vec![ValId(0)],
                    },
                },
                SsaBlock {
                    id: BlockId(3),
                    params: vec![ValId(2)],
                    instrs: vec![
                        SsaInstr::Prim {
                            dsts: vec![ValId(3)],
                            op: PrimOp::BsStartMatch,
                            args: vec![ValId(2)],
                            fail: Some(BlockId(4)),
                        },
                        SsaInstr::Prim {
                            dsts: vec![ValId(4)],
                            op: PrimOp::BsGetTail,
                            args: vec![ValId(3)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Return(vec![ValId(4)]),
                },
                SsaBlock {
                    id: BlockId(4),
                    params: vec![],
                    instrs: vec![SsaInstr::ConstNil { dst: ValId(5) }],
                    term: SsaTerm::Return(vec![ValId(5)]),
                },
            ],
            val_types: vec![
                ValType::Term,
                ValType::Bool,
                ValType::Term,
                ValType::Term,
                ValType::Term,
                ValType::Term,
            ],
        };
        let p = make_prog(f.clone());
        let mut fx = Facts::all_any(&p);
        assert_eq!(hoist_starts(&mut f, &mut fx, 0), 0);
    }

    #[test]
    fn hoist_starts_hoists_true_loop_and_clears_param_fact() {
        // True binary-match loop: v1's sole use is BsStartMatch(v1), back-edge passes v2.
        let mut f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![ValType::Term],
            ret_types: vec![ValType::Term],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0)],
                    instrs: vec![],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(0)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(1)],
                    instrs: vec![
                        SsaInstr::RedsCheck { cost: 1 },
                        SsaInstr::Prim {
                            dsts: vec![ValId(2)],
                            op: PrimOp::BsStartMatch,
                            args: vec![ValId(1)],
                            fail: Some(BlockId(3)),
                        },
                        SsaInstr::Prim {
                            dsts: vec![ValId(3)],
                            op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 8 },
                            args: vec![ValId(2)],
                            fail: None,
                        },
                    ],
                    term: SsaTerm::Branch {
                        cond: ValId(3),
                        then_bb: BlockId(1),
                        then_args: vec![ValId(2)],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![SsaInstr::Prim {
                        dsts: vec![ValId(4)],
                        op: PrimOp::BsGetTail,
                        args: vec![ValId(2)],
                        fail: None,
                    }],
                    term: SsaTerm::Return(vec![ValId(4)]),
                },
                SsaBlock {
                    id: BlockId(3),
                    params: vec![],
                    instrs: vec![SsaInstr::ConstNil { dst: ValId(5) }],
                    term: SsaTerm::Return(vec![ValId(5)]),
                },
            ],
            val_types: vec![
                ValType::Term,
                ValType::Term,
                ValType::Term,
                ValType::Bool,
                ValType::Term,
                ValType::Term,
            ],
        };
        let p = make_prog(f.clone());
        let mut fx = Facts::all_any(&p);
        fx.vals[0][1] = ValFact::Float; // synthetic stale fact on v1
        assert_eq!(hoist_starts(&mut f, &mut fx, 0), 1);
        assert_eq!(fx.vals[0][1], ValFact::Any);
        assert!(matches!(
            f.blocks[0].instrs.last(),
            Some(SsaInstr::Prim {
                op: PrimOp::BsStartMatch,
                ..
            })
        ));
    }
}
