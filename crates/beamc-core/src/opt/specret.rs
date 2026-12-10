//! Speculative unboxed returns for self-recursive pure functions (e.g. `fib/1`).
//!
//! Dual ABI (`dualabi`) unboxes integer params, but a return value can only become `I64`
//! when its range is proven, which never holds for `fib(N - 1) + fib(N - 2)`. Such a
//! worker `W(p) -> Term` keeps boxing / tag-checking every intermediate result. This pass
//! clones `W` into a *speculative* worker `S(p) -> (I64 value, I64 ok)`:
//!  * every self call `d = W(a)` becomes `(r, ok) = S(a)`; `ok == 0` returns `(0, 0)` at
//!    once, otherwise `d = BoxI64(r)` (dead after the rewrites below);
//!  * `Term` `Add/Sub/Mul` (`overflow: None`) whose operands have unboxed shadows (results
//!    of self calls, `BoxI64`, integer constants) become checked `I64` ops whose overflow
//!    returns `(0, 0)`;
//!  * `Return(v)` returns `(shadow(v), 1)`, or `(UnboxI64(v), 1)` with an unbox failure
//!    returning `(0, 0)`.
//!
//! `W` itself becomes `(r, ok) = S(p); ok ? BoxI64(r) : <original body of W>`.
//!
//! Correctness: `S` only contains replayable instructions (as `spec`: pure, deterministic,
//! no calls other than to itself, no messages), so when it gives up (`ok == 0`, a 64-bit
//! overflow or a non-fixnum value) `W` re-runs the original computation from its unchanged
//! arguments and returns exactly the original result (bignums included); exceptions raised
//! inside `S` are the ones the original body raises first on the same path. Every `ok == 1`
//! result is the exact integer value of the original `Term` result. Only reductions of the
//! abandoned attempt are double-counted. `S` keeps `W`'s entry `RedsCheck` (one reduction per
//! recursive call), so soft real-time is unchanged.

use super::cfg;
use super::facts::{self, Facts};
use super::ir;
use super::rewrite;
use super::util::BitSet;
use crate::ssa::{
    BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId,
    ValType,
};
use crate::witness::ValFact;
use alloc::vec::Vec;

const NONE: u32 = u32::MAX;

fn self_call(i: &SsaInstr, me: FuncId) -> bool {
    match i {
        SsaInstr::CallDirect {
            dsts,
            callee,
            exc: None,
            ..
        } => *callee == me && dsts.len() == 1,
        _ => false,
    }
}

fn replayable(i: &SsaInstr) -> bool {
    match i {
        SsaInstr::CallDirect { .. }
        | SsaInstr::CallBif { .. }
        | SsaInstr::CallApply { .. }
        | SsaInstr::CallFun { .. }
        | SsaInstr::MakeFun { .. }
        | SsaInstr::Send { .. }
        | SsaInstr::RecvPeek { .. }
        | SsaInstr::RecvWait { .. }
        | SsaInstr::RecvRemove => false,
        SsaInstr::Prim { op, fail, .. } => fail.is_none() && ir::is_pure_prim(op),
        _ => true,
    }
}

fn is_term_arith(f: &SsaFunction, i: &SsaInstr) -> bool {
    match i {
        SsaInstr::Add {
            dst,
            overflow: None,
            ..
        }
        | SsaInstr::Sub {
            dst,
            overflow: None,
            ..
        }
        | SsaInstr::Mul {
            dst,
            overflow: None,
            ..
        } => f.val_types[dst.0 as usize] == ValType::Term,
        _ => false,
    }
}

fn candidate_term(term: &SsaTerm) -> bool {
    match term {
        SsaTerm::Return(values) => values.len() == 1,
        SsaTerm::Jump { .. }
        | SsaTerm::Branch { .. }
        | SsaTerm::Switch { .. }
        | SsaTerm::Raise { .. }
        | SsaTerm::Unreachable => true,
        _ => false,
    }
}

fn scan_candidate_block(
    f: &SsaFunction, block: &SsaBlock, mut valid: bool, mut calls: u32, mut arith: u32,
) -> (bool, u32, u32) {
    let mut i = 0;
    while i < block.instrs.len() {
        let instr = &block.instrs[i];
        if self_call(instr, f.id) {
            calls += 1;
        } else {
            valid &= replayable(instr);
        }
        if is_term_arith(f, instr) {
            arith += 1;
        }
        i += 1;
    }
    (valid & candidate_term(&block.term), calls, arith)
}

/// Is `W` a candidate: one `Term` result, recursive, replayable body, no tail calls, and
/// some `Term` arithmetic to unbox.
pub fn candidate(p: &SsaProgram, wi: usize) -> bool {
    let f = &p.functions[wi];
    if f.ret_types.len() != 1
        || f.ret_types[0] != ValType::Term
        || f.blocks.is_empty()
        || super::callgraph::is_nif_stub(f)
    {
        return false;
    }
    let mut ok = true;
    let mut calls = 0u32;
    let mut arith = 0u32;
    let mut b = 0;
    while b < f.blocks.len() {
        (ok, calls, arith) = scan_candidate_block(f, &f.blocks[b], ok, calls, arith);
        b += 1;
    }
    ok && calls > 0 && arith > 0
}

fn shadow_of(sh: &[ValId], v: ValId) -> ValId {
    let i = v.0 as usize;
    if i < sh.len() {
        sh[i]
    } else {
        ValId(NONE)
    }
}

fn set_shadow(sh: &mut Vec<ValId>, v: ValId, s: ValId) {
    let i = v.0 as usize;
    if i >= sh.len() {
        sh.resize(i + 1, ValId(NONE));
    }
    sh[i] = s;
}

fn int_or_any(f: ValFact) -> ValFact {
    if facts::int_range(f).is_some() {
        f
    } else {
        ValFact::Any
    }
}

fn singleton<T>(value: T) -> Vec<T> {
    let mut values = Vec::with_capacity(1);
    values.push(value);
    values
}

#[allow(clippy::vec_init_then_push)]
fn pair<T>(first: T, second: T) -> Vec<T> {
    let mut values = Vec::with_capacity(2);
    values.push(first);
    values.push(second);
    values
}

/// Rewrite one block of `S` (and the continuation blocks its self calls split off).
#[allow(clippy::too_many_arguments, clippy::mem_replace_with_default)]
fn rewrite_chain(
    p: &mut SsaProgram,
    fx: &mut Facts,
    si: usize,
    w: FuncId,
    start: usize,
    sent: BlockId,
    zero: ValId,
    one: ValId,
    sh: &mut Vec<ValId>,
) {
    let me = p.functions[si].id;
    let mut cur = start;
    let mut go = true;
    while go {
        let old = core::mem::replace(&mut p.functions[si].blocks[cur].instrs, Vec::new());
        let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 4);
        let mut k = 0;
        let mut split: Option<(ValId, ValId, ValId)> = None;
        while k < old.len() && split.is_none() {
            let ins = old[k].clone();
            k += 1;
            match &ins {
                SsaInstr::BoxI64 { dst, src } => {
                    set_shadow(sh, *dst, *src);
                    out.push(ins.clone());
                }
                SsaInstr::ConstSmall { dst, val }
                    if p.functions[si].val_types[dst.0 as usize] == ValType::Term =>
                {
                    let c = rewrite::new_val(
                        &mut p.functions[si],
                        fx,
                        si,
                        ValType::I64,
                        ValFact::SmallInt { lo: *val, hi: *val },
                    );
                    out.push(ins.clone());
                    out.push(SsaInstr::ConstSmall { dst: c, val: *val });
                    set_shadow(sh, *dst, c);
                }
                SsaInstr::CallDirect {
                    dsts,
                    callee,
                    args,
                    exc: None,
                } if *callee == w && dsts.len() == 1 => {
                    let f = &mut p.functions[si];
                    let r = rewrite::new_val(f, fx, si, ValType::I64, ValFact::Any);
                    let okv = rewrite::new_val(
                        &mut p.functions[si],
                        fx,
                        si,
                        ValType::I64,
                        ValFact::SmallInt { lo: 0, hi: 1 },
                    );
                    out.push(SsaInstr::CallDirect {
                        dsts: pair(r, okv),
                        callee: me,
                        args: args.clone(),
                        exc: None,
                    });
                    split = Some((dsts[0], r, okv));
                }
                _ => {
                    let mut done = false;
                    if is_term_arith(&p.functions[si], &ins) {
                        let (op, dst, l, r) = match &ins {
                            SsaInstr::Add { dst, lhs, rhs, .. } => (0u8, *dst, *lhs, *rhs),
                            SsaInstr::Sub { dst, lhs, rhs, .. } => (1u8, *dst, *lhs, *rhs),
                            SsaInstr::Mul { dst, lhs, rhs, .. } => (2u8, *dst, *lhs, *rhs),
                            _ => (3u8, ValId(NONE), ValId(NONE), ValId(NONE)),
                        };
                        let (sl, sr) = (shadow_of(sh, l), shadow_of(sh, r));
                        if op < 3 && sl.0 != NONE && sr.0 != NONE {
                            let fact = int_or_any(fx.val(si, dst));
                            let s =
                                rewrite::new_val(&mut p.functions[si], fx, si, ValType::I64, fact);
                            let ovf = Some(sent);
                            out.push(if op == 0 {
                                SsaInstr::Add { dst: s, lhs: sl, rhs: sr, overflow: ovf }
                            } else if op == 1 {
                                SsaInstr::Sub { dst: s, lhs: sl, rhs: sr, overflow: ovf }
                            } else {
                                SsaInstr::Mul { dst: s, lhs: sl, rhs: sr, overflow: ovf }
                            });
                            out.push(SsaInstr::BoxI64 { dst, src: s });
                            set_shadow(sh, dst, s);
                            done = true;
                        }
                    }
                    if !done {
                        out.push(ins.clone());
                    }
                }
            }
        }
        match split {
            Some((d, r, okv)) => {
                let f = &mut p.functions[si];
                let c = rewrite::new_val(f, fx, si, ValType::Bool, ValFact::Boolean);
                out.push(SsaInstr::CmpEq {
                    dst: c,
                    lhs: okv,
                    rhs: zero,
                });
                let f = &mut p.functions[si];
                let cont = f.blocks.len() as u32;
                let mut rest: Vec<SsaInstr> = Vec::with_capacity(old.len() - k + 1);
                rest.push(SsaInstr::BoxI64 { dst: d, src: r });
                while k < old.len() {
                    rest.push(old[k].clone());
                    k += 1;
                }
                let old_term = core::mem::replace(
                    &mut f.blocks[cur].term,
                    SsaTerm::Branch {
                        cond: c,
                        then_bb: sent,
                        then_args: Vec::new(),
                        else_bb: BlockId(cont),
                        else_args: Vec::new(),
                    },
                );
                f.blocks[cur].instrs = out;
                f.blocks.push(SsaBlock {
                    id: BlockId(cont),
                    params: Vec::new(),
                    instrs: rest,
                    term: old_term,
                });
                cur = cont as usize;
            }
            None => {
                let t = p.functions[si].blocks[cur].term.clone();
                if let SsaTerm::Return(vs) = t {
                    let v = vs[0];
                    let s = shadow_of(sh, v);
                    let rv = if s.0 != NONE {
                        s
                    } else {
                        let fact = facts::meet(fx.val(si, v), facts::FIX_RANGE);
                        let u = rewrite::new_val(
                            &mut p.functions[si],
                            fx,
                            si,
                            ValType::I64,
                            int_or_any(fact),
                        );
                        out.push(SsaInstr::UnboxI64 {
                            dst: u,
                            src: v,
                            fail: sent,
                        });
                        u
                    };
                    p.functions[si].blocks[cur].term = SsaTerm::Return(pair(rv, one));
                }
                p.functions[si].blocks[cur].instrs = out;
                go = false;
            }
        }
    }
}

/// Apply the transformation to worker `wi`. Returns the id of the speculative worker.
#[allow(clippy::mem_replace_with_default, clippy::vec_init_then_push)]
pub fn spec_return(
    p: &mut SsaProgram,
    fx: &mut Facts,
    wi: usize,
    st: &mut super::OptStats,
) -> Option<usize> {
    if !candidate(p, wi) {
        return None;
    }
    let w = p.functions[wi].clone();
    let si = p.functions.len();
    // ---- S: clone of W with (I64 value, I64 ok) results ----
    let mut s = w.clone();
    s.id = FuncId(si as u32);
    s.conv = CallConv::UnboxedWorker;
    s.ret_types = pair(ValType::I64, ValType::I64);
    p.functions.push(s);
    fx.vals.push(fx.vals[wi].clone());
    fx.rets.push(pair(ValFact::Any, ValFact::SmallInt { lo: 0, hi: 1 }));
    fx.exec.push(BitSet::new(0));
    let order = cfg::build(&p.functions[si]).rpo;
    let zero = rewrite::new_val(
        &mut p.functions[si],
        fx,
        si,
        ValType::I64,
        ValFact::SmallInt { lo: 0, hi: 0 },
    );
    let one = rewrite::new_val(
        &mut p.functions[si],
        fx,
        si,
        ValType::I64,
        ValFact::SmallInt { lo: 1, hi: 1 },
    );
    {
        let f = &mut p.functions[si];
        let old = core::mem::replace(&mut f.blocks[0].instrs, Vec::new());
        let mut ni: Vec<SsaInstr> = Vec::with_capacity(old.len() + 2);
        let mut k = 0;
        // Keep the entry `RedsCheck`s first.
        while k < old.len() {
            if let SsaInstr::RedsCheck { .. } = old[k] {
                ni.push(old[k].clone());
            }
            k += 1;
        }
        ni.push(SsaInstr::ConstSmall { dst: zero, val: 0 });
        ni.push(SsaInstr::ConstSmall { dst: one, val: 1 });
        k = 0;
        while k < old.len() {
            let is_reds = match old[k] {
                SsaInstr::RedsCheck { .. } => true,
                _ => false,
            };
            if !is_reds {
                ni.push(old[k].clone());
            }
            k += 1;
        }
        f.blocks[0].instrs = ni;
    }
    let sent = {
        let f = &mut p.functions[si];
        let id = BlockId(f.blocks.len() as u32);
        f.blocks.push(SsaBlock {
            id,
            params: Vec::new(),
            instrs: Vec::new(),
            term: SsaTerm::Return(pair(zero, zero)),
        });
        id
    };
    let mut sh: Vec<ValId> = Vec::new();
    let mut q = 0;
    while q < order.len() {
        rewrite_chain(p, fx, si, w.id, order[q] as usize, sent, zero, one, &mut sh);
        q += 1;
    }
    rewrite::cleanup_then_schedule(&mut p.functions[si], st);
    fx.reset_exec_one(p, si);
    // ---- W: (r, ok) = S(params); ok ? BoxI64(r) : original body ----
    let params = w.blocks[0].params.clone();
    let mut qs: Vec<ValId> = Vec::with_capacity(params.len());
    let mut k = 0;
    while k < params.len() {
        let t = w.val_types[params[k].0 as usize];
        let fact = fx.val(wi, params[k]);
        qs.push(rewrite::new_val(&mut p.functions[wi], fx, wi, t, fact));
        k += 1;
    }
    let f = &mut p.functions[wi];
    let r = rewrite::new_val(f, fx, wi, ValType::I64, ValFact::Any);
    let f = &mut p.functions[wi];
    let okv = rewrite::new_val(f, fx, wi, ValType::I64, ValFact::SmallInt { lo: 0, hi: 1 });
    let f = &mut p.functions[wi];
    let z = rewrite::new_val(f, fx, wi, ValType::I64, ValFact::SmallInt { lo: 0, hi: 0 });
    let f = &mut p.functions[wi];
    let c = rewrite::new_val(f, fx, wi, ValType::Bool, ValFact::Boolean);
    let ret_fact = if fx.rets[wi].is_empty() {
        ValFact::Any
    } else {
        fx.rets[wi][0]
    };
    let f = &mut p.functions[wi];
    let t = rewrite::new_val(f, fx, wi, ValType::Term, ret_fact);
    let f = &mut p.functions[wi];
    let mut instrs = Vec::with_capacity(3);
    instrs.push(SsaInstr::CallDirect {
        dsts: pair(r, okv),
        callee: FuncId(si as u32),
        args: qs.clone(),
        exc: None,
    });
    instrs.push(SsaInstr::ConstSmall { dst: z, val: 0 });
    instrs.push(SsaInstr::CmpEq { dst: c, lhs: okv, rhs: z });
    let moved = rewrite::prepend_entry(f, qs.clone(), instrs, qs.clone());
    let ok_b = f.blocks.len() as u32;
    f.blocks.push(SsaBlock {
        id: BlockId(ok_b),
        params: Vec::new(),
        instrs: singleton(SsaInstr::BoxI64 { dst: t, src: r }),
        term: SsaTerm::Return(singleton(t)),
    });
    let slow_b = f.blocks.len() as u32;
    f.blocks.push(SsaBlock {
        id: BlockId(slow_b),
        params: Vec::new(),
        instrs: Vec::new(),
        term: SsaTerm::Jump {
            target: BlockId(moved),
            args: qs,
        },
    });
    f.blocks[0].term = SsaTerm::Branch {
        cond: c,
        then_bb: BlockId(slow_b),
        then_args: Vec::new(),
        else_bb: BlockId(ok_b),
        else_args: Vec::new(),
    };
    fx.reset_exec_one(p, wi);
    Some(si)
}
