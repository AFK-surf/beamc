//! Dual ABI: `f` (Boxed, keeps its `FuncId`, exports and indirect callers) becomes a thin
//! wrapper that unboxes its arguments and calls `f_spec` (`CallConv::UnboxedWorker`, raw
//! `I64` params/returns). Accepted only for witnesses core can justify:
//!  * an `I64` return requires a *verified* fixnum fact for that return, an `F64` return
//!    that every `Return` passes a certainly-float value (`unbox::float_certain`: `FloatBox`
//!    results, float constants and phis of those),
//!  * an `I64` parameter needs nothing (the wrapper checks dynamically and falls back to
//!    a generic clone of the original body), and direct call sites are redirected to the
//!    worker only where the argument's verified fact proves it is a fixnum,
//!  * an `F64` parameter (raw IEEE-754 bits) needs nothing either: the wrapper tests
//!    `is_float` dynamically (generic clone otherwise) and unboxes; direct call sites are
//!    redirected only where the argument is a verified `Float` fact or a `FloatBox` result
//!    (the inserted `FloatUnbox` then cancels against it in `fold::peephole`).

use super::facts::{self, Facts};
use super::rewrite;
use super::util::BitSet;
use crate::ssa::{
    BlockId, CallConv, FuncId, PrimOp, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm,
    TypeTest, ValId, ValType,
};
use crate::witness::{FuncTypeWitness, ValFact};
use alloc::vec::Vec;

// Keep singleton operands in the Vec construction supported by extraction.
fn singleton(value: ValId) -> Vec<ValId> {
    let mut result = Vec::with_capacity(1);
    result.push(value);
    result
}

fn same_val_type(left: ValType, right: ValType) -> bool {
    matches!(
        (left, right),
        (ValType::Term, ValType::Term)
            | (ValType::I64, ValType::I64)
            | (ValType::F64, ValType::F64)
            | (ValType::Bool, ValType::Bool)
            | (ValType::RawHeapPtr, ValType::RawHeapPtr)
    )
}

fn param_change(old: ValType, new: ValType) -> (bool, bool) {
    if same_val_type(old, new) {
        (true, false)
    } else if matches!((old, new), (ValType::Term, ValType::I64 | ValType::F64)) {
        (true, true)
    } else {
        (false, false)
    }
}

fn valid(p: &SsaProgram, fx: &Facts, w: &FuncTypeWitness) -> bool {
    let fi = w.func.0 as usize;
    if !w.specialize_unboxed || fi >= p.functions.len() {
        return false;
    }
    let f = &p.functions[fi];
    if super::callgraph::is_nif_stub(f) {
        return false;
    }
    if f.conv != CallConv::Boxed
        || w.param_types.len() != f.param_types.len()
        || w.ret_types.len() != f.ret_types.len()
    {
        return false;
    }
    let mut any = false;
    let mut ok = true;
    let mut k = 0;
    while k < w.param_types.len() {
        let (o, n) = (f.param_types[k], w.param_types[k]);
        let (allowed, changed) = param_change(o, n);
        any |= changed;
        ok &= allowed;
        k += 1;
    }
    let mut spec_ret = false;
    let mut cf: Option<BitSet> = None;
    k = 0;
    while k < w.ret_types.len() {
        let (o, n) = (f.ret_types[k], w.ret_types[k]);
        if !same_val_type(n, o) {
            if matches!(o, ValType::Term)
                && matches!(n, ValType::I64)
                && facts::int_range(fx.rets[fi][k]).is_some()
            {
                any = true;
                spec_ret = true;
            } else if matches!(o, ValType::Term) && matches!(n, ValType::F64) {
                if cf.is_none() {
                    cf = Some(super::unbox::float_certain(f, &p.literals));
                }
                let proven = match &cf {
                    Some(c) => returns_float(f, c, k),
                    None => false,
                };
                if proven {
                    any = true;
                    spec_ret = true;
                } else {
                    ok = false;
                }
            } else {
                ok = false;
            }
        }
        k += 1;
    }
    if spec_ret {
        // Returns are converted at `Return` sites; a tail call would return a boxed
        // value through the unboxed convention.
        let mut b = 0;
        while b < f.blocks.len() {
            if matches!(
                f.blocks[b].term,
                SsaTerm::TailCallDirect { .. }
                    | SsaTerm::TailCallApply { .. }
                    | SsaTerm::TailCallFun { .. }
                    | SsaTerm::TailCallBif { .. }
            ) {
                ok = false;
            }
            b += 1;
        }
    }
    ok && any
}

fn return_float(term: &SsaTerm, cf: &BitSet, k: usize) -> Option<bool> {
    match term {
        SsaTerm::Return(vs) => Some(k < vs.len() && cf.contains(vs[k].0 as usize)),
        _ => None,
    }
}

/// Every `Return` of `f` (at least one) returns a certainly-float value at position `k`
/// (`unbox::float_certain`), so the worker's `FloatUnbox` there cannot fail.
fn returns_float(f: &SsaFunction, cf: &BitSet, k: usize) -> bool {
    let mut ok = true;
    let mut any = false;
    let mut b = 0;
    while b < f.blocks.len() {
        if let Some(proven) = return_float(&f.blocks[b].term, cf, k) {
            any = true;
            ok &= proven;
        }
        b += 1;
    }
    ok && any
}

fn all_blocks(f: &SsaFunction) -> BitSet {
    let mut e = BitSet::new(f.blocks.len());
    let mut b = 0;
    while b < f.blocks.len() {
        e.insert(b);
        b += 1;
    }
    e
}

fn box_fact(x: ValFact) -> ValFact {
    if facts::int_range(x).is_some() {
        x
    } else {
        ValFact::Any
    }
}

/// An applied specialization (`wrapper` keeps the original `FuncId`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Spec {
    pub wrapper: usize,
    pub worker: usize,
    pub params: Vec<ValType>,
    pub rets: Vec<ValType>,
    pub orig_params: Vec<ValType>,
    pub orig_rets: Vec<ValType>,
    /// Generic slow-path clone (only entered with non-fixnum arguments).
    pub generic: Option<usize>,
}

/// Apply all valid witnesses. Returns the applied specializations.
pub fn dual_abi(
    p: &mut SsaProgram,
    fx: &mut Facts,
    ws: &[FuncTypeWitness],
    done: &mut BitSet,
) -> Vec<Spec> {
    let mut out: Vec<Spec> = Vec::new();
    let mut k = 0;
    while k < ws.len() {
        let fi = ws[k].func.0 as usize;
        if fi < p.functions.len() && !done.contains(fi) && valid(p, fx, &ws[k]) {
            done.insert(fi);
            out.push(apply_witness(p, fx, fi, &ws[k]));
        }
        k += 1;
    }
    out
}

fn apply_witness(p: &mut SsaProgram, fx: &mut Facts, fi: usize, w: &FuncTypeWitness) -> Spec {
    let orig_params = p.functions[fi].param_types.clone();
    let orig_rets = p.functions[fi].ret_types.clone();
    let before = p.functions.len();
    let worker = specialize(p, fx, fi, &w.param_types, &w.ret_types);
    let generic = if p.functions.len() > before + 1 {
        Some(before + 1)
    } else {
        None
    };
    Spec {
        wrapper: fi,
        worker,
        params: w.param_types.clone(),
        rets: w.ret_types.clone(),
        orig_params,
        orig_rets,
        generic,
    }
}

/// Re-run call-site redirection (after facts improved) for every applied spec.
///
/// Scans the whole program **once** (collecting each function's set of wrapper specs it
/// actually calls) and then only runs `redirect_calls` for the specs a caller genuinely
/// targets. Previously each of the ≈`S/2` specs re-scanned all `F` functions per round,
/// so three rounds cost `3 × S × F` — the ~4× `O(F^2)` slot Neon flagged in
/// `opt/dualabi.rs:148-158, 399-407`. Now: `3 × (F + Σ callers)` = linear in program size.
pub fn redirect_all(p: &mut SsaProgram, fx: &mut Facts, specs: &[Spec]) {
    let idx = spec_by_wrapper(p.functions.len(), specs);
    let callers = wrapper_callers(p, &idx);
    let nf = p.functions.len();
    let mut gi = 0;
    while gi < nf {
        let self_spec = if gi < idx.len() { idx[gi] } else { usize::MAX };
        let list = if gi < callers.len() {
            &callers[gi][..]
        } else {
            &[][..]
        };
        let mut s = 0;
        while s < list.len() {
            let si = list[s] as usize;
            if si != self_spec && si < specs.len() {
                redirect_calls(p, fx, gi, &specs[si]);
            }
            s += 1;
        }
        gi += 1;
    }
}

/// `spec_by_wrapper[fi] = spec index` (or `usize::MAX`). Each `fi` has at most one spec
/// because `done.insert(fi)` in `dual_abi` enforces uniqueness.
fn spec_by_wrapper(nf: usize, specs: &[Spec]) -> alloc::vec::Vec<usize> {
    let mut idx: alloc::vec::Vec<usize> = alloc::vec::Vec::new();
    idx.resize(nf, usize::MAX);
    let mut s = 0;
    while s < specs.len() {
        let w = specs[s].wrapper;
        if w < nf {
            idx[w] = s;
        }
        s += 1;
    }
    idx
}

fn record_caller(list: &mut Vec<u32>, index: &[usize], callee: FuncId) {
    let ci = callee.0 as usize;
    if ci < index.len() && index[ci] != usize::MAX {
        let spec = index[ci] as u32;
        if !list.contains(&spec) {
            list.push(spec);
        }
    }
}

fn record_tail_caller(list: &mut Vec<u32>, index: &[usize], term: &SsaTerm) {
    if let SsaTerm::TailCallDirect { callee, .. } = term {
        record_caller(list, index, *callee);
    }
}

/// `callers[gi]` = deduplicated spec indices for every CallDirect / TailCallDirect in
/// `gi` whose callee is a Dual-ABI wrapper. Inner lists are short (number of distinct
/// specialized wrappers one function actually calls, typically 0-5).
fn wrapper_callers(p: &SsaProgram, idx: &[usize]) -> alloc::vec::Vec<alloc::vec::Vec<u32>> {
    let nf = p.functions.len();
    let mut out = Vec::with_capacity(nf);
    let mut gi = 0;
    while gi < nf {
        let g = &p.functions[gi];
        let mut list = Vec::new();
        let mut b = 0;
        while b < g.blocks.len() {
            let mut i = 0;
            while i < g.blocks[b].instrs.len() {
                if let SsaInstr::CallDirect { callee, .. } = &g.blocks[b].instrs[i] {
                    record_caller(&mut list, idx, *callee);
                }
                i += 1;
            }
            record_tail_caller(&mut list, idx, &g.blocks[b].term);
            b += 1;
        }
        out.push(list);
        gi += 1;
    }
    out
}

fn specialize(
    p: &mut SsaProgram,
    fx: &mut Facts,
    fi: usize,
    sp: &[ValType],
    sr: &[ValType],
) -> usize {
    let orig = p.functions[fi].clone();
    let orig_vals = fx.vals[fi].clone();
    let orig_rets = fx.rets[fi].clone();
    let params = orig.blocks[0].params.clone();
    // Does the wrapper's dynamic unbox check need a generic slow path?
    let mut need_generic = false;
    let mut k = 0;
    while k < sp.len() {
        if matches!(sp[k], ValType::I64) && facts::int_range(fx.val(fi, params[k])).is_none() {
            need_generic = true;
        }
        if matches!(sp[k], ValType::F64) && fx.val(fi, params[k]) != ValFact::Float {
            need_generic = true;
        }
        k += 1;
    }
    // --- Worker -------------------------------------------------------------------
    let wid = p.functions.len();
    let mut w = orig.clone();
    w.id = FuncId(wid as u32);
    w.conv = CallConv::UnboxedWorker;
    w.param_types = sp.to_vec();
    w.ret_types = sr.to_vec();
    p.functions.push(w);
    fx.vals.push(orig_vals.clone());
    let mut wr = orig_rets.clone();
    k = 0;
    while k < wr.len() {
        wr[k] = orig_rets[k];
        k += 1;
    }
    fx.rets.push(wr);
    fx.exec.push(BitSet::new(0));
    {
        let mut q: Vec<ValId> = Vec::with_capacity(sp.len());
        let mut instrs: Vec<SsaInstr> = Vec::new();
        let mut jargs: Vec<ValId> = Vec::with_capacity(sp.len());
        k = 0;
        while k < sp.len() {
            // The worker is never address-taken: the wrapper passes `UnboxI64` results and
            // redirected call sites pass proven fixnums, so I64 params are fixnums.
            let pf0 = fx.val(fi, params[k]);
            let pf = if matches!(sp[k], ValType::I64)
                && matches!(orig.param_types[k], ValType::Term)
            {
                super::fold::meet(pf0, facts::FIX_RANGE)
            } else if matches!(sp[k], ValType::F64) && matches!(orig.param_types[k], ValType::Term)
            {
                // Wrapper: `FloatUnbox` after `is_float`; redirected sites: proven floats.
                ValFact::Float
            } else {
                pf0
            };
            let qv = rewrite::new_val(&mut p.functions[wid], fx, wid, sp[k], pf);
            q.push(qv);
            if matches!(sp[k], ValType::I64) && matches!(orig.param_types[k], ValType::Term) {
                let t =
                    rewrite::new_val(&mut p.functions[wid], fx, wid, ValType::Term, box_fact(pf));
                instrs.push(SsaInstr::BoxI64 { dst: t, src: qv });
                jargs.push(t);
            } else if matches!(sp[k], ValType::F64) && matches!(orig.param_types[k], ValType::Term)
            {
                // Re-boxed for the original body; `FloatUnbox` of it cancels, and an unused
                // box is dead code.
                let t = rewrite::new_val(
                    &mut p.functions[wid],
                    fx,
                    wid,
                    ValType::Term,
                    ValFact::Float,
                );
                instrs.push(SsaInstr::Prim {
                    dsts: singleton(t),
                    op: PrimOp::FloatBox,
                    args: singleton(qv),
                    fail: None,
                });
                jargs.push(t);
            } else {
                jargs.push(qv);
            }
            k += 1;
        }
        rewrite::prepend_entry(&mut p.functions[wid], q, instrs, jargs);
        // Unbox specialized return values at every `Return` (proven fixnum).
        let mut unreach: Option<BlockId> = None;
        let nb = p.functions[wid].blocks.len();
        let mut b = 0;
        while b < nb {
            let t = p.functions[wid].blocks[b].term.clone();
            if let SsaTerm::Return(vs) = t {
                let mut nv: Vec<ValId> = Vec::with_capacity(vs.len());
                let mut j = 0;
                while j < vs.len() {
                    if matches!(sr[j], ValType::I64) && matches!(orig.ret_types[j], ValType::Term) {
                        let ub = match unreach {
                            Some(x) => x,
                            None => {
                                let x = rewrite::add_unreachable_block(&mut p.functions[wid]);
                                unreach = Some(x);
                                x
                            }
                        };
                        let fact = fx.val(wid, vs[j]);
                        let rf = if facts::int_range(fact).is_some() {
                            fact
                        } else {
                            orig_rets[j]
                        };
                        let u = rewrite::new_val(&mut p.functions[wid], fx, wid, ValType::I64, rf);
                        p.functions[wid].blocks[b].instrs.push(SsaInstr::UnboxI64 {
                            dst: u,
                            src: vs[j],
                            fail: ub,
                        });
                        nv.push(u);
                    } else if matches!(sr[j], ValType::F64)
                        && matches!(orig.ret_types[j], ValType::Term)
                    {
                        // Certainly a float (`valid`): the unbox cannot fail.
                        let u = rewrite::new_val(
                            &mut p.functions[wid],
                            fx,
                            wid,
                            ValType::F64,
                            ValFact::Float,
                        );
                        p.functions[wid].blocks[b]
                            .instrs
                            .push(float_unbox(u, vs[j]));
                        nv.push(u);
                    } else {
                        nv.push(vs[j]);
                    }
                    j += 1;
                }
                p.functions[wid].blocks[b].term = SsaTerm::Return(nv);
            }
            b += 1;
        }
        fx.exec[wid] = all_blocks(&p.functions[wid]);
    }
    // --- Generic clone (slow path of the wrapper) ----------------------------------
    let gid = if need_generic {
        let id = p.functions.len();
        let mut g = orig.clone();
        g.id = FuncId(id as u32);
        p.functions.push(g);
        fx.vals.push(orig_vals.clone());
        fx.rets.push(orig_rets.clone());
        fx.exec.push(all_blocks(&p.functions[id]));
        Some(id)
    } else {
        None
    };
    // --- Wrapper (keeps FuncId fi) ------------------------------------------------
    let mut vt: Vec<ValType> = Vec::new();
    let mut vf: Vec<ValFact> = Vec::new();
    let mut wp: Vec<ValId> = Vec::with_capacity(params.len());
    k = 0;
    while k < params.len() {
        wp.push(ValId(vt.len() as u32));
        vt.push(orig.param_types[k]);
        vf.push(orig_vals[params[k].0 as usize]);
        k += 1;
    }
    let mut instrs: Vec<SsaInstr> = Vec::new();
    let mut cargs: Vec<ValId> = Vec::with_capacity(params.len());
    k = 0;
    while k < params.len() {
        if matches!(sp[k], ValType::I64) && matches!(orig.param_types[k], ValType::Term) {
            let u = ValId(vt.len() as u32);
            vt.push(ValType::I64);
            let pf = orig_vals[params[k].0 as usize];
            vf.push(if facts::int_range(pf).is_some() {
                pf
            } else {
                facts::FIX_RANGE
            });
            instrs.push(SsaInstr::UnboxI64 {
                dst: u,
                src: wp[k],
                fail: BlockId(1),
            });
            cargs.push(u);
        } else {
            cargs.push(wp[k]);
        }
        k += 1;
    }
    // `F64` parameters: `is_float` test (else the generic clone), then `FloatUnbox`, one
    // block per parameter: b0 -> b2 -> b3 -> ... (b1 is the slow path).
    let mut chain: Vec<SsaBlock> = Vec::new();
    k = 0;
    while k < params.len() {
        if matches!(sp[k], ValType::F64) && matches!(orig.param_types[k], ValType::Term) {
            let c = ValId(vt.len() as u32);
            vt.push(ValType::Bool);
            vf.push(ValFact::Boolean);
            instrs.push(SsaInstr::Prim {
                dsts: singleton(c),
                op: PrimOp::TypeTest(TypeTest::Float),
                args: singleton(wp[k]),
                fail: None,
            });
            let cur = if chain.is_empty() {
                0
            } else {
                chain.len() as u32 + 1
            };
            let next = chain.len() as u32 + 2;
            chain.push(SsaBlock {
                id: BlockId(cur),
                params: if cur == 0 { wp.clone() } else { Vec::new() },
                #[allow(clippy::mem_replace_with_default)]
                instrs: core::mem::replace(&mut instrs, Vec::new()),
                term: SsaTerm::Branch {
                    cond: c,
                    then_bb: BlockId(next),
                    then_args: Vec::new(),
                    else_bb: BlockId(1),
                    else_args: Vec::new(),
                },
            });
            let u = ValId(vt.len() as u32);
            vt.push(ValType::F64);
            vf.push(ValFact::Float);
            instrs.push(SsaInstr::Prim {
                dsts: singleton(u),
                op: PrimOp::FloatUnbox,
                args: singleton(wp[k]),
                fail: None,
            });
            cargs[k] = u;
        }
        k += 1;
    }
    let mut spec_ret = false;
    k = 0;
    while k < sr.len() {
        if !same_val_type(sr[k], orig.ret_types[k]) {
            spec_ret = true;
        }
        k += 1;
    }
    let term = if spec_ret {
        let mut rs: Vec<ValId> = Vec::with_capacity(sr.len());
        let mut outs: Vec<ValId> = Vec::with_capacity(sr.len());
        let mut boxes: Vec<SsaInstr> = Vec::new();
        k = 0;
        while k < sr.len() {
            let r = ValId(vt.len() as u32);
            vt.push(sr[k]);
            vf.push(orig_rets[k]);
            rs.push(r);
            if matches!(sr[k], ValType::I64) && matches!(orig.ret_types[k], ValType::Term) {
                let bx = ValId(vt.len() as u32);
                vt.push(ValType::Term);
                vf.push(box_fact(orig_rets[k]));
                boxes.push(SsaInstr::BoxI64 { dst: bx, src: r });
                outs.push(bx);
            } else if matches!(sr[k], ValType::F64) && matches!(orig.ret_types[k], ValType::Term) {
                let bx = ValId(vt.len() as u32);
                vt.push(ValType::Term);
                vf.push(ValFact::Any);
                boxes.push(float_box(bx, r));
                outs.push(bx);
            } else {
                outs.push(r);
            }
            k += 1;
        }
        instrs.push(SsaInstr::CallDirect {
            dsts: rs,
            callee: FuncId(wid as u32),
            args: cargs,
            exc: None,
        });
        let mut q = 0;
        while q < boxes.len() {
            instrs.push(boxes[q].clone());
            q += 1;
        }
        SsaTerm::Return(outs)
    } else {
        SsaTerm::TailCallDirect {
            callee: FuncId(wid as u32),
            args: cargs,
        }
    };
    let slow_term = match gid {
        Some(g) => SsaTerm::TailCallDirect {
            callee: FuncId(g as u32),
            args: wp.clone(),
        },
        None => SsaTerm::Unreachable,
    };
    let last = SsaBlock {
        id: BlockId(if chain.is_empty() {
            0
        } else {
            chain.len() as u32 + 1
        }),
        params: if chain.is_empty() { wp } else { Vec::new() },
        instrs,
        term,
    };
    let slow = SsaBlock {
        id: BlockId(1),
        params: Vec::new(),
        instrs: Vec::new(),
        term: slow_term,
    };
    let mut wrapper_blocks: Vec<SsaBlock> = Vec::with_capacity(chain.len() + 2);
    if chain.is_empty() {
        wrapper_blocks.push(last);
        wrapper_blocks.push(slow);
    } else {
        let mut c = 0;
        while c < chain.len() {
            wrapper_blocks.push(chain[c].clone());
            if c == 0 {
                wrapper_blocks.push(slow.clone());
            }
            c += 1;
        }
        wrapper_blocks.push(last);
    }
    let f = &mut p.functions[fi];
    f.blocks = wrapper_blocks;
    f.val_types = vt;
    fx.vals[fi] = vf;
    fx.exec[fi] = all_blocks(&p.functions[fi]);
    let spec = Spec {
        wrapper: fi,
        worker: wid,
        params: sp.to_vec(),
        rets: sr.to_vec(),
        orig_params: orig.param_types.clone(),
        orig_rets: orig.ret_types.clone(),
        generic: gid,
    };
    // Eager call-site redirection was removed in Track 6E R2: its O(F) scan per
    // specialized function made `dual_abi` O(S × F). The first `redirect_all` of
    // `opt::optimize_program_with_stats`'s round loop runs right after `dual_abi`
    // returns, so every proven-fixnum call site is rewritten exactly once there in
    // a single O(F + call_sites) sweep — nothing is left out, just batched.
    let _ = spec;
    wid
}
#[allow(clippy::mem_replace_with_default)] // Keep the modeled Aeneas replacement.
fn redirect_calls(p: &mut SsaProgram, fx: &mut Facts, gi: usize, spec: &Spec) {
    let fi = spec.wrapper;
    let wid = spec.worker;
    let sp: &[ValType] = &spec.params;
    let sr: &[ValType] = &spec.rets;
    let orig_pt = spec.orig_params.clone();
    let orig_rt = spec.orig_rets.clone();
    let fbox = float_boxed(&p.functions[gi], sp);
    let mut unreach: Option<BlockId> = None;
    let nb = p.functions[gi].blocks.len();
    let mut b = 0;
    while b < nb {
        let old = core::mem::replace(&mut p.functions[gi].blocks[b].instrs, Vec::new());
        let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len());
        let mut i = 0;
        while i < old.len() {
            let mut handled = false;
            if let SsaInstr::CallDirect {
                dsts,
                callee,
                args,
                exc,
            } = &old[i]
            {
                if callee.0 as usize == fi && args_proven(fx, gi, args, sp, &orig_pt, &fbox) {
                    let ub = match unreach {
                        Some(x) => x,
                        None => {
                            let x = rewrite::add_unreachable_block(&mut p.functions[gi]);
                            unreach = Some(x);
                            x
                        }
                    };
                    let mut nargs: Vec<ValId> = Vec::with_capacity(args.len());
                    let mut k = 0;
                    while k < args.len() {
                        if matches!(sp[k], ValType::I64) && matches!(orig_pt[k], ValType::Term) {
                            let af = fx.val(gi, args[k]);
                            let u =
                                rewrite::new_val(&mut p.functions[gi], fx, gi, ValType::I64, af);
                            out.push(SsaInstr::UnboxI64 {
                                dst: u,
                                src: args[k],
                                fail: ub,
                            });
                            nargs.push(u);
                        } else if matches!(sp[k], ValType::F64)
                            && matches!(orig_pt[k], ValType::Term)
                        {
                            let u = rewrite::new_val(
                                &mut p.functions[gi],
                                fx,
                                gi,
                                ValType::F64,
                                ValFact::Float,
                            );
                            out.push(float_unbox(u, args[k]));
                            nargs.push(u);
                        } else {
                            nargs.push(args[k]);
                        }
                        k += 1;
                    }
                    let mut ndsts: Vec<ValId> = Vec::with_capacity(dsts.len());
                    let mut boxes: Vec<SsaInstr> = Vec::new();
                    k = 0;
                    while k < dsts.len() {
                        if matches!(sr[k], ValType::I64) && matches!(orig_rt[k], ValType::Term) {
                            let df = fx.val(gi, dsts[k]);
                            let r =
                                rewrite::new_val(&mut p.functions[gi], fx, gi, ValType::I64, df);
                            boxes.push(SsaInstr::BoxI64 {
                                dst: dsts[k],
                                src: r,
                            });
                            ndsts.push(r);
                        } else if matches!(sr[k], ValType::F64)
                            && matches!(orig_rt[k], ValType::Term)
                        {
                            let r = rewrite::new_val(
                                &mut p.functions[gi],
                                fx,
                                gi,
                                ValType::F64,
                                ValFact::Float,
                            );
                            boxes.push(float_box(dsts[k], r));
                            ndsts.push(r);
                        } else {
                            ndsts.push(dsts[k]);
                        }
                        k += 1;
                    }
                    out.push(SsaInstr::CallDirect {
                        dsts: ndsts,
                        callee: FuncId(wid as u32),
                        args: nargs,
                        exc: *exc,
                    });
                    let mut q = 0;
                    while q < boxes.len() {
                        out.push(boxes[q].clone());
                        q += 1;
                    }
                    handled = true;
                }
            }
            if !handled {
                out.push(old[i].clone());
            }
            i += 1;
        }
        p.functions[gi].blocks[b].instrs = out;
        // Tail calls keep their convention only when returns are not specialized.
        let t = p.functions[gi].blocks[b].term.clone();
        if let SsaTerm::TailCallDirect { callee, args } = t {
            let ret_same = p.functions[gi].ret_types == p.functions[wid].ret_types;
            if callee.0 as usize == fi
                && ret_same
                && args_proven(fx, gi, &args, sp, &orig_pt, &fbox)
            {
                let ub = match unreach {
                    Some(x) => x,
                    None => {
                        let x = rewrite::add_unreachable_block(&mut p.functions[gi]);
                        unreach = Some(x);
                        x
                    }
                };
                let mut nargs: Vec<ValId> = Vec::with_capacity(args.len());
                let mut k = 0;
                while k < args.len() {
                    if matches!(sp[k], ValType::I64) && matches!(orig_pt[k], ValType::Term) {
                        let af = fx.val(gi, args[k]);
                        let u = rewrite::new_val(&mut p.functions[gi], fx, gi, ValType::I64, af);
                        p.functions[gi].blocks[b].instrs.push(SsaInstr::UnboxI64 {
                            dst: u,
                            src: args[k],
                            fail: ub,
                        });
                        nargs.push(u);
                    } else if matches!(sp[k], ValType::F64) && matches!(orig_pt[k], ValType::Term) {
                        let u = rewrite::new_val(
                            &mut p.functions[gi],
                            fx,
                            gi,
                            ValType::F64,
                            ValFact::Float,
                        );
                        p.functions[gi].blocks[b]
                            .instrs
                            .push(float_unbox(u, args[k]));
                        nargs.push(u);
                    } else {
                        nargs.push(args[k]);
                    }
                    k += 1;
                }
                p.functions[gi].blocks[b].term = SsaTerm::TailCallDirect {
                    callee: FuncId(wid as u32),
                    args: nargs,
                };
            }
        }
        b += 1;
    }
    if unreach.is_some() {
        fx.exec[gi] = all_blocks(&p.functions[gi]);
    }
}

fn float_box(dst: ValId, src: ValId) -> SsaInstr {
    SsaInstr::Prim {
        dsts: singleton(dst),
        op: PrimOp::FloatBox,
        args: singleton(src),
        fail: None,
    }
}

fn float_unbox(dst: ValId, src: ValId) -> SsaInstr {
    SsaInstr::Prim {
        dsts: singleton(dst),
        op: PrimOp::FloatUnbox,
        args: singleton(src),
        fail: None,
    }
}

fn float_box_destination(instr: &SsaInstr) -> Option<ValId> {
    match instr {
        SsaInstr::Prim {
            dsts,
            op: PrimOp::FloatBox,
            ..
        } if dsts.len() == 1 => Some(dsts[0]),
        _ => None,
    }
}

/// `fbox[v]`: `v` is defined by a `FloatBox` in `f` (empty when `sp` has no `F64`).
fn float_boxed(f: &SsaFunction, sp: &[ValType]) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    let mut any = false;
    let mut k = 0;
    while k < sp.len() {
        if matches!(sp[k], ValType::F64) {
            any = true;
        }
        k += 1;
    }
    if !any {
        return out;
    }
    out.resize(f.val_types.len(), false);
    let mut b = 0;
    while b < f.blocks.len() {
        let mut i = 0;
        while i < f.blocks[b].instrs.len() {
            if let Some(dst) = float_box_destination(&f.blocks[b].instrs[i]) {
                let index = dst.0 as usize;
                if index < out.len() {
                    out[index] = true;
                }
            }
            i += 1;
        }
        b += 1;
    }
    out
}

fn args_proven(
    fx: &Facts,
    gi: usize,
    args: &[ValId],
    sp: &[ValType],
    orig_pt: &[ValType],
    fbox: &[bool],
) -> bool {
    let mut ok = true;
    let mut k = 0;
    while k < args.len() {
        if matches!(sp[k], ValType::I64)
            && matches!(orig_pt[k], ValType::Term)
            && facts::int_range(fx.val(gi, args[k])).is_none()
        {
            ok = false;
        }
        if matches!(sp[k], ValType::F64) && matches!(orig_pt[k], ValType::Term) {
            let a = args[k].0 as usize;
            let boxed = a < fbox.len() && fbox[a];
            if !boxed && fx.val(gi, args[k]) != ValFact::Float {
                ok = false;
            }
        }
        k += 1;
    }
    ok
}
