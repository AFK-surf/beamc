//! Integer unboxing across arithmetic and block parameters (phis).
//!
//! A `Term` value is *cheaply unboxable* (CU) when it is `BoxI64 x`, a `ConstSmall`, a
//! `Term` `Add/Sub/Mul` with `overflow: None` whose operands are CU with verified
//! fixnum facts and whose exact result fits in `i64` (so the `I64` op cannot overflow),
//! or a non-entry block parameter all of whose incoming arguments are CU (greatest
//! fixpoint). Every CU value gets an `I64` shadow; arithmetic is performed on shadows,
//! block parameters are passed unboxed, and the `Term` value is re-materialised with
//! `BoxI64` (dead boxes are removed by DCE). `BoxI64` of the exact `i64` result yields
//! the same term as Erlang's generic arithmetic (bignum when outside the fixnum range).
//!
//! Floats (`unbox_floats`): a `Term` value is *certainly a float* (CF) when it is
//! `FloatBox x`, a float constant (`ConstFloatBits` into a `Term`, a float literal), or a
//! non-entry block parameter all of whose incoming arguments are CF (greatest fixpoint).
//! Every CF block parameter becomes an `F64` parameter (its incoming arguments pass their
//! raw bits: `x`, or a `ConstFloatBits`), and the `Term` parameter is re-materialised with a
//! `FloatBox` at the start of its block. `fold::peephole` then cancels the
//! `FloatUnbox(FloatBox ..)` pairs this exposes, DCE drops unused boxes and `sink` moves the
//! remaining ones (e.g. a loop accumulator only returned on exit) out of the loop. No fact is
//! needed: CF is a purely syntactic property of the defining instructions.

use super::cfg::{self, DefSite};
use super::facts::{self, Facts};
use super::rewrite;
use super::util::BitSet;
use crate::ssa::{
    BlockId, CmpOp, FloatOp, InlineBif, IntBitOp, LitNode, PrimOp, SsaBlock, SsaFunction, SsaInstr,
    SsaProgram, SsaTerm, ValId, ValType,
};
use crate::witness::ValFact;
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    No,
    Box(ValId),
    Const(i64),
    Arith(u8, ValId, ValId),
    Div(ValId, ValId),
    Rem(ValId, ValId),
    BitBin(IntBitOp, ValId, ValId),
    BitUn(IntBitOp, ValId),
    Param,
    Fix,
}

fn singleton(value: ValId) -> Vec<ValId> {
    let mut values = Vec::with_capacity(1);
    values.resize(1, value);
    values
}

fn pair(first: ValId, second: ValId) -> Vec<ValId> {
    let mut values = Vec::with_capacity(2);
    values.push(first);
    values.resize(2, second);
    values
}

fn int_fact(fx: &Facts, fi: usize, v: ValId) -> bool {
    facts::int_range(fx.val(fi, v)).is_some()
}

/// Integer and float unboxing of function `fi`; returns the number of rewrites.
pub fn unbox(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let n = unbox_ints(p, fi, fx);
    let c = unbox_float_conv(p, fi, fx);
    let m = unbox_sqrt(p, fi, fx);
    let t = unbox_trunc(p, fi, fx);
    let q = unbox_float_cmp(p, fi, fx);
    let total = n + c + m + t + q + unbox_floats(p, fi, fx);
    rewrite::eliminate_trivial_phis(&mut p.functions[fi], fx, fi);
    total
}

/// Is `v` certainly a float (CF, or a verified `ValFact::Float`)?
fn certain_float(cf: &BitSet, fx: &Facts, fi: usize, v: ValId) -> bool {
    cf.contains(v.0 as usize) || fx.val(fi, v) == ValFact::Float
}

/// `Cmp(Lt | Ge)` of two certain floats (one of them a `FloatBox` result, so there is boxing
/// to save) becomes `FloatCmp` of their `FloatUnbox`es: `fold::peephole` cancels the unbox
/// of the box and folds the unbox of a float literal, so e.g. `mandelbrot`'s
/// `RR + II > 4.0` is a hardware `ucomisd` / `fcmp` instead of a heap-allocated box and a
/// term comparison on every iteration. Floats are never NaN, so IEEE order = term order.
#[allow(clippy::mem_replace_with_default)]
pub fn unbox_float_cmp(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let (kind, cf) = float_kinds(&p.functions[fi], &p.literals);
    let nb = p.functions[fi].blocks.len();
    let mut n: u32 = 0;
    let mut b = 0;
    while b < nb {
        let mut found = false;
        let mut k = 0;
        while k < p.functions[fi].blocks[b].instrs.len() {
            if float_cmp_operands(&p.functions[fi].blocks[b].instrs[k], &kind, &cf, fx, fi).is_some() {
                found = true;
            }
            k += 1;
        }
        if found {
            let old = core::mem::replace(&mut p.functions[fi].blocks[b].instrs, Vec::new());
            let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 4);
            let mut i = 0;
            while i < old.len() {
                match float_cmp_operands(&old[i], &kind, &cf, fx, fi) {
                    Some((c, x, y, d)) => {
                        let f = &mut p.functions[fi];
                        let ux = rewrite::new_val(f, fx, fi, ValType::F64, ValFact::Float);
                        let uy = rewrite::new_val(f, fx, fi, ValType::F64, ValFact::Float);
                        out.push(SsaInstr::Prim {
                            dsts: singleton(ux),
                            op: PrimOp::FloatUnbox,
                            args: singleton(x),
                            fail: None,
                        });
                        out.push(SsaInstr::Prim {
                            dsts: singleton(uy),
                            op: PrimOp::FloatUnbox,
                            args: singleton(y),
                            fail: None,
                        });
                        out.push(SsaInstr::Prim {
                            dsts: singleton(d),
                            op: PrimOp::FloatCmp(c),
                            args: pair(ux, uy),
                            fail: None,
                        });
                        n += 1;
                    }
                    None => out.push(old[i].clone()),
                }
                i += 1;
            }
            p.functions[fi].blocks[b].instrs = out;
        }
        b += 1;
    }
    n
}

fn is_box_kind(kind: &[FKind], v: ValId) -> bool {
    let k = v.0 as usize;
    if k < kind.len() {
        match kind[k] {
            FKind::Box(_) => true,
            _ => false,
        }
    } else {
        false
    }
}

/// `(op, lhs, rhs, result)` of a rewritable float comparison.
fn float_cmp_operands(
    i: &SsaInstr,
    kind: &[FKind],
    cf: &BitSet,
    fx: &Facts,
    fi: usize,
) -> Option<(CmpOp, ValId, ValId, ValId)> {
    match i {
        SsaInstr::Prim {
            dsts,
            op: PrimOp::Cmp(c),
            args,
            fail: None,
        } => {
            if (*c == CmpOp::Lt || *c == CmpOp::Ge)
                && dsts.len() == 1
                && args.len() == 2
                && certain_float(cf, fx, fi, args[0])
                && certain_float(cf, fx, fi, args[1])
                && (is_box_kind(kind, args[0]) || is_box_kind(kind, args[1]))
            {
                Some((*c, args[0], args[1], dsts[0]))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `erlang:float/1` of a value with a verified fixnum or float fact cannot fail (`badarg` is
/// only for non-numbers) and is `fconv`: `FloatBox(FloatFromTerm(x))` (inline `cvtsi2sd` /
/// `scvtf` of a small, the bits of a float). The box is CF, so e.g. `math:sqrt(float(N))`
/// becomes a hardware `sqrt` on unboxed bits.
#[allow(clippy::mem_replace_with_default)]
pub fn unbox_float_conv(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let nb = p.functions[fi].blocks.len();
    let mut n: u32 = 0;
    let mut b = 0;
    while b < nb {
        let mut found = false;
        let mut k = 0;
        while k < p.functions[fi].blocks[b].instrs.len() {
            if float_conv_operand(&p.atom_table, &p.functions[fi].blocks[b].instrs[k], fx, fi).is_some() {
                found = true;
            }
            k += 1;
        }
        if found {
            let old = core::mem::replace(&mut p.functions[fi].blocks[b].instrs, Vec::new());
            let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 2);
            let mut i = 0;
            while i < old.len() {
                match float_conv_operand(&p.atom_table, &old[i], fx, fi) {
                    Some((x, d)) => {
                        let u = rewrite::new_val(&mut p.functions[fi], fx, fi, ValType::F64, ValFact::Float);
                        out.push(SsaInstr::Prim {
                            dsts: singleton(u),
                            op: PrimOp::FloatFromTerm,
                            args: singleton(x),
                            fail: None,
                        });
                        out.push(SsaInstr::Prim {
                            dsts: singleton(d),
                            op: PrimOp::FloatBox,
                            args: singleton(u),
                            fail: None,
                        });
                        n += 1;
                    }
                    None => out.push(old[i].clone()),
                }
                i += 1;
            }
            p.functions[fi].blocks[b].instrs = out;
        }
        b += 1;
    }
    n
}

/// `(operand, result)` of an `erlang:float/1` call on a proven fixnum or float.
fn float_conv_operand(atoms: &[alloc::string::String], i: &SsaInstr, fx: &Facts, fi: usize) -> Option<(ValId, ValId)> {
    match i {
        SsaInstr::CallBif {
            dst,
            mod_atom,
            fun_atom,
            args,
            ..
        } => {
            if args.len() == 1
                && is_erlang_float(atoms, *mod_atom, *fun_atom)
                && (int_fact(fx, fi, args[0]) || fx.val(fi, args[0]) == ValFact::Float)
            {
                Some((args[0], *dst))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_erlang_float(atoms: &[alloc::string::String], module: u32, function: u32) -> bool {
    match (atoms.get(module as usize), atoms.get(function as usize)) {
        (Some(module), Some(function)) => module == "erlang" && function == "float",
        _ => false,
    }
}

/// `math:sqrt/1` (`PrimOp::Bif`) of an operand that is certainly a float (CF, or a verified
/// `ValFact::Float`) becomes `FloatBox(FloatArith(Sqrt, [FloatUnbox(x)]))` with the same
/// `fail` edge: hardware `sqrt`, `badarith` on a negative operand (NaN) exactly like OTP,
/// `math:sqrt(-0.0) == -0.0`. `fold::peephole` then cancels the `FloatUnbox(FloatBox ..)`
/// around it, so a float expression feeding `math:sqrt` stays unboxed.
#[allow(clippy::mem_replace_with_default)]
pub fn unbox_sqrt(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let cf = float_certain(&p.functions[fi], &p.literals);
    let nb = p.functions[fi].blocks.len();
    let mut n: u32 = 0;
    let mut b = 0;
    while b < nb {
        let mut found = false;
        let mut k = 0;
        while k < p.functions[fi].blocks[b].instrs.len() {
            if sqrt_operand(&p.functions[fi].blocks[b].instrs[k], &cf, fx, fi).is_some() {
                found = true;
            }
            k += 1;
        }
        if found {
            let old = core::mem::replace(&mut p.functions[fi].blocks[b].instrs, Vec::new());
            let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 4);
            let mut i = 0;
            while i < old.len() {
                match sqrt_operand(&old[i], &cf, fx, fi) {
                    Some((x, d, fail)) => {
                        let f = &mut p.functions[fi];
                        let u = rewrite::new_val(f, fx, fi, ValType::F64, ValFact::Float);
                        let r = rewrite::new_val(f, fx, fi, ValType::F64, ValFact::Float);
                        out.push(SsaInstr::Prim {
                            dsts: singleton(u),
                            op: PrimOp::FloatUnbox,
                            args: singleton(x),
                            fail: None,
                        });
                        out.push(SsaInstr::Prim {
                            dsts: singleton(r),
                            op: PrimOp::FloatArith(FloatOp::Sqrt),
                            args: singleton(u),
                            fail,
                        });
                        out.push(SsaInstr::Prim {
                            dsts: singleton(d),
                            op: PrimOp::FloatBox,
                            args: singleton(r),
                            fail: None,
                        });
                        n += 1;
                    }
                    None => out.push(old[i].clone()),
                }
                i += 1;
            }
            p.functions[fi].blocks[b].instrs = out;
        }
        b += 1;
    }
    n
}

/// `(operand, result, fail)` of a `math:sqrt/1` whose operand is certainly a float.
fn sqrt_operand(i: &SsaInstr, cf: &BitSet, fx: &Facts, fi: usize) -> Option<(ValId, ValId, Option<crate::ssa::BlockId>)> {
    match i {
        SsaInstr::Prim {
            dsts,
            op:
                PrimOp::Bif {
                    bif: InlineBif::MathSqrt,
                    ..
                },
            args,
            fail,
        } => {
            if dsts.len() == 1
                && args.len() == 1
                && (cf.contains(args[0].0 as usize) || fx.val(fi, args[0]) == ValFact::Float)
            {
                Some((args[0], dsts[0], *fail))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `erlang:trunc/1` (`PrimOp::Bif`) of an operand that is certainly a float (CF, or a
/// verified `ValFact::Float`) becomes `FloatTrunc(FloatUnbox(x))` with the same `fail` edge
/// (it never fails: a small integer inline, a bignum on a cold path). `fold::peephole`
/// cancels the `FloatUnbox(FloatBox ..)`, so e.g. `fasta`'s `trunc(Seed / IM * PREC)` no
/// longer heap-allocates a float per character.
#[allow(clippy::mem_replace_with_default)]
pub fn unbox_trunc(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let cf = float_certain(&p.functions[fi], &p.literals);
    let nb = p.functions[fi].blocks.len();
    let mut n: u32 = 0;
    let mut b = 0;
    while b < nb {
        let mut found = false;
        let mut k = 0;
        while k < p.functions[fi].blocks[b].instrs.len() {
            if trunc_operand(&p.functions[fi].blocks[b].instrs[k], &cf, fx, fi).is_some() {
                found = true;
            }
            k += 1;
        }
        if found {
            let old = core::mem::replace(&mut p.functions[fi].blocks[b].instrs, Vec::new());
            let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 2);
            let mut i = 0;
            while i < old.len() {
                match trunc_operand(&old[i], &cf, fx, fi) {
                    Some((x, d, fail, mod_atom, fun_atom)) => {
                        let u = rewrite::new_val(&mut p.functions[fi], fx, fi, ValType::F64, ValFact::Float);
                        out.push(SsaInstr::Prim {
                            dsts: singleton(u),
                            op: PrimOp::FloatUnbox,
                            args: singleton(x),
                            fail: None,
                        });
                        out.push(SsaInstr::Prim {
                            dsts: singleton(d),
                            op: PrimOp::FloatTrunc { mod_atom, fun_atom },
                            args: singleton(u),
                            fail,
                        });
                        n += 1;
                    }
                    None => out.push(old[i].clone()),
                }
                i += 1;
            }
            p.functions[fi].blocks[b].instrs = out;
        }
        b += 1;
    }
    n
}

/// `(operand, result, fail, mod_atom, fun_atom)` of a `trunc/1` whose operand is certainly
/// a float.
#[allow(clippy::type_complexity)]
fn trunc_operand(
    i: &SsaInstr,
    cf: &BitSet,
    fx: &Facts,
    fi: usize,
) -> Option<(ValId, ValId, Option<crate::ssa::BlockId>, u32, u32)> {
    match i {
        SsaInstr::Prim {
            dsts,
            op:
                PrimOp::Bif {
                    bif: InlineBif::Trunc,
                    mod_atom,
                    fun_atom,
                },
            args,
            fail,
        } => {
            if dsts.len() == 1 && args.len() == 1 && certain_float(cf, fx, fi, args[0]) {
                Some((args[0], dsts[0], *fail, *mod_atom, *fun_atom))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn classify_bit_prim(
    f: &SsaFunction,
    fx: &Facts,
    fi: usize,
    op: &PrimOp,
    args: &[ValId],
    fail: Option<BlockId>,
) -> Kind {
    if fail.is_some() {
        return Kind::No;
    }
    let mut k = 0;
    while k < args.len() {
        if f.val_types[args[k].0 as usize] != ValType::Term {
            return Kind::No;
        }
        k += 1;
    }
    match op {
        PrimOp::Bif { bif, .. } => match bif {
            InlineBif::Band if args.len() == 2 && int_fact(fx, fi, args[0]) && int_fact(fx, fi, args[1]) => {
                Kind::BitBin(IntBitOp::Band, args[0], args[1])
            }
            InlineBif::Bor if args.len() == 2 && int_fact(fx, fi, args[0]) && int_fact(fx, fi, args[1]) => {
                Kind::BitBin(IntBitOp::Bor, args[0], args[1])
            }
            InlineBif::Bxor if args.len() == 2 && int_fact(fx, fi, args[0]) && int_fact(fx, fi, args[1]) => {
                Kind::BitBin(IntBitOp::Bxor, args[0], args[1])
            }
            InlineBif::Bnot if args.len() == 1 && int_fact(fx, fi, args[0]) => {
                Kind::BitUn(IntBitOp::Bnot, args[0])
            }
            InlineBif::Bsl | InlineBif::Bsr if args.len() == 2 && int_fact(fx, fi, args[0]) => {
                let is_left = matches!(bif, InlineBif::Bsl);
                match facts::int_range(fx.val(fi, args[1])) {
                    Some((k, k2)) if k == k2 => {
                        let sh = if is_left { k } else { -k };
                        if sh <= 0 {
                            let r = if -sh > 63 { 63u8 } else { (-sh) as u8 };
                            Kind::BitUn(IntBitOp::Sar(r), args[0])
                        } else if sh <= 59
                            && facts::int_range(facts::shift_fact(
                                fx.val(fi, args[0]),
                                fx.val(fi, args[1]),
                                is_left,
                            ))
                            .is_some()
                        {
                            Kind::BitUn(IntBitOp::Shl(sh as u8), args[0])
                        } else {
                            Kind::No
                        }
                    }
                    _ => Kind::No,
                }
            }
            InlineBif::Div | InlineBif::Rem
                if args.len() == 2 && int_fact(fx, fi, args[0]) =>
            {
                match facts::int_range(fx.val(fi, args[1])) {
                    Some((lo, hi)) if lo > 0 || hi < 0 => {
                        if matches!(bif, InlineBif::Div) {
                            Kind::Div(args[0], args[1])
                        } else {
                            Kind::Rem(args[0], args[1])
                        }
                    }
                    _ => Kind::No,
                }
            }
            _ => Kind::No,
        },
        _ => Kind::No,
    }
}

fn is_leaf_fix_instr(ins: &SsaInstr) -> bool {
    matches!(
        ins,
        SsaInstr::Prim {
            op: PrimOp::BsGet {
                kind: crate::ssa::BsKind::Integer,
                ..
            } | PrimOp::Bif {
                bif: InlineBif::TupleSize | InlineBif::ByteSize | InlineBif::BitSize,
                ..
            },
            ..
        }
    )
}

fn classify_int_value(
    f: &SsaFunction, fx: &Facts, fi: usize, value: usize, defs: &[DefSite], g: &cfg::Cfg,
    edges: &[Vec<(u32, u32)>],
) -> Kind {
    if f.val_types[value] != ValType::Term {
        return Kind::No;
    }
    match &defs[value] {
        DefSite::Instr { block, idx } => {
            let ins = &f.blocks[*block as usize].instrs[*idx as usize];
            match ins {
                SsaInstr::BoxI64 { src, .. } => Kind::Box(*src),
                SsaInstr::ConstSmall { val, .. } => Kind::Const(*val),
                SsaInstr::Add { lhs, rhs, overflow: None, .. } => arith(fx, fi, 0, *lhs, *rhs),
                SsaInstr::Sub { lhs, rhs, overflow: None, .. } => arith(fx, fi, 1, *lhs, *rhs),
                SsaInstr::Mul { lhs, rhs, overflow: None, .. } => arith(fx, fi, 2, *lhs, *rhs),
                SsaInstr::Prim { op, args, fail, .. } => {
                    let k = classify_bit_prim(f, fx, fi, op, args, *fail);
                    if k != Kind::No {
                        k
                    } else if is_leaf_fix_instr(ins) && int_fact(fx, fi, ValId(value as u32)) {
                        Kind::Fix
                    } else {
                        Kind::No
                    }
                }
                _ => Kind::No,
            }
        }
        DefSite::Param { block, .. } => {
            let block = *block as usize;
            if block != 0 && g.reachable(block) && !edges[block].is_empty() {
                Kind::Param
            } else if block == 0 && int_fact(fx, fi, ValId(value as u32)) {
                Kind::Fix
            } else {
                Kind::No
            }
        }
        _ => Kind::No,
    }
}

#[allow(clippy::mem_replace_with_default)]
fn unbox_ints(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let nv0 = p.functions[fi].val_types.len();
    let defs = cfg::def_sites(&p.functions[fi]);
    let edges = rewrite::in_edges(&p.functions[fi]);
    let g = cfg::build(&p.functions[fi]);
    let mut kind: Vec<Kind> = Vec::new();
    kind.resize(nv0, Kind::No);
    {
        let f = &p.functions[fi];
        let mut v = 0;
        while v < nv0 {
            kind[v] = classify_int_value(f, fx, fi, v, &defs, &g, &edges);
            v += 1;
        }
    }
    // Greatest fixpoint: drop arith whose operands are not CU, params with a non-CU arg.
    let mut cu = BitSet::new(nv0);
    let mut v = 0;
    while v < nv0 {
        if kind[v] != Kind::No {
            cu.insert(v);
        }
        v += 1;
    }
    let mut changed = true;
    while changed {
        changed = false;
        v = 0;
        while v < nv0 {
            if cu.contains(v) {
                let keep = match kind[v] {
                    Kind::Arith(_, l, r)
                    | Kind::Div(l, r)
                    | Kind::Rem(l, r)
                    | Kind::BitBin(_, l, r) => {
                        cu.contains(l.0 as usize) && cu.contains(r.0 as usize)
                    }
                    Kind::BitUn(_, x) => cu.contains(x.0 as usize),
                    Kind::Param => {
                        let (block, idx) = match defs[v] {
                            DefSite::Param { block, idx } => (block, idx),
                            _ => (0, 0),
                        };
                        let es = &edges[block as usize];
                        let mut ok = true;
                        let mut e = 0;
                        while e < es.len() {
                            match rewrite::edge_arg(
                                &p.functions[fi],
                                es[e].0,
                                es[e].1,
                                idx as usize,
                            ) {
                                Some(a) => {
                                    if !cu.contains(a.0 as usize) {
                                        ok = false;
                                    }
                                }
                                None => ok = false,
                            }
                            e += 1;
                        }
                        ok
                    }
                    _ => true,
                };
                if !keep {
                    cu.clear_bit(v);
                    changed = true;
                }
            }
            v += 1;
        }
    }
    // Only worth it when some phi or arithmetic/bitwise op is involved.
    let mut interesting = false;
    v = 0;
    while v < nv0 {
        if cu.contains(v)
            && matches!(
                kind[v],
                Kind::Param
                    | Kind::Arith(..)
                    | Kind::Div(..)
                    | Kind::Rem(..)
                    | Kind::BitBin(..)
                    | Kind::BitUn(..)
            )
        {
            interesting = true;
        }
        v += 1;
    }
    if !interesting {
        return 0;
    }
    // Keep `Kind::Fix` values only when an unboxed op or param actually consumes them.
    let mut used_fix = BitSet::new(nv0);
    let mut any_unreach = false;
    v = 0;
    while v < nv0 {
        if cu.contains(v) {
            match kind[v] {
                Kind::Div(l, r) | Kind::Rem(l, r) => {
                    any_unreach = true;
                    if kind[l.0 as usize] == Kind::Fix {
                        used_fix.insert(l.0 as usize);
                    }
                    if kind[r.0 as usize] == Kind::Fix {
                        used_fix.insert(r.0 as usize);
                    }
                }
                Kind::Arith(_, l, r) | Kind::BitBin(_, l, r) => {
                    if kind[l.0 as usize] == Kind::Fix {
                        used_fix.insert(l.0 as usize);
                        any_unreach = true;
                    }
                    if kind[r.0 as usize] == Kind::Fix {
                        used_fix.insert(r.0 as usize);
                        any_unreach = true;
                    }
                }
                Kind::BitUn(_, x) => {
                    if kind[x.0 as usize] == Kind::Fix {
                        used_fix.insert(x.0 as usize);
                        any_unreach = true;
                    }
                }
                Kind::Param => {
                    if let DefSite::Param { block, idx } = defs[v] {
                        let es = &edges[block as usize];
                        let mut e = 0;
                        while e < es.len() {
                            if let Some(a) = rewrite::edge_arg(
                                &p.functions[fi],
                                es[e].0,
                                es[e].1,
                                idx as usize,
                            ) {
                                if kind[a.0 as usize] == Kind::Fix {
                                    used_fix.insert(a.0 as usize);
                                    any_unreach = true;
                                }
                            }
                            e += 1;
                        }
                    }
                }
                _ => {}
            }
        }
        v += 1;
    }
    v = 0;
    while v < nv0 {
        if cu.contains(v) && kind[v] == Kind::Fix && !used_fix.contains(v) {
            cu.clear_bit(v);
        }
        v += 1;
    }
    // Allocate shadows.
    let mut shadow: Vec<ValId> = Vec::new();
    shadow.resize(nv0, ValId(u32::MAX));
    v = 0;
    while v < nv0 {
        if cu.contains(v) {
            shadow[v] = match kind[v] {
                Kind::Box(x) => x,
                _ => {
                    let fact = fx.val(fi, ValId(v as u32));
                    rewrite::new_val(&mut p.functions[fi], fx, fi, ValType::I64, fact)
                }
            };
        }
        v += 1;
    }
    let f = &mut p.functions[fi];
    let nb = f.blocks.len();
    let unreach_blk = if any_unreach {
        let id = BlockId(nb as u32);
        f.blocks.push(SsaBlock {
            id,
            params: Vec::new(),
            instrs: Vec::new(),
            term: SsaTerm::Unreachable,
        });
        id
    } else {
        BlockId(0)
    };
    let mut n: u32 = 0;
    // Rewrite instructions.
    let mut b = 0;
    while b < nb {
        let old = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
        let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 2);
        // Re-box unboxed params at block start (or unbox entry `Kind::Fix` params).
        let ps = f.blocks[b].params.clone();
        let mut newp: Vec<ValId> = Vec::with_capacity(ps.len());
        let mut q = 0;
        while q < ps.len() {
            let pv = ps[q].0 as usize;
            if pv < nv0 && cu.contains(pv) && kind[pv] == Kind::Param {
                newp.push(shadow[pv]);
                out.push(SsaInstr::BoxI64 {
                    dst: ps[q],
                    src: shadow[pv],
                });
                n += 1;
            } else {
                newp.push(ps[q]);
                if pv < nv0 && cu.contains(pv) && kind[pv] == Kind::Fix {
                    out.push(SsaInstr::UnboxI64 {
                        dst: shadow[pv],
                        src: ps[q],
                        fail: unreach_blk,
                    });
                }
            }
            q += 1;
        }
        f.blocks[b].params = newp;
        let mut i = 0;
        while i < old.len() {
            let mut handled = false;
            let mut ds: Vec<ValId> = Vec::new();
            super::ir::instr_defs(&old[i], &mut ds);
            if ds.len() == 1 {
                let d = ds[0].0 as usize;
                if d < nv0 && cu.contains(d) {
                    match kind[d] {
                        Kind::Fix => {
                            out.push(old[i].clone());
                            out.push(SsaInstr::UnboxI64 {
                                dst: shadow[d],
                                src: ds[0],
                                fail: unreach_blk,
                            });
                            handled = true;
                        }
                        Kind::Const(c) => {
                            out.push(old[i].clone());
                            out.push(SsaInstr::ConstSmall {
                                dst: shadow[d],
                                val: c,
                            });
                            handled = true;
                        }
                        Kind::Arith(op, l, r) => {
                            let (sl, sr) = (shadow[l.0 as usize], shadow[r.0 as usize]);
                            let ni = if op == 0 {
                                SsaInstr::Add {
                                    dst: shadow[d],
                                    lhs: sl,
                                    rhs: sr,
                                    overflow: None,
                                }
                            } else if op == 1 {
                                SsaInstr::Sub {
                                    dst: shadow[d],
                                    lhs: sl,
                                    rhs: sr,
                                    overflow: None,
                                }
                            } else {
                                SsaInstr::Mul {
                                    dst: shadow[d],
                                    lhs: sl,
                                    rhs: sr,
                                    overflow: None,
                                }
                            };
                            out.push(ni);
                            out.push(SsaInstr::BoxI64 {
                                dst: ds[0],
                                src: shadow[d],
                            });
                            handled = true;
                            n += 1;
                        }
                        Kind::Div(l, r) => {
                            let (sl, sr) = (shadow[l.0 as usize], shadow[r.0 as usize]);
                            out.push(SsaInstr::IntDiv {
                                dst: shadow[d],
                                lhs: sl,
                                rhs: sr,
                                fail: unreach_blk,
                            });
                            out.push(SsaInstr::BoxI64 {
                                dst: ds[0],
                                src: shadow[d],
                            });
                            handled = true;
                            n += 1;
                        }
                        Kind::Rem(l, r) => {
                            let (sl, sr) = (shadow[l.0 as usize], shadow[r.0 as usize]);
                            out.push(SsaInstr::IntRem {
                                dst: shadow[d],
                                lhs: sl,
                                rhs: sr,
                                fail: unreach_blk,
                            });
                            out.push(SsaInstr::BoxI64 {
                                dst: ds[0],
                                src: shadow[d],
                            });
                            handled = true;
                            n += 1;
                        }
                        Kind::BitBin(bop, l, r) => {
                            let (sl, sr) = (shadow[l.0 as usize], shadow[r.0 as usize]);
                            out.push(SsaInstr::Prim {
                                dsts: singleton(shadow[d]),
                                op: PrimOp::IntBitOp(bop),
                                args: pair(sl, sr),
                                fail: None,
                            });
                            out.push(SsaInstr::BoxI64 {
                                dst: ds[0],
                                src: shadow[d],
                            });
                            handled = true;
                            n += 1;
                        }
                        Kind::BitUn(bop, x) => {
                            let sx = shadow[x.0 as usize];
                            out.push(SsaInstr::Prim {
                                dsts: singleton(shadow[d]),
                                op: PrimOp::IntBitOp(bop),
                                args: singleton(sx),
                                fail: None,
                            });
                            out.push(SsaInstr::BoxI64 {
                                dst: ds[0],
                                src: shadow[d],
                            });
                            handled = true;
                            n += 1;
                        }
                        _ => {}
                    }
                }
            }
            if !handled {
                out.push(old[i].clone());
            }
            i += 1;
        }
        f.blocks[b].instrs = out;
        b += 1;
    }
    // Rewrite edge arguments for unboxed params.
    let mut masks: Vec<Vec<bool>> = Vec::with_capacity(nb);
    b = 0;
    while b < nb {
        let mut m: Vec<bool> = Vec::new();
        m.resize(edge_len(&edges, f, b), false);
        masks.push(m);
        b += 1;
    }
    v = 0;
    while v < nv0 {
        if cu.contains(v) && kind[v] == Kind::Param {
            if let DefSite::Param { block, idx } = defs[v] {
                let m = &mut masks[block as usize];
                if (idx as usize) >= m.len() {
                    m.resize(idx as usize + 1, false);
                }
                m[idx as usize] = true;
            }
        }
        v += 1;
    }
    b = 0;
    while b < nb {
        remap_terminator(&mut f.blocks[b].term, &masks, &shadow);
        b += 1;
    }
    n
}

fn arith(fx: &Facts, fi: usize, op: u8, l: ValId, r: ValId) -> Kind {
    let (lf, rf) = (fx.val(fi, l), fx.val(fi, r));
    match (facts::int_range(lf), facts::int_range(rf)) {
        (Some(a), Some(b)) => {
            if int_fact(fx, fi, l)
                && int_fact(fx, fi, r)
                && facts::arith_interval(op, a, b).is_some()
            {
                Kind::Arith(op, l, r)
            } else {
                Kind::No
            }
        }
        _ => Kind::No,
    }
}

fn edge_len(_edges: &[Vec<(u32, u32)>], f: &crate::ssa::SsaFunction, b: usize) -> usize {
    f.blocks[b].params.len()
}

fn remap_terminator(term: &mut crate::ssa::SsaTerm, masks: &[Vec<bool>], shadow: &[ValId]) {
    let mut arms = Vec::new();
    super::ir::term_arms(term, &mut arms);
    let mut i = 0;
    while i < arms.len() {
        let (arm, target) = arms[i];
        if let Some(args) = super::ir::arm_args_mut(term, arm) {
            *args = remap_args(&masks[target.0 as usize], args, shadow);
        }
        i += 1;
    }
}

fn remap_args(mask: &[bool], args: &[ValId], shadow: &[ValId]) -> Vec<ValId> {
    let mut out = Vec::with_capacity(args.len());
    let mut k = 0;
    while k < args.len() {
        if k < mask.len() && mask[k] {
            out.push(shadow[args[k].0 as usize]);
        } else {
            out.push(args[k]);
        }
        k += 1;
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FKind {
    No,
    Box(ValId),
    Lit(u64),
    Param,
}

/// Syntactic float kinds of every value of `f` (see the module documentation) and the
/// greatest-fixpoint set of *certainly float* (CF) values.
fn float_kinds(f: &SsaFunction, lits: &[LitNode]) -> (Vec<FKind>, BitSet) {
    let nv0 = f.val_types.len();
    let defs = cfg::def_sites(f);
    let edges = rewrite::in_edges(f);
    let g = cfg::build(f);
    let mut kind: Vec<FKind> = Vec::new();
    kind.resize(nv0, FKind::No);
    let mut v = 0;
    while v < nv0 {
        if f.val_types[v] == ValType::Term {
            kind[v] = match defs[v] {
                DefSite::Instr { block, idx } => {
                    match &f.blocks[block as usize].instrs[idx as usize] {
                        SsaInstr::Prim {
                            op: PrimOp::FloatBox,
                            args,
                            dsts,
                            fail: None,
                        } => {
                            if args.len() == 1 && dsts.len() == 1 {
                                FKind::Box(args[0])
                            } else {
                                FKind::No
                            }
                        }
                        SsaInstr::ConstFloatBits { bits, .. } => FKind::Lit(*bits),
                        SsaInstr::ConstLiteral { lit, .. } => match lits.get(*lit as usize) {
                            Some(LitNode::FloatBits(bits)) => FKind::Lit(*bits),
                            _ => FKind::No,
                        },
                        _ => FKind::No,
                    }
                }
                DefSite::Param { block, .. } => {
                    if block != 0 && g.reachable(block as usize) && !edges[block as usize].is_empty()
                    {
                        FKind::Param
                    } else {
                        FKind::No
                    }
                }
                _ => FKind::No,
            };
        }
        v += 1;
    }
    // Greatest fixpoint: a parameter stays CF only if every incoming argument is CF.
    let mut cf = BitSet::new(nv0);
    v = 0;
    while v < nv0 {
        if kind[v] != FKind::No {
            cf.insert(v);
        }
        v += 1;
    }
    let mut changed = true;
    while changed {
        changed = false;
        v = 0;
        while v < nv0 {
            if cf.contains(v) && kind[v] == FKind::Param {
                let (block, idx) = match defs[v] {
                    DefSite::Param { block, idx } => (block, idx),
                    _ => (0, 0),
                };
                let es = &edges[block as usize];
                let mut ok = true;
                let mut e = 0;
                while e < es.len() {
                    match rewrite::edge_arg(f, es[e].0, es[e].1, idx as usize) {
                        Some(a) => {
                            if !cf.contains(a.0 as usize) {
                                ok = false;
                            }
                        }
                        None => ok = false,
                    }
                    e += 1;
                }
                if !ok {
                    cf.clear_bit(v);
                    changed = true;
                }
            }
            v += 1;
        }
    }
    (kind, cf)
}

/// Values of `f` that are certainly boxed floats whenever they are defined: `FloatBox`
/// results, float constants and block parameters fed only by such values (no fact needed).
pub fn float_certain(f: &SsaFunction, lits: &[LitNode]) -> BitSet {
    float_kinds(f, lits).1
}

#[allow(clippy::mem_replace_with_default)]
pub fn unbox_floats(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    let nv0 = p.functions[fi].val_types.len();
    let defs = cfg::def_sites(&p.functions[fi]);
    let (kind, cf) = float_kinds(&p.functions[fi], &p.literals);
    let mut interesting = false;
    let mut v = 0;
    while v < nv0 {
        if cf.contains(v) && kind[v] == FKind::Param {
            interesting = true;
        }
        v += 1;
    }
    if !interesting {
        return 0;
    }
    // Shadows: the boxed operand, a new F64 constant, or a new F64 parameter.
    let mut shadow: Vec<ValId> = Vec::new();
    shadow.resize(nv0, ValId(u32::MAX));
    v = 0;
    while v < nv0 {
        if cf.contains(v) {
            shadow[v] = match kind[v] {
                FKind::Box(x) => x,
                _ => rewrite::new_val(&mut p.functions[fi], fx, fi, ValType::F64, ValFact::Float),
            };
        }
        v += 1;
    }
    let f = &mut p.functions[fi];
    let mut n: u32 = 0;
    let nb = f.blocks.len();
    let mut b = 0;
    while b < nb {
        let old = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
        let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 2);
        let ps = f.blocks[b].params.clone();
        let mut newp: Vec<ValId> = Vec::with_capacity(ps.len());
        let mut q = 0;
        while q < ps.len() {
            let pv = ps[q].0 as usize;
            if pv < nv0 && cf.contains(pv) && kind[pv] == FKind::Param {
                newp.push(shadow[pv]);
                out.push(SsaInstr::Prim {
                    dsts: singleton(ps[q]),
                    op: PrimOp::FloatBox,
                    args: singleton(shadow[pv]),
                    fail: None,
                });
                n += 1;
            } else {
                newp.push(ps[q]);
            }
            q += 1;
        }
        f.blocks[b].params = newp;
        let mut i = 0;
        while i < old.len() {
            out.push(old[i].clone());
            let mut ds: Vec<ValId> = Vec::new();
            super::ir::instr_defs(&old[i], &mut ds);
            if ds.len() == 1 {
                let d = ds[0].0 as usize;
                if d < nv0 && cf.contains(d) {
                    if let FKind::Lit(bits) = kind[d] {
                        out.push(SsaInstr::ConstFloatBits {
                            dst: shadow[d],
                            bits,
                        });
                    }
                }
            }
            i += 1;
        }
        f.blocks[b].instrs = out;
        b += 1;
    }
    let mut masks: Vec<Vec<bool>> = Vec::with_capacity(nb);
    b = 0;
    while b < nb {
        let mut m: Vec<bool> = Vec::new();
        m.resize(f.blocks[b].params.len(), false);
        masks.push(m);
        b += 1;
    }
    v = 0;
    while v < nv0 {
        if cf.contains(v) && kind[v] == FKind::Param {
            if let DefSite::Param { block, idx } = defs[v] {
                let m = &mut masks[block as usize];
                if (idx as usize) < m.len() {
                    m[idx as usize] = true;
                }
            }
        }
        v += 1;
    }
    b = 0;
    while b < nb {
        remap_terminator(&mut f.blocks[b].term, &masks, &shadow);
        b += 1;
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssa::{BsKind, CallConv, FuncId, SsaBlock, SsaTerm};
    use crate::witness::ProgramWitness;
    use alloc::string::String;
    use alloc::vec;

    #[test]
    fn work_loop_bitwise_specializes_and_compiles_both_arches() {
        // Mirrors GatewayMesh.work_loop(H, I, Iters):
        //   when I >= Iters -> H;
        //   else -> T = (H * 1664525 + 1013904223) band 0xFFFFFFFF,
        //           H2 = ((T bxor (H bsr 13)) bxor (I band 0xFFFFFFFF)) band 0xFFFFFFFF,
        //           work_loop(H2, I + 1, Iters).
        let atom_table = vec![
            String::from("erlang"),
            String::from("band"),
            String::from("bxor"),
            String::from("bsr"),
            String::from("work_loop"),
        ];
        let mut val_types = Vec::new();
        val_types.resize(20, ValType::Term);
        val_types[5] = ValType::Bool;
        let prog = SsaProgram {
            atom_table,
            literals: Vec::new(),
            records: Vec::new(),
            functions: vec![SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 4,
                arity: 3,
                conv: CallConv::Boxed,
                param_types: vec![ValType::Term, ValType::Term, ValType::Term],
                ret_types: vec![ValType::Term],
                val_types,
                blocks: vec![
                    SsaBlock {
                        id: BlockId(0),
                        params: vec![ValId(0), ValId(1), ValId(2)],
                        instrs: vec![],
                        term: SsaTerm::Jump {
                            target: BlockId(1),
                            args: vec![ValId(0), ValId(1)],
                        },
                    },
                    SsaBlock {
                        id: BlockId(1),
                        params: vec![ValId(3), ValId(4)],
                        instrs: vec![
                            SsaInstr::RedsCheck { cost: 1 },
                            SsaInstr::CmpLt {
                                dst: ValId(5),
                                lhs: ValId(4),
                                rhs: ValId(2),
                            },
                        ],
                        term: SsaTerm::Branch {
                            cond: ValId(5),
                            then_bb: BlockId(2),
                            then_args: vec![],
                            else_bb: BlockId(3),
                            else_args: vec![],
                        },
                    },
                    SsaBlock {
                        id: BlockId(2),
                        params: vec![],
                        instrs: vec![
                            SsaInstr::ConstSmall { dst: ValId(6), val: 1_664_525 },
                            SsaInstr::Mul { dst: ValId(7), lhs: ValId(3), rhs: ValId(6), overflow: None },
                            SsaInstr::ConstSmall { dst: ValId(8), val: 1_013_904_223 },
                            SsaInstr::Add { dst: ValId(9), lhs: ValId(7), rhs: ValId(8), overflow: None },
                            SsaInstr::ConstSmall { dst: ValId(10), val: 0xFFFF_FFFF },
                            SsaInstr::Prim {
                                dsts: vec![ValId(11)],
                                op: PrimOp::Bif { bif: InlineBif::Band, mod_atom: 0, fun_atom: 1 },
                                args: vec![ValId(9), ValId(10)],
                                fail: None,
                            },
                            SsaInstr::ConstSmall { dst: ValId(12), val: 13 },
                            SsaInstr::Prim {
                                dsts: vec![ValId(13)],
                                op: PrimOp::Bif { bif: InlineBif::Bsr, mod_atom: 0, fun_atom: 3 },
                                args: vec![ValId(3), ValId(12)],
                                fail: None,
                            },
                            SsaInstr::Prim {
                                dsts: vec![ValId(14)],
                                op: PrimOp::Bif { bif: InlineBif::Bxor, mod_atom: 0, fun_atom: 2 },
                                args: vec![ValId(11), ValId(13)],
                                fail: None,
                            },
                            SsaInstr::Prim {
                                dsts: vec![ValId(15)],
                                op: PrimOp::Bif { bif: InlineBif::Band, mod_atom: 0, fun_atom: 1 },
                                args: vec![ValId(4), ValId(10)],
                                fail: None,
                            },
                            SsaInstr::Prim {
                                dsts: vec![ValId(16)],
                                op: PrimOp::Bif { bif: InlineBif::Bxor, mod_atom: 0, fun_atom: 2 },
                                args: vec![ValId(14), ValId(15)],
                                fail: None,
                            },
                            SsaInstr::Prim {
                                dsts: vec![ValId(17)],
                                op: PrimOp::Bif { bif: InlineBif::Band, mod_atom: 0, fun_atom: 1 },
                                args: vec![ValId(16), ValId(10)],
                                fail: None,
                            },
                            SsaInstr::ConstSmall { dst: ValId(18), val: 1 },
                            SsaInstr::Add { dst: ValId(19), lhs: ValId(4), rhs: ValId(18), overflow: None },
                        ],
                        term: SsaTerm::Jump {
                            target: BlockId(1),
                            args: vec![ValId(17), ValId(19)],
                        },
                    },
                    SsaBlock {
                        id: BlockId(3),
                        params: vec![],
                        instrs: vec![],
                        term: SsaTerm::Return(vec![ValId(3)]),
                    },
                ],
            }],
            exports: vec![],
            on_load: vec![],
        };
        let (opt_p, st) = crate::opt::optimize_program_with_stats(&prog, &ProgramWitness::default())
            .expect("optimize");
        assert!(!st.fell_back, "optimizer fell back");
        assert!(st.spec_loops >= 1, "work_loop should specialize: {st:?}");
        crate::opt::wf::check_program(&opt_p).expect("wf::check_program");

        // Function 0's specialized fast loop must have zero PrimOp::Bif bitwise ops
        // and must contain unboxed IntBitOp instructions.
        let f0 = &opt_p.functions[0];
        let mut bit_ops = 0usize;
        let mut bif_ops = 0usize;
        for blk in &f0.blocks {
            for ins in &blk.instrs {
                if let SsaInstr::Prim { op, .. } = ins {
                    match op {
                        PrimOp::IntBitOp(_) => bit_ops += 1,
                        PrimOp::Bif { .. } => bif_ops += 1,
                        _ => {}
                    }
                }
            }
        }
        assert!(bit_ops >= 4, "expected unboxed IntBitOp in work_loop, got {bit_ops}");
        assert_eq!(bif_ops, 0, "expected zero dynamic bitwise BIFs in fast work_loop");

        // Verify native codegen & regalloc succeed on both x86-64 and AArch64.
        for target in [crate::Target::LinuxX86_64, crate::Target::LinuxAArch64] {
            let low = crate::lower_rt::lower_program(&opt_p, target).expect("lower_rt");
            let mp = crate::mach::select_and_validate(&low, target, &Vec::new()).expect("mach");
            let enc = crate::encode::encode_program(&mp, target).expect("encode");
            assert!(!enc.text.is_empty());
        }
    }

    #[test]
    fn fnv32_loop_unboxes_with_bs_get_fixnum() {
        // Mirrors fnv32_loop(<<b, rest::binary>>, h):
        //   h starts at 2_166_136_261, b is 8-bit unsigned BsGet,
        //   h2 = (bxor(h, b) * 16_777_619) band 0xFFFFFFFF.
        let atom_table = vec![
            String::from("erlang"),
            String::from("band"),
            String::from("bxor"),
            String::from("fnv32"),
        ];
        let mut val_types = Vec::new();
        val_types.resize(12, ValType::Term);
        val_types[4] = ValType::Bool;
        let prog = SsaProgram {
            atom_table,
            literals: Vec::new(),
            records: Vec::new(),
            functions: vec![SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 3,
                arity: 1,
                conv: CallConv::Boxed,
                param_types: vec![ValType::Term],
                ret_types: vec![ValType::Term],
                val_types,
                blocks: vec![
                    SsaBlock {
                        id: BlockId(0),
                        params: vec![ValId(0)],
                        instrs: vec![
                            SsaInstr::Prim {
                                dsts: vec![ValId(1)],
                                op: PrimOp::BsStartMatch,
                                args: vec![ValId(0)],
                                fail: None,
                            },
                            SsaInstr::ConstSmall { dst: ValId(2), val: 2_166_136_261 },
                        ],
                        term: SsaTerm::Jump {
                            target: BlockId(1),
                            args: vec![ValId(2)],
                        },
                    },
                    SsaBlock {
                        id: BlockId(1),
                        params: vec![ValId(3)],
                        instrs: vec![
                            SsaInstr::RedsCheck { cost: 1 },
                            SsaInstr::Prim {
                                dsts: vec![ValId(4)],
                                op: PrimOp::BsEnsureAtLeast { bits: 8, unit: 1 },
                                args: vec![ValId(1)],
                                fail: None,
                            },
                        ],
                        term: SsaTerm::Branch {
                            cond: ValId(4),
                            then_bb: BlockId(2),
                            then_args: vec![],
                            else_bb: BlockId(3),
                            else_args: vec![],
                        },
                    },
                    SsaBlock {
                        id: BlockId(2),
                        params: vec![],
                        instrs: vec![
                            SsaInstr::ConstSmall { dst: ValId(5), val: 8 },
                            SsaInstr::Prim {
                                dsts: vec![ValId(6)],
                                op: PrimOp::BsGet { kind: BsKind::Integer, unit: 1, flags: 0 },
                                args: vec![ValId(1), ValId(5)],
                                fail: None,
                            },
                            SsaInstr::Prim {
                                dsts: vec![ValId(7)],
                                op: PrimOp::Bif { bif: InlineBif::Bxor, mod_atom: 0, fun_atom: 2 },
                                args: vec![ValId(3), ValId(6)],
                                fail: None,
                            },
                            SsaInstr::ConstSmall { dst: ValId(8), val: 16_777_619 },
                            SsaInstr::Mul { dst: ValId(9), lhs: ValId(7), rhs: ValId(8), overflow: None },
                            SsaInstr::ConstSmall { dst: ValId(10), val: 0xFFFF_FFFF },
                            SsaInstr::Prim {
                                dsts: vec![ValId(11)],
                                op: PrimOp::Bif { bif: InlineBif::Band, mod_atom: 0, fun_atom: 1 },
                                args: vec![ValId(9), ValId(10)],
                                fail: None,
                            },
                        ],
                        term: SsaTerm::Jump {
                            target: BlockId(1),
                            args: vec![ValId(11)],
                        },
                    },
                    SsaBlock {
                        id: BlockId(3),
                        params: vec![],
                        instrs: vec![],
                        term: SsaTerm::Return(vec![ValId(3)]),
                    },
                ],
            }],
            exports: vec![],
            on_load: vec![],
        };
        let (opt_p, st) = crate::opt::optimize_program_with_stats(&prog, &ProgramWitness::default())
            .expect("optimize");
        assert!(!st.fell_back, "optimizer fell back");
        assert!(st.unboxed >= 3, "fnv32_loop should unbox statically: {st:?}");
        crate::opt::wf::check_program(&opt_p).expect("wf::check_program");

        let f0 = &opt_p.functions[0];
        let mut bit_ops = 0usize;
        let mut bif_ops = 0usize;
        for blk in &f0.blocks {
            for ins in &blk.instrs {
                if let SsaInstr::Prim { op, .. } = ins {
                    match op {
                        PrimOp::IntBitOp(_) => bit_ops += 1,
                        PrimOp::Bif { .. } => bif_ops += 1,
                        _ => {}
                    }
                }
            }
        }
        assert!(bit_ops >= 2, "expected unboxed IntBitOp in fnv32_loop, got {bit_ops}");
        assert_eq!(bif_ops, 0, "expected zero dynamic bitwise BIFs in fnv32_loop");
    }
}
