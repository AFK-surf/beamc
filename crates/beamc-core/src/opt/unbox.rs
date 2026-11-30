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

use super::cfg::{self, DefSite};
use super::facts::{self, Facts};
use super::rewrite;
use super::util::BitSet;
use crate::ssa::{SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    No,
    Box(ValId),
    Const(i64),
    Arith(u8, ValId, ValId),
    Param,
}

fn int_fact(fx: &Facts, fi: usize, v: ValId) -> bool {
    facts::int_range(fx.val(fi, v)).is_some()
}

pub fn unbox(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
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
            if f.val_types[v] == ValType::Term {
                kind[v] = match defs[v] {
                    DefSite::Instr { block, idx } => {
                        match &f.blocks[block as usize].instrs[idx as usize] {
                            SsaInstr::BoxI64 { src, .. } => Kind::Box(*src),
                            SsaInstr::ConstSmall { val, .. } => Kind::Const(*val),
                            SsaInstr::Add {
                                lhs,
                                rhs,
                                overflow: None,
                                ..
                            } => arith(fx, fi, 0, *lhs, *rhs),
                            SsaInstr::Sub {
                                lhs,
                                rhs,
                                overflow: None,
                                ..
                            } => arith(fx, fi, 1, *lhs, *rhs),
                            SsaInstr::Mul {
                                lhs,
                                rhs,
                                overflow: None,
                                ..
                            } => arith(fx, fi, 2, *lhs, *rhs),
                            _ => Kind::No,
                        }
                    }
                    DefSite::Param { block, .. } => {
                        if block != 0
                            && g.reachable(block as usize)
                            && !edges[block as usize].is_empty()
                        {
                            Kind::Param
                        } else {
                            Kind::No
                        }
                    }
                    _ => Kind::No,
                };
            }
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
                    Kind::Arith(_, l, r) => cu.contains(l.0 as usize) && cu.contains(r.0 as usize),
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
    // Only worth it when some phi or arithmetic is involved.
    let mut interesting = false;
    v = 0;
    while v < nv0 {
        if cu.contains(v) && matches!(kind[v], Kind::Param | Kind::Arith(..)) {
            interesting = true;
        }
        v += 1;
    }
    if !interesting {
        return 0;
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
    let mut n: u32 = 0;
    // Rewrite instructions.
    let nb = f.blocks.len();
    let mut b = 0;
    while b < nb {
        let old = core::mem::take(&mut f.blocks[b].instrs);
        let mut out: Vec<SsaInstr> = Vec::with_capacity(old.len() + 2);
        // Re-box unboxed params at block start.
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
        let t = f.blocks[b].term.clone();
        let nt = match t {
            SsaTerm::Jump { target, args } => {
                let a = remap_args(&masks[target.0 as usize], &args, &shadow);
                SsaTerm::Jump { target, args: a }
            }
            SsaTerm::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            } => {
                let ta = remap_args(&masks[then_bb.0 as usize], &then_args, &shadow);
                let ea = remap_args(&masks[else_bb.0 as usize], &else_args, &shadow);
                SsaTerm::Branch {
                    cond,
                    then_bb,
                    then_args: ta,
                    else_bb,
                    else_args: ea,
                }
            }
            other => other,
        };
        f.blocks[b].term = nt;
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

fn edge_len(_edges: &[Vec<(u32, u8)>], f: &crate::ssa::SsaFunction, b: usize) -> usize {
    f.blocks[b].params.len()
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
