//! Loop-invariant code motion. Only *speculatable* instructions move: constants,
//! fixnum `BoxI64`, comparisons, unchecked `I64` arithmetic and `TupleGet` on a value whose
//! verified fact is a tuple of sufficient arity. Nothing that can raise, branch, yield
//! (`RedsCheck`), allocate, or touch the mailbox is ever hoisted, so every cycle keeps
//! its reduction check.

use super::cfg::{self, DefSite};
use super::facts::Facts;
use super::ir;
use super::rewrite;
use super::util::BitSet;
use crate::ssa::{BlockId, SsaBlock, SsaInstr, SsaProgram, SsaTerm, ValId, ValType};
use crate::witness::ValFact;
use alloc::vec::Vec;

fn speculatable(p: &SsaProgram, fi: usize, fx: &Facts, i: &SsaInstr) -> bool {
    let f = &p.functions[fi];
    match i {
        SsaInstr::ConstSmall { .. }
        | SsaInstr::ConstAtom { .. }
        | SsaInstr::ConstNil { .. }
        | SsaInstr::ConstFloatBits { .. }
        | SsaInstr::ConstLiteral { .. }
        | SsaInstr::CmpEq { .. }
        | SsaInstr::CmpLt { .. } => true,
        // A non-fixnum `BoxI64` allocates a bignum: only a proven fixnum is a pure tag.
        SsaInstr::BoxI64 { src, .. } => super::facts::int_range(fx.val(fi, *src)).is_some(),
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
        } => matches!(f.val_types[dst.0 as usize], ValType::I64),
        SsaInstr::TupleGet { tuple, idx, .. } => match fx.val(fi, *tuple) {
            ValFact::Tuple { arity } => *idx < arity,
            _ => false,
        },
        SsaInstr::Prim {
            dsts,
            op: crate::ssa::PrimOp::FloatFromTerm,
            args,
            fail: None,
        } if dsts.len() == 1 && args.len() == 1 => {
            let af = fx.val(fi, args[0]);
            super::facts::int_range(af).is_some() || af == ValFact::Float
        }
        SsaInstr::Prim {
            dsts,
            op: crate::ssa::PrimOp::FloatUnbox,
            args,
            fail: None,
        } if dsts.len() == 1 && args.len() == 1 => fx.val(fi, args[0]) == ValFact::Float,
        _ => false,
    }
}

fn only_jump_to(block: &SsaBlock, header: usize) -> bool {
    let jump_only =
        matches!(&block.term, SsaTerm::Jump { target, .. } if target.0 as usize == header);
    let mut side_exit = false;
    let mut i = 0;
    while i < block.instrs.len() {
        if let Some(target) = ir::instr_side_exit(&block.instrs[i]) {
            side_exit |= target.0 as usize == header;
        }
        i += 1;
    }
    jump_only && !side_exit
}

/// Find or create a preheader for loop header `h` with body `body`; returns its index.
pub fn preheader(
    p: &mut SsaProgram,
    fi: usize,
    fx: &mut Facts,
    h: usize,
    body: &BitSet,
) -> Option<usize> {
    let g = cfg::build(&p.functions[fi]);
    let mut outside: Vec<u32> = Vec::new();
    let mut k = 0;
    while k < g.preds[h].len() {
        let pr = g.preds[h][k];
        if !body.contains(pr as usize) && g.reachable(pr as usize) {
            outside.push(pr);
        }
        k += 1;
    }
    if outside.is_empty() {
        return None;
    }
    if outside.len() == 1 {
        let pr = outside[0] as usize;
        if only_jump_to(&p.functions[fi].blocks[pr], h) {
            return Some(pr);
        }
    }
    if h == 0 {
        // The function entry is a loop header (no explicit preheader possible without
        // changing the ABI block); skip.
        return None;
    }
    // Create a preheader block with fresh params forwarding to the header.
    let hp = p.functions[fi].blocks[h].params.clone();
    let mut np: Vec<ValId> = Vec::with_capacity(hp.len());
    k = 0;
    while k < hp.len() {
        let t = p.functions[fi].val_types[hp[k].0 as usize];
        let fact = fx.val(fi, hp[k]);
        let f = &mut p.functions[fi];
        np.push(rewrite::new_val(f, fx, fi, t, fact));
        k += 1;
    }
    let f = &mut p.functions[fi];
    let ph = f.blocks.len();
    f.blocks.push(SsaBlock {
        id: BlockId(ph as u32),
        params: np.clone(),
        instrs: Vec::new(),
        term: SsaTerm::Jump {
            target: BlockId(h as u32),
            args: np,
        },
    });
    k = 0;
    while k < outside.len() {
        let pr = outside[k] as usize;
        ir::term_retarget(
            &mut f.blocks[pr].term,
            BlockId(h as u32),
            BlockId(ph as u32),
        );
        let mut i = 0;
        while i < f.blocks[pr].instrs.len() {
            ir::instr_retarget(
                &mut f.blocks[pr].instrs[i],
                BlockId(h as u32),
                BlockId(ph as u32),
            );
            i += 1;
        }
        k += 1;
    }
    Some(ph)
}

/// Hoist invariants out of every natural loop (innermost first). Returns #hoisted.
pub fn licm(p: &mut SsaProgram, fi: usize, fx: &mut Facts) -> u32 {
    // Loop-free functions (no retreating edge in a DFS) have no natural loop: skip the
    // dominator tree (Track 10B).
    if !cfg::has_retreating_edge(&p.functions[fi]) {
        return 0;
    }
    rewrite::eliminate_trivial_phis(&mut p.functions[fi], fx, fi);
    let mut g = cfg::build(&p.functions[fi]);
    let mut loops = cfg::natural_loops(&p.functions[fi], &g);
    let headers = loops.headers.clone();
    let mut hoisted: u32 = 0;
    // `g` / `loops` describe the current function until a hoist changes it (Track 10B:
    // they were rebuilt for every header even when nothing moved).
    let mut dirty = false;
    let mut hk = headers.len();
    while hk > 0 {
        hk -= 1;
        let h = headers[hk] as usize;
        if dirty {
            g = cfg::build(&p.functions[fi]);
            loops = cfg::natural_loops(&p.functions[fi], &g);
            dirty = false;
        }
        let mut li = usize::MAX;
        let mut k = 0;
        while k < loops.headers.len() {
            if loops.headers[k] as usize == h {
                li = k;
            }
            k += 1;
        }
        if li != usize::MAX {
            let body = loops.bodies[li].clone();
            // Any candidates at all?
            let defs = cfg::def_sites(&p.functions[fi]);
            let mut moved = BitSet::new(p.functions[fi].val_types.len());
            let mut candidates: Vec<(u32, u32)> = Vec::new();
            let mut r = 0;
            while r < g.rpo.len() {
                let b = g.rpo[r] as usize;
                if body.contains(b) {
                    let f = &p.functions[fi];
                    let mut i = 0;
                    while i < f.blocks[b].instrs.len() {
                        let ins = &f.blocks[b].instrs[i];
                        if speculatable(p, fi, fx, ins)
                            && operands_invariant(&defs, &body, &moved, ins)
                        {
                            let mut ds: Vec<ValId> = Vec::new();
                            ir::instr_defs(ins, &mut ds);
                            let mut q = 0;
                            while q < ds.len() {
                                moved.insert(ds[q].0 as usize);
                                q += 1;
                            }
                            candidates.push((b as u32, i as u32));
                        }
                        i += 1;
                    }
                }
                r += 1;
            }
            if !candidates.is_empty() {
                if let Some(ph) = preheader(p, fi, fx, h, &body) {
                    dirty = true;
                    let f = &mut p.functions[fi];
                    let mut taken: Vec<SsaInstr> = Vec::with_capacity(candidates.len());
                    let mut c = 0;
                    while c < candidates.len() {
                        let (b, i) = candidates[c];
                        taken.push(core::mem::replace(
                            &mut f.blocks[b as usize].instrs[i as usize],
                            SsaInstr::RecvRemove,
                        ));
                        c += 1;
                    }
                    // Remove from their blocks (rebuild lists without the moved indices).
                    let mut b = 0;
                    while b < f.blocks.len() {
                        if body.contains(b) {
                            #[allow(clippy::mem_replace_with_default)]
                            let mut old = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
                            let mut keep = Vec::with_capacity(old.len());
                            let mut i = 0;
                            while i < old.len() {
                                let mut is_c = false;
                                let mut q = 0;
                                while q < candidates.len() {
                                    if candidates[q].0 as usize == b
                                        && candidates[q].1 as usize == i
                                    {
                                        is_c = true;
                                    }
                                    q += 1;
                                }
                                if !is_c {
                                    keep.push(core::mem::replace(&mut old[i], SsaInstr::RecvRemove));
                                }
                                i += 1;
                            }
                            f.blocks[b].instrs = keep;
                        }
                        b += 1;
                    }
                    let mut q = 0;
                    while q < taken.len() {
                        f.blocks[ph]
                            .instrs
                            .push(core::mem::replace(&mut taken[q], SsaInstr::RecvRemove));
                        q += 1;
                    }
                    hoisted += taken.len() as u32;
                }
            }
        }
    }
    hoisted
}

fn defined_in_loop(definition: &DefSite, body: &BitSet) -> bool {
    match *definition {
        DefSite::Param { block, .. } | DefSite::Instr { block, .. } => {
            body.contains(block as usize)
        }
        _ => true,
    }
}

fn operands_invariant(defs: &[DefSite], body: &BitSet, moved: &BitSet, i: &SsaInstr) -> bool {
    let mut uses: Vec<ValId> = Vec::new();
    ir::instr_uses(i, &mut uses);
    let mut ok = true;
    let mut k = 0;
    while k < uses.len() {
        let v = uses[k].0 as usize;
        if !moved.contains(v) && defined_in_loop(&defs[v], body) {
            ok = false;
        }
        k += 1;
    }
    ok
}
