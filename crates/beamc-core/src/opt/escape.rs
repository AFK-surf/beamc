//! Verified escape / uniqueness flags.
//!
//! * `StackAlloc`: a `MakeTuple` whose value is only *read* (`TupleGet`, comparisons) or
//!   passed to a verified non-escaping parameter of a direct, non-tail call.
//! * `MoveOnSend`: a `Send` whose message is a fresh tuple/cons tree used exactly once
//!   (by that `Send`), each inner node used exactly once (by its parent), all leaves
//!   immediates. Nothing else can reference the tree, so the runtime may move it.
//! * `InPlaceReuse { dead_src }`: verified (fresh, same arity, every other use of the
//!   source precedes the reuse in the same block); the IR has no reuse instruction yet,
//!   so accepted reuse sites are only counted (see PR notes for the proposed variant).
//! * `NoEscapeParam` summaries are checked as an inductive set (greatest fixpoint).

use super::cfg::{self, DefSite};
use super::facts::Facts;
use super::ir;
use crate::ssa::{SsaFunction, SsaInstr, SsaProgram, ValId};
use crate::witness::{EscapeKind, EscapeWitness, NoEscapeParam, ValFact};
use alloc::vec::Vec;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EscapeStats {
    pub stack_alloc: u32,
    pub move_on_send: u32,
    pub inplace_reuse_verified: u32,
    pub rejected: u32,
}

fn claim_holds(claims: &[NoEscapeParam], live: &[bool], f: u32, k: u32) -> bool {
    let mut found = false;
    let mut c = 0;
    while c < claims.len() {
        if live[c] && claims[c].func.0 == f && claims[c].param == k {
            found = true;
        }
        c += 1;
    }
    found
}

/// Are all uses of `v` in `f` read-only (or passes into verified no-escape params)?
pub fn read_only_uses(f: &SsaFunction, v: ValId, claims: &[NoEscapeParam], live: &[bool]) -> bool {
    let mut ok = true;
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            match &blk.instrs[i] {
                SsaInstr::TupleGet { .. } | SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. } => {}
                SsaInstr::CallDirect { callee, args, .. } => {
                    let mut k = 0;
                    while k < args.len() {
                        if args[k] == v && !claim_holds(claims, live, callee.0, k as u32) {
                            ok = false;
                        }
                        k += 1;
                    }
                }
                other => {
                    uses.clear();
                    ir::instr_uses(other, &mut uses);
                    if has(&uses, v) {
                        ok = false;
                    }
                }
            }
            i += 1;
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        if has(&uses, v) {
            ok = false;
        }
        b += 1;
    }
    ok
}

fn has(v: &[ValId], x: ValId) -> bool {
    let mut k = 0;
    let mut f = false;
    while k < v.len() {
        if v[k] == x {
            f = true;
        }
        k += 1;
    }
    f
}

/// Greatest fixpoint of the claimed no-escape parameter set.
pub fn verify_noescape(p: &SsaProgram, claims: &[NoEscapeParam]) -> Vec<bool> {
    let mut live: Vec<bool> = Vec::new();
    let mut c = 0;
    while c < claims.len() {
        let fi = claims[c].func.0 as usize;
        live.push(
            fi < p.functions.len()
                && !p.functions[fi].blocks.is_empty()
                && (claims[c].param as usize) < p.functions[fi].blocks[0].params.len(),
        );
        c += 1;
    }
    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds <= claims.len() {
        changed = false;
        c = 0;
        while c < claims.len() {
            if live[c] {
                let f = &p.functions[claims[c].func.0 as usize];
                let pv = f.blocks[0].params[claims[c].param as usize];
                if !read_only_uses(f, pv, claims, &live) {
                    live[c] = false;
                    changed = true;
                }
            }
            c += 1;
        }
        rounds += 1;
    }
    live
}

fn use_count(f: &SsaFunction, v: ValId) -> u32 {
    let mut n: u32 = 0;
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            uses.clear();
            ir::instr_uses(&blk.instrs[i], &mut uses);
            let mut k = 0;
            while k < uses.len() {
                if uses[k] == v {
                    n += 1;
                }
                k += 1;
            }
            i += 1;
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        let mut k = 0;
        while k < uses.len() {
            if uses[k] == v {
                n += 1;
            }
            k += 1;
        }
        b += 1;
    }
    n
}

fn is_immediate(f: &SsaFunction, defs: &[DefSite], fx: &Facts, fi: usize, v: ValId) -> bool {
    match fx.val(fi, v) {
        ValFact::SmallInt { .. } | ValFact::Atom { .. } | ValFact::Boolean | ValFact::Nil => true,
        _ => match defs[v.0 as usize] {
            DefSite::Instr { block, idx } => matches!(
                f.blocks[block as usize].instrs[idx as usize],
                SsaInstr::ConstSmall { .. }
                    | SsaInstr::ConstAtom { .. }
                    | SsaInstr::ConstNil { .. }
            ),
            _ => false,
        },
    }
}

/// Is `msg` the root of a unique, fresh, immediates-only tree (used once by its Send)?
pub fn unique_tree(f: &SsaFunction, defs: &[DefSite], fx: &Facts, fi: usize, msg: ValId) -> bool {
    let mut work: Vec<ValId> = alloc::vec![msg];
    let mut cur = 0;
    let mut ok = true;
    while ok && cur < work.len() && cur <= f.val_types.len() {
        let v = work[cur];
        cur += 1;
        if use_count(f, v) != 1 {
            ok = false;
        } else {
            match defs[v.0 as usize] {
                DefSite::Instr { block, idx } => {
                    match &f.blocks[block as usize].instrs[idx as usize] {
                        SsaInstr::MakeTuple {
                            elems,
                            stack_alloc: false,
                            ..
                        } => {
                            let mut k = 0;
                            while k < elems.len() {
                                if !is_immediate(f, defs, fx, fi, elems[k]) {
                                    work.push(elems[k]);
                                }
                                k += 1;
                            }
                        }
                        SsaInstr::MakeCons { head, tail, .. } => {
                            if !is_immediate(f, defs, fx, fi, *head) {
                                work.push(*head);
                            }
                            if !is_immediate(f, defs, fx, fi, *tail) {
                                work.push(*tail);
                            }
                        }
                        _ => ok = false,
                    }
                }
                _ => ok = false,
            }
        }
    }
    ok && cur == work.len()
}

/// Verify the in-place reuse of `dead_src` by the `MakeTuple` defining `val`.
pub fn reuse_ok(f: &SsaFunction, defs: &[DefSite], val: ValId, dead_src: ValId) -> bool {
    if val == dead_src || val.0 as usize >= defs.len() || dead_src.0 as usize >= defs.len() {
        return false;
    }
    let (rb, ri, arity) = match defs[val.0 as usize] {
        DefSite::Instr { block, idx } => match &f.blocks[block as usize].instrs[idx as usize] {
            SsaInstr::MakeTuple {
                elems,
                stack_alloc: false,
                ..
            } => {
                if has(elems, dead_src) {
                    return false;
                }
                (block, idx, elems.len())
            }
            _ => return false,
        },
        _ => return false,
    };
    let src_ok = match defs[dead_src.0 as usize] {
        DefSite::Instr { block, idx } => match &f.blocks[block as usize].instrs[idx as usize] {
            SsaInstr::MakeTuple {
                elems,
                stack_alloc: false,
                ..
            } => elems.len() == arity && block == rb && idx < ri,
            _ => false,
        },
        _ => false,
    };
    if !src_ok {
        return false;
    }
    // Every use of dead_src: a read in block rb strictly before the reuse.
    let mut ok = true;
    let mut uses: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut i = 0;
        while i < blk.instrs.len() {
            uses.clear();
            ir::instr_uses(&blk.instrs[i], &mut uses);
            if has(&uses, dead_src) {
                let read = matches!(
                    blk.instrs[i],
                    SsaInstr::TupleGet { .. } | SsaInstr::CmpEq { .. } | SsaInstr::CmpLt { .. }
                );
                if !(read && b as u32 == rb && (i as u32) < ri) {
                    ok = false;
                }
            }
            i += 1;
        }
        uses.clear();
        ir::term_uses(&blk.term, &mut uses);
        if has(&uses, dead_src) {
            ok = false;
        }
        b += 1;
    }
    ok
}

/// Validate and apply escape witnesses on the (input-numbered) program.
pub fn apply(
    p: &mut SsaProgram,
    fx: &Facts,
    hints: &[EscapeWitness],
    claims: &[NoEscapeParam],
) -> EscapeStats {
    let live = verify_noescape(p, claims);
    let mut st = EscapeStats::default();
    let mut h = 0;
    while h < hints.len() {
        let w = &hints[h];
        let fi = w.func.0 as usize;
        let mut applied = false;
        if fi < p.functions.len() && (w.val.0 as usize) < p.functions[fi].val_types.len() {
            let defs = cfg::def_sites(&p.functions[fi]);
            match w.kind {
                EscapeKind::StackAlloc => {
                    if let DefSite::Instr { block, idx } = defs[w.val.0 as usize] {
                        let is_tuple = matches!(
                            p.functions[fi].blocks[block as usize].instrs[idx as usize],
                            SsaInstr::MakeTuple { .. }
                        );
                        if is_tuple && read_only_uses(&p.functions[fi], w.val, claims, &live) {
                            if let SsaInstr::MakeTuple { stack_alloc, .. } =
                                &mut p.functions[fi].blocks[block as usize].instrs[idx as usize]
                            {
                                *stack_alloc = true;
                            }
                            st.stack_alloc += 1;
                            applied = true;
                        }
                    }
                }
                EscapeKind::MoveOnSend => {
                    // `val` is the message; find its unique Send.
                    let f = &p.functions[fi];
                    let mut site: Option<(usize, usize)> = None;
                    let mut b = 0;
                    while b < f.blocks.len() {
                        let mut i = 0;
                        while i < f.blocks[b].instrs.len() {
                            if let SsaInstr::Send { pid, msg, .. } = &f.blocks[b].instrs[i] {
                                if *msg == w.val && *pid != w.val {
                                    site = Some((b, i));
                                }
                            }
                            i += 1;
                        }
                        b += 1;
                    }
                    if let Some((b, i)) = site {
                        if unique_tree(f, &defs, fx, fi, w.val) {
                            if let SsaInstr::Send { move_unique, .. } =
                                &mut p.functions[fi].blocks[b].instrs[i]
                            {
                                *move_unique = true;
                            }
                            st.move_on_send += 1;
                            applied = true;
                        }
                    }
                }
                EscapeKind::InPlaceReuse { dead_src } => {
                    if reuse_ok(&p.functions[fi], &defs, w.val, dead_src) {
                        st.inplace_reuse_verified += 1;
                        applied = true;
                    }
                }
            }
        }
        if !applied {
            st.rejected += 1;
        }
        h += 1;
    }
    st
}

/// Post-condition enforced after the whole pipeline: every `stack_alloc` tuple is still
/// only read and every `move_unique` send still sends a unique tree. Any flag a later
/// pass invalidated is cleared (clearing a flag is always semantics-preserving).
/// Returns the number of cleared flags.
pub fn sanitize_flags(p: &mut SsaProgram, fx: &Facts, claims: &[NoEscapeParam]) -> u32 {
    let live = verify_noescape(p, claims);
    let mut cleared: u32 = 0;
    let mut fi = 0;
    while fi < p.functions.len() {
        let defs = cfg::def_sites(&p.functions[fi]);
        let mut b = 0;
        while b < p.functions[fi].blocks.len() {
            let mut i = 0;
            while i < p.functions[fi].blocks[b].instrs.len() {
                let bad = match &p.functions[fi].blocks[b].instrs[i] {
                    SsaInstr::MakeTuple {
                        dst,
                        stack_alloc: true,
                        ..
                    } => !read_only_uses(&p.functions[fi], *dst, claims, &live),
                    SsaInstr::Send {
                        pid,
                        msg,
                        move_unique: true,
                        ..
                    } => *pid == *msg || !unique_tree(&p.functions[fi], &defs, fx, fi, *msg),
                    _ => false,
                };
                if bad {
                    match &mut p.functions[fi].blocks[b].instrs[i] {
                        SsaInstr::MakeTuple { stack_alloc, .. } => *stack_alloc = false,
                        SsaInstr::Send { move_unique, .. } => *move_unique = false,
                        _ => {}
                    }
                    cleared += 1;
                }
                i += 1;
            }
            b += 1;
        }
        fi += 1;
    }
    cleared
}
