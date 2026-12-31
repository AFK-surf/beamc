//! Sinking of `BoxI64` / `FloatBox` re-materialisations (and of match-context `BsGetPosition` reads that
//! only a loop exit needs) out of hot blocks.
//!
//! Unboxing passes (`spec`, `unbox`, `dualabi`) keep the original `Term` of an unboxed value
//! alive by re-boxing it where it was defined, e.g. at a loop header, even when the boxed
//! value is only used on the loop exit (`Return(acc)`). A `BoxI64` then runs (with its
//! `HeapCheck` and bignum slow path) on every iteration. This pass moves a `BoxI64` whose
//! uses all lie in one other block `U` to the start of `U`, when the defining block `B` is
//! the *only* predecessor edge of `U`:
//! * dominance: `U` is entered only from `B`, after the box's operand is defined there, and
//!   every use of the result is in `U`;
//! * frequency: every execution of `U` immediately follows one of `B`, so the box never runs
//!   more often than before (and runs not at all on paths that do not reach `U`);
//! * semantics: `BoxI64` and `FloatBox` are pure (no exception, no observable effect besides
//!   allocation).
//!
//! Repeated to a fixpoint (bounded by the block count) so a box sinks along a chain.

use super::ir;
use crate::ssa::{PrimOp, SsaFunction, SsaInstr, ValId};
use alloc::vec::Vec;

const NO_BLOCK: u32 = u32::MAX;
const MANY: u32 = u32::MAX - 1;

/// Number of incoming CFG edges per block (terminator arms and side exits).
fn in_degrees(f: &SsaFunction) -> Vec<u32> {
    let mut d: Vec<u32> = Vec::new();
    d.resize(f.blocks.len(), 0);
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            if let Some(t) = ir::instr_side_exit(&blk.instrs[k]) {
                if (t.0 as usize) < d.len() {
                    d[t.0 as usize] += 1;
                }
            }
            k += 1;
        }
        let mut ts = Vec::new();
        ir::term_succs(&blk.term, &mut ts);
        let mut s = 0;
        while s < ts.len() {
            if (ts[s].0 as usize) < d.len() {
                d[ts[s].0 as usize] += 1;
            }
            s += 1;
        }
        b += 1;
    }
    d
}

fn note_use(site: &mut [u32], v: ValId, b: u32) {
    let i = v.0 as usize;
    if i < site.len() {
        if site[i] == NO_BLOCK {
            site[i] = b;
        } else if site[i] != b {
            site[i] = MANY;
        }
    }
}

/// The single block using each value (`NO_BLOCK` = unused, `MANY` = several blocks).
fn use_blocks(f: &SsaFunction) -> Vec<u32> {
    let mut site: Vec<u32> = Vec::new();
    site.resize(f.val_types.len(), NO_BLOCK);
    let mut us: Vec<ValId> = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        let blk = &f.blocks[b];
        let mut k = 0;
        while k < blk.instrs.len() {
            us.resize(0, ValId(0));
            ir::instr_uses(&blk.instrs[k], &mut us);
            let mut j = 0;
            while j < us.len() {
                note_use(&mut site, us[j], b as u32);
                j += 1;
            }
            k += 1;
        }
        us.resize(0, ValId(0));
        ir::term_uses(&blk.term, &mut us);
        let mut j = 0;
        while j < us.len() {
            note_use(&mut site, us[j], b as u32);
            j += 1;
        }
        b += 1;
    }
    site
}

/// Is `t` the target of exactly one edge, and is that edge out of `b`?
fn only_pred_is(f: &SsaFunction, indeg: &[u32], b: usize, t: usize) -> bool {
    if t == b || t == 0 || indeg[t] != 1 {
        return false;
    }
    let mut ts = Vec::new();
    ir::term_succs(&f.blocks[b].term, &mut ts);
    let mut found = false;
    let mut s = 0;
    while s < ts.len() {
        if ts[s].0 as usize == t {
            found = true;
        }
        s += 1;
    }
    found
}

/// Do the instructions from `from` to the end of the block leave every match context's
/// position unchanged (so a `BsGetPosition` may move past them to the block's successor)?
fn rest_keeps_positions(instrs: &[SsaInstr], from: usize) -> bool {
    let mut ok = true;
    let mut k = from;
    while k < instrs.len() {
        if !keeps_position(&instrs[k]) {
            ok = false;
        }
        k += 1;
    }
    ok
}

fn keeps_position(instr: &SsaInstr) -> bool {
    matches!(
        instr,
        SsaInstr::RedsCheck { .. }
            | SsaInstr::Line { .. }
            | SsaInstr::Prim {
                op: PrimOp::BsEnsureAtLeast { .. }
                    | PrimOp::BsEnsureExactly { .. }
                    | PrimOp::BsTestTail { .. }
                    | PrimOp::BsTestUnit { .. }
                    | PrimOp::BsGetPosition,
                ..
            }
    ) || ir::is_pure(instr)
}

fn sinkable_dst(instr: &SsaInstr) -> Option<ValId> {
    match instr {
        SsaInstr::BoxI64 { dst, .. } => Some(*dst),
        SsaInstr::Prim {
            op: PrimOp::FloatBox | PrimOp::BsGetPosition,
            dsts,
            fail: None,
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

fn sink_target(
    f: &SsaFunction,
    indeg: &[u32],
    site: &[u32],
    b: usize,
    instrs: &[SsaInstr],
    k: usize,
) -> usize {
    let dst = match sinkable_dst(&instrs[k]) {
        Some(dst) => dst,
        None => return usize::MAX,
    };
    if matches!(&instrs[k], SsaInstr::Prim { op: PrimOp::BsGetPosition, .. })
        && !rest_keeps_positions(instrs, k + 1)
    {
        return usize::MAX;
    }
    let u = site[dst.0 as usize];
    if u != NO_BLOCK && u != MANY && only_pred_is(f, indeg, b, u as usize) {
        u as usize
    } else {
        usize::MAX
    }
}

/// One sinking sweep; returns the number of moved boxes.
#[allow(clippy::mem_replace_with_default)]
fn sink_once(f: &mut SsaFunction) -> u32 {
    let indeg = in_degrees(f);
    let site = use_blocks(f);
    let nb = f.blocks.len();
    let mut moved_to: Vec<Vec<SsaInstr>> = Vec::with_capacity(nb);
    let mut b = 0;
    while b < nb {
        moved_to.push(Vec::new());
        b += 1;
    }
    let mut n = 0u32;
    b = 0;
    while b < nb {
        let old = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
        let mut keep: Vec<SsaInstr> = Vec::with_capacity(old.len());
        let mut k = 0;
        while k < old.len() {
            let target = sink_target(f, &indeg, &site, b, &old, k);
            if target == usize::MAX {
                keep.push(old[k].clone());
            } else {
                moved_to[target].push(old[k].clone());
                n += 1;
            }
            k += 1;
        }
        f.blocks[b].instrs = keep;
        b += 1;
    }
    b = 0;
    while b < nb {
        if !moved_to[b].is_empty() {
            let mut ni = core::mem::replace(&mut moved_to[b], Vec::new());
            let old = core::mem::replace(&mut f.blocks[b].instrs, Vec::new());
            let mut k = 0;
            while k < old.len() {
                ni.push(old[k].clone());
                k += 1;
            }
            f.blocks[b].instrs = ni;
        }
        b += 1;
    }
    n
}

/// Sink `BoxI64`s of function `f` to a fixpoint. Returns the number of moves.
pub fn sink_boxes(f: &mut SsaFunction) -> u32 {
    let mut total = 0u32;
    let mut rounds = 0;
    let mut go = true;
    while go && rounds <= f.blocks.len() {
        let n = sink_once(f);
        total += n;
        go = n > 0;
        rounds += 1;
    }
    total
}
