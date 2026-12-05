//! Keep function-wide literal pools out of entry paths that never use them.

use super::{instr_uses, term_uses};
use crate::ssa::{SsaFunction, SsaInstr, ValId};
use alloc::vec::Vec;

#[derive(Clone, Copy)]
enum UseSite {
    None,
    OneBlock { block: usize, first: usize },
    MultipleBlocks,
}

fn record_uses(sites: &mut [UseSite], uses: &[ValId], block: usize, first: usize) {
    for &value in uses {
        let site = &mut sites[value.0 as usize];
        *site = match *site {
            UseSite::None => UseSite::OneBlock { block, first },
            UseSite::OneBlock { block: earlier, .. } if earlier != block => UseSite::MultipleBlocks,
            previous => previous,
        };
    }
}

type LiteralMove = (usize, usize, u32, u32);

pub(super) fn sink(f: &mut SsaFunction) {
    let (moves, moved) = plan(f);
    apply_moves(f, &moves, &moved);
}

fn has_large_pool(f: &SsaFunction) -> bool {
    if f.blocks.len() < 32 {
        return false;
    }
    let mut count = 0;
    let mut block = 0;
    while block < f.blocks.len() && count < 64 {
        let rows = &f.blocks[block].instrs;
        let mut index = 0;
        while index < rows.len() && count < 64 {
            if matches!(rows[index], SsaInstr::ConstLiteral { .. }) {
                count += 1;
            }
            index += 1;
        }
        block += 1;
    }
    count == 64
}

fn plan(f: &SsaFunction) -> (Vec<LiteralMove>, Vec<bool>) {
    // Only scan uses in functions with a large literal pool.
    if !has_large_pool(f) {
        return (Vec::new(), Vec::new());
    }

    let mut sites = Vec::new();
    sites.resize(f.val_types.len(), UseSite::None);
    let mut uses = Vec::new();
    for (block, body) in f.blocks.iter().enumerate() {
        for (index, instr) in body.instrs.iter().enumerate() {
            uses.clear();
            instr_uses(instr, &mut uses);
            record_uses(&mut sites, &uses, block, index);
        }
        uses.clear();
        term_uses(&body.term, &mut uses);
        record_uses(&mut sites, &uses, block, body.instrs.len());
    }

    // The checked SSA has one definition per value. A literal has no effects
    // or failure edge, so it can move immediately before its first use when
    // all uses are in the same block.
    let mut moves = Vec::new();
    let mut moved = Vec::new();
    moved.resize(f.val_types.len(), false);
    for (origin, body) in f.blocks.iter().enumerate() {
        for instr in &body.instrs {
            let SsaInstr::ConstLiteral { dst, lit } = *instr else {
                continue;
            };
            if let UseSite::OneBlock { block, first } = sites[dst.0 as usize] {
                if origin != block {
                    moves.push((block, first, dst.0, lit));
                    moved[dst.0 as usize] = true;
                }
            }
        }
    }
    moves.sort_unstable();
    (moves, moved)
}

// Aeneas models mem::replace directly.
#[allow(clippy::mem_replace_with_default)]
fn apply_moves(f: &mut SsaFunction, moves: &[LiteralMove], moved: &[bool]) {
    if moves.is_empty() {
        return;
    }
    let mut next = 0;
    let mut block = 0;
    while block < f.blocks.len() {
        let old = core::mem::replace(&mut f.blocks[block].instrs, Vec::new());
        f.blocks[block].instrs = apply_block(old, moves, moved, &mut next, block);
        block += 1;
    }
}

fn apply_block(
    mut old: Vec<SsaInstr>,
    moves: &[LiteralMove],
    moved: &[bool],
    next: &mut usize,
    block: usize,
) -> Vec<SsaInstr> {
    let count = old.len();
    let mut instrs = Vec::with_capacity(count);
    let mut index = 0;
    while index < count {
        place(&mut instrs, moves, next, block, index);
        let instr = core::mem::replace(&mut old[index], SsaInstr::RecvRemove);
        if !matches!(instr, SsaInstr::ConstLiteral { dst, .. } if moved[dst.0 as usize]) {
            instrs.push(instr);
        }
        index += 1;
    }
    place(&mut instrs, moves, next, block, count);
    instrs
}

fn place(
    instrs: &mut Vec<SsaInstr>,
    moves: &[LiteralMove],
    next: &mut usize,
    block: usize,
    index: usize,
) {
    while let Some(&(to, at, value, lit)) = moves.get(*next) {
        if to != block || at != index {
            break;
        }
        instrs.push(SsaInstr::ConstLiteral {
            dst: ValId(value),
            lit,
        });
        *next += 1;
    }
}
