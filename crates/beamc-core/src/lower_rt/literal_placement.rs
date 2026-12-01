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

pub(super) fn sink(f: &mut SsaFunction) {
    // Only scan uses in functions with a large literal pool.
    if f.blocks.len() < 32
        || f.blocks
            .iter()
            .flat_map(|block| &block.instrs)
            .filter(|ins| matches!(ins, SsaInstr::ConstLiteral { .. }))
            .take(64)
            .count()
            < 64
    {
        return;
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
    if moves.is_empty() {
        return;
    }
    moves.sort_unstable();
    let mut next = 0;
    for (block, body) in f.blocks.iter_mut().enumerate() {
        let at = core::mem::take(&mut body.instrs);
        let count = at.len();
        body.instrs.reserve(count);
        for (index, instr) in at.into_iter().enumerate() {
            place(&mut body.instrs, &moves, &mut next, block, index);
            if !matches!(instr, SsaInstr::ConstLiteral { dst, .. } if moved[dst.0 as usize]) {
                body.instrs.push(instr);
            }
        }
        place(&mut body.instrs, &moves, &mut next, block, count);
    }
}

fn place(
    instrs: &mut Vec<SsaInstr>,
    moves: &[(usize, usize, u32, u32)],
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
