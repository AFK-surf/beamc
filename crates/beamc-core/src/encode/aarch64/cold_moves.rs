//! Combine adjacent accesses to the same active process stack frame.

use crate::mach::{MachOp, FPR_BASE};
use crate::encode::Relocation;
use alloc::vec::Vec;

use super::{cold_pool, ldp_off, stp_off, A64Emitter, LR, SP};

const MIN_OUTLINE_BYTES: usize = 20;

#[derive(Clone, Copy)]
struct FrameMove {
    load: bool,
    reg: u8,
    offset: i32,
}

impl FrameMove {
    fn from_op(op: &MachOp, frame: u32) -> Option<Self> {
        let (load, reg, base, offset) = match *op {
            MachOp::Load { dst, base, off } => (true, dst, base, off),
            MachOp::Store { src, base, off } => (false, src, base, off),
            _ => return None,
        };
        let end = u32::try_from(offset).ok()?.checked_add(8)?;
        if base != SP || reg == SP || reg >= FPR_BASE + 32 || end > frame || offset & 7 != 0 {
            return None;
        }
        Some(Self { load, reg, offset })
    }

    fn pair(self, next: Self) -> Option<u32> {
        let fp = self.reg >= FPR_BASE;
        if self.load != next.load
            || fp != (next.reg >= FPR_BASE)
            || (self.load && self.reg == next.reg)
            || self.offset.abs_diff(next.offset) != 8
        {
            return None;
        }
        let (low, high) = if self.offset < next.offset { (self, next) } else { (next, self) };
        if low.offset > 504 {
            return None;
        }
        if fp {
            // Pair of 64-bit D registers, unsigned operands in the offset form.
            let opcode = if self.load { 0x6D40_0000 } else { 0x6D00_0000 };
            Some(opcode
                | ((low.offset as u32 / 8) << 15)
                | (u32::from(high.reg - FPR_BASE) << 10)
                | (u32::from(SP) << 5)
                | u32::from(low.reg - FPR_BASE))
        } else if self.load {
            Some(ldp_off(low.reg, high.reg, SP, low.offset))
        } else {
            Some(stp_off(low.reg, high.reg, SP, low.offset))
        }
    }

    fn emit(self, e: &mut A64Emitter) {
        if self.load {
            e.load(self.reg, SP, self.offset);
        } else {
            e.store(self.reg, SP, self.offset);
        }
    }
}

pub(super) struct Sites {
    frame: u32,
    cold: bool,
    outline: bool,
}

impl Sites {
    pub(super) fn new(frame: u32, outline: bool) -> Self {
        Self { frame, cold: false, outline }
    }

    pub(super) fn emit(
        &mut self, e: &mut A64Emitter, relocs: &mut Vec<Relocation>, ops: &[MachOp], i: usize,
    ) -> usize {
        if !self.cold {
            // The first grow-stack slow path marks the out-of-line region.
            self.cold = matches!(ops[i], MachOp::GrowStack { .. });
            return 0;
        }
        if self.outline && self.frame >= 16 {
            let consumed = self.outline_run(e, relocs, &ops[i..]);
            if consumed != 0 {
                return consumed;
            }
        }
        if let Some(pair) = self.pair_at(ops, i) {
            e.w(pair);
            2
        } else {
            0
        }
    }

    fn outline_run(&mut self, e: &mut A64Emitter, relocs: &mut Vec<Relocation>, ops: &[MachOp]) -> usize {
        // The incoming LR lives in the final eight bytes of the active frame.
        // BL can borrow LR for this leaf body. It has no safepoint or stack adjustment.
        let usable_frame = self.frame - 8;
        let mut run = ops.iter().map(|op| FrameMove::from_op(op, usable_frame).filter(|m| m.reg != LR));
        let Some(Some(first)) = run.next() else { return 0 };
        let start = e.buf.len();
        let mut current = first;
        let mut consumed = 0;
        loop {
            let next = run.next().flatten().filter(|m| m.load == first.load);
            if let Some(pair) = next.and_then(|m| current.pair(m)) {
                e.w(pair);
                consumed += 2;
                let Some(move_after_pair) = run.next().flatten().filter(|m| m.load == first.load) else { break };
                current = move_after_pair;
            } else {
                current.emit(e);
                consumed += 1;
                let Some(move_after_single) = next else { break };
                current = move_after_single;
            }
        }
        if e.buf.len() - start >= MIN_OUTLINE_BYTES {
            cold_pool::record(relocs, e, start);
        }
        consumed
    }

    fn pair_at(&self, ops: &[MachOp], i: usize) -> Option<u32> {
        let first = FrameMove::from_op(&ops[i], self.frame)?;
        let second = FrameMove::from_op(ops.get(i + 1)?, self.frame)?;
        first.pair(second)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pairs_in_slot_order_and_preserves_load_order_constraints() {
        let sites = Sites::new(544, false);
        let make_load = |dst, off| MachOp::Load { dst, base: SP, off };
        let pair = [make_load(3, 512), make_load(2, 504)];
        assert_eq!(sites.pair_at(&pair, 0), Some(ldp_off(2, 3, SP, 504)));
        assert_eq!(sites.pair_at(&[make_load(2, 512), make_load(2, 504)], 0), None);
        assert_eq!(sites.pair_at(&[make_load(3, 520), make_load(2, 512)], 0), None);
        assert_eq!(sites.pair_at(&[make_load(3, 16), make_load(FPR_BASE, 8)], 0), None);
        assert_eq!(sites.pair_at(&[make_load(FPR_BASE, 8), make_load(FPR_BASE + 1, 16)], 0), Some(0x6D40_87E0));
    }
}
