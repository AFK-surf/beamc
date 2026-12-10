//! Combine adjacent accesses to the same active process stack frame.

use crate::mach::{MachOp, A64_REGS, FPR_BASE};
use crate::encode::Relocation;
use alloc::vec::Vec;

use super::{cold_pool, ldp_off, stp_off, A64Emitter, CTX, LR, SP};

const MIN_OUTLINE_BYTES: usize = 8;

#[derive(Clone, Copy)]
struct FrameMove {
    load: bool,
    base: u8,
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
        if reg == SP || reg == CTX || reg >= FPR_BASE + 32 || offset < 0 || offset & 7 != 0 {
            return None;
        }
        if base == SP {
            let end = u32::try_from(offset).ok()?.checked_add(8)?;
            if end > frame {
                return None;
            }
        } else if base == CTX {
            if offset > 504 {
                return None;
            }
        } else {
            return None;
        }
        Some(Self { load, base, reg, offset })
    }

    fn pair(self, next: Self) -> Option<u32> {
        let fp = self.reg >= FPR_BASE;
        if self.load != next.load
            || self.base != next.base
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
                | (u32::from(self.base) << 5)
                | u32::from(low.reg - FPR_BASE))
        } else if self.load {
            Some(ldp_off(low.reg, high.reg, self.base, low.offset))
        } else {
            Some(stp_off(low.reg, high.reg, self.base, low.offset))
        }
    }

    fn emit(self, e: &mut A64Emitter) {
        if self.load {
            e.load(self.reg, self.base, self.offset);
        } else {
            e.store(self.reg, self.base, self.offset);
        }
    }
}

pub(in crate::encode) struct Sites {
    frame: u32,
    cold: bool,
    cold_start: usize,
    outline: bool,
}

impl Sites {
    pub(in crate::encode) fn new(frame: u32, outline: bool) -> Self {
        Self { frame, cold: false, cold_start: usize::MAX, outline }
    }

    /// `emit` in the cold section (for the verifier: once cold, the output depends only on
    /// the frame, the outlining flag and the ops).
    pub(in crate::encode) fn emit_cold(
        &mut self, e: &mut A64Emitter, relocs: &mut Vec<Relocation>, ops: &[MachOp], i: usize,
    ) -> usize {
        self.cold = true;
        self.emit(e, relocs, ops, i)
    }

    pub(super) fn emit(
        &mut self, e: &mut A64Emitter, relocs: &mut Vec<Relocation>, ops: &[MachOp], i: usize,
    ) -> usize {
        if !self.cold {
            if i == 0 {
                self.cold_start = crate::mach::find_cold_start(ops, A64_REGS.rets[0], false);
            }
            if matches!(ops[i], MachOp::GrowStack { .. }) {
                self.cold = true;
                return 0;
            }
            if i >= self.cold_start {
                self.cold = true;
            } else {
                return 0;
            }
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
        let Some(first) = FrameMove::from_op(&ops[0], usable_frame).filter(|m| m.reg != LR) else {
            return 0;
        };
        let mut moves = Vec::new();
        moves.push(first);
        for op in &ops[1..] {
            let Some(m) = FrameMove::from_op(op, usable_frame)
                .filter(|m| m.reg != LR && m.load == first.load)
            else {
                break;
            };
            // Stop before any aliasing move so sorting by (base, offset) is exact.
            let aliases = if first.load {
                moves.iter().any(|prev| prev.reg == m.reg)
            } else {
                moves.iter().any(|prev| prev.base == m.base && prev.offset == m.offset)
            };
            if aliases {
                break;
            }
            moves.push(m);
        }
        let consumed = moves.len();
        // Sort descending by offset so smaller frame-move sets become exact suffixes of larger
        // ones in `cold_pool`, while adjacent offsets remain consecutive for `stp`/`ldp` pairing.
        moves.sort_unstable_by_key(|m| (
            core::cmp::Reverse(m.base),
            core::cmp::Reverse(m.offset),
            core::cmp::Reverse(m.reg),
        ));
        let start = e.buf.len();
        let mut k = 0;
        while k < moves.len() {
            if let Some(pair) = moves.get(k + 1).and_then(|&next| moves[k].pair(next)) {
                e.w(pair);
                k += 2;
            } else {
                moves[k].emit(e);
                k += 1;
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
        // CTX x_regs adjacent stores/loads pair into STP/LDP.
        let ctx_pair = [
            MachOp::Store { src: 0, base: CTX, off: 0x68 },
            MachOp::Store { src: 1, base: CTX, off: 0x70 },
        ];
        assert_eq!(sites.pair_at(&ctx_pair, 0), Some(stp_off(0, 1, CTX, 0x68)));
        // SP + CTX never cross-pair.
        let mixed = [
            MachOp::Store { src: 0, base: SP, off: 0x68 },
            MachOp::Store { src: 1, base: CTX, off: 0x70 },
        ];
        assert_eq!(sites.pair_at(&mixed, 0), None);
    }

    #[test]
    fn cold_start_without_grow_stack_outlines_and_canonicalizes_moves() {
        use crate::mach::RtSym;
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut sites = Sites::new(64, true);
        let ops = [
            MachOp::FrameEnter { frame: 64 },
            MachOp::Label(0),
            MachOp::FrameExit { frame: 64 },
            MachOp::Ret,
            MachOp::Label(1),
            // Unordered non-adjacent offsets that become adjacent after canonical sort.
            MachOp::Load { dst: 4, base: SP, off: 32 },
            MachOp::Load { dst: 1, base: SP, off: 0 },
            MachOp::Load { dst: 3, base: SP, off: 16 },
            MachOp::Load { dst: 2, base: SP, off: 8 },
            MachOp::Load { dst: 5, base: SP, off: 24 },
            MachOp::Load { dst: 6, base: SP, off: 40 },
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
            MachOp::Jmp { label: 0 },
        ];
        assert_eq!(sites.emit(&mut e, &mut relocs, &ops, 0), 0);
        assert!(!sites.cold);
        // Index 5 is inside the cold Yield block even with no GrowStack.
        assert_eq!(sites.emit(&mut e, &mut relocs, &ops, 5), 6);
        assert!(sites.cold);
        // 6 loads sorted into 3 LDP instructions = 12 bytes >= MIN_OUTLINE_BYTES -> outlined as 1 BL.
        assert_eq!(relocs.len(), 1);
        assert_eq!(e.buf.len(), 4);
    }
}
