//! Pair adjacent ordinary 64-bit loads in the native AArch64 emitter.

use crate::mach::MachOp;

use super::super::aarch64::{A64Emitter, SP, ldp_off};

pub(in crate::encode) fn emit_pair(e: &mut A64Emitter, ops: &[MachOp]) -> usize {
    // Match only neighbors so labels, safepoints and checks are boundaries.
    let [MachOp::Load { dst: first, base, off }, MachOp::Load { dst: second, base: other, off: next }, ..] =
        ops
    else {
        return 0;
    };
    // Each original load must fit one instruction without materializing
    // an address in the scratch register.
    if first == second
        || first == base
        || *first >= SP
        || *second >= SP
        || base != other
        || *base > SP
        || !(-256..=504).contains(off)
        || off % 8 != 0
        || *next != off + 8
    {
        return 0;
    }
    e.w(ldp_off(*first, *second, *base, *off));
    2
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::A64_REGS;

    #[test]
    fn load_pair_keeps_registers_and_signed_offset() {
        let mut emitter = A64Emitter::new();
        let base = A64_REGS.heap;
        let ops = [
            MachOp::Load { dst: 2, base, off: -256 },
            MachOp::Load { dst: 4, base, off: -248 },
        ];
        assert_eq!(emit_pair(&mut emitter, &ops), 2);
        assert_eq!(emitter.read(0), 0xa970_1002 | (u32::from(base) << 5));
    }

    #[test]
    fn load_pair_requires_two_distinct_destinations_and_preserves_the_address() {
        let mut emitter = A64Emitter::new();
        let base = 12;
        for dst in [base, 4] {
            let ops = [
                MachOp::Load { dst, base, off: 504 },
                MachOp::Load { dst: 4, base, off: 512 },
            ];
            assert_eq!(emit_pair(&mut emitter, &ops), 0);
        }
        let ops = [
            MachOp::Load { dst: 3, base, off: 504 },
            MachOp::Load { dst: 4, base, off: 512 },
        ];
        assert_eq!(emit_pair(&mut emitter, &ops), 2);
        assert_eq!(emitter.read(0), 0xa95f_9003 | (u32::from(base) << 5));
    }

    #[test]
    fn pairing_respects_access_range_and_labels() {
        let mut emitter = A64Emitter::new();
        let base = A64_REGS.sp;
        let first = MachOp::Load { dst: 3, base, off: 504 };
        let second = MachOp::Load { dst: 4, base, off: 512 };
        let outside = MachOp::Load { dst: 5, base, off: 520 };
        assert_eq!(emit_pair(&mut emitter, &[second.clone(), outside]), 0);
        assert_eq!(emit_pair(&mut emitter, &[first, MachOp::Label(1), second]), 0);
    }
}
