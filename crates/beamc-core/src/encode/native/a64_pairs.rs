//! Pair adjacent ordinary 64-bit loads and compact small frames in the native AArch64 emitter.

use crate::mach::MachOp;

use super::super::aarch64::{A64Emitter, LR, SP, XZR, ldp_off, ldp_post, stp_pre};

pub(in crate::encode) fn emit_pair(e: &mut A64Emitter, ops: &[MachOp]) -> usize {
    // The link register stays at old SP - 8. The other word belongs to
    // the frame being allocated or released, and its value is discarded on exit.
    match ops {
        [MachOp::FrameEnter { frame: 16 }, ..] => {
            e.w(stp_pre(XZR, LR, SP, -16));
            return 1;
        }
        [MachOp::FrameExit { frame: 16 }, ..] => {
            e.w(ldp_post(XZR, LR, SP, 16));
            return 1;
        }
        _ => {}
    }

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
    {
        return 0;
    }
    let Some((lo, hi, offset)) = ordered_pair(*first, *off, *second, *next) else {
        return 0;
    };
    e.w(ldp_off(lo, hi, *base, offset));
    2
}

fn ordered_pair(a: u8, off: i32, b: u8, next: i32) -> Option<(u8, u8, i32)> {
    let (lo, start, hi, end) = if off <= next {
        (a, off, b, next)
    } else {
        (b, next, a, off)
    };
    if !(-256..=504).contains(&start) || start % 8 != 0 || end != start + 8 {
        return None;
    }
    Some((lo, hi, start))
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

    #[test]
    fn descending_loads_keep_each_destination_and_the_original_base() {
        let mut emitter = A64Emitter::new();
        let ops = [
            MachOp::Load { dst: 9, base: 12, off: 16 },
            MachOp::Load { dst: 12, base: 12, off: 8 },
        ];
        assert_eq!(emit_pair(&mut emitter, &ops), 2);
        assert_eq!(emitter.read(0), ldp_off(12, 9, 12, 8));
        let dependent = [ops[1].clone(), ops[0].clone()];
        assert_eq!(emit_pair(&mut emitter, &dependent), 0);
    }

    #[test]
    fn sixteen_byte_frame_keeps_link_register_at_old_sp_minus_eight() {
        let mut emitter = A64Emitter::new();
        assert_eq!(emit_pair(&mut emitter, &[MachOp::FrameEnter { frame: 16 }]), 1);
        assert_eq!(emit_pair(&mut emitter, &[MachOp::FrameExit { frame: 16 }]), 1);
        assert_eq!(emitter.read(0), 0xa9bf_7bff);
        assert_eq!(emitter.read(4), 0xa8c1_7bff);
        assert_eq!(emit_pair(&mut emitter, &[MachOp::FrameEnter { frame: 32 }]), 0);
    }
}
