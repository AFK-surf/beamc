//! Pair adjacent ordinary 64-bit loads, cold-only 64-bit stores, and compact small frames in the native AArch64 emitter.

use crate::mach::{MachOp, FPR_BASE};

use super::super::aarch64::{A64Emitter, LR, SP, XZR, ldp_off, ldp_post, stp_off, stp_pre};

pub(in crate::encode) fn emit_pair(e: &mut A64Emitter, ops: &[MachOp], in_cold: bool) -> usize {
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
    match ops {
        [MachOp::Load { dst: first, base, off }, MachOp::Load { dst: second, base: other, off: next }, ..]
            if base == other && *base <= SP =>
        {
            if *first < SP && *second < SP {
                // Each original load must fit one instruction without materializing
                // an address in the scratch register.
                if first == second || first == base {
                    return 0;
                }
                let Some((lo, hi, offset)) = ordered_pair(*first, *off, *second, *next) else {
                    return 0;
                };
                e.w(ldp_off(lo, hi, *base, offset));
                return 2;
            }
            if in_cold && is_fp(*first) && is_fp(*second) && first != second {
                let Some((lo, hi, offset)) = ordered_pair(*first, *off, *second, *next) else {
                    return 0;
                };
                e.w(fp_pair(true, lo - FPR_BASE, hi - FPR_BASE, *base, offset));
                return 2;
            }
        }
        // Only pair stores in out-of-line cold blocks so hot paths never pay STP
        // store-forwarding / throughput penalties on Apple Silicon or other cores.
        [MachOp::Store { src: first, base, off }, MachOp::Store { src: second, base: other, off: next }, ..]
            if in_cold && base == other && *base <= SP =>
        {
            if *first < SP && *second < SP {
                let Some((lo, hi, offset)) = ordered_pair(*first, *off, *second, *next) else {
                    return 0;
                };
                e.w(stp_off(lo, hi, *base, offset));
                return 2;
            }
            if is_fp(*first) && is_fp(*second) {
                let Some((lo, hi, offset)) = ordered_pair(*first, *off, *second, *next) else {
                    return 0;
                };
                e.w(fp_pair(false, lo - FPR_BASE, hi - FPR_BASE, *base, offset));
                return 2;
            }
        }
        _ => {}
    }
    0
}

fn is_fp(reg: u8) -> bool {
    (FPR_BASE..FPR_BASE + 32).contains(&reg)
}

fn fp_pair(load: bool, t1: u8, t2: u8, base: u8, off: i32) -> u32 {
    let opcode = if load { 0x6D40_0000 } else { 0x6D00_0000 };
    opcode
        | ((((off / 8) as u32) & 0x7F) << 15)
        | (u32::from(t2) << 10)
        | (u32::from(base) << 5)
        | u32::from(t1)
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
        assert_eq!(emit_pair(&mut emitter, &ops, false), 2);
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
            assert_eq!(emit_pair(&mut emitter, &ops, false), 0);
        }
        let ops = [
            MachOp::Load { dst: 3, base, off: 504 },
            MachOp::Load { dst: 4, base, off: 512 },
        ];
        assert_eq!(emit_pair(&mut emitter, &ops, false), 2);
        assert_eq!(emitter.read(0), 0xa95f_9003 | (u32::from(base) << 5));
    }

    #[test]
    fn pairing_respects_access_range_and_labels() {
        let mut emitter = A64Emitter::new();
        let base = A64_REGS.sp;
        let first = MachOp::Load { dst: 3, base, off: 504 };
        let second = MachOp::Load { dst: 4, base, off: 512 };
        let outside = MachOp::Load { dst: 5, base, off: 520 };
        assert_eq!(emit_pair(&mut emitter, &[second.clone(), outside], false), 0);
        assert_eq!(emit_pair(&mut emitter, &[first, MachOp::Label(1), second], false), 0);
    }

    #[test]
    fn descending_loads_keep_each_destination_and_the_original_base() {
        let mut emitter = A64Emitter::new();
        let ops = [
            MachOp::Load { dst: 9, base: 12, off: 16 },
            MachOp::Load { dst: 12, base: 12, off: 8 },
        ];
        assert_eq!(emit_pair(&mut emitter, &ops, false), 2);
        assert_eq!(emitter.read(0), ldp_off(12, 9, 12, 8));
        let dependent = [ops[1].clone(), ops[0].clone()];
        assert_eq!(emit_pair(&mut emitter, &dependent, false), 0);
    }

    #[test]
    fn sixteen_byte_frame_keeps_link_register_at_old_sp_minus_eight() {
        let mut emitter = A64Emitter::new();
        assert_eq!(emit_pair(&mut emitter, &[MachOp::FrameEnter { frame: 16 }], false), 1);
        assert_eq!(emit_pair(&mut emitter, &[MachOp::FrameExit { frame: 16 }], false), 1);
        assert_eq!(emitter.read(0), 0xa9bf_7bff);
        assert_eq!(emitter.read(4), 0xa8c1_7bff);
        assert_eq!(emit_pair(&mut emitter, &[MachOp::FrameEnter { frame: 32 }], false), 0);
    }

    #[test]
    fn store_pair_only_fires_in_cold_blocks_and_respects_order_and_range() {
        let mut emitter = A64Emitter::new();
        let ctx = A64_REGS.ctx;
        let pair = [
            MachOp::Store { src: 2, base: ctx, off: 64 },
            MachOp::Store { src: 3, base: ctx, off: 72 },
        ];
        assert_eq!(emit_pair(&mut emitter, &pair, false), 0);
        assert_eq!(emit_pair(&mut emitter, &pair, true), 2);
        assert_eq!(emitter.read(0), stp_off(2, 3, ctx, 64));

        // Duplicate source register and descending offsets are valid for cold STP.
        let dup_desc = [
            MachOp::Store { src: 5, base: SP, off: 16 },
            MachOp::Store { src: 5, base: SP, off: 8 },
        ];
        assert_eq!(emit_pair(&mut emitter, &dup_desc, true), 2);
        assert_eq!(emitter.read(4), stp_off(5, 5, SP, 8));

        // FP stores pair in cold blocks only.
        let fp_pair_ops = [
            MachOp::Store { src: FPR_BASE + 1, base: SP, off: 24 },
            MachOp::Store { src: FPR_BASE + 2, base: SP, off: 32 },
        ];
        assert_eq!(emit_pair(&mut emitter, &fp_pair_ops, false), 0);
        assert_eq!(emit_pair(&mut emitter, &fp_pair_ops, true), 2);
        assert_eq!(emitter.read(8), fp_pair(false, 1, 2, SP, 24));

        // SP as store source or out-of-range offset must not pair.
        assert_eq!(
            emit_pair(
                &mut emitter,
                &[
                    MachOp::Store { src: SP, base: ctx, off: 0 },
                    MachOp::Store { src: 2, base: ctx, off: 8 },
                ],
                true,
            ),
            0
        );
        assert_eq!(
            emit_pair(
                &mut emitter,
                &[
                    MachOp::Store { src: 2, base: ctx, off: 512 },
                    MachOp::Store { src: 3, base: ctx, off: 520 },
                ],
                true,
            ),
            0
        );
    }
}
