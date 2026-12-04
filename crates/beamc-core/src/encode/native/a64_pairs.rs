//! Pair adjacent ordinary 64-bit loads, cold-only 64-bit stores, compare-and-branch
//! (`cbz`/`cbnz`), reduction-check `subs`, and compact small frames in the native AArch64 emitter.

use crate::mach::{AluOp, Cond, MachOp, A64_REGS, FPR_BASE};

use super::super::aarch64::{
    A64Emitter, LR, OpsState, SP, XZR, addsub_imm, ldp_off, ldp_post, stp_off, stp_pre,
};

const FIX_B19: u8 = 1;

pub(in crate::encode) fn emit_pair(
    e: &mut A64Emitter,
    st: &mut OpsState,
    ops: &[MachOp],
    in_cold: bool,
) -> usize {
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
        // Fuse `cmp x, #0; b.eq/b.ne label` into `cbz/cbnz x, label` whenever NZCV flags
        // are not consumed by a subsequent flag-reading instruction. Uses the same 19-bit
        // signed PC-relative offset (`FIX_B19`, ±1 MiB) and relaxation as `b.cond`.
        [
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: cond @ (Cond::Eq | Cond::Ne), label },
            rest @ ..,
        ] if *a < SP && !matches!(rest.first(), Some(MachOp::Jcc { .. } | MachOp::SetCC { .. })) =>
        {
            let opcode = if *cond == Cond::Eq { 0xB400_0000 } else { 0xB500_0000 };
            st.fix_pos.push(e.pos());
            st.fix_label.push(*label);
            st.fix_kind.push(FIX_B19);
            e.w(opcode | u32::from(*a));
            return 2;
        }
        // Fuse `sub reds, reds, #imm12; cmp reds, #0; b.<signed>` into `subs reds, reds, #imm12`
        // followed by the original `b.<signed>`. The reduction counter stays well within signed
        // range (never near i64::MIN), so `subs` produces identical signed flags without `cmp #0`.
        [
            MachOp::AluRI { op: AluOp::Sub, dst, imm },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq | Cond::Ne | Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge, .. },
            rest @ ..,
        ] if *dst == A64_REGS.reds
            && *a == A64_REGS.reds
            && (1..=4095).contains(imm)
            && !matches!(rest.first(), Some(MachOp::Jcc { .. } | MachOp::SetCC { .. })) =>
        {
            e.w(addsub_imm(true, true, *dst, *dst, *imm as u32, false));
            return 2;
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
    use alloc::vec::Vec;
    use crate::mach::A64_REGS;

    fn empty_state() -> OpsState {
        OpsState {
            labels: Vec::new(),
            fix_pos: Vec::new(),
            fix_label: Vec::new(),
            fix_kind: Vec::new(),
            sp_pcs: Vec::new(),
            relocs: Vec::new(),
            func_fixups: Vec::new(),
            bad: false,
        }
    }

    #[test]
    fn load_pair_keeps_registers_and_signed_offset() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let base = A64_REGS.heap;
        let ops = [
            MachOp::Load { dst: 2, base, off: -256 },
            MachOp::Load { dst: 4, base, off: -248 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &ops, false), 2);
        assert_eq!(emitter.read(0), 0xa970_1002 | (u32::from(base) << 5));
    }

    #[test]
    fn load_pair_requires_two_distinct_destinations_and_preserves_the_address() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let base = 12;
        for dst in [base, 4] {
            let ops = [
                MachOp::Load { dst, base, off: 504 },
                MachOp::Load { dst: 4, base, off: 512 },
            ];
            assert_eq!(emit_pair(&mut emitter, &mut st, &ops, false), 0);
        }
        let ops = [
            MachOp::Load { dst: 3, base, off: 504 },
            MachOp::Load { dst: 4, base, off: 512 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &ops, false), 2);
        assert_eq!(emitter.read(0), 0xa95f_9003 | (u32::from(base) << 5));
    }

    #[test]
    fn pairing_respects_access_range_and_labels() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let base = A64_REGS.sp;
        let first = MachOp::Load { dst: 3, base, off: 504 };
        let second = MachOp::Load { dst: 4, base, off: 512 };
        let outside = MachOp::Load { dst: 5, base, off: 520 };
        assert_eq!(emit_pair(&mut emitter, &mut st, &[second.clone(), outside], false), 0);
        assert_eq!(emit_pair(&mut emitter, &mut st, &[first, MachOp::Label(1), second], false), 0);
    }

    #[test]
    fn descending_loads_keep_each_destination_and_the_original_base() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let ops = [
            MachOp::Load { dst: 9, base: 12, off: 16 },
            MachOp::Load { dst: 12, base: 12, off: 8 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &ops, false), 2);
        assert_eq!(emitter.read(0), ldp_off(12, 9, 12, 8));
        let dependent = [ops[1].clone(), ops[0].clone()];
        assert_eq!(emit_pair(&mut emitter, &mut st, &dependent, false), 0);
    }

    #[test]
    fn sixteen_byte_frame_keeps_link_register_at_old_sp_minus_eight() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        assert_eq!(emit_pair(&mut emitter, &mut st, &[MachOp::FrameEnter { frame: 16 }], false), 1);
        assert_eq!(emit_pair(&mut emitter, &mut st, &[MachOp::FrameExit { frame: 16 }], false), 1);
        assert_eq!(emitter.read(0), 0xa9bf_7bff);
        assert_eq!(emitter.read(4), 0xa8c1_7bff);
        assert_eq!(emit_pair(&mut emitter, &mut st, &[MachOp::FrameEnter { frame: 32 }], false), 0);
    }

    #[test]
    fn store_pair_only_fires_in_cold_blocks_and_respects_order_and_range() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let ctx = A64_REGS.ctx;
        let pair = [
            MachOp::Store { src: 2, base: ctx, off: 64 },
            MachOp::Store { src: 3, base: ctx, off: 72 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &pair, false), 0);
        assert_eq!(emit_pair(&mut emitter, &mut st, &pair, true), 2);
        assert_eq!(emitter.read(0), stp_off(2, 3, ctx, 64));

        // Duplicate source register and descending offsets are valid for cold STP.
        let dup_desc = [
            MachOp::Store { src: 5, base: SP, off: 16 },
            MachOp::Store { src: 5, base: SP, off: 8 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &dup_desc, true), 2);
        assert_eq!(emitter.read(4), stp_off(5, 5, SP, 8));

        // FP stores pair in cold blocks only.
        let fp_pair_ops = [
            MachOp::Store { src: FPR_BASE + 1, base: SP, off: 24 },
            MachOp::Store { src: FPR_BASE + 2, base: SP, off: 32 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &fp_pair_ops, false), 0);
        assert_eq!(emit_pair(&mut emitter, &mut st, &fp_pair_ops, true), 2);
        assert_eq!(emitter.read(8), fp_pair(false, 1, 2, SP, 24));

        // SP as store source or out-of-range offset must not pair.
        assert_eq!(
            emit_pair(
                &mut emitter,
                &mut st,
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
                &mut st,
                &[
                    MachOp::Store { src: 2, base: ctx, off: 512 },
                    MachOp::Store { src: 3, base: ctx, off: 520 },
                ],
                true,
            ),
            0
        );
    }

    #[test]
    fn cbz_cbnz_fuses_zero_compare_only_when_flags_are_dead() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let eq_ops = [
            MachOp::CmpRI { a: 5, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 7 },
            MachOp::Ret,
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &eq_ops, false), 2);
        assert_eq!(emitter.read(0), 0xB400_0005);
        assert_eq!(st.fix_pos, [0]);
        assert_eq!(st.fix_label, [7]);
        assert_eq!(st.fix_kind, [FIX_B19]);

        let ne_ops = [
            MachOp::CmpRI { a: 9, imm: 0 },
            MachOp::Jcc { cond: Cond::Ne, label: 11 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &ne_ops, false), 2);
        assert_eq!(emitter.read(4), 0xB500_0009);
        assert_eq!(st.fix_pos, [0, 4]);
        assert_eq!(st.fix_label, [7, 11]);
        assert_eq!(st.fix_kind, [FIX_B19, FIX_B19]);

        // Live flags consumed by a second branch or SetCC must NOT fuse.
        let live_jcc = [
            MachOp::CmpRI { a: 5, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 7 },
            MachOp::Jcc { cond: Cond::Lt, label: 8 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &live_jcc, false), 0);
        let live_setcc = [
            MachOp::CmpRI { a: 5, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 7 },
            MachOp::SetCC { cond: Cond::Ne, dst: 1 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &live_setcc, false), 0);
    }

    #[test]
    fn reds_sub_cmp_zero_fuses_into_subs() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let reds = A64_REGS.reds;
        let ops = [
            MachOp::AluRI { op: AluOp::Sub, dst: reds, imm: 1 },
            MachOp::CmpRI { a: reds, imm: 0 },
            MachOp::Jcc { cond: Cond::Le, label: 3 },
            MachOp::Ret,
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &ops, false), 2);
        assert_eq!(emitter.read(0), addsub_imm(true, true, reds, reds, 1, false));

        // Non-reds register must NOT fuse signed SUBS.
        let non_reds = [
            MachOp::AluRI { op: AluOp::Sub, dst: 2, imm: 1 },
            MachOp::CmpRI { a: 2, imm: 0 },
            MachOp::Jcc { cond: Cond::Le, label: 3 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &non_reds, false), 0);
    }
}
