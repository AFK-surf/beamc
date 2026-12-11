//! Pair adjacent ordinary 64-bit loads, cold-only 64-bit stores, compare-and-branch
//! (`cbz`/`cbnz`), test-bit-and-branch (`tbz`/`tbnz`), flag-setting ALU (`ands`/`subs`),
//! and compact small frames in the native AArch64 emitter.

use alloc::vec::Vec;

use crate::mach::{tail_jump_reads, AluOp, Cond, MachOp, ShiftOp, A64_REGS, FPR_BASE};

use super::super::aarch64::{
    A64Emitter, LR, OpsState, SP, XZR, addsub_imm, encode_bitmask, ldp_off, ldp_post,
    logic_imm_enc, stp_off, stp_pre,
};

const FIX_B19: u8 = 1;

fn reads_flags(op: Option<&MachOp>) -> bool {
    matches!(op, Some(MachOp::Jcc { .. } | MachOp::SetCC { .. }))
}

fn tbz_op(ne: bool, rt: u8, bit: u32) -> u32 {
    let b5 = (bit >> 5) & 1;
    let b40 = bit & 0x1F;
    0x3600_0000
        | (b5 << 31)
        | (u32::from(ne) << 24)
        | (b40 << 19)
        | u32::from(rt)
}

/// Returns `true` when `reg` is a non-allocatable scratch register (`s0`/`s1`) and is
/// provably overwritten or hits a control boundary before any read on the fallthrough path.
/// A label is not a boundary: the fallthrough path continues through it, and a dense
/// jump-table dispatch label is followed by a `TailJmpInd` that reads `s0`.
fn is_scratch_dead_after(reg: u8, rest: &[MachOp]) -> bool {
    if reg != A64_REGS.s0 && reg != A64_REGS.s1 {
        return false;
    }
    let mut steps = 0usize;
    while steps < rest.len() && steps < 16 {
        match &rest[steps] {
            MachOp::Label(_) => {}
            MachOp::Ret
            | MachOp::Jmp { .. }
            | MachOp::TailJmpFunc { .. }
            | MachOp::CallFunc { .. }
            | MachOp::CallRt { .. }
            | MachOp::Trap
            | MachOp::FrameExit { .. }
            | MachOp::GrowStack { .. } => return true,
            MachOp::TailJmpInd { reg: target } if !tail_jump_reads(*target, A64_REGS.s0, reg) => {
                return true;
            }
            MachOp::CallInd { reg: target, .. } if *target != reg => {
                return true;
            }
            MachOp::MovRI { dst, .. }
            | MachOp::PrimDesc { dst, .. }
            | MachOp::SetCC { dst, .. }
                if *dst == reg =>
            {
                return true;
            }
            MachOp::MovRR { dst, src } if *dst == reg && *src != reg => return true,
            MachOp::Load { dst, base, .. } | MachOp::Lea { dst, base, .. }
                if *dst == reg && *base != reg =>
            {
                return true;
            }
            MachOp::MovRI { .. }
            | MachOp::PrimDesc { .. }
            | MachOp::SetCC { .. }
            | MachOp::Jcc { .. } => {}
            MachOp::MovRR { src, .. } if *src != reg => {}
            MachOp::Load { base, .. } | MachOp::Lea { base, .. } if *base != reg => {}
            MachOp::Store { src, base, .. } if *src != reg && *base != reg => {}
            MachOp::CmpRI { a, .. } if *a != reg => {}
            MachOp::CmpRR { a, b } if *a != reg && *b != reg => {}
            MachOp::AluRI { dst, .. } | MachOp::Shift { dst, .. } if *dst != reg => {}
            MachOp::AluRR { dst, src, .. } if *dst != reg && *src != reg => {}
            _ => return false,
        }
        steps += 1;
    }
    false
}

pub(in crate::encode) fn emit_pair(
    e: &mut A64Emitter,
    st: &mut OpsState,
    tbz_fixups: &mut Vec<(u32, u32)>,
    ops: &[MachOp],
    in_cold: bool,
) -> usize {
    // The link register stays at old SP - 8. The other word belongs to
    // the frame being allocated or released, and its value is discarded on exit.
    match ops {
        [MachOp::FrameEnter { frame: 16 }, ..] if st.saved_csr_mask == 0 => {
            e.w(stp_pre(XZR, LR, SP, -16));
            return 1;
        }
        [MachOp::FrameExit { frame: 16 }, ..] if st.saved_csr_mask == 0 => {
            e.w(ldp_post(XZR, LR, SP, 16));
            return 1;
        }
        // Fuse `[MovRR?, Shift Shr amt, And 1, CmpRI 0, Jcc(Eq|Ne)]` -> `tbz/tbnz src, #amt, label`
        [
            MachOp::MovRR { dst, src },
            MachOp::Shift { op: ShiftOp::Shr, dst: d1, amt },
            MachOp::AluRI { op: AluOp::And, dst: d2, imm: 1 },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: cond @ (Cond::Eq | Cond::Ne), label },
            rest @ ..,
        ] if dst == d1
            && dst == d2
            && dst == a
            && *src < SP
            && *amt < 64
            && !reads_flags(rest.first())
            && is_scratch_dead_after(*dst, rest) =>
        {
            tbz_fixups.push((e.pos(), *label));
            e.w(tbz_op(*cond == Cond::Ne, *src, u32::from(*amt)));
            return 5;
        }
        [
            MachOp::Shift { op: ShiftOp::Shr, dst, amt },
            MachOp::AluRI { op: AluOp::And, dst: d2, imm: 1 },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: cond @ (Cond::Eq | Cond::Ne), label },
            rest @ ..,
        ] if dst == d2
            && dst == a
            && *dst < SP
            && *amt < 64
            && !reads_flags(rest.first())
            && is_scratch_dead_after(*dst, rest) =>
        {
            tbz_fixups.push((e.pos(), *label));
            e.w(tbz_op(*cond == Cond::Ne, *dst, u32::from(*amt)));
            return 4;
        }
        // Fuse `[MovRR?, And (1 << b), CmpRI 0, Jcc(Eq|Ne)]` -> `tbz/tbnz src, #b, label`
        [
            MachOp::MovRR { dst, src },
            MachOp::AluRI { op: AluOp::And, dst: d2, imm },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: cond @ (Cond::Eq | Cond::Ne), label },
            rest @ ..,
        ] if dst == d2
            && dst == a
            && *src < SP
            && *imm > 0
            && (*imm as u32).is_power_of_two()
            && !reads_flags(rest.first())
            && is_scratch_dead_after(*dst, rest) =>
        {
            tbz_fixups.push((e.pos(), *label));
            e.w(tbz_op(*cond == Cond::Ne, *src, (*imm as u32).trailing_zeros()));
            return 4;
        }
        [
            MachOp::AluRI { op: AluOp::And, dst, imm },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: cond @ (Cond::Eq | Cond::Ne), label },
            rest @ ..,
        ] if dst == a
            && *dst < SP
            && *imm > 0
            && (*imm as u32).is_power_of_two()
            && !reads_flags(rest.first())
            && is_scratch_dead_after(*dst, rest) =>
        {
            tbz_fixups.push((e.pos(), *label));
            e.w(tbz_op(*cond == Cond::Ne, *dst, (*imm as u32).trailing_zeros()));
            return 3;
        }
        // Fuse `[MovRR?, And #imm, CmpRI 0, SetCC(Eq|Ne)]` -> `ands dst, src, #imm` + `cset`
        [
            MachOp::MovRR { dst, src },
            MachOp::AluRI { op: AluOp::And, dst: d2, imm },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::SetCC { cond: Cond::Eq | Cond::Ne, .. },
            rest @ ..,
        ] if dst == d2 && dst == a && *dst < SP && *src < SP && !reads_flags(rest.first()) => {
            if let Some(bm) = encode_bitmask((*imm as i64) as u64) {
                e.w(logic_imm_enc(3, *dst, *src, bm));
                return 3;
            }
        }
        [
            MachOp::AluRI { op: AluOp::And, dst, imm },
            MachOp::CmpRI { a, imm: 0 },
            MachOp::SetCC { cond: Cond::Eq | Cond::Ne, .. },
            rest @ ..,
        ] if dst == a && *dst < SP && !reads_flags(rest.first()) => {
            if let Some(bm) = encode_bitmask((*imm as i64) as u64) {
                e.w(logic_imm_enc(3, *dst, *dst, bm));
                return 2;
            }
        }
        // Fuse `cmp x, #0; b.eq/b.ne label` into `cbz/cbnz x, label` whenever NZCV flags
        // are not consumed by a subsequent flag-reading instruction. Uses the same 19-bit
        // signed PC-relative offset (`FIX_B19`, ±1 MiB) and relaxation as `b.cond`.
        [
            MachOp::CmpRI { a, imm: 0 },
            MachOp::Jcc { cond: cond @ (Cond::Eq | Cond::Ne), label },
            rest @ ..,
        ] if *a < SP && !reads_flags(rest.first()) =>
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
            && !reads_flags(rest.first()) =>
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
        // Pair 64-bit stores in cold blocks, on fresh young-heap allocations (`x26`), on
        // pre-call `ctx` (`x28`) argument writes, and on `sp` slots not immediately reloaded.
        [MachOp::Store { src: first, base, off }, MachOp::Store { src: second, base: other, off: next }, rest @ ..]
            if base == other && *base <= SP =>
        {
            if *first < SP
                && *second < SP
                && (in_cold
                    || *base == A64_REGS.heap
                    || *base == A64_REGS.ctx
                    || (*base == SP && sp_pair_safe(rest, *off, *next)))
            {
                let Some((lo, hi, offset)) = ordered_pair(*first, *off, *second, *next) else {
                    return 0;
                };
                e.w(stp_off(lo, hi, *base, offset));
                return 2;
            }
            if (in_cold || *base == A64_REGS.heap) && is_fp(*first) && is_fp(*second) {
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

/// Returns `true` when neither `[sp, #off0]` nor `[sp, #off1]` is reloaded before a call/control
/// boundary or within the next 8 ops, avoiding 128-bit `stp` -> 64-bit `ldr` forwarding stalls.
fn sp_pair_safe(rest: &[MachOp], off0: i32, off1: i32) -> bool {
    for op in rest.iter().take(8) {
        match op {
            MachOp::CallFunc { .. }
            | MachOp::CallRt { .. }
            | MachOp::CallInd { .. }
            | MachOp::TailJmpFunc { .. }
            | MachOp::TailJmpInd { .. }
            | MachOp::Ret
            | MachOp::Jmp { .. }
            | MachOp::Jcc { .. }
            | MachOp::Label(_)
            | MachOp::FrameExit { .. }
            | MachOp::Trap => return true,
            MachOp::Load { base, off, .. } if *base == SP && (*off == off0 || *off == off1) => {
                return false;
            }
            _ => {}
        }
    }
    true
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
            saved_csr_mask: 0,
            bad: false,
        }
    }

    #[test]
    fn load_pair_keeps_registers_and_signed_offset() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let mut tbz = Vec::new();
        let base = A64_REGS.heap;
        let ops = [
            MachOp::Load { dst: 2, base, off: -256 },
            MachOp::Load { dst: 4, base, off: -248 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &ops, false), 2);
        assert_eq!(emitter.read(0), 0xa970_1002 | (u32::from(base) << 5));
    }

    #[test]
    fn load_pair_requires_two_distinct_destinations_and_preserves_the_address() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let mut tbz = Vec::new();
        let base = 12;
        for dst in [base, 4] {
            let ops = [
                MachOp::Load { dst, base, off: 504 },
                MachOp::Load { dst: 4, base, off: 512 },
            ];
            assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &ops, false), 0);
        }
        let ops = [
            MachOp::Load { dst: 3, base, off: 504 },
            MachOp::Load { dst: 4, base, off: 512 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &ops, false), 2);
        assert_eq!(emitter.read(0), 0xa95f_9003 | (u32::from(base) << 5));
    }

    #[test]
    fn pairing_respects_access_range_and_labels() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let mut tbz = Vec::new();
        let base = A64_REGS.sp;
        let first = MachOp::Load { dst: 3, base, off: 504 };
        let second = MachOp::Load { dst: 4, base, off: 512 };
        let outside = MachOp::Load { dst: 5, base, off: 520 };
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &[second.clone(), outside], false), 0);
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &[first, MachOp::Label(1), second], false), 0);
    }

    #[test]
    fn descending_loads_keep_each_destination_and_the_original_base() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let mut tbz = Vec::new();
        let ops = [
            MachOp::Load { dst: 9, base: 12, off: 16 },
            MachOp::Load { dst: 12, base: 12, off: 8 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &ops, false), 2);
        assert_eq!(emitter.read(0), ldp_off(12, 9, 12, 8));
        let dependent = [ops[1].clone(), ops[0].clone()];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &dependent, false), 0);
    }

    #[test]
    fn sixteen_byte_frame_keeps_link_register_at_old_sp_minus_eight() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let mut tbz = Vec::new();
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &[MachOp::FrameEnter { frame: 16 }], false), 1);
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &[MachOp::FrameExit { frame: 16 }], false), 1);
        assert_eq!(emitter.read(0), 0xa9bf_7bff);
        assert_eq!(emitter.read(4), 0xa8c1_7bff);
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &[MachOp::FrameEnter { frame: 32 }], false), 0);
    }

    #[test]
    fn store_pair_respects_base_reload_safety_order_and_range() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let mut tbz = Vec::new();
        let ctx = A64_REGS.ctx;
        // Hot ctx stores (pre-call x_regs writes) pair directly into STP.
        let pair = [
            MachOp::Store { src: 2, base: ctx, off: 64 },
            MachOp::Store { src: 3, base: ctx, off: 72 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &pair, false), 2);
        assert_eq!(emitter.read(0), stp_off(2, 3, ctx, 64));

        // Hot SP stores with immediate reload must NOT pair; pre-call SP stores DO pair.
        let sp_reloaded = [
            MachOp::Store { src: 5, base: SP, off: 16 },
            MachOp::Store { src: 6, base: SP, off: 8 },
            MachOp::Load { dst: 7, base: SP, off: 8 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &sp_reloaded, false), 0);
        let dup_desc = [
            MachOp::Store { src: 5, base: SP, off: 16 },
            MachOp::Store { src: 5, base: SP, off: 8 },
            MachOp::CallFunc { func: 0, safepoint: 0 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &dup_desc, false), 2);
        assert_eq!(emitter.read(4), stp_off(5, 5, SP, 8));

        // Hot non-heap FP stores stay unpaired; cold FP stores pair.
        let fp_pair_ops = [
            MachOp::Store { src: FPR_BASE + 1, base: SP, off: 24 },
            MachOp::Store { src: FPR_BASE + 2, base: SP, off: 32 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &fp_pair_ops, false), 0);
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &fp_pair_ops, true), 2);
        assert_eq!(emitter.read(8), fp_pair(false, 1, 2, SP, 24));

        // SP as store source or out-of-range offset must not pair.
        assert_eq!(
            emit_pair(
                &mut emitter,
                &mut st,
                &mut tbz,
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
                &mut tbz,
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
        let mut tbz = Vec::new();
        let eq_ops = [
            MachOp::CmpRI { a: 5, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 7 },
            MachOp::Ret,
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &eq_ops, false), 2);
        assert_eq!(emitter.read(0), 0xB400_0005);
        assert_eq!(st.fix_pos, [0]);
        assert_eq!(st.fix_label, [7]);
        assert_eq!(st.fix_kind, [FIX_B19]);

        let ne_ops = [
            MachOp::CmpRI { a: 9, imm: 0 },
            MachOp::Jcc { cond: Cond::Ne, label: 11 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &ne_ops, false), 2);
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
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &live_jcc, false), 0);
        let live_setcc = [
            MachOp::CmpRI { a: 5, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 7 },
            MachOp::SetCC { cond: Cond::Ne, dst: 1 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &live_setcc, false), 0);
    }

    #[test]
    fn reds_sub_cmp_zero_fuses_into_subs() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let mut tbz = Vec::new();
        let reds = A64_REGS.reds;
        let ops = [
            MachOp::AluRI { op: AluOp::Sub, dst: reds, imm: 1 },
            MachOp::CmpRI { a: reds, imm: 0 },
            MachOp::Jcc { cond: Cond::Le, label: 3 },
            MachOp::Ret,
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &ops, false), 2);
        assert_eq!(emitter.read(0), addsub_imm(true, true, reds, reds, 1, false));

        // Non-reds register must NOT fuse signed SUBS.
        let non_reds = [
            MachOp::AluRI { op: AluOp::Sub, dst: 2, imm: 1 },
            MachOp::CmpRI { a: 2, imm: 0 },
            MachOp::Jcc { cond: Cond::Le, label: 3 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &non_reds, false), 0);
    }

    #[test]
    fn tbz_tbnz_fuses_single_bit_tests_only_when_scratch_and_flags_are_dead() {
        let mut emitter = A64Emitter::new();
        let mut st = empty_state();
        let mut tbz = Vec::new();
        let s0 = A64_REGS.s0;

        // MovRR + And(1<<4) + CmpRI(0) + Jcc(Ne) -> tbnz x2, #4, label 9
        let mov_and = [
            MachOp::MovRR { dst: s0, src: 2 },
            MachOp::AluRI { op: AluOp::And, dst: s0, imm: 16 },
            MachOp::CmpRI { a: s0, imm: 0 },
            MachOp::Jcc { cond: Cond::Ne, label: 9 },
            MachOp::MovRI { dst: s0, imm: 0 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &mov_and, false), 4);
        assert_eq!(emitter.read(0), tbz_op(true, 2, 4));
        assert_eq!(tbz, [(0, 9)]);

        // Shift(Shr, 63) + And(1) + CmpRI(0) + Jcc(Eq) -> tbz s0, #63, label 12
        let shr_and = [
            MachOp::Shift { op: ShiftOp::Shr, dst: s0, amt: 63 },
            MachOp::AluRI { op: AluOp::And, dst: s0, imm: 1 },
            MachOp::CmpRI { a: s0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 12 },
            MachOp::Ret,
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &shr_and, false), 4);
        assert_eq!(emitter.read(4), tbz_op(false, s0, 63));
        assert_eq!(tbz, [(0, 9), (4, 12)]);

        // Live scratch (read after branch) must NOT fuse into tbz/tbnz.
        let live_scratch = [
            MachOp::AluRI { op: AluOp::And, dst: s0, imm: 1 },
            MachOp::CmpRI { a: s0, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 12 },
            MachOp::MovRR { dst: 3, src: s0 },
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &live_scratch, false), 0);

        // Non-scratch allocatable register must NOT fuse (may be live on taken edge).
        let non_scratch = [
            MachOp::AluRI { op: AluOp::And, dst: 2, imm: 1 },
            MachOp::CmpRI { a: 2, imm: 0 },
            MachOp::Jcc { cond: Cond::Eq, label: 12 },
            MachOp::Ret,
        ];
        assert_eq!(emit_pair(&mut emitter, &mut st, &mut tbz, &non_scratch, false), 0);
    }
}
