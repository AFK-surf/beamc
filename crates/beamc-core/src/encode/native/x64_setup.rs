//! Share cold call setup and exception exits across x86-64 functions, plus
//! x86-64 scratch-register memory-operand fusion (`emit_mem_pair`).

use alloc::{string::String, vec::Vec};

use crate::abi::TERM_THE_NON_VALUE;
use crate::abi_names::native_thunk::{NativeThunk, X86_GROW_FRAME};
use crate::mach::{tail_jump_reads, AluOp, Cond, MachOp, FPR_BASE, X86_REGS};
use crate::CompileError;

use super::super::x86_64::{emit_primitive_id, X86Emitter};
use super::super::{enc_err, patch_u32, PrimFixup, RelocKind, Relocation};
use super::setup::{match_site, MatchCfg, Setup, PREFIX};

fn record(setup: Setup, e: &mut X86Emitter, relocs: &mut Vec<Relocation>) {
    let (symbol, addend) = setup.encode_reloc(0);
    let pos = if setup.is_tail_jump() {
        let pos = e.jmp32();
        if !matches!(setup, Setup::Propagate(_, _) | Setup::FrameExitRet(_, _)) {
            e.ud2();
        }
        pos
    } else {
        e.call32()
    };
    relocs.push(Relocation {
        offset: pos as u32,
        symbol,
        kind: RelocKind::X86PcRel32,
        addend,
    });
}

fn emit_raise_tuple_finalize(e: &mut X86Emitter, class: u8, arity: u8) -> NativeThunk {
    e.op_mem(true, &[0xC7], 0, X86_REGS.heap, 0);
    e.buf.extend_from_slice(&(i32::from(arity) << 6).to_le_bytes());
    e.lea(X86_REGS.args[2], X86_REGS.heap, 2);
    e.alu_ri(AluOp::Add, X86_REGS.heap, i32::from(arity + 1) * 8);
    e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
    e.mov_ri(X86_REGS.args[1], u64::from(class));
    NativeThunk::Raise
}

fn emit_stub(
    setup: Setup,
    e: &mut X86Emitter,
    relocs: &mut Vec<Relocation>,
    prims: &super::super::PrimTable,
) -> Result<(), CompileError> {
    let thunk = match setup {
        Setup::Propagate(frame, mask) => {
            e.mov_ri(X86_REGS.rets[0], TERM_THE_NON_VALUE);
            super::super::x86_64::emit_frame_exit(e, frame, mask);
            e.ret();
            e.ud2();
            return Ok(());
        }
        Setup::FrameExitRet(frame, mask) => {
            super::super::x86_64::emit_frame_exit(e, frame, mask);
            e.ret();
            e.ud2();
            return Ok(());
        }
        Setup::GrowStack(frame) => {
            e.mov_ri(X86_GROW_FRAME, u64::from(frame));
            NativeThunk::GrowStack
        }
        Setup::Yield => {
            e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
            NativeThunk::Yield
        }
        Setup::CallWithCtx(thunk) => {
            e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
            thunk
        }
        Setup::CallImm { thunk, with_ctx, arg_idx, imm } => {
            if with_ctx {
                e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
            }
            e.mov_ri(X86_REGS.args[arg_idx as usize], imm);
            thunk
        }
        Setup::CallImm2 { thunk, with_ctx, a1, v1, a2, v2 } => {
            if with_ctx {
                e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
            }
            e.mov_ri(X86_REGS.args[a1 as usize], u64::from(v1));
            e.mov_ri(X86_REGS.args[a2 as usize], u64::from(v2));
            thunk
        }
        Setup::BsMatch(packed) => {
            e.mov_ri(X86_REGS.args[2], u64::from(packed >> 24));
            e.mov_ri(X86_REGS.args[3], u64::from((packed >> 8) & 0xFFFF));
            e.mov_ri(X86_REGS.args[4], u64::from(packed & 0xFF));
            NativeThunk::BsMatch
        }
        Setup::BifCmpFromRet(exact) => {
            e.mov_rr(X86_REGS.args[2], X86_REGS.rets[0]);
            e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
            e.mov_ri(X86_REGS.args[3], u64::from(exact));
            NativeThunk::BifCmp
        }
        Setup::RaiseReg(class, reg) => {
            // Move reason before clobbering args[0] (rdi) with ctx.
            e.mov_rr(X86_REGS.args[2], reg);
            e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
            e.mov_ri(X86_REGS.args[1], u64::from(class));
            NativeThunk::Raise
        }
        Setup::RaiseTuple(class, arity) => emit_raise_tuple_finalize(e, class, arity),
        Setup::RaiseTuple2(class, r1, r2) => {
            e.store(r1, X86_REGS.heap, 8);
            e.store(r2, X86_REGS.heap, 16);
            emit_raise_tuple_finalize(e, class, 2)
        }
        Setup::RaiseTuple2Spill(class, r1, sp_off) => {
            // Store r1 before clobbering s0; add 8 for the CALL return address on RSP.
            e.store(r1, X86_REGS.heap, 8);
            e.load(X86_REGS.s0, X86_REGS.sp, i32::from(sp_off) + 8);
            e.store(X86_REGS.s0, X86_REGS.heap, 16);
            emit_raise_tuple_finalize(e, class, 2)
        }
        Setup::PrimOpcode { opcode, nargs } => {
            let id = prims
                .payload_free_id(u32::from(opcode))
                .ok_or_else(|| enc_err("missing x86-64 payload-free primitive descriptor"))?;
            e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
            e.mov_ri(X86_REGS.args[1], u64::from(id));
            e.mov_ri(X86_REGS.args[2], u64::from(nargs));
            NativeThunk::Prim
        }
    };
    let symbol = NativeThunk::func_symbol(thunk.func_id())
        .ok_or_else(|| enc_err("missing x86-64 cold setup thunk symbol"))?;
    // Keep the return address pushed by the original caller and leave
    // its frame intact for the runtime thunk.
    relocs.push(Relocation {
        offset: e.jmp32() as u32,
        symbol: String::from(symbol),
        kind: RelocKind::X86PcRel32,
        addend: -4,
    });
    e.ud2();
    Ok(())
}

pub(in crate::encode) fn emit(
    e: &mut X86Emitter,
    relocs: &mut Vec<Relocation>,
    prim_fixups: &mut Vec<PrimFixup>,
    pcs: &mut [u32],
    ops: &[MachOp],
    in_cold: bool,
    saved_csr_mask: u8,
    prims: &[crate::ssa::PrimOp],
) -> usize {
    let cfg = MatchCfg { is_a64: false, in_cold, saved_csr_mask };
    let Some(site) = match_site(ops, cfg) else { return 0 };
    if let (
        Some(local),
        Setup::CallImm {
            thunk: NativeThunk::Prim,
            with_ctx: true,
            arg_idx: 2,
            imm,
        },
    ) = (site.caller_prim_local, site.setup)
    {
        if imm <= u64::from(u16::MAX) {
            if let Some(opcode) = prims
                .get(local as usize)
                .and_then(super::super::payload_free_prim_opcode)
            {
                record(
                    Setup::PrimOpcode {
                        opcode: opcode as u16,
                        nargs: imm as u16,
                    },
                    e,
                    relocs,
                );
                if let Some(pc) = site.safepoint.and_then(|id| pcs.get_mut(id as usize)) {
                    *pc = e.buf.len() as u32;
                }
                return site.consumed;
            }
        }
    }
    if let Some(local) = site.caller_prim_local {
        emit_primitive_id(e, prim_fixups, X86_REGS.args[1], local);
    }
    if let Some(reason) = site.caller_reason {
        e.mov_ri(X86_REGS.args[2], reason);
    }
    record(site.setup, e, relocs);
    if let Some(pc) = site.safepoint.and_then(|id| pcs.get_mut(id as usize)) {
        *pc = e.buf.len() as u32;
    }
    site.consumed
}

fn is_x64_scratch_dead_depth(
    ops: &[MachOp],
    start: usize,
    reg: u8,
    label_pos: &[usize],
    depth: u8,
) -> bool {
    let limit = ops.len().min(start + 48);
    let mut k = start;
    while k < limit {
        match &ops[k] {
            MachOp::FrameEnter { .. } | MachOp::FrameExit { .. } | MachOp::Label(_) => {}
            MachOp::Ret
            | MachOp::Trap
            | MachOp::TailJmpFunc { .. }
            | MachOp::CallFunc { .. }
            | MachOp::CallRt { .. }
            | MachOp::GrowStack { .. } => return true,
            MachOp::TailJmpInd { reg: target } => return !tail_jump_reads(*target, X86_REGS.s0, reg),
            MachOp::CallInd { reg: target, .. } => return *target != reg,
            MachOp::Jmp { label } => {
                if depth == 0 {
                    return false;
                }
                let lu = *label as usize;
                return lu < label_pos.len()
                    && label_pos[lu] != usize::MAX
                    && is_x64_scratch_dead_depth(ops, label_pos[lu] + 1, reg, label_pos, depth - 1);
            }
            MachOp::Jcc { label, .. } => {
                if depth == 0 {
                    return false;
                }
                let lu = *label as usize;
                return lu < label_pos.len()
                    && label_pos[lu] != usize::MAX
                    && is_x64_scratch_dead_depth(ops, k + 1, reg, label_pos, depth - 1)
                    && is_x64_scratch_dead_depth(ops, label_pos[lu] + 1, reg, label_pos, depth - 1);
            }
            MachOp::MovRI { dst, .. }
            | MachOp::PrimDesc { dst, .. }
            | MachOp::SetCC { dst, .. } => {
                if *dst == reg {
                    return true;
                }
            }
            MachOp::MovRR { dst, src } => {
                if *src == reg {
                    return false;
                }
                if *dst == reg {
                    return true;
                }
            }
            MachOp::Load { dst, base, .. } | MachOp::Lea { dst, base, .. } => {
                if *base == reg {
                    return false;
                }
                if *dst == reg {
                    return true;
                }
            }
            MachOp::Store { src, base, .. } => {
                if *src == reg || *base == reg {
                    return false;
                }
            }
            MachOp::CmpRI { a, .. } => {
                if *a == reg {
                    return false;
                }
            }
            MachOp::CmpRR { a, b } => {
                if *a == reg || *b == reg {
                    return false;
                }
            }
            MachOp::AluRI { dst, .. } | MachOp::Shift { dst, .. } => {
                if *dst == reg {
                    return false;
                }
            }
            MachOp::AluRR { dst, src, .. } => {
                if *dst == reg || *src == reg {
                    return false;
                }
            }
            _ => return false,
        }
        k += 1;
    }
    false
}

fn is_x64_scratch_dead_after(ops: &[MachOp], start: usize, reg: u8, label_pos: &[usize]) -> bool {
    if reg != X86_REGS.s0 && reg != X86_REGS.s1 {
        return false;
    }
    is_x64_scratch_dead_depth(ops, start, reg, label_pos, 2)
}

fn flags_dead_after(ops: &[MachOp], start: usize) -> bool {
    let limit = ops.len().min(start + 16);
    let mut k = start;
    while k < limit {
        match &ops[k] {
            MachOp::Jcc { .. } | MachOp::SetCC { .. } => return false,
            MachOp::CmpRI { .. }
            | MachOp::CmpRR { .. }
            | MachOp::AluRI { .. }
            | MachOp::AluRR { .. }
            | MachOp::FloatCmp { .. }
            | MachOp::CallFunc { .. }
            | MachOp::CallRt { .. }
            | MachOp::CallInd { .. }
            | MachOp::TailJmpFunc { .. }
            | MachOp::TailJmpInd { .. }
            | MachOp::Ret
            | MachOp::Trap
            | MachOp::GrowStack { .. }
            | MachOp::FrameEnter { .. }
            | MachOp::FrameExit { .. } => return true,
            MachOp::Shift { amt, .. } if (*amt & 63) != 0 => return true,
            MachOp::Shift { .. } => {}
            MachOp::MovRI { .. }
            | MachOp::MovRR { .. }
            | MachOp::Load { .. }
            | MachOp::Store { .. }
            | MachOp::Lea { .. }
            | MachOp::PrimDesc { .. } => {}
            _ => return false,
        }
        k += 1;
    }
    false
}

fn dec_inc_flags_ok(ops: &[MachOp], next: usize, label_pos: &[usize]) -> bool {
    match ops.get(next) {
        Some(MachOp::Jcc {
            cond: Cond::Eq | Cond::Ne | Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge,
            label,
        }) => {
            let lu = *label as usize;
            flags_dead_after(ops, next + 1)
                && lu < label_pos.len()
                && label_pos[lu] != usize::MAX
                && flags_dead_after(ops, label_pos[lu] + 1)
        }
        Some(MachOp::SetCC {
            cond: Cond::Eq | Cond::Ne | Cond::Lt | Cond::Le | Cond::Gt | Cond::Ge,
            ..
        }) => flags_dead_after(ops, next + 1),
        _ => flags_dead_after(ops, next),
    }
}

/// Fuse scratch-register memory-operand ops and compact zero comparisons on x86-64.
pub(super) fn emit_mem_pair(
    e: &mut X86Emitter,
    ops: &[MachOp],
    i: usize,
    label_pos: &[usize],
) -> usize {
    match &ops[i..] {
        // `mov $imm32, s; mov s, [base+off]` -> `movq $imm32, [base+off]` (C7 /0)
        [MachOp::MovRI { dst, imm }, MachOp::Store { src, base, off }, ..]
            if dst == src
                && *base != *dst
                && *dst < FPR_BASE
                && *base < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            if let Ok(imm32) = i32::try_from(*imm as i64) {
                e.op_mem(true, &[0xC7], 0, *base, *off);
                e.buf.extend_from_slice(&imm32.to_le_bytes());
                return 2;
            }
        }
        // `mov [base+off], s; cmp $imm, s` -> `cmpq $imm8/32, [base+off]` (83/81 /7)
        [MachOp::Load { dst, base, off }, MachOp::CmpRI { a, imm }, ..]
            if dst == a
                && *dst < FPR_BASE
                && *base < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            if (-128..=127).contains(imm) {
                e.op_mem(true, &[0x83], 7, *base, *off);
                e.buf.push(*imm as u8);
            } else {
                e.op_mem(true, &[0x81], 7, *base, *off);
                e.buf.extend_from_slice(&imm.to_le_bytes());
            }
            return 2;
        }
        // `mov [base+off], s; cmp a, b` -> `cmpq b, [base+off]` (39 /r) or `cmpq [base+off], a` (3B /r)
        [MachOp::Load { dst, base, off }, MachOp::CmpRR { a, b }, ..]
            if (*dst == *a || *dst == *b)
                && a != b
                && *dst < FPR_BASE
                && *base < FPR_BASE
                && *a < FPR_BASE
                && *b < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            if *dst == *a {
                e.op_mem(true, &[0x39], *b, *base, *off);
            } else {
                e.op_mem(true, &[0x3B], *a, *base, *off);
            }
            return 2;
        }
        // `mov [base+off], s; alu adst, s` -> `aluq [base+off], adst`
        [MachOp::Load { dst, base, off }, MachOp::AluRR { op, dst: adst, src: asrc }, ..]
            if dst == asrc
                && adst != dst
                && *dst < FPR_BASE
                && *base < FPR_BASE
                && *adst < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            let opcode: &[u8] = match op {
                AluOp::Add => &[0x03],
                AluOp::Sub => &[0x2B],
                AluOp::And => &[0x23],
                AluOp::Or => &[0x0B],
                AluOp::Xor => &[0x33],
                AluOp::Mul => &[0x0F, 0xAF],
            };
            e.op_mem(true, opcode, *adst, *base, *off);
            return 2;
        }
        // `mov dst, src; and $imm7, dst; je/jne` -> `testb $imm7, src_lo8`
        [
            MachOp::MovRR { dst, src },
            MachOp::AluRI { op: AluOp::And, dst: adst, imm },
            MachOp::Jcc { cond: Cond::Eq | Cond::Ne, .. },
            ..,
        ] if dst == adst
            && *dst < FPR_BASE
            && *src < FPR_BASE
            && (1..=0x7F).contains(imm)
            && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos)
            && flags_dead_after(ops, i + 3) =>
        {
            let m = *imm as u8;
            match *src {
                0 => e.buf.extend_from_slice(&[0xA8, m]),
                1..=3 => e.buf.extend_from_slice(&[0xF6, 0xC0 | *src, m]),
                4..=7 => e.buf.extend_from_slice(&[0x40, 0xF6, 0xC0 | *src, m]),
                _ => e.buf.extend_from_slice(&[0x41, 0xF6, 0xC0 | (*src & 7), m]),
            }
            return 2;
        }
        // `mov dst, src; add/sub $imm32, dst` -> `leaq disp(src), dst` when RFLAGS are dead.
        [
            MachOp::MovRR { dst, src },
            MachOp::AluRI { op: op @ (AluOp::Add | AluOp::Sub), dst: adst, imm },
            ..,
        ] if dst == adst
            && dst != src
            && *dst < FPR_BASE
            && *src < FPR_BASE
            && flags_dead_after(ops, i + 2) =>
        {
            let disp = if *op == AluOp::Add { Some(*imm) } else { imm.checked_neg() };
            if let Some(disp) = disp {
                e.lea(*dst, *src, disp);
                return 2;
            }
        }
        // `mov [base+off], s; and $imm7, s; je/jne` -> `testb $imm7, [base+off]` (F6 /0).
        // For `imm in 1..=0x7F`, `testb` sets ZF/PF/SF/CF/OF identically to `andq` (SF=0, CF=0, OF=0).
        [
            MachOp::Load { dst, base, off },
            MachOp::AluRI { op: AluOp::And, dst: adst, imm },
            MachOp::Jcc { cond: Cond::Eq | Cond::Ne, .. },
            ..,
        ] if dst == adst
            && *dst < FPR_BASE
            && *base < FPR_BASE
            && (1..=0x7F).contains(imm)
            && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            e.op_mem(false, &[0xF6], 0, *base, *off);
            e.buf.push(*imm as u8);
            return 2;
        }
        // `mov dst, src; mov [dst+off], dst` -> `mov [src+off], dst`
        [MachOp::MovRR { dst, src }, MachOp::Load { dst: ldst, base, off }, ..]
            if dst == base
                && dst == ldst
                && dst != src
                && *dst < FPR_BASE
                && *src < FPR_BASE =>
        {
            e.load(*dst, *src, *off);
            return 2;
        }
        // `mov dst, src; cmp $imm, dst` -> `cmp $imm, src` (or `test src, src` for 0)
        [MachOp::MovRR { dst, src }, MachOp::CmpRI { a, imm }, ..]
            if dst == a
                && dst != src
                && *dst < FPR_BASE
                && *src < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            if *imm == 0 {
                e.op_rr(true, &[0x85], *src, *src, false);
            } else {
                e.cmp_ri(*src, *imm);
            }
            return 2;
        }
        // `mov dst, src; cmp a, b` -> `cmp` directly on `src`
        [MachOp::MovRR { dst, src }, MachOp::CmpRR { a, b }, ..]
            if (*dst == *a || *dst == *b)
                && a != b
                && dst != src
                && *dst < FPR_BASE
                && *src < FPR_BASE
                && *a < FPR_BASE
                && *b < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            let (na, nb) = if *dst == *a { (*src, *b) } else { (*a, *src) };
            e.cmp_rr(na, nb);
            return 2;
        }
        // `mov dst, src; mov dst, [base+off]` -> `mov src, [base+off]`
        [MachOp::MovRR { dst, src }, MachOp::Store { src: s, base, off }, ..]
            if dst == s
                && dst != src
                && *base != *dst
                && *dst < FPR_BASE
                && *src < FPR_BASE
                && *base < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            e.store(*src, *base, *off);
            return 2;
        }
        // `mov [base+off], dst; mov mdst, dst` -> `mov [base+off], mdst`
        [MachOp::Load { dst, base, off }, MachOp::MovRR { dst: mdst, src }, ..]
            if dst == src
                && mdst != dst
                && *dst < FPR_BASE
                && *mdst < FPR_BASE
                && *base < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            e.load(*mdst, *base, *off);
            return 2;
        }
        // `mov dst, src; alu adst, dst` -> `alu adst, src`
        [MachOp::MovRR { dst, src }, MachOp::AluRR { op, dst: adst, src: asrc }, ..]
            if dst == asrc
                && adst != dst
                && dst != src
                && *dst < FPR_BASE
                && *src < FPR_BASE
                && *adst < FPR_BASE
                && is_x64_scratch_dead_after(ops, i + 2, *dst, label_pos) =>
        {
            e.alu_rr(*op, *adst, *src);
            return 2;
        }
        // `cmpq $0, r` (4 B) -> `testq r, r` (3 B)
        [MachOp::CmpRI { a, imm: 0 }, ..] if *a < FPR_BASE => {
            e.op_rr(true, &[0x85], *a, *a, false);
            return 1;
        }
        // `mov $0, r32` (5-6 B) -> `xor r32, r32` (2-3 B) when RFLAGS are dead.
        [MachOp::MovRI { dst, imm: 0 }, ..]
            if *dst < FPR_BASE && flags_dead_after(ops, i + 1) =>
        {
            e.op_rr(false, &[0x31], *dst, *dst, false);
            return 1;
        }
        // `sub/add $1, r64` (4 B) -> `dec/inc r64` (3 B) when CF is unobserved.
        // `DEC`/`INC` set OF, SF, ZF, AF, PF identically to `SUB`/`ADD $1`, leaving CF untouched.
        [MachOp::AluRI { op: op @ (AluOp::Add | AluOp::Sub), dst, imm: 1 }, ..]
            if *dst < FPR_BASE && dec_inc_flags_ok(ops, i + 1, label_pos) =>
        {
            let digit = if *op == AluOp::Add { 0 } else { 1 };
            e.op_rr(true, &[0xFF], digit, *dst, false);
            return 1;
        }
        _ => {}
    }
    0
}

/// The stub `resolve` places for the setup relocation `symbol`/`addend` (for the verifier).
pub(in crate::encode) fn expected_stub(
    e: &mut X86Emitter,
    relocs: &mut Vec<Relocation>,
    symbol: &str,
    addend: i64,
    prims: &super::super::PrimTable,
) -> bool {
    match Setup::decode_reloc(symbol, addend, false) {
        Some((setup, 0)) => emit_stub(setup, e, relocs, prims).is_ok(),
        _ => false,
    }
}

pub(in crate::encode) fn resolve(
    e: &mut X86Emitter,
    relocs: &mut Vec<Relocation>,
    prims: &super::super::PrimTable,
) -> Result<(), CompileError> {
    let mut entries = Vec::new();
    let mut invalid = false;
    relocs.retain_mut(|r| {
        if !r.symbol.starts_with(PREFIX) {
            return true;
        }
        if r.kind != RelocKind::X86PcRel32 {
            invalid = true;
            return false;
        }
        match Setup::decode_reloc(&r.symbol, r.addend, false) {
            Some((setup, 0)) => entries.push((setup, r.offset as usize)),
            _ => invalid = true,
        }
        false
    });
    if invalid {
        return Err(enc_err("invalid x86-64 cold setup relocation"));
    }
    entries.sort_unstable();
    let body_end = e.buf.len();
    let mut previous = None;
    let mut target = 0;
    for (setup, pos) in entries {
        let opcode = if setup.is_tail_jump() { 0xe9 } else { 0xe8 };
        if pos == 0 || pos.saturating_add(4) > body_end || e.buf[pos - 1] != opcode {
            return Err(enc_err("invalid x86-64 cold setup branch"));
        }
        if previous != Some(setup) {
            target = e.buf.len();
            emit_stub(setup, e, relocs, prims)?;
            previous = Some(setup);
        }
        let disp = i32::try_from(target as i64 - pos as i64 - 4)
            .map_err(|_| enc_err("x86-64 cold setup branch is out of range"))?;
        patch_u32(&mut e.buf, pos, disp as u32);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::RtSym;

    fn target(e: &X86Emitter, start: usize) -> usize {
        let disp = i32::from_le_bytes(e.buf[start + 1..start + 5].try_into().unwrap());
        (start as i64 + 5 + i64::from(disp)) as usize
    }

    #[test]
    fn growth_and_propagation_keep_distinct_frame_contracts() {
        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX];
        for frame in [24, 40, 24] {
            assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &[MachOp::GrowStack { frame }], true, 0, &[]), 1);
        }
        for frame in [24, 40, 24] {
            let propagate = [
                MachOp::MovRI { dst: X86_REGS.rets[0], imm: TERM_THE_NON_VALUE },
                MachOp::FrameExit { frame },
                MachOp::Ret,
                MachOp::Trap,
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &propagate, true, 0, &[]), 4);
        }
        assert_eq!(pcs, [u32::MAX]);
        let empty_prims = crate::encode::PrimTable::build(&[]).unwrap();
        resolve(&mut e, &mut relocs, &empty_prims).unwrap();
        for (i, frame) in [24, 40, 24].into_iter().enumerate() {
            let call = 5 * i;
            let jump = 15 + 5 * i;
            assert_eq!(e.buf[call], 0xe8);
            assert_eq!(e.buf[jump], 0xe9);
            let growth = target(&e, call);
            let exit = target(&e, jump);
            assert_eq!(&e.buf[growth..growth + 2], &[0x41, 0xba]);
            assert_eq!(e.buf[growth + 2], frame);
            assert_eq!(e.buf[growth + 6], 0xe9);
            assert_eq!(&e.buf[exit..exit + 12],
                &[0xb8, 0x13, 0, 0, 0, 0x48, 0x83, 0xc4, frame, 0xc3, 0x0f, 0x0b]);
        }
        assert_eq!(target(&e, 0), target(&e, 10));
        assert_eq!(target(&e, 15), target(&e, 25));
        assert_eq!(relocs.len(), 2);
        assert!(relocs.iter().all(|r| r.symbol == "beamrt_grow_stack_thunk" && r.addend == -4));
    }

    #[test]
    fn prim_bif_cmp_make_fun_bs_match_and_raise_share_stubs() {
        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX; 7];
        for (local, safepoint) in [(31, 0), (71, 1)] {
            let ops = [
                MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
                MachOp::PrimDesc { dst: X86_REGS.args[1], local },
                MachOp::MovRI { dst: X86_REGS.args[2], imm: 2 },
                MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &ops, false, 0, &[]), 4);
        }
        let with_ctx = [
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 2 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &with_ctx, false, 0, &[]), 3);
        let make_fun_eq = [
            MachOp::MovRI { dst: X86_REGS.args[2], imm: 2 },
            MachOp::MovRR { dst: X86_REGS.args[3], src: X86_REGS.args[2] },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint: 3 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &make_fun_eq, false, 0, &[]), 3);
        let bs = [
            MachOp::MovRI { dst: X86_REGS.args[2], imm: 0 },
            MachOp::MovRI { dst: X86_REGS.args[3], imm: 8 },
            MachOp::MovRI { dst: X86_REGS.args[4], imm: 0 },
            MachOp::CallRt { sym: RtSym::BsMatch, safepoint: 4 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &bs, false, 0, &[]), 4);
        let raise_reg = [
            MachOp::MovRR { dst: X86_REGS.args[2], src: X86_REGS.args[0] },
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 5 },
            MachOp::Jmp { label: 9 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &raise_reg, true, 0, &[]), 4);
        let tup2_spill = [
            MachOp::Store { src: 1, base: X86_REGS.heap, off: 8 },
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.sp, off: 16 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 16 },
            MachOp::MovRI { dst: X86_REGS.s0, imm: 0x80 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 0 },
            MachOp::Lea { dst: X86_REGS.rets[0], base: X86_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: X86_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: X86_REGS.args[2], src: X86_REGS.rets[0] },
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 6 },
            MachOp::Jmp { label: 9 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &tup2_spill, true, 0, &[]), 11);
        let small_exit = [MachOp::FrameExit { frame: 40 }, MachOp::Ret, MachOp::Trap];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &small_exit, false, 0, &[]), 0);
        let large_exit = [MachOp::FrameExit { frame: 136 }, MachOp::Ret, MachOp::Trap];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &large_exit, false, 0, &[]), 3);

        assert_eq!(prims.iter().map(|f| (f.pos, f.local)).collect::<Vec<_>>(), [(1, 31), (11, 71)]);
        let empty_prims = crate::encode::PrimTable::build(&[]).unwrap();
        resolve(&mut e, &mut relocs, &empty_prims).unwrap();
        assert_eq!(target(&e, 5), target(&e, 15));
        assert_eq!(relocs.len(), 6);
    }

    #[test]
    fn mem_pair_fuses_dead_scratch_store_imm_and_mem_compares() {
        let mut e = X86Emitter::new();
        let store_imm = [
            MachOp::MovRI { dst: X86_REGS.s0, imm: 0x80 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 0 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &store_imm, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x49, 0xC7, 0x45, 0x00, 0x80, 0x00, 0x00, 0x00]);

        let store_live = [
            MachOp::MovRI { dst: X86_REGS.s0, imm: 0x80 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 0 },
            MachOp::MovRR { dst: X86_REGS.rets[0], src: X86_REGS.s0 },
        ];
        assert_eq!(emit_mem_pair(&mut e, &store_live, 0, &[]), 0);

        let jcc_live_target = [
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.ctx, off: 8 },
            MachOp::CmpRI { a: X86_REGS.s0, imm: 0x13 },
            MachOp::Jcc { cond: Cond::Eq, label: 0 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::MovRR { dst: X86_REGS.rets[0], src: X86_REGS.s0 },
        ];
        assert_eq!(emit_mem_pair(&mut e, &jcc_live_target, 0, &[4]), 0);

        e.buf.clear();
        let load_cmpi8 = [
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.ctx, off: 8 },
            MachOp::CmpRI { a: X86_REGS.s0, imm: 0x13 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &load_cmpi8, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x49, 0x83, 0x7F, 0x08, 0x13]);

        e.buf.clear();
        let load_cmpr_b = [
            MachOp::Load { dst: X86_REGS.s1, base: X86_REGS.ctx, off: 24 },
            MachOp::CmpRR { a: X86_REGS.s0, b: X86_REGS.s1 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &load_cmpr_b, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x4D, 0x3B, 0x57, 0x18]);

        e.buf.clear();
        let load_and = [
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.sp, off: 8 },
            MachOp::AluRR { op: AluOp::And, dst: X86_REGS.rets[0], src: X86_REGS.s0 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &load_and, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x48, 0x23, 0x44, 0x24, 0x08]);

        e.buf.clear();
        assert_eq!(emit_mem_pair(&mut e, &[MachOp::CmpRI { a: 0, imm: 0 }], 0, &[]), 1);
        assert_eq!(&e.buf, &[0x48, 0x85, 0xC0]);

        e.buf.clear();
        assert_eq!(emit_mem_pair(&mut e, &[MachOp::MovRI { dst: 0, imm: 0 }, MachOp::Ret], 0, &[]), 1);
        assert_eq!(&e.buf, &[0x31, 0xC0]);
        assert_eq!(
            emit_mem_pair(
                &mut e,
                &[
                    MachOp::MovRI { dst: 0, imm: 0 },
                    MachOp::Shift { op: crate::mach::ShiftOp::Shl, dst: 1, amt: 0 },
                    MachOp::Jcc { cond: Cond::Eq, label: 0 },
                ],
                0,
                &[]
            ),
            0
        );

        e.buf.clear();
        assert_eq!(
            emit_mem_pair(
                &mut e,
                &[
                    MachOp::MovRR { dst: X86_REGS.s0, src: 0 },
                    MachOp::AluRI { op: AluOp::And, dst: X86_REGS.s0, imm: 0x30 },
                    MachOp::Jcc { cond: Cond::Eq, label: 0 },
                    MachOp::Ret,
                    MachOp::Label(0),
                    MachOp::Ret,
                ],
                0,
                &[4],
            ),
            2
        );
        assert_eq!(&e.buf, &[0xA8, 0x30]);

        e.buf.clear();
        assert_eq!(
            emit_mem_pair(
                &mut e,
                &[
                    MachOp::MovRR { dst: 0, src: 7 },
                    MachOp::AluRI { op: AluOp::Sub, dst: 0, imm: 16 },
                    MachOp::Ret,
                ],
                0,
                &[],
            ),
            2
        );
        assert_eq!(&e.buf, &[0x48, 0x8D, 0x47, 0xF0]);

        // `sub r14, 1; jle` -> `dec r14` (49 FF CE) when both fallthrough and target kill flags.
        e.buf.clear();
        let reds = [
            MachOp::AluRI { op: AluOp::Sub, dst: 14, imm: 1 },
            MachOp::Jcc { cond: Cond::Le, label: 0 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &reds, 0, &[3]), 1);
        assert_eq!(&e.buf, &[0x49, 0xFF, 0xCE]);

        // If the `Jcc` target reads CF (`Ult`), preserve `sub`.
        e.buf.clear();
        let target_reads_cf = [
            MachOp::AluRI { op: AluOp::Sub, dst: 14, imm: 1 },
            MachOp::Jcc { cond: Cond::Le, label: 0 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::Jcc { cond: Cond::Ult, label: 1 },
            MachOp::Label(1),
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &target_reads_cf, 0, &[3, 5]), 0);

        e.buf.clear();
        let unsigned_sub = [
            MachOp::AluRI { op: AluOp::Sub, dst: 14, imm: 1 },
            MachOp::Jcc { cond: Cond::Ult, label: 0 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &unsigned_sub, 0, &[3]), 0);

        // `Prim` (both 4-op and 3-op production forms) with fail flag in bit 32 (`(1 << 32) | 2`)
        // share a single `$beamc.s2.i1` stub.
        e.buf.clear();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX; 3];
        let prim_fail_4 = [
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::PrimDesc { dst: X86_REGS.args[1], local: 5 },
            MachOp::MovRI { dst: X86_REGS.args[2], imm: (1u64 << 32) | 2 },
            MachOp::CallRt { sym: RtSym::Prim, safepoint: 0 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &prim_fail_4, false, 0, &[]), 4);
        let prim_fail_3 = [
            MachOp::PrimDesc { dst: X86_REGS.args[1], local: 7 },
            MachOp::MovRI { dst: X86_REGS.args[2], imm: (1u64 << 32) | 2 },
            MachOp::CallRt { sym: RtSym::Prim, safepoint: 1 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &prim_fail_3, false, 0, &[]), 3);

        // `CallWithCtx` emits `call stub` with safepoint recorded right after the 5-byte call,
        // and resolves to `mov rdi, r15; jmp rel32; ud2`.
        let cw_start = e.buf.len();
        let cw = [
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::CallRt { sym: RtSym::RecvRemove, safepoint: 2 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &cw, false, 0, &[]), 2);
        assert_eq!(pcs[2], (cw_start + 5) as u32);

        let empty_prims = crate::encode::PrimTable::build(&[]).unwrap();
        resolve(&mut e, &mut relocs, &empty_prims).unwrap();
        assert_eq!(relocs.len(), 2);
        assert!(relocs.iter().any(|r| r.symbol == "beamrt_prim_thunk"));
        assert!(relocs.iter().any(|r| r.symbol == "beamrt_recv_remove_thunk"));
        // Verify `CallWithCtx` stub body is `mov rdi, r15` (`4C 89 FF`) + `jmp rel32` (`E9`) + `ud2` (`0F 0B`).
        let cw_stub = target(&e, cw_start);
        assert_eq!(&e.buf[cw_stub..cw_stub + 4], &[0x4C, 0x89, 0xFF, 0xE9]);
        assert_eq!(&e.buf[cw_stub + 8..cw_stub + 10], &[0x0F, 0x0B]);
    }

    #[test]
    fn prim_opcode_outlines_payload_free_prim_and_mem_pair_fuses_tag_test_and_moves() {
        use crate::mach::{PhysMachFunction, RegAllocSource};
        use crate::ssa::{FuncId, PrimOp};
        use crate::witness::FuncRegAllocWitness;

        let f = PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            nparams: 0,
            nrets: 0,
            frame_size: 0,
            saved_csr_mask: 0,
            num_labels: 0,
            ops: Vec::new(),
            jump_tables: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: 0, assignments: Vec::new() },
            regalloc_source: RegAllocSource::Baseline,
            prims: alloc::vec![PrimOp::TestArity(3), PrimOp::MapGetElements],
        };
        let table = crate::encode::PrimTable::build(&[f]).unwrap();
        let prims_slice = [PrimOp::TestArity(3), PrimOp::MapGetElements];

        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prim_fixups = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let ops_free = [
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::PrimDesc { dst: X86_REGS.args[1], local: 1 },
            MachOp::MovRI { dst: X86_REGS.args[2], imm: 2 },
            MachOp::CallRt { sym: RtSym::Prim, safepoint: 0 },
        ];
        assert_eq!(
            emit(&mut e, &mut relocs, &mut prim_fixups, &mut pcs, &ops_free, false, 0, &prims_slice),
            4
        );
        assert_eq!(e.buf.len(), 5);
        assert!(prim_fixups.is_empty());
        assert_eq!(pcs[0], 5);
        resolve(&mut e, &mut relocs, &table).unwrap();
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_prim_thunk");

        // Verify `Load + And(imm7) + Jcc(Eq)` -> `testb $imm7, [base+off]`
        let mut e2 = X86Emitter::new();
        let load_and = [
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.sp, off: 16 },
            MachOp::AluRI { op: AluOp::And, dst: X86_REGS.s0, imm: 0x0F },
            MachOp::Jcc { cond: Cond::Eq, label: 0 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e2, &load_and, 0, &[4]), 2);
        assert_eq!(&e2.buf, &[0xF6, 0x44, 0x24, 0x10, 0x0F]);

        // Verify `MovRR + Load` -> `Load(src)`
        let mut e3 = X86Emitter::new();
        let mov_load = [
            MachOp::MovRR { dst: X86_REGS.s0, src: X86_REGS.args[0] },
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.s0, off: 8 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e3, &mov_load, 0, &[]), 2);
        let mut expected = X86Emitter::new();
        expected.load(X86_REGS.s0, X86_REGS.args[0], 8);
        assert_eq!(e3.buf, expected.buf);

        // Verify remaining 5 dead-scratch fusions: MovRR+CmpRI, MovRR+CmpRR, MovRR+Store, Load+MovRR, MovRR+AluRR
        let mut e4 = X86Emitter::new();
        let mov_cmp_ri = [
            MachOp::MovRR { dst: X86_REGS.s0, src: X86_REGS.args[0] },
            MachOp::CmpRI { a: X86_REGS.s0, imm: 0 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e4, &mov_cmp_ri, 0, &[]), 2);
        let mut exp4 = X86Emitter::new();
        exp4.op_rr(true, &[0x85], X86_REGS.args[0], X86_REGS.args[0], false);
        assert_eq!(e4.buf, exp4.buf);

        let mut e5 = X86Emitter::new();
        let mov_cmp_rr = [
            MachOp::MovRR { dst: X86_REGS.s0, src: X86_REGS.args[0] },
            MachOp::CmpRR { a: X86_REGS.s0, b: X86_REGS.args[1] },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e5, &mov_cmp_rr, 0, &[]), 2);
        let mut exp5 = X86Emitter::new();
        exp5.cmp_rr(X86_REGS.args[0], X86_REGS.args[1]);
        assert_eq!(e5.buf, exp5.buf);

        let mut e6 = X86Emitter::new();
        let mov_store = [
            MachOp::MovRR { dst: X86_REGS.s0, src: X86_REGS.args[0] },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.sp, off: 24 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e6, &mov_store, 0, &[]), 2);
        let mut exp6 = X86Emitter::new();
        exp6.store(X86_REGS.args[0], X86_REGS.sp, 24);
        assert_eq!(e6.buf, exp6.buf);

        let mut e7 = X86Emitter::new();
        let load_mov = [
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.sp, off: 32 },
            MachOp::MovRR { dst: X86_REGS.args[1], src: X86_REGS.s0 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e7, &load_mov, 0, &[]), 2);
        let mut exp7 = X86Emitter::new();
        exp7.load(X86_REGS.args[1], X86_REGS.sp, 32);
        assert_eq!(e7.buf, exp7.buf);

        let mut e8 = X86Emitter::new();
        let mov_alu_rr = [
            MachOp::MovRR { dst: X86_REGS.s0, src: X86_REGS.args[0] },
            MachOp::AluRR { op: AluOp::Add, dst: X86_REGS.args[1], src: X86_REGS.s0 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e8, &mov_alu_rr, 0, &[]), 2);
        let mut exp8 = X86Emitter::new();
        exp8.alu_rr(AluOp::Add, X86_REGS.args[1], X86_REGS.args[0]);
        assert_eq!(e8.buf, exp8.buf);
    }
}
