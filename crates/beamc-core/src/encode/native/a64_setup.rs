//! Share argument setup for AArch64 runtime calls that have constant inputs.

use alloc::{format, string::String};
use alloc::vec::Vec;

use crate::abi::TERM_THE_NON_VALUE;
use crate::abi_names::native_thunk::{NativeThunk, A64_GROW_FRAME, A64_GROW_LINK};
use crate::mach::{AluOp, MachOp, RtSym, A64_REGS};
use crate::CompileError;

use crate::encode::aarch64::{addsub_imm, b, bl, mov_reg, stp_off, A64Emitter, BRK0, LR, RET};
use crate::encode::{enc_err, FuncFixup, FuncLayout, RelocKind, Relocation};

// These markers are local to cached function fragments. Assembly replaces
// them with text-local fixups to stubs keyed by their constant argument.
const RAISE: &str = "$beamc.raise.setup.v1";
const RAISE_IMM: &str = "$beamc.raise_imm.setup.v1";
const RAISE_REG: &str = "$beamc.raise_reg.setup.v1";
const RAISE_TUPLE: &str = "$beamc.raise_tuple.setup.v1";
const RAISE_TUPLE2: &str = "$beamc.raise_tuple2.setup.v1";
const RAISE_TUPLE2_SPILL: &str = "$beamc.raise_tuple2_spill.setup.v1";
const YIELD: &str = "$beamc.yield.setup.v1";
const GC_ALLOC: &str = "$beamc.gc_alloc.setup.v1";
const BIF_CMP: &str = "$beamc.bif_cmp.setup.v1";
const BIF_CMP_FROM_RET: &str = "$beamc.bif_cmp_from_ret.setup.v1";
const BIF_CMP_NO_CTX: &str = "$beamc.bif_cmp_no_ctx.setup.v1";
const GROW_STACK: &str = "$beamc.grow_stack.setup.v1";
const PRIM: &str = "$beamc.prim.setup.v1";
const BIF_DIRECT: &str = "$beamc.bif_direct.setup.v1";
const PROPAGATE: &str = "$beamc.propagate.setup.v1";
const APPLY_MFA_PACKED: &str = "$beamc.apply_mfa_packed.setup.v1";
const MAKE_FUN: &str = "$beamc.make_fun.setup.v1";
const APPLY_FUN: &str = "$beamc.apply_fun.setup.v1";
const APPLY_MFA: &str = "$beamc.apply_mfa.setup.v1";
const BIF_ADD: &str = "$beamc.bif_add.setup.v1";
const BIF_SUB: &str = "$beamc.bif_sub.setup.v1";
const BIF_MUL: &str = "$beamc.bif_mul.setup.v1";
const SEND: &str = "$beamc.send.setup.v1";
const RECV_WAIT: &str = "$beamc.recv_wait.setup.v1";
const RECV_WAIT_INF: &str = "$beamc.recv_wait_inf.setup.v1";
const BS_MATCH: &str = "$beamc.bs_match.setup.v1";
const GC_ALLOC_DYN: &str = "$beamc.gc_alloc_dyn.setup.v1";
const FRAME_EXIT_RET: &str = "$beamc.frame_exit_ret.setup.v1";
const MAX_PACKED_MFA: u64 = 0xFFFF_FFFF_FFFF;
// Keep the relocation key bounded. Longer runs can still use the frame-move pool.
const MAX_SAVES: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Saves(u64);

impl Saves {
    fn take(ops: &[MachOp]) -> (Self, usize) {
        let mut key = 0;
        let mut count = 0;
        for op in ops.iter().take(MAX_SAVES) {
            let MachOp::Store { src, base, off } = *op else { break };
            // The island may use IP0 and S0 before reaching the stub. Only
            // use allocatable GP registers and keep the original frame SP.
            if base != A64_REGS.sp || !A64_REGS.alloc.contains(&src)
                || !(0..=504).contains(&off) || off % 8 != 0
            {
                break;
            }
            let slot = (u64::from(src) + 1) | ((off as u64 / 8) << 5);
            key |= slot << (16 * count);
            count += 1;
        }
        (Self(key), count)
    }

    fn emit(self, e: &mut A64Emitter) -> Result<(), CompileError> {
        let mut pending: Option<(u8, i32)> = None;
        let mut bits = self.0;
        while bits != 0 {
            let slot = bits & u64::from(u16::MAX);
            bits >>= 16;
            let raw_reg = (slot & 31) as u8;
            if raw_reg == 0 || !A64_REGS.alloc.contains(&(raw_reg - 1)) || slot >> 5 > 63 {
                return Err(enc_err("invalid AArch64 setup-stub frame save"));
            }
            let reg = raw_reg - 1;
            let off = ((slot >> 5) * 8) as i32;
            if let Some((prev, prev_off)) = pending.take() {
                if off == prev_off + 8 {
                    e.w(stp_off(prev, reg, A64_REGS.sp, prev_off));
                    continue;
                }
                if prev_off == off + 8 {
                    e.w(stp_off(reg, prev, A64_REGS.sp, off));
                    continue;
                }
                e.store(prev, A64_REGS.sp, prev_off);
            }
            pending = Some((reg, off));
        }
        if let Some((reg, off)) = pending {
            e.store(reg, A64_REGS.sp, off);
        }
        Ok(())
    }
}


#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Tail {
    Raise(u64),
    RaiseImm(u64, u16),
    RaiseReg(u64, u8),
    RaiseTuple(u64, u8),
    RaiseTuple2(u64, u8, u8),
    RaiseTuple2Spill(u64, u8, u16),
    Yield,
    GcAlloc(u64),
    BifCmp(u64),
    BifCmpFromRet(u64),
    BifCmpNoCtx(u64),
    GrowStack(u32),
    Prim(u64),
    BifDirect(u32),
    Propagate(u32),
    ApplyMfaPacked(u64),
    MakeFun(u32),
    ApplyFun(u32),
    ApplyMfa(u32),
    BifAdd(u32),
    BifSub(u32),
    BifMul(u32),
    Send(u32),
    RecvWait(u32),
    RecvWaitInf(u32),
    BsMatch(u32),
    GcAllocDyn,
    FrameExitRet(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Setup {
    tail: Tail,
    saves: Saves,
}

impl Tail {
    fn marker(self) -> (&'static str, i64) {
        match self {
            Self::Raise(class) => (RAISE, class as i64),
            Self::RaiseImm(class, reason) => (RAISE_IMM, ((class << 16) | u64::from(reason)) as i64),
            Self::RaiseReg(class, reg) => (RAISE_REG, ((class << 5) | u64::from(reg)) as i64),
            Self::RaiseTuple(class, arity) => (RAISE_TUPLE, ((class << 4) | u64::from(arity)) as i64),
            Self::RaiseTuple2(class, r1, r2) => {
                (RAISE_TUPLE2, ((class << 10) | (u64::from(r1) << 5) | u64::from(r2)) as i64)
            }
            Self::RaiseTuple2Spill(class, r1, sp_off) => (
                RAISE_TUPLE2_SPILL,
                ((class << 11) | (u64::from(r1) << 6) | u64::from(sp_off / 8)) as i64,
            ),
            Self::Yield => (YIELD, 0),
            Self::GcAlloc(words) => (GC_ALLOC, words as i64),
            Self::GcAllocDyn => (GC_ALLOC_DYN, 0),
            Self::BifCmp(exact) => (BIF_CMP, exact as i64),
            Self::BifCmpFromRet(exact) => (BIF_CMP_FROM_RET, exact as i64),
            Self::BifCmpNoCtx(exact) => (BIF_CMP_NO_CTX, exact as i64),
            Self::GrowStack(frame) => (GROW_STACK, i64::from(frame)),
            Self::Prim(nargs) => (PRIM, nargs as i64),
            Self::BifDirect(key) => (BIF_DIRECT, i64::from(key)),
            Self::Propagate(frame) => (PROPAGATE, i64::from(frame)),
            Self::FrameExitRet(frame) => (FRAME_EXIT_RET, i64::from(frame)),
            Self::ApplyMfaPacked(packed) => (APPLY_MFA_PACKED, packed as i64),
            Self::MakeFun(packed) => (MAKE_FUN, i64::from(packed)),
            Self::ApplyFun(arity) => (APPLY_FUN, i64::from(arity)),
            Self::ApplyMfa(arity) => (APPLY_MFA, i64::from(arity)),
            Self::BifAdd(imm) => (BIF_ADD, i64::from(imm)),
            Self::BifSub(imm) => (BIF_SUB, i64::from(imm)),
            Self::BifMul(imm) => (BIF_MUL, i64::from(imm)),
            Self::Send(flags) => (SEND, i64::from(flags)),
            Self::RecvWait(ignore) => (RECV_WAIT, i64::from(ignore)),
            Self::RecvWaitInf(ignore) => (RECV_WAIT_INF, i64::from(ignore)),
            Self::BsMatch(packed) => (BS_MATCH, i64::from(packed)),
        }
    }

    fn site_branch(self) -> u32 {
        if matches!(self, Self::Propagate(_) | Self::FrameExitRet(_)) { b(0) } else { bl(0) }
    }

    fn emit(self, e: &mut A64Emitter, relocs: &mut Vec<Relocation>) -> Result<(), CompileError> {
        // GrowStack must see the incoming BEAM arguments intact; implicit-ctx thunks inject x28.
        if !matches!(
            self,
            Self::RaiseImm(_, _)
                | Self::RaiseReg(_, _)
                | Self::RaiseTuple(_, _)
                | Self::RaiseTuple2(_, _, _)
                | Self::RaiseTuple2Spill(_, _, _)
                | Self::BifCmpFromRet(_)
                | Self::GrowStack(_)
                | Self::Propagate(_)
                | Self::FrameExitRet(_)
                | Self::BifCmpNoCtx(_)
                | Self::ApplyMfaPacked(_)
                | Self::MakeFun(_)
                | Self::ApplyFun(_)
                | Self::ApplyMfa(_)
                | Self::BifAdd(_)
                | Self::BifSub(_)
                | Self::BifMul(_)
                | Self::Send(_)
                | Self::RecvWait(_)
                | Self::RecvWaitInf(_)
                | Self::BsMatch(_)
        ) {
            e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        }
        let thunk = match self {
            Self::Raise(class) => {
                e.mov_imm(A64_REGS.args[1], class);
                NativeThunk::Raise
            }
            Self::RaiseImm(class, reason) => {
                e.mov_imm(A64_REGS.args[2], u64::from(reason));
                e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
                e.mov_imm(A64_REGS.args[1], class);
                NativeThunk::Raise
            }
            Self::RaiseReg(class, reg) => {
                e.w(mov_reg(A64_REGS.args[2], reg));
                e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
                e.mov_imm(A64_REGS.args[1], class);
                NativeThunk::Raise
            }
            Self::RaiseTuple(class, arity) => {
                e.mov_imm(A64_REGS.s0, u64::from(arity) << 6);
                e.store(A64_REGS.s0, A64_REGS.heap, 0);
                e.w(addsub_imm(false, false, A64_REGS.args[2], A64_REGS.heap, 2, false));
                e.w(addsub_imm(
                    false,
                    false,
                    A64_REGS.heap,
                    A64_REGS.heap,
                    u32::from(arity + 1) * 8,
                    false,
                ));
                e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
                e.mov_imm(A64_REGS.args[1], class);
                NativeThunk::Raise
            }
            Self::RaiseTuple2(class, r1, r2) => {
                e.w(stp_off(r1, r2, A64_REGS.heap, 8));
                e.mov_imm(A64_REGS.s0, 2 << 6);
                e.store(A64_REGS.s0, A64_REGS.heap, 0);
                e.w(addsub_imm(false, false, A64_REGS.args[2], A64_REGS.heap, 2, false));
                e.w(addsub_imm(false, false, A64_REGS.heap, A64_REGS.heap, 24, false));
                e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
                e.mov_imm(A64_REGS.args[1], class);
                NativeThunk::Raise
            }
            Self::RaiseTuple2Spill(class, r1, sp_off) => {
                e.load(A64_REGS.s0, A64_REGS.sp, i32::from(sp_off));
                e.w(stp_off(r1, A64_REGS.s0, A64_REGS.heap, 8));
                e.mov_imm(A64_REGS.s0, 2 << 6);
                e.store(A64_REGS.s0, A64_REGS.heap, 0);
                e.w(addsub_imm(false, false, A64_REGS.args[2], A64_REGS.heap, 2, false));
                e.w(addsub_imm(false, false, A64_REGS.heap, A64_REGS.heap, 24, false));
                e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
                e.mov_imm(A64_REGS.args[1], class);
                NativeThunk::Raise
            }
            Self::Yield => NativeThunk::Yield,
            Self::GcAlloc(words) => {
                e.mov_imm(A64_REGS.args[1], words);
                NativeThunk::GcAlloc
            }
            Self::GcAllocDyn => NativeThunk::GcAlloc,
            Self::BifCmp(exact) | Self::BifCmpNoCtx(exact) => {
                e.mov_imm(A64_REGS.args[3], exact);
                NativeThunk::BifCmp
            }
            Self::BifCmpFromRet(exact) => {
                e.w(mov_reg(A64_REGS.args[2], A64_REGS.rets[0]));
                e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
                e.mov_imm(A64_REGS.args[3], exact);
                NativeThunk::BifCmp
            }
            Self::GrowStack(frame) => {
                e.mov_imm(A64_GROW_FRAME, u64::from(frame));
                NativeThunk::GrowStack
            }
            Self::Prim(nargs) => {
                e.mov_imm(A64_REGS.args[2], nargs);
                NativeThunk::Prim
            }
            Self::BifDirect(key) => {
                e.mov_imm(A64_REGS.args[1], u64::from(key));
                NativeThunk::CallBifDirect
            }
            Self::ApplyMfaPacked(packed) => {
                e.mov_imm(A64_REGS.args[1], packed);
                NativeThunk::ApplyMfaPacked
            }
            Self::MakeFun(packed) => {
                e.mov_imm(A64_REGS.args[2], u64::from(packed >> 16));
                e.mov_imm(A64_REGS.args[3], u64::from(packed & 0xFFFF));
                NativeThunk::MakeFun
            }
            Self::ApplyFun(arity) => {
                e.mov_imm(A64_REGS.args[2], u64::from(arity));
                NativeThunk::ApplyFun
            }
            Self::ApplyMfa(arity) => {
                e.mov_imm(A64_REGS.args[3], u64::from(arity));
                NativeThunk::ApplyMfa
            }
            Self::BifAdd(imm) => {
                e.mov_imm(A64_REGS.args[2], u64::from(imm));
                NativeThunk::BifAdd
            }
            Self::BifSub(imm) => {
                e.mov_imm(A64_REGS.args[2], u64::from(imm));
                NativeThunk::BifSub
            }
            Self::BifMul(imm) => {
                e.mov_imm(A64_REGS.args[2], u64::from(imm));
                NativeThunk::BifMul
            }
            Self::Send(flags) => {
                e.mov_imm(A64_REGS.args[3], u64::from(flags));
                NativeThunk::Send
            }
            Self::RecvWait(ignore) => {
                e.mov_imm(A64_REGS.args[2], u64::from(ignore));
                NativeThunk::RecvWait
            }
            Self::RecvWaitInf(ignore) => {
                e.mov_imm(A64_REGS.args[1], TERM_THE_NON_VALUE);
                e.mov_imm(A64_REGS.args[2], u64::from(ignore));
                NativeThunk::RecvWait
            }
            Self::BsMatch(packed) => {
                e.mov_imm(A64_REGS.args[2], u64::from(packed >> 24));
                e.mov_imm(A64_REGS.args[3], u64::from((packed >> 8) & 0xFFFF));
                e.mov_imm(A64_REGS.args[4], u64::from(packed & 0xFF));
                NativeThunk::BsMatch
            }
            Self::Propagate(frame) => {
                e.mov_imm(A64_REGS.rets[0], TERM_THE_NON_VALUE);
                e.load(LR, A64_REGS.sp, (frame as i32) - 8);
                e.sp_adjust(false, frame);
                e.w(RET);
                return Ok(());
            }
            Self::FrameExitRet(frame) => {
                e.load(LR, A64_REGS.sp, (frame as i32) - 8);
                e.sp_adjust(false, frame);
                e.w(RET);
                return Ok(());
            }
        };
        let symbol = NativeThunk::func_symbol(thunk.func_id())
            .ok_or_else(|| enc_err("missing AArch64 setup thunk symbol"))?;
        relocs.push(Relocation {
            offset: e.pos(),
            kind: RelocKind::AArch64Call26,
            addend: 0,
            symbol: String::from(symbol),
        });
        // The caller's BL already set LR to its stack map. The tail branch
        // leaves LR and SP intact for the process-stack runtime thunk.
        e.w(b(0));
        Ok(())
    }
}

pub(in crate::encode) fn emit_grow_stack(e: &mut A64Emitter, relocs: &mut Vec<Relocation>, frame: u32) {
    // Save the function's original LR before BL records the cold continuation.
    e.w(mov_reg(A64_GROW_LINK, LR));
    emit_site(e, relocs, Tail::GrowStack(frame), Saves(0));
}

pub(in crate::encode) fn emit_propagate(
    e: &mut A64Emitter, relocs: &mut Vec<Relocation>, ops: &[MachOp],
) -> usize {
    let [MachOp::MovRI { dst, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame }, MachOp::Ret] = ops
    else { return 0 };
    if *dst != A64_REGS.rets[0] {
        return 0;
    }
    // This terminal path restores the original LR and returns to the BEAM
    // caller. It has no runtime call or safepoint.
    emit_site(e, relocs, Tail::Propagate(*frame), Saves(0));
    ops.len()
}

pub(in crate::encode) fn prim_site(ops: &[MachOp]) -> Option<(u32, u64, u32)> {
    match ops {
        [
            MachOp::MovRR { dst: ctx, src },
            MachOp::PrimDesc { dst: desc, local },
            MachOp::MovRI { dst: args, imm },
            MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ..
        ] if [*ctx, *desc, *args] == A64_REGS.args[..3] && *src == A64_REGS.ctx => {
            Some((*local, *imm, *safepoint))
        }
        _ => None,
    }
}

pub(in crate::encode) fn emit_prim(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    pcs: &mut [u32],
    nargs: u64,
    safepoint: u32,
) {
    // The descriptor was materialized in the caller and stays live in x1.
    emit_site(e, relocs, Tail::Prim(nargs), Saves(0));
    if let Some(slot) = pcs.get_mut(safepoint as usize) {
        *slot = e.pos();
    }
}

fn emit_site(e: &mut A64Emitter, relocs: &mut Vec<Relocation>, tail: Tail, saves: Saves) {
    let (marker, addend) = tail.marker();
    let symbol = if saves.0 == 0 { String::from(marker) } else { format!("{marker}.{:x}", saves.0) };
    relocs.push(Relocation {
        offset: e.pos(),
        kind: RelocKind::AArch64Call26,
        addend,
        symbol,
    });
    e.w(tail.site_branch());
}

struct Site {
    tail: Tail,
    reason: Option<u64>,
    safepoint: u32,
    consumed: usize,
}

fn site(ops: &[MachOp]) -> Option<Site> {
    match ops {
        // Cold 2-element raise-tuple with spilled 2nd element:
        // `[Store(r1, heap, 8), Load(s0/s1, sp, sp_off), Store(s0/s1, heap, 16), <RaiseTuple(2)>]`
        [
            MachOp::Store { src: r1, base: b1, off: 8 },
            MachOp::Load { dst: tmp, base: spb, off: sp_off },
            MachOp::Store { src: tmp2, base: b2, off: 16 },
            MachOp::MovRI { dst: hreg, imm: 0x80 },
            MachOp::Store { src: sreg, base: sbase, off: 0 },
            MachOp::Lea { dst: tup, base: lbase, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: hdst, imm: 24 },
            rest @ ..,
        ] if *b1 == A64_REGS.heap
            && *spb == A64_REGS.sp
            && *b2 == A64_REGS.heap
            && tmp == tmp2
            && (*tmp == A64_REGS.s0 || *tmp == A64_REGS.s1)
            && A64_REGS.alloc.contains(r1)
            && (0..=504).contains(sp_off)
            && sp_off % 8 == 0
            && (*hreg == A64_REGS.s0 || *hreg == A64_REGS.s1)
            && hreg == sreg
            && *sbase == A64_REGS.heap
            && *lbase == A64_REGS.heap
            && *hdst == A64_REGS.heap
            && *tup < 18 =>
        {
            let (after_move, extra) = if *tup == A64_REGS.args[2] {
                (rest, 0)
            } else if let [MachOp::MovRR { dst: rdst, src: rsrc }, tail @ ..] = rest {
                if *rdst == A64_REGS.args[2] && rsrc == tup {
                    (tail, 1)
                } else {
                    (&[][..], 0)
                }
            } else {
                (&[][..], 0)
            };
            if let [
                MachOp::MovRR { dst: cdst, src: csrc },
                MachOp::MovRI { dst: kdst, imm: class },
                MachOp::CallRt { sym: RtSym::Raise, safepoint },
                ..,
            ] = after_move
            {
                if *cdst == A64_REGS.args[0]
                    && *csrc == A64_REGS.ctx
                    && *kdst == A64_REGS.args[1]
                    && *class <= 0xFF
                {
                    return Some(Site {
                        tail: Tail::RaiseTuple2Spill(*class, *r1, *sp_off as u16),
                        reason: None,
                        safepoint: *safepoint,
                        consumed: 10 + extra,
                    });
                }
            }
        }
        // Cold 2-element raise-tuple: `[Store(r1, heap, 8), Store(r2, heap, 16), <RaiseTuple(2)>]`
        [
            MachOp::Store { src: sa, base: ba, off: oa },
            MachOp::Store { src: sb, base: bb, off: ob },
            MachOp::MovRI { dst: hreg, imm: 0x80 },
            MachOp::Store { src: sreg, base: sbase, off: 0 },
            MachOp::Lea { dst: tup, base: lbase, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: hdst, imm: 24 },
            rest @ ..,
        ] if *ba == A64_REGS.heap
            && *bb == A64_REGS.heap
            && ((*oa == 8 && *ob == 16) || (*oa == 16 && *ob == 8))
            && A64_REGS.alloc.contains(sa)
            && A64_REGS.alloc.contains(sb)
            && (*hreg == A64_REGS.s0 || *hreg == A64_REGS.s1)
            && hreg == sreg
            && *sbase == A64_REGS.heap
            && *lbase == A64_REGS.heap
            && *hdst == A64_REGS.heap
            && *tup < 18 =>
        {
            let (r1, r2) = if *oa == 8 { (*sa, *sb) } else { (*sb, *sa) };
            let (after_move, extra) = if *tup == A64_REGS.args[2] {
                (rest, 0)
            } else if let [MachOp::MovRR { dst: rdst, src: rsrc }, tail @ ..] = rest {
                if *rdst == A64_REGS.args[2] && rsrc == tup {
                    (tail, 1)
                } else {
                    (&[][..], 0)
                }
            } else {
                (&[][..], 0)
            };
            if let [
                MachOp::MovRR { dst: cdst, src: csrc },
                MachOp::MovRI { dst: kdst, imm: class },
                MachOp::CallRt { sym: RtSym::Raise, safepoint },
                ..,
            ] = after_move
            {
                if *cdst == A64_REGS.args[0]
                    && *csrc == A64_REGS.ctx
                    && *kdst == A64_REGS.args[1]
                    && *class <= 0xFF
                {
                    return Some(Site {
                        tail: Tail::RaiseTuple2(*class, r1, r2),
                        reason: None,
                        safepoint: *safepoint,
                        consumed: 9 + extra,
                    });
                }
            }
        }
        // Cold exception tuple finalize + raise:
        // `[MovRI(s0, arity<<6), Store(s0, heap, 0), Lea(tup, heap, 2), AluRI(Add, heap, (arity+1)*8),
        //   MovRR?(args[2], tup), MovRR(args[0], ctx), MovRI(args[1], class), CallRt(Raise)]`
        [
            MachOp::MovRI { dst: hreg, imm: hdr },
            MachOp::Store { src: sreg, base: sbase, off: 0 },
            MachOp::Lea { dst: tup, base: lbase, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: hdst, imm: bytes },
            rest @ ..,
        ] if (*hreg == A64_REGS.s0 || *hreg == A64_REGS.s1)
            && hreg == sreg
            && *sbase == A64_REGS.heap
            && *lbase == A64_REGS.heap
            && *hdst == A64_REGS.heap
            && (*hdr & 0x3F) == 0
            && (1..=15).contains(&(*hdr >> 6))
            && *bytes == (((*hdr >> 6) + 1) * 8) as i32
            && *tup < 18 =>
        {
            let arity = (*hdr >> 6) as u8;
            let (after_move, extra) = if *tup == A64_REGS.args[2] {
                (rest, 0)
            } else if let [MachOp::MovRR { dst: rdst, src: rsrc }, tail @ ..] = rest {
                if *rdst == A64_REGS.args[2] && rsrc == tup {
                    (tail, 1)
                } else {
                    (&[][..], 0)
                }
            } else {
                (&[][..], 0)
            };
            if let [
                MachOp::MovRR { dst: cdst, src: csrc },
                MachOp::MovRI { dst: kdst, imm: class },
                MachOp::CallRt { sym: RtSym::Raise, safepoint },
                ..,
            ] = after_move
            {
                if *cdst == A64_REGS.args[0]
                    && *csrc == A64_REGS.ctx
                    && *kdst == A64_REGS.args[1]
                    && *class <= 0xFF
                {
                    return Some(Site {
                        tail: Tail::RaiseTuple(*class, arity),
                        reason: None,
                        safepoint: *safepoint,
                        consumed: 7 + extra,
                    });
                }
            }
        }
        [
            MachOp::MovRI { dst: r, imm: reason },
            MachOp::MovRR { dst: rdst, src: rsrc },
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: kdst, imm: class },
            MachOp::CallRt { sym: RtSym::Raise, safepoint },
            ..
        ] if r == rsrc
            && *r < 18
            && *rdst == A64_REGS.args[2]
            && *reason <= 0xFFFF
            && *cdst == A64_REGS.args[0]
            && *csrc == A64_REGS.ctx
            && *kdst == A64_REGS.args[1]
            && *class <= 0xFF =>
        {
            return Some(Site {
                tail: Tail::RaiseImm(*class, *reason as u16),
                reason: None,
                safepoint: *safepoint,
                consumed: 5,
            });
        }
        [
            MachOp::MovRR { dst: rdst, src: rsrc },
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: kdst, imm: class },
            MachOp::CallRt { sym: RtSym::Raise, safepoint },
            ..
        ] if *rdst == A64_REGS.args[2]
            && *rsrc != A64_REGS.args[2]
            && A64_REGS.alloc.contains(rsrc)
            && *cdst == A64_REGS.args[0]
            && *csrc == A64_REGS.ctx
            && *kdst == A64_REGS.args[1]
            && *class <= 0xFF =>
        {
            return Some(Site {
                tail: Tail::RaiseReg(*class, *rsrc),
                reason: None,
                safepoint: *safepoint,
                consumed: 4,
            });
        }
        [
            MachOp::MovRR { dst: rdst, src: rsrc },
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: edst, imm: exact },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint },
            ..
        ] if *rdst == A64_REGS.args[2]
            && *rsrc == A64_REGS.rets[0]
            && *cdst == A64_REGS.args[0]
            && *csrc == A64_REGS.ctx
            && *edst == A64_REGS.args[3]
            && *exact <= 1 =>
        {
            return Some(Site {
                tail: Tail::BifCmpFromRet(*exact),
                reason: None,
                safepoint: *safepoint,
                consumed: 4,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt {
            sym: RtSym::BifCmp,
            safepoint,
        }, ..] if *dst == A64_REGS.args[3] && *imm <= 1 => {
            return Some(Site {
                tail: Tail::BifCmpNoCtx(*imm),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallFunc { func, safepoint }, ..]
            if *dst == A64_REGS.args[1]
                && *func == NativeThunk::ApplyMfaPacked.func_id()
                && *imm <= MAX_PACKED_MFA =>
        {
            return Some(Site {
                tail: Tail::ApplyMfaPacked(*imm),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst: d2, imm: arity }, MachOp::MovRI { dst: d3, imm: num_free },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint }, ..]
            if *d2 == A64_REGS.args[2]
                && *d3 == A64_REGS.args[3]
                && *arity <= 0xFFFF
                && *num_free <= 0xFFFF =>
        {
            let packed = ((*arity as u32) << 16) | (*num_free as u32);
            return Some(Site {
                tail: Tail::MakeFun(packed),
                reason: None,
                safepoint: *safepoint,
                consumed: 3,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::ApplyFun, safepoint }, ..]
            if *dst == A64_REGS.args[2] && *imm <= 0xFFFF =>
        {
            return Some(Site {
                tail: Tail::ApplyFun(*imm as u32),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::ApplyMfa, safepoint }, ..]
            if *dst == A64_REGS.args[3] && *imm <= 0xFFFF =>
        {
            return Some(Site {
                tail: Tail::ApplyMfa(*imm as u32),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::BifAdd, safepoint }, ..]
            if *dst == A64_REGS.args[2] && *imm <= 0xFFF && (*imm & 0xF) == 0xF =>
        {
            return Some(Site {
                tail: Tail::BifAdd(*imm as u32),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::BifSub, safepoint }, ..]
            if *dst == A64_REGS.args[2] && *imm <= 0xFFF && (*imm & 0xF) == 0xF =>
        {
            return Some(Site {
                tail: Tail::BifSub(*imm as u32),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::BifMul, safepoint }, ..]
            if *dst == A64_REGS.args[2] && *imm <= 0xFFF && (*imm & 0xF) == 0xF =>
        {
            return Some(Site {
                tail: Tail::BifMul(*imm as u32),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::Send, safepoint }, ..]
            if *dst == A64_REGS.args[3] && *imm <= 1 =>
        {
            return Some(Site {
                tail: Tail::Send(*imm as u32),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst: d1, imm: TERM_THE_NON_VALUE }, MachOp::MovRI { dst: d2, imm },
            MachOp::CallRt { sym: RtSym::RecvWait, safepoint }, ..]
            if *d1 == A64_REGS.args[1] && *d2 == A64_REGS.args[2] && *imm <= 1 =>
        {
            return Some(Site {
                tail: Tail::RecvWaitInf(*imm as u32),
                reason: None,
                safepoint: *safepoint,
                consumed: 3,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::RecvWait, safepoint }, ..]
            if *dst == A64_REGS.args[2] && *imm <= 1 =>
        {
            return Some(Site {
                tail: Tail::RecvWait(*imm as u32),
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst: d2, imm: code }, MachOp::MovRI { dst: d3, imm: bits },
            MachOp::MovRI { dst: d4, imm: flags }, MachOp::CallRt { sym: RtSym::BsMatch, safepoint }, ..]
            if *d2 == A64_REGS.args[2]
                && *d3 == A64_REGS.args[3]
                && *d4 == A64_REGS.args[4]
                && *code <= 0xFF
                && *bits <= 0xFFFF
                && *flags <= 0xFF =>
        {
            let packed = ((*code as u32) << 24) | ((*bits as u32) << 8) | (*flags as u32);
            return Some(Site {
                tail: Tail::BsMatch(packed),
                reason: None,
                safepoint: *safepoint,
                consumed: 4,
            });
        }
        _ => {}
    }
    let [MachOp::MovRR { dst, src }, rest @ ..] = ops else {
        return None;
    };
    if *dst != A64_REGS.args[0] || *src != A64_REGS.ctx {
        return None;
    }
    match rest {
        [MachOp::CallRt {
            sym: RtSym::Yield,
            safepoint,
        }, ..] => {
            return Some(Site {
                tail: Tail::Yield,
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::CallRt {
            sym: RtSym::GcAlloc,
            safepoint,
        }, ..] => {
            return Some(Site {
                tail: Tail::GcAllocDyn,
                reason: None,
                safepoint: *safepoint,
                consumed: 2,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt {
            sym: RtSym::GcAlloc,
            safepoint,
        }, ..]
            if *dst == A64_REGS.args[1] =>
        {
            return Some(Site {
                tail: Tail::GcAlloc(*imm),
                reason: None,
                safepoint: *safepoint,
                consumed: 3,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallFunc { func, safepoint }, ..]
            if *dst == A64_REGS.args[1] && *func == NativeThunk::CallBifDirect.func_id() =>
        {
            return Some(Site {
                tail: Tail::BifDirect(u32::try_from(*imm).ok()?),
                reason: None,
                safepoint: *safepoint,
                consumed: 3,
            });
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt {
            sym: RtSym::BifCmp,
            safepoint,
        }, ..] if *dst == A64_REGS.args[3] && *imm <= 1 => {
            // BifCmp is reached from the inline comparison's slow arm.
            return Some(Site {
                tail: Tail::BifCmp(*imm),
                reason: None,
                safepoint: *safepoint,
                consumed: 3,
            });
        }
        _ => {}
    }
    let [MachOp::MovRI { dst, imm: class }, rest @ ..] = rest else {
        return None;
    };
    if *dst != A64_REGS.args[1] {
        return None;
    }
    let (reason, rest) = match rest {
        [MachOp::MovRI { dst, imm }, tail @ ..] if *dst == A64_REGS.args[2] => (Some(*imm), tail),
        _ => (None, rest),
    };
    let Some(MachOp::CallRt {
        sym: RtSym::Raise,
        safepoint,
    }) = rest.first()
    else {
        return None;
    };
    // Keep the return PC at the original caller, which owns the stack map.
    let consumed = 3 + usize::from(reason.is_some());
    if let Some(imm) = reason {
        if *class <= 0xFF && imm <= 0xFFFF {
            return Some(Site {
                tail: Tail::RaiseImm(*class, imm as u16),
                reason: None,
                safepoint: *safepoint,
                consumed,
            });
        }
    }
    Some(Site {
        tail: Tail::Raise(*class),
        reason,
        safepoint: *safepoint,
        consumed,
    })
}

pub(in crate::encode) fn emit(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    pcs: &mut [u32],
    ops: &[MachOp],
) -> usize {
    if ops.len() == 3 {
        let prop = emit_propagate(e, relocs, ops);
        if prop != 0 {
            return prop;
        }
    }
    if let [MachOp::FrameExit { frame }, MachOp::Ret, ..] = ops {
        if *frame > 16 {
            emit_site(e, relocs, Tail::FrameExitRet(*frame), Saves(0));
            return 2;
        }
    }
    let (saves, count) = Saves::take(ops);
    let Some(site) = site(&ops[count..]) else { return 0 };
    // Only outline frame saves around the explicit runtime slow paths.
    if count != 0
        && matches!(
            site.tail,
            Tail::Raise(_)
                | Tail::RaiseImm(_, _)
                | Tail::RaiseReg(_, _)
                | Tail::RaiseTuple(_, _)
                | Tail::RaiseTuple2(_, _, _)
                | Tail::RaiseTuple2Spill(_, _, _)
                | Tail::BifDirect(_)
                | Tail::BifCmpFromRet(_)
                | Tail::BifCmpNoCtx(_)
                | Tail::ApplyMfaPacked(_)
                | Tail::MakeFun(_)
                | Tail::ApplyFun(_)
                | Tail::ApplyMfa(_)
                | Tail::BifAdd(_)
                | Tail::BifSub(_)
                | Tail::BifMul(_)
                | Tail::Send(_)
                | Tail::RecvWait(_)
                | Tail::RecvWaitInf(_)
                | Tail::BsMatch(_)
                | Tail::FrameExitRet(_)
        )
    {
        return 0;
    }
    if let Some(reason) = site.reason {
        e.mov_imm(A64_REGS.args[2], reason);
    }
    emit_site(e, relocs, site.tail, saves);
    if let Some(slot) = pcs.get_mut(site.safepoint as usize) {
        *slot = e.pos();
    }
    count + site.consumed
}

fn take_sites(relocs: &mut Vec<Relocation>) -> Result<Vec<(Setup, u32)>, CompileError> {
    let mut sites = Vec::new();
    let mut valid = true;
    relocs.retain_mut(|r| {
        if !r.symbol.starts_with("$beamc.") {
            return true;
        }
        let (marker, suffix) = r.symbol.rsplit_once('.').unwrap_or((&r.symbol, ""));
        let (marker, suffix) = match r.symbol.as_str() {
            RAISE | RAISE_IMM | RAISE_REG | RAISE_TUPLE | RAISE_TUPLE2 | RAISE_TUPLE2_SPILL
            | YIELD | GC_ALLOC | GC_ALLOC_DYN | BIF_CMP | BIF_CMP_FROM_RET | BIF_CMP_NO_CTX
            | GROW_STACK | PRIM | BIF_DIRECT | PROPAGATE | FRAME_EXIT_RET | APPLY_MFA_PACKED
            | MAKE_FUN | APPLY_FUN | APPLY_MFA | BIF_ADD | BIF_SUB | BIF_MUL | SEND | RECV_WAIT
            | RECV_WAIT_INF | BS_MATCH => (r.symbol.as_str(), ""),
            _ => (marker, suffix),
        };
        let tail = match marker {
            RAISE => Tail::Raise(r.addend as u64),
            RAISE_IMM => {
                let raw = r.addend as u64;
                Tail::RaiseImm(raw >> 16, (raw & 0xFFFF) as u16)
            }
            RAISE_REG => {
                let raw = r.addend as u64;
                Tail::RaiseReg(raw >> 5, (raw & 31) as u8)
            }
            RAISE_TUPLE => {
                let raw = r.addend as u64;
                Tail::RaiseTuple(raw >> 4, (raw & 15) as u8)
            }
            RAISE_TUPLE2 => {
                let raw = r.addend as u64;
                Tail::RaiseTuple2(raw >> 10, ((raw >> 5) & 31) as u8, (raw & 31) as u8)
            }
            RAISE_TUPLE2_SPILL => {
                let raw = r.addend as u64;
                Tail::RaiseTuple2Spill(
                    raw >> 11,
                    ((raw >> 6) & 31) as u8,
                    ((raw & 63) * 8) as u16,
                )
            }
            YIELD => Tail::Yield,
            GC_ALLOC => Tail::GcAlloc(r.addend as u64),
            GC_ALLOC_DYN => Tail::GcAllocDyn,
            BIF_CMP => Tail::BifCmp(r.addend as u64),
            BIF_CMP_FROM_RET => Tail::BifCmpFromRet(r.addend as u64),
            BIF_CMP_NO_CTX => Tail::BifCmpNoCtx(r.addend as u64),
            GROW_STACK => Tail::GrowStack(r.addend as u32),
            PRIM => Tail::Prim(r.addend as u64),
            BIF_DIRECT => Tail::BifDirect(r.addend as u32),
            PROPAGATE => Tail::Propagate(r.addend as u32),
            FRAME_EXIT_RET => Tail::FrameExitRet(r.addend as u32),
            APPLY_MFA_PACKED => Tail::ApplyMfaPacked(r.addend as u64),
            MAKE_FUN => Tail::MakeFun(r.addend as u32),
            APPLY_FUN => Tail::ApplyFun(r.addend as u32),
            APPLY_MFA => Tail::ApplyMfa(r.addend as u32),
            BIF_ADD => Tail::BifAdd(r.addend as u32),
            BIF_SUB => Tail::BifSub(r.addend as u32),
            BIF_MUL => Tail::BifMul(r.addend as u32),
            SEND => Tail::Send(r.addend as u32),
            RECV_WAIT => Tail::RecvWait(r.addend as u32),
            RECV_WAIT_INF => Tail::RecvWaitInf(r.addend as u32),
            BS_MATCH => Tail::BsMatch(r.addend as u32),
            _ => return true,
        };
        let saves = if suffix.is_empty() {
            Saves(0)
        } else if let Ok(bits) = u64::from_str_radix(suffix, 16) {
            Saves(bits)
        } else {
            valid = false;
            Saves(0)
        };
        valid &= r.kind == RelocKind::AArch64Call26;
        valid &= !matches!(tail, Tail::Yield | Tail::GcAllocDyn) || r.addend == 0;
        valid &= !matches!(tail, Tail::BifCmp(_)) || (0..=1).contains(&r.addend);
        valid &= !matches!(
            tail,
            Tail::BifCmpFromRet(_)
                | Tail::BifCmpNoCtx(_)
                | Tail::Send(_)
                | Tail::RecvWait(_)
                | Tail::RecvWaitInf(_)
        ) || ((0..=1).contains(&r.addend) && saves.0 == 0);
        valid &= !matches!(tail, Tail::RaiseImm(c, _) if r.addend < 0 || c > 0xFF || saves.0 != 0);
        valid &= !matches!(tail, Tail::RaiseReg(c, reg) if r.addend < 0 || c > 0xFF || !A64_REGS.alloc.contains(&reg) || reg == A64_REGS.args[2] || saves.0 != 0);
        valid &= !matches!(tail, Tail::RaiseTuple(c, arity) if r.addend < 0 || c > 0xFF || !(1..=15).contains(&arity) || saves.0 != 0);
        valid &= !matches!(tail, Tail::RaiseTuple2(c, r1, r2) if r.addend < 0 || c > 0xFF || !A64_REGS.alloc.contains(&r1) || !A64_REGS.alloc.contains(&r2) || saves.0 != 0);
        valid &= !matches!(tail, Tail::RaiseTuple2Spill(c, r1, off) if r.addend < 0 || c > 0xFF || !A64_REGS.alloc.contains(&r1) || off > 504 || off % 8 != 0 || saves.0 != 0);
        valid &= !matches!(
            tail,
            Tail::GrowStack(_)
                | Tail::Propagate(_)
                | Tail::FrameExitRet(_)
                | Tail::BifDirect(_)
                | Tail::MakeFun(_)
                | Tail::ApplyFun(_)
                | Tail::ApplyMfa(_)
                | Tail::BifAdd(_)
                | Tail::BifSub(_)
                | Tail::BifMul(_)
                | Tail::BsMatch(_)
        ) || (u32::try_from(r.addend).is_ok() && saves.0 == 0);
        valid &= !matches!(tail, Tail::ApplyMfaPacked(_))
            || (r.addend >= 0 && (r.addend as u64) <= MAX_PACKED_MFA && saves.0 == 0);
        valid &= !matches!(tail, Tail::ApplyFun(a) | Tail::ApplyMfa(a) if a > 0xFFFF);
        valid &= !matches!(tail, Tail::BifAdd(imm) | Tail::BifSub(imm) | Tail::BifMul(imm) if imm > 0xFFF);
        valid &= !matches!(tail, Tail::Prim(_)) || saves.0 == 0;
        valid &= !matches!(tail, Tail::Raise(_)) || saves.0 == 0;
        sites.push((Setup { tail, saves }, r.offset));
        false
    });
    if !valid {
        return Err(enc_err("invalid AArch64 setup-stub relocation"));
    }
    sites.sort_unstable();
    Ok(sites)
}

pub(in crate::encode) fn resolve(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    fixups: &mut Vec<FuncFixup>,
    layouts: &mut Vec<FuncLayout>,
) -> Result<(), CompileError> {
    let sites = take_sites(relocs)?;
    let text_end = e.pos();
    let mut previous = None;
    let mut func = 0;
    for (setup, pos) in sites {
        if !pos.is_multiple_of(4) || pos >= text_end || e.read(pos) != setup.tail.site_branch() {
            return Err(enc_err("invalid AArch64 setup stub branch"));
        }
        if previous != Some(setup) {
            if matches!(setup.tail, Tail::BifDirect(_)) {
                while !e.pos().is_multiple_of(16) {
                    e.w(BRK0);
                }
            }
            func = layouts.len() as u32;
            let start = e.pos();
            setup.saves.emit(e)?;
            setup.tail.emit(e, relocs)?;
            layouts.push(FuncLayout {
                start,
                len: e.pos() - start,
                safepoint_pcs: Vec::new(),
            });
            previous = Some(setup);
        }
        fixups.push(FuncFixup { pos, func });
    }
    fixups.sort_unstable_by_key(|fixup| fixup.pos);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn propagation_shares_only_identical_frame_exits() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        for frame in [32, 48, 32] {
            let ops = [
                MachOp::MovRI { dst: A64_REGS.rets[0], imm: TERM_THE_NON_VALUE },
                MachOp::FrameExit { frame },
                MachOp::Ret,
            ];
            assert_eq!(emit_propagate(&mut e, &mut relocs, &ops[..2]), 0);
            assert_eq!(emit_propagate(&mut e, &mut relocs, &ops), 3);
            assert_eq!(e.read(e.pos() - 4), b(0));
        }
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(),
                   [(0, 0), (4, 1), (8, 0)]);
        assert_eq!(layouts.len(), 2);
        assert!(relocs.is_empty());
        for (layout, frame) in layouts.iter().zip([32, 48]) {
            let mut expected = A64Emitter::new();
            expected.mov_imm(A64_REGS.rets[0], TERM_THE_NON_VALUE);
            expected.load(LR, A64_REGS.sp, frame as i32 - 8);
            expected.sp_adjust(false, frame);
            expected.w(RET);
            assert_eq!(&e.buf[layout.start as usize..(layout.start + layout.len) as usize],
                       &expected.buf);
            assert!(layout.safepoint_pcs.is_empty());
        }
    }

    #[test]
    fn direct_bif_key_and_link_register_use_one_stub() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        for safepoint in 0..2 {
            let ops = [
                MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
                MachOp::MovRI { dst: A64_REGS.args[1], imm: 0x1234_abcd },
                MachOp::CallFunc { func: NativeThunk::CallBifDirect.func_id(), safepoint },
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &ops), 3);
        }
        let mut fixups = Vec::new();
        let mut layouts = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(pcs, [4, 8]);
        assert_eq!(fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(), [(0, 0), (4, 0)]);
        assert_eq!(layouts.len(), 1);
        let start = layouts[0].start;
        let mut key = A64Emitter::new();
        key.mov_imm(A64_REGS.args[1], 0x1234_abcd);
        assert_eq!(e.read(start), mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        assert_eq!(&e.buf[(start + 4) as usize..(start + 12) as usize], &key.buf);
        assert_eq!(e.read(start + 12), b(0));
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_call_bif_direct");
    }

    #[test]
    fn shared_growth_keeps_the_incoming_link_and_arguments() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        for (i, frame) in [32, 48, 32].into_iter().enumerate() {
            emit_grow_stack(&mut e, &mut relocs, frame);
            assert_eq!(e.read(8 * i as u32), mov_reg(A64_GROW_LINK, LR));
            assert_eq!(e.read(8 * i as u32 + 4), bl(0));
        }
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(),
                   [(4, 0), (12, 1), (20, 0)]);
        assert_eq!(layouts.len(), 2);
        assert!(layouts.iter().all(|layout| layout.safepoint_pcs.is_empty()));
        assert_eq!(relocs.len(), 2);
        for (i, frame) in [32, 48].into_iter().enumerate() {
            let start = layouts[i].start;
            let mut expected = A64Emitter::new();
            expected.mov_imm(A64_GROW_FRAME, frame);
            assert_eq!(e.read(start), expected.read(0));
            assert_eq!(e.read(start + 4), b(0));
            assert_eq!(relocs[i].symbol, "beamrt_grow_stack_thunk");
            assert_eq!(relocs[i].offset, start + 4);
        }
    }

    #[test]
    fn cold_prim_keeps_the_descriptor_and_caller_safepoints() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        let mut pcs = [u32::MAX; 2];
        for (local, safepoint) in [(3, 0), (7, 1)] {
            let ops = [
                MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
                MachOp::PrimDesc { dst: A64_REGS.args[1], local },
                MachOp::MovRI { dst: A64_REGS.args[2], imm: 2 },
                MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ];
            assert_eq!(prim_site(&ops), Some((local, 2, safepoint)));
            e.mov_imm(A64_REGS.args[1], u64::from(local));
            emit_prim(&mut e, &mut relocs, &mut pcs, 2, safepoint);
        }
        assert_eq!(pcs, [8, 16]);
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(layouts.len(), 1);
        assert_eq!(fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(), [(4, 0), (12, 0)]);
        let start = layouts[0].start;
        assert_eq!(e.read(start), mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        let mut count = A64Emitter::new();
        count.mov_imm(A64_REGS.args[2], 2);
        assert_eq!(e.read(start + 4), count.read(0));
        assert_eq!(e.read(start + 8), b(0));
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].offset, start + 8);
        assert_eq!(relocs[0].symbol, "beamrt_prim_thunk");
    }

    fn call(safepoint: u32) -> [MachOp; 4] {
        [
            MachOp::MovRR {
                dst: A64_REGS.args[0],
                src: A64_REGS.ctx,
            },
            MachOp::MovRI {
                dst: A64_REGS.args[1],
                imm: 2,
            },
            MachOp::MovRI {
                dst: A64_REGS.args[2],
                imm: 0x14b,
            },
            MachOp::CallRt {
                sym: RtSym::Raise,
                safepoint,
            },
        ]
    }

    #[test]
    fn save_pair_and_yield_share_one_caller_return_pc() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let mut ops = [
            MachOp::Store { src: 2, base: A64_REGS.sp, off: 8 },
            MachOp::Store { src: 3, base: A64_REGS.sp, off: 16 },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &ops), ops.len());
        ops[3] = MachOp::CallRt { sym: RtSym::Yield, safepoint: 1 };
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &ops), ops.len());
        assert_eq!(pcs, [4, 8]);

        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(layouts.len(), 1);
        assert_eq!(fixups.iter().map(|fixup| (fixup.pos, fixup.func)).collect::<Vec<_>>(),
                   [(0, 0), (4, 0)]);
        let start = layouts[0].start;
        assert_eq!(e.read(start), stp_off(2, 3, A64_REGS.sp, 8));
        assert_eq!(e.read(start + 4), mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        assert_eq!(e.read(start + 8), b(0));
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_yield_thunk");
        assert_eq!(relocs[0].offset, start + 8);
    }

    #[test]
    fn aarch64_raise_sites_share_setup_but_keep_distinct_return_pcs() {
        let mut emitter = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        assert_eq!(emit(&mut emitter, &mut relocs, &mut pcs, &call(0)), 4);
        assert_eq!(emit(&mut emitter, &mut relocs, &mut pcs, &call(1)), 4);
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut emitter, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(pcs, [4, 8]);
        assert_eq!(layouts.len(), 1);
        assert_eq!(
            fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(),
            [(0, 0), (4, 0)]
        );
        assert_eq!(emitter.read(emitter.pos() - 4), b(0));
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].kind, RelocKind::AArch64Call26);
        assert_eq!(
            Some(relocs[0].symbol.as_str()),
            NativeThunk::func_symbol(NativeThunk::Raise.func_id())
        );
    }

    #[test]
    fn gc_and_yield_share_only_identical_setup_and_keep_caller_safepoints() {
        let mut emitter = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 5];
        for (point, words) in [
            (0, Some(4)),
            (1, None),
            (2, Some(4)),
            (3, None),
            (4, Some(8)),
        ] {
            let ctx = MachOp::MovRR {
                dst: A64_REGS.args[0],
                src: A64_REGS.ctx,
            };
            let consumed = match words {
                Some(imm) => emit(
                    &mut emitter,
                    &mut relocs,
                    &mut pcs,
                    &[
                        ctx,
                        MachOp::MovRI {
                            dst: A64_REGS.args[1],
                            imm,
                        },
                        MachOp::CallRt {
                            sym: RtSym::GcAlloc,
                            safepoint: point,
                        },
                    ],
                ),
                None => emit(
                    &mut emitter,
                    &mut relocs,
                    &mut pcs,
                    &[
                        ctx,
                        MachOp::CallRt {
                            sym: RtSym::Yield,
                            safepoint: point,
                        },
                    ],
                ),
            };
            assert_eq!(consumed, if words.is_some() { 3 } else { 2 });
        }

        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut emitter, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(pcs, [4, 8, 12, 16, 20]);
        assert_eq!(layouts.len(), 3);
        assert_eq!(
            fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(),
            [(0, 1), (4, 0), (8, 1), (12, 0), (16, 2)]
        );
        assert_eq!(relocs.len(), 3);
        assert_eq!(layouts[0].len, 8);
        for (index, (layout, reloc)) in layouts.iter().zip(&relocs).enumerate() {
            let thunk = if index == 0 {
                NativeThunk::Yield
            } else {
                NativeThunk::GcAlloc
            };
            assert_eq!(
                Some(reloc.symbol.as_str()),
                NativeThunk::func_symbol(thunk.func_id())
            );
            assert_eq!(
                emitter.read(layout.start),
                mov_reg(A64_REGS.args[0], A64_REGS.ctx)
            );
            assert_eq!(reloc.offset, layout.start + layout.len - 4);
            assert_eq!(emitter.read(reloc.offset), b(0));
        }
        let mut args = A64Emitter::new();
        args.mov_imm(A64_REGS.args[1], 4);
        args.mov_imm(A64_REGS.args[1], 8);
        assert_eq!(emitter.read(layouts[1].start + 4), args.read(0));
        assert_eq!(emitter.read(layouts[2].start + 4), args.read(4));
    }

    #[test]
    fn bif_cmp_without_adjacent_ctx_and_leaf_propagate_share_stubs() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let cmp = [
            MachOp::MovRI { dst: A64_REGS.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 0 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &cmp), 2);
        let prop = [
            MachOp::MovRI { dst: A64_REGS.rets[0], imm: TERM_THE_NON_VALUE },
            MachOp::FrameExit { frame: 32 },
            MachOp::Ret,
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &prop), 3);
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(pcs[0], 4);
        assert_eq!(layouts.len(), 2);
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_bif_cmp_thunk");
    }

    #[test]
    fn apply_mfa_packed_and_make_fun_share_stubs_without_ctx_move() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 4];
        let mfa_key = 0x0004_003e_003b_u64;
        for sp in 0..2 {
            let ops = [
                MachOp::MovRI { dst: A64_REGS.args[1], imm: mfa_key },
                MachOp::CallFunc { func: NativeThunk::ApplyMfaPacked.func_id(), safepoint: sp },
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &ops), 2);
        }
        for sp in 2..4 {
            let ops = [
                MachOp::MovRI { dst: A64_REGS.args[2], imm: 1 },
                MachOp::MovRI { dst: A64_REGS.args[3], imm: 2 },
                MachOp::CallRt { sym: RtSym::MakeFun, safepoint: sp },
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &ops), 3);
        }
        assert_eq!(pcs, [4, 8, 12, 16]);
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(),
                   [(0, 0), (4, 0), (8, 1), (12, 1)]);
        assert_eq!(layouts.len(), 2);
        assert_eq!(relocs.len(), 2);
        assert_eq!(relocs[0].symbol, "beamrt_apply_mfa_packed_thunk");
        assert_eq!(relocs[1].symbol, "beamrt_make_fun_thunk");
        assert_ne!(e.read(layouts[0].start), mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        assert_ne!(e.read(layouts[1].start), mov_reg(A64_REGS.args[0], A64_REGS.ctx));
    }

    #[test]
    fn frame_exit_ret_bs_match_and_gc_dyn_share_stubs() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let small = [MachOp::FrameExit { frame: 16 }, MachOp::Ret];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &small), 0);
        for _ in 0..2 {
            let exit = [MachOp::FrameExit { frame: 48 }, MachOp::Ret];
            assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &exit), 2);
            assert_eq!(e.read(e.pos() - 4), b(0));
        }
        let bs = [
            MachOp::MovRI { dst: A64_REGS.args[2], imm: 0 },
            MachOp::MovRI { dst: A64_REGS.args[3], imm: 8 },
            MachOp::MovRI { dst: A64_REGS.args[4], imm: 0 },
            MachOp::CallRt { sym: RtSym::BsMatch, safepoint: 0 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &bs), 4);
        let gc_dyn = [
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 1 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &gc_dyn), 2);
        assert_eq!(pcs, [12, 16]);
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(layouts.len(), 3);
        assert_eq!(fixups[0].func, fixups[1].func);
        assert_eq!(relocs.len(), 2);
        assert_eq!(relocs[0].symbol, "beamrt_bs_match_thunk");
        assert_eq!(relocs[1].symbol, "beamrt_gc_alloc_thunk");
    }

    #[test]
    fn raise_reg_and_bif_cmp_from_ret_move_arg2_before_ctx() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 3];
        for sp in 0..2 {
            let raise_x0 = [
                MachOp::MovRR { dst: A64_REGS.args[2], src: A64_REGS.args[0] },
                MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
                MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
                MachOp::CallRt { sym: RtSym::Raise, safepoint: sp },
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &raise_x0), 4);
        }
        let cmp = [
            MachOp::MovRR { dst: A64_REGS.args[2], src: A64_REGS.rets[0] },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 2 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &cmp), 4);
        assert_eq!(pcs, [4, 8, 12]);
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(layouts.len(), 2);
        assert_eq!(fixups[0].func, fixups[1].func);
        // First instruction of both stubs must copy x0 into x2 BEFORE overwriting x0 with x28.
        assert_eq!(e.read(layouts[0].start), mov_reg(A64_REGS.args[2], A64_REGS.args[0]));
        assert_eq!(e.read(layouts[0].start + 4), mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        assert_eq!(e.read(layouts[1].start), mov_reg(A64_REGS.args[2], A64_REGS.rets[0]));
        assert_eq!(e.read(layouts[1].start + 4), mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        assert_eq!(relocs.len(), 2);
        assert_eq!(relocs[0].symbol, "beamrt_raise_thunk");
        assert_eq!(relocs[1].symbol, "beamrt_bif_cmp_thunk");
    }

    #[test]
    fn raise_tuple_finalizes_header_heap_and_raises_in_one_shared_stub() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        // Case A: tup = x0, followed by MovRR(x2, x0)
        let site_a = [
            MachOp::MovRI { dst: A64_REGS.s0, imm: 0x80 },
            MachOp::Store { src: A64_REGS.s0, base: A64_REGS.heap, off: 0 },
            MachOp::Lea { dst: 0, base: A64_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: A64_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: A64_REGS.args[2], src: 0 },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
        ];
        // Case B: tup = x2 directly (no MovRR)
        let site_b = [
            MachOp::MovRI { dst: A64_REGS.s0, imm: 0x80 },
            MachOp::Store { src: A64_REGS.s0, base: A64_REGS.heap, off: 0 },
            MachOp::Lea { dst: A64_REGS.args[2], base: A64_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: A64_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 1 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &site_a), 8);
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &site_b), 7);
        assert_eq!(pcs, [4, 8]);
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(layouts.len(), 1);
        assert_eq!(fixups[0].func, fixups[1].func);
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_raise_thunk");
    }

    #[test]
    fn raise_imm_tuple2_spill_and_recv_wait_inf_share_stubs() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 5];
        let imm_via_reg = [
            MachOp::MovRI { dst: 0, imm: 0x20b },
            MachOp::MovRR { dst: A64_REGS.args[2], src: 0 },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 0 },
        ];
        let imm_direct = [
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::MovRI { dst: A64_REGS.args[2], imm: 0x20b },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 1 },
        ];
        let tup2 = [
            MachOp::Store { src: 1, base: A64_REGS.heap, off: 8 },
            MachOp::Store { src: 0, base: A64_REGS.heap, off: 16 },
            MachOp::MovRI { dst: A64_REGS.s0, imm: 0x80 },
            MachOp::Store { src: A64_REGS.s0, base: A64_REGS.heap, off: 0 },
            MachOp::Lea { dst: 0, base: A64_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: A64_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: A64_REGS.args[2], src: 0 },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 2 },
        ];
        let tup2_spill = [
            MachOp::Store { src: 0, base: A64_REGS.heap, off: 8 },
            MachOp::Load { dst: A64_REGS.s0, base: A64_REGS.sp, off: 40 },
            MachOp::Store { src: A64_REGS.s0, base: A64_REGS.heap, off: 16 },
            MachOp::MovRI { dst: A64_REGS.s0, imm: 0x80 },
            MachOp::Store { src: A64_REGS.s0, base: A64_REGS.heap, off: 0 },
            MachOp::Lea { dst: 0, base: A64_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: A64_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: A64_REGS.args[2], src: 0 },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 3 },
        ];
        let recv_inf = [
            MachOp::MovRI { dst: A64_REGS.args[1], imm: TERM_THE_NON_VALUE },
            MachOp::MovRI { dst: A64_REGS.args[2], imm: 0 },
            MachOp::CallRt { sym: RtSym::RecvWait, safepoint: 4 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &imm_via_reg), 5);
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &imm_direct), 4);
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &tup2), 10);
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &tup2_spill), 11);
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &recv_inf), 3);
        assert_eq!(pcs, [4, 8, 12, 16, 20]);
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts).unwrap();
        assert_eq!(layouts.len(), 4);
        assert_eq!(fixups[0].func, fixups[1].func);
        assert_eq!(relocs.len(), 4);
    }
}
