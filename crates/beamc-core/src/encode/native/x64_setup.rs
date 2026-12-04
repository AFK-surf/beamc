//! Share cold call setup and exception exits across x86-64 functions.

use alloc::{string::String, vec::Vec};

use crate::abi::TERM_THE_NON_VALUE;
use crate::abi_names::native_thunk::{NativeThunk, X86_GROW_FRAME};
use crate::mach::{AluOp, Cond, MachOp, RtSym, FPR_BASE, X86_REGS};
use crate::CompileError;

use super::super::x86_64::{emit_primitive_id, X86Emitter};
use super::super::{enc_err, patch_u32, PrimFixup, RelocKind, Relocation};

// These relocations carry operands through the function cache. Assembly
// consumes them before handing the real relocations to the object writer.
const GROW_STACK: &str = "$beamc.x86.setup.grow_stack.v1";
const PROPAGATE: &str = "$beamc.x86.setup.propagate.v1";
const PRIM: &str = "$beamc.x86.setup.prim.v1";
const BIF_CMP: &str = "$beamc.x86.setup.bif_cmp.v1";
const BIF_CMP_CTX: &str = "$beamc.x86.setup.bif_cmp_ctx.v1";
const BIF_CMP_FROM_RET: &str = "$beamc.x86.setup.bif_cmp_from_ret.v1";
const APPLY_MFA_PACKED: &str = "$beamc.x86.setup.apply_mfa_packed.v1";
const MAKE_FUN: &str = "$beamc.x86.setup.make_fun.v1";
const APPLY_FUN: &str = "$beamc.x86.setup.apply_fun.v1";
const APPLY_MFA: &str = "$beamc.x86.setup.apply_mfa.v1";
const BIF_ADD: &str = "$beamc.x86.setup.bif_add.v1";
const BIF_SUB: &str = "$beamc.x86.setup.bif_sub.v1";
const BIF_MUL: &str = "$beamc.x86.setup.bif_mul.v1";
const SEND: &str = "$beamc.x86.setup.send.v1";
const RECV_WAIT: &str = "$beamc.x86.setup.recv_wait.v1";
const RECV_WAIT_INF: &str = "$beamc.x86.setup.recv_wait_inf.v1";
const BS_MATCH: &str = "$beamc.x86.setup.bs_match.v1";
const GC_ALLOC: &str = "$beamc.x86.setup.gc_alloc.v1";
const GC_ALLOC_DYN: &str = "$beamc.x86.setup.gc_alloc_dyn.v1";
const YIELD: &str = "$beamc.x86.setup.yield.v1";
const FRAME_EXIT_RET: &str = "$beamc.x86.setup.frame_exit_ret.v1";

const MAX_PACKED_MFA: u64 = 0xFFFF_FFFF_FFFF;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Setup {
    GrowStack(u32),
    Propagate(u32),
    FrameExitRet(u32),
    Prim(u32),
    BifCmp(u32),
    BifCmpWithCtx(u32),
    BifCmpFromRet(u32),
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
    GcAlloc(u32),
    GcAllocDyn,
    Yield,
}

impl Setup {
    fn marker(self) -> (&'static str, i64) {
        match self {
            Self::GrowStack(frame) => (GROW_STACK, i64::from(frame)),
            Self::Propagate(frame) => (PROPAGATE, i64::from(frame)),
            Self::FrameExitRet(frame) => (FRAME_EXIT_RET, i64::from(frame)),
            Self::Prim(nargs) => (PRIM, i64::from(nargs)),
            Self::BifCmp(exact) => (BIF_CMP, i64::from(exact)),
            Self::BifCmpWithCtx(exact) => (BIF_CMP_CTX, i64::from(exact)),
            Self::BifCmpFromRet(exact) => (BIF_CMP_FROM_RET, i64::from(exact)),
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
            Self::GcAlloc(words) => (GC_ALLOC, i64::from(words)),
            Self::GcAllocDyn => (GC_ALLOC_DYN, 0),
            Self::Yield => (YIELD, 0),
        }
    }

    fn is_tail_jump(self) -> bool {
        matches!(self, Self::Propagate(_) | Self::FrameExitRet(_))
    }

    fn record(self, e: &mut X86Emitter, relocs: &mut Vec<Relocation>) {
        let (marker, addend) = self.marker();
        let pos = if self.is_tail_jump() {
            let pos = e.jmp32();
            if !matches!(self, Self::Propagate(_)) {
                e.ud2();
            }
            pos
        } else {
            e.call32()
        };
        relocs.push(Relocation {
            offset: pos as u32,
            symbol: String::from(marker),
            kind: RelocKind::X86PcRel32,
            addend,
        });
    }

    fn emit(self, e: &mut X86Emitter, relocs: &mut Vec<Relocation>) -> Result<(), CompileError> {
        let thunk = match self {
            Self::Propagate(frame) => {
                e.mov_ri(X86_REGS.rets[0], TERM_THE_NON_VALUE);
                e.alu_ri(AluOp::Add, X86_REGS.sp, frame as i32);
                e.ret();
                e.ud2();
                return Ok(());
            }
            Self::FrameExitRet(frame) => {
                e.alu_ri(AluOp::Add, X86_REGS.sp, frame as i32);
                e.ret();
                e.ud2();
                return Ok(());
            }
            Self::GrowStack(frame) => {
                e.mov_ri(X86_GROW_FRAME, u64::from(frame));
                NativeThunk::GrowStack
            }
            Self::Prim(nargs) => {
                e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
                e.mov_ri(X86_REGS.args[2], u64::from(nargs));
                NativeThunk::Prim
            }
            Self::BifCmp(exact) => {
                e.mov_ri(X86_REGS.args[3], u64::from(exact));
                NativeThunk::BifCmp
            }
            Self::BifCmpWithCtx(exact) => {
                e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
                e.mov_ri(X86_REGS.args[3], u64::from(exact));
                NativeThunk::BifCmp
            }
            Self::BifCmpFromRet(exact) => {
                e.mov_rr(X86_REGS.args[2], X86_REGS.rets[0]);
                e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
                e.mov_ri(X86_REGS.args[3], u64::from(exact));
                NativeThunk::BifCmp
            }
            Self::ApplyMfaPacked(packed) => {
                e.mov_ri(X86_REGS.args[1], packed);
                NativeThunk::ApplyMfaPacked
            }
            Self::MakeFun(packed) => {
                e.mov_ri(X86_REGS.args[2], u64::from(packed >> 16));
                e.mov_ri(X86_REGS.args[3], u64::from(packed & 0xFFFF));
                NativeThunk::MakeFun
            }
            Self::ApplyFun(arity) => {
                e.mov_ri(X86_REGS.args[2], u64::from(arity));
                NativeThunk::ApplyFun
            }
            Self::ApplyMfa(arity) => {
                e.mov_ri(X86_REGS.args[3], u64::from(arity));
                NativeThunk::ApplyMfa
            }
            Self::BifAdd(imm) => {
                e.mov_ri(X86_REGS.args[2], u64::from(imm));
                NativeThunk::BifAdd
            }
            Self::BifSub(imm) => {
                e.mov_ri(X86_REGS.args[2], u64::from(imm));
                NativeThunk::BifSub
            }
            Self::BifMul(imm) => {
                e.mov_ri(X86_REGS.args[2], u64::from(imm));
                NativeThunk::BifMul
            }
            Self::Send(flags) => {
                e.mov_ri(X86_REGS.args[3], u64::from(flags));
                NativeThunk::Send
            }
            Self::RecvWait(ignore) => {
                e.mov_ri(X86_REGS.args[2], u64::from(ignore));
                NativeThunk::RecvWait
            }
            Self::RecvWaitInf(ignore) => {
                e.mov_ri(X86_REGS.args[1], TERM_THE_NON_VALUE);
                e.mov_ri(X86_REGS.args[2], u64::from(ignore));
                NativeThunk::RecvWait
            }
            Self::BsMatch(packed) => {
                e.mov_ri(X86_REGS.args[2], u64::from(packed >> 24));
                e.mov_ri(X86_REGS.args[3], u64::from((packed >> 8) & 0xFFFF));
                e.mov_ri(X86_REGS.args[4], u64::from(packed & 0xFF));
                NativeThunk::BsMatch
            }
            Self::GcAlloc(words) => {
                e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
                e.mov_ri(X86_REGS.args[1], u64::from(words));
                NativeThunk::GcAlloc
            }
            Self::GcAllocDyn => {
                e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
                NativeThunk::GcAlloc
            }
            Self::Yield => {
                e.mov_rr(X86_REGS.args[0], X86_REGS.ctx);
                NativeThunk::Yield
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
}

pub(in crate::encode) fn emit(
    e: &mut X86Emitter, relocs: &mut Vec<Relocation>, prim_fixups: &mut Vec<PrimFixup>,
    pcs: &mut [u32], ops: &[MachOp], in_cold: bool,
) -> usize {
    let (setup, width, safepoint) = match ops {
        [MachOp::GrowStack { frame }, ..] if in_cold => (Setup::GrowStack(*frame), 1, None),
        // Retained alongside the 3-op arm for callers/tests that include a trailing `Trap`.
        [MachOp::MovRI { dst, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame },
            MachOp::Ret, MachOp::Trap] if in_cold && *dst == X86_REGS.rets[0] =>
        {
            (Setup::Propagate(*frame), 4, None)
        }
        [MachOp::MovRI { dst, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame },
            MachOp::Ret] if in_cold && *dst == X86_REGS.rets[0] =>
        {
            (Setup::Propagate(*frame), 3, None)
        }
        [MachOp::FrameExit { frame }, MachOp::Ret, MachOp::Trap, ..] if *frame >= 128 => {
            (Setup::FrameExitRet(*frame), 3, None)
        }
        [MachOp::MovRR { dst, src }, MachOp::PrimDesc { dst: desc, local },
            MachOp::MovRI { dst: nargs, imm }, MachOp::CallRt { sym: RtSym::Prim, safepoint }, ..]
            if [*dst, *desc, *nargs] == X86_REGS.args[..3] && *src == X86_REGS.ctx =>
        {
            let Ok(nargs) = u32::try_from(*imm) else { return 0 };
            emit_primitive_id(e, prim_fixups, *desc, *local);
            (Setup::Prim(nargs), 4, Some(*safepoint))
        }
        [MachOp::MovRR { dst: rdst, src: rsrc }, MachOp::MovRR { dst: ctx_dst, src: ctx_src },
            MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::BifCmp, safepoint }, ..]
            if *rdst == X86_REGS.args[2] && *rsrc == X86_REGS.rets[0]
                && *ctx_dst == X86_REGS.args[0] && *ctx_src == X86_REGS.ctx
                && *dst == X86_REGS.args[3] && *imm <= 1 =>
        {
            (Setup::BifCmpFromRet(*imm as u32), 4, Some(*safepoint))
        }
        [MachOp::MovRR { dst: ctx_dst, src: ctx_src }, MachOp::MovRI { dst, imm },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint }, ..]
            if *ctx_dst == X86_REGS.args[0] && *ctx_src == X86_REGS.ctx
                && *dst == X86_REGS.args[3] && *imm <= 1 =>
        {
            (Setup::BifCmpWithCtx(*imm as u32), 3, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::BifCmp, safepoint }, ..]
            if *dst == X86_REGS.args[3] && *imm <= 1 =>
        {
            (Setup::BifCmp(*imm as u32), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallFunc { func, safepoint }, ..]
            if *dst == X86_REGS.args[1]
                && *func == NativeThunk::ApplyMfaPacked.func_id()
                && *imm <= MAX_PACKED_MFA =>
        {
            (Setup::ApplyMfaPacked(*imm), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst: d2, imm: arity }, MachOp::MovRI { dst: d3, imm: num_free },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint }, ..]
            if *d2 == X86_REGS.args[2]
                && *d3 == X86_REGS.args[3]
                && *arity <= 0xFFFF
                && *num_free <= 0xFFFF =>
        {
            let packed = ((*arity as u32) << 16) | (*num_free as u32);
            (Setup::MakeFun(packed), 3, Some(*safepoint))
        }
        [MachOp::MovRI { dst: d2, imm: arity }, MachOp::MovRR { dst: d3, src: s3 },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint }, ..]
            if *d2 == X86_REGS.args[2]
                && *d3 == X86_REGS.args[3]
                && *s3 == *d2
                && *arity <= 0xFFFF =>
        {
            let a = *arity as u32;
            (Setup::MakeFun((a << 16) | a), 3, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::ApplyFun, safepoint }, ..]
            if *dst == X86_REGS.args[2] && *imm <= 0xFFFF =>
        {
            (Setup::ApplyFun(*imm as u32), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::ApplyMfa, safepoint }, ..]
            if *dst == X86_REGS.args[3] && *imm <= 0xFFFF =>
        {
            (Setup::ApplyMfa(*imm as u32), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::BifAdd, safepoint }, ..]
            if *dst == X86_REGS.args[2] && *imm <= 0xFFF && (*imm & 0xF) == 0xF =>
        {
            (Setup::BifAdd(*imm as u32), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::BifSub, safepoint }, ..]
            if *dst == X86_REGS.args[2] && *imm <= 0xFFF && (*imm & 0xF) == 0xF =>
        {
            (Setup::BifSub(*imm as u32), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::BifMul, safepoint }, ..]
            if *dst == X86_REGS.args[2] && *imm <= 0xFFF && (*imm & 0xF) == 0xF =>
        {
            (Setup::BifMul(*imm as u32), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::Send, safepoint }, ..]
            if *dst == X86_REGS.args[3] && *imm <= 1 =>
        {
            (Setup::Send(*imm as u32), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst: d1, imm: TERM_THE_NON_VALUE }, MachOp::MovRI { dst: d2, imm },
            MachOp::CallRt { sym: RtSym::RecvWait, safepoint }, ..]
            if *d1 == X86_REGS.args[1] && *d2 == X86_REGS.args[2] && *imm <= 1 =>
        {
            (Setup::RecvWaitInf(*imm as u32), 3, Some(*safepoint))
        }
        [MachOp::MovRI { dst, imm }, MachOp::CallRt { sym: RtSym::RecvWait, safepoint }, ..]
            if *dst == X86_REGS.args[2] && *imm <= 1 =>
        {
            (Setup::RecvWait(*imm as u32), 2, Some(*safepoint))
        }
        [MachOp::MovRI { dst: d2, imm: code }, MachOp::MovRI { dst: d3, imm: bits },
            MachOp::MovRI { dst: d4, imm: flags }, MachOp::CallRt { sym: RtSym::BsMatch, safepoint }, ..]
            if *d2 == X86_REGS.args[2]
                && *d3 == X86_REGS.args[3]
                && *d4 == X86_REGS.args[4]
                && *code <= 0xFF
                && *bits <= 0xFFFF
                && *flags <= 0xFF =>
        {
            let packed = ((*code as u32) << 24) | ((*bits as u32) << 8) | (*flags as u32);
            (Setup::BsMatch(packed), 4, Some(*safepoint))
        }
        [MachOp::MovRR { dst: ctx_dst, src: ctx_src }, MachOp::MovRI { dst: words, imm },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint }, ..]
            if *ctx_dst == X86_REGS.args[0] && *ctx_src == X86_REGS.ctx && *words == X86_REGS.args[1] =>
        {
            let Ok(words) = u32::try_from(*imm) else { return 0 };
            (Setup::GcAlloc(words), 3, Some(*safepoint))
        }
        [MachOp::MovRR { dst: ctx_dst, src: ctx_src },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint }, ..]
            if *ctx_dst == X86_REGS.args[0] && *ctx_src == X86_REGS.ctx =>
        {
            (Setup::GcAllocDyn, 2, Some(*safepoint))
        }
        [MachOp::MovRR { dst: ctx_dst, src: ctx_src },
            MachOp::CallRt { sym: RtSym::Yield, safepoint }, ..]
            if *ctx_dst == X86_REGS.args[0] && *ctx_src == X86_REGS.ctx =>
        {
            (Setup::Yield, 2, Some(*safepoint))
        }
        _ => return 0,
    };
    setup.record(e, relocs);
    if let Some(pc) = safepoint.and_then(|id| pcs.get_mut(id as usize)) {
        *pc = e.buf.len() as u32;
    }
    width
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
            MachOp::CallInd { reg: target, .. } | MachOp::TailJmpInd { reg: target, .. } => {
                return *target != reg;
            }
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
                // flags = [base+off] - b
                e.op_mem(true, &[0x39], *b, *base, *off);
            } else {
                // flags = a - [base+off]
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
        // `mov dst, src; and $imm7, dst; je/jne` -> `testb $imm7, src_lo8` when scratch `dst`
        // is dead and RFLAGS are dead after the branch.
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
        // `cmpq $0, r` (4 B) -> `testq r, r` (3 B); identical CF=0, OF=0, SF, ZF, PF.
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
        _ => {}
    }
    0
}

pub(in crate::encode) fn resolve(e: &mut X86Emitter, relocs: &mut Vec<Relocation>) -> Result<(), CompileError> {
    let mut entries = Vec::new();
    let mut invalid = false;
    relocs.retain_mut(|r| {
        let setup = match r.symbol.as_str() {
            GROW_STACK => Setup::GrowStack(r.addend as u32),
            PROPAGATE => Setup::Propagate(r.addend as u32),
            FRAME_EXIT_RET => Setup::FrameExitRet(r.addend as u32),
            PRIM => Setup::Prim(r.addend as u32),
            BIF_CMP => Setup::BifCmp(r.addend as u32),
            BIF_CMP_CTX => Setup::BifCmpWithCtx(r.addend as u32),
            BIF_CMP_FROM_RET => Setup::BifCmpFromRet(r.addend as u32),
            APPLY_MFA_PACKED => Setup::ApplyMfaPacked(r.addend as u64),
            MAKE_FUN => Setup::MakeFun(r.addend as u32),
            APPLY_FUN => Setup::ApplyFun(r.addend as u32),
            APPLY_MFA => Setup::ApplyMfa(r.addend as u32),
            BIF_ADD => Setup::BifAdd(r.addend as u32),
            BIF_SUB => Setup::BifSub(r.addend as u32),
            BIF_MUL => Setup::BifMul(r.addend as u32),
            SEND => Setup::Send(r.addend as u32),
            RECV_WAIT => Setup::RecvWait(r.addend as u32),
            RECV_WAIT_INF => Setup::RecvWaitInf(r.addend as u32),
            BS_MATCH => Setup::BsMatch(r.addend as u32),
            GC_ALLOC => Setup::GcAlloc(r.addend as u32),
            GC_ALLOC_DYN => Setup::GcAllocDyn,
            YIELD => Setup::Yield,
            _ => return true,
        };
        invalid |= r.kind != RelocKind::X86PcRel32;
        if matches!(setup, Setup::ApplyMfaPacked(_)) {
            invalid |= r.addend < 0 || (r.addend as u64) > MAX_PACKED_MFA;
        } else {
            invalid |= u32::try_from(r.addend).is_err();
        }
        invalid |= matches!(
            setup,
            Setup::BifCmp(v)
                | Setup::BifCmpWithCtx(v)
                | Setup::BifCmpFromRet(v)
                | Setup::Send(v)
                | Setup::RecvWait(v)
                | Setup::RecvWaitInf(v)
                if v > 1
        );
        invalid |= matches!(setup, Setup::GcAllocDyn | Setup::Yield) && r.addend != 0;
        invalid |= matches!(setup, Setup::ApplyFun(a) | Setup::ApplyMfa(a) if a > 0xFFFF);
        invalid |= matches!(setup, Setup::BifAdd(imm) | Setup::BifSub(imm) | Setup::BifMul(imm) if imm > 0xFFF);
        entries.push((setup, r.offset as usize));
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
            setup.emit(e, relocs)?;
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
            let grow = [MachOp::GrowStack { frame }];
            assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &grow, true), 1);
        }
        for frame in [24, 40, 24] {
            let propagate = [
                MachOp::MovRI { dst: X86_REGS.rets[0], imm: TERM_THE_NON_VALUE },
                MachOp::FrameExit { frame },
                MachOp::Ret,
                MachOp::Trap,
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &propagate, true), 4);
        }
        assert_eq!(pcs, [u32::MAX]);
        resolve(&mut e, &mut relocs).unwrap();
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
    fn primitive_descriptor_and_safepoints_stay_at_the_callers() {
        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX; 2];
        for (local, safepoint) in [(31, 0), (71, 1)] {
            let ops = [
                MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
                MachOp::PrimDesc { dst: X86_REGS.args[1], local },
                MachOp::MovRI { dst: X86_REGS.args[2], imm: 2 },
                MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &ops, false), 4);
        }
        assert_eq!(pcs, [10, 20]);
        assert_eq!(prims.iter().map(|f| (f.pos, f.local)).collect::<Vec<_>>(), [(1, 31), (11, 71)]);
        resolve(&mut e, &mut relocs).unwrap();
        assert_eq!(target(&e, 5), target(&e, 15));
        assert_eq!(&e.buf[20..29], &[0x4c, 0x89, 0xff, 0xba, 2, 0, 0, 0, 0xe9]);
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_prim_thunk");
    }

    #[test]
    fn bif_cmp_with_ctx_shares_ctx_move_in_stub() {
        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX; 2];
        let with_ctx = [
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::MovRI { dst: X86_REGS.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 0 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &with_ctx, false), 3);
        let no_ctx = [
            MachOp::MovRI { dst: X86_REGS.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 1 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &no_ctx, false), 2);
        assert_eq!(pcs, [5, 10]);
        resolve(&mut e, &mut relocs).unwrap();
        assert_eq!(relocs.len(), 2);
        assert!(relocs.iter().all(|r| r.symbol == "beamrt_bif_cmp_thunk"));
        let stub_with_ctx = target(&e, 0);
        assert_eq!(&e.buf[stub_with_ctx..stub_with_ctx + 3], &[0x4c, 0x89, 0xff]);
    }

    #[test]
    fn apply_mfa_packed_and_make_fun_share_stubs() {
        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX; 4];
        let mfa_key = 0x0004_003e_003b_u64;
        for sp in 0..2 {
            let ops = [
                MachOp::MovRI { dst: X86_REGS.args[1], imm: mfa_key },
                MachOp::CallFunc { func: NativeThunk::ApplyMfaPacked.func_id(), safepoint: sp },
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &ops, false), 2);
        }
        for sp in 2..4 {
            let ops = [
                MachOp::MovRI { dst: X86_REGS.args[2], imm: 1 },
                MachOp::MovRI { dst: X86_REGS.args[3], imm: 2 },
                MachOp::CallRt { sym: RtSym::MakeFun, safepoint: sp },
            ];
            assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &ops, false), 3);
        }
        assert_eq!(pcs, [5, 10, 15, 20]);
        resolve(&mut e, &mut relocs).unwrap();
        assert_eq!(target(&e, 0), target(&e, 5));
        assert_eq!(target(&e, 10), target(&e, 15));
        assert_eq!(relocs.len(), 2);
        assert_eq!(relocs[0].symbol, "beamrt_apply_mfa_packed_thunk");
        assert_eq!(relocs[1].symbol, "beamrt_make_fun_thunk");
    }

    #[test]
    fn make_fun_equal_arity_bs_match_gc_dyn_and_large_frame_exit_share_stubs() {
        let mut e = X86Emitter::new();
        let mut relocs = Vec::new();
        let mut prims = Vec::new();
        let mut pcs = [u32::MAX; 3];
        let make_fun_eq = [
            MachOp::MovRI { dst: X86_REGS.args[2], imm: 2 },
            MachOp::MovRR { dst: X86_REGS.args[3], src: X86_REGS.args[2] },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint: 0 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &make_fun_eq, false), 3);
        let bs = [
            MachOp::MovRI { dst: X86_REGS.args[2], imm: 0 },
            MachOp::MovRI { dst: X86_REGS.args[3], imm: 8 },
            MachOp::MovRI { dst: X86_REGS.args[4], imm: 0 },
            MachOp::CallRt { sym: RtSym::BsMatch, safepoint: 1 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &bs, false), 4);
        let gc_dyn = [
            MachOp::MovRR { dst: X86_REGS.args[0], src: X86_REGS.ctx },
            MachOp::CallRt { sym: RtSym::GcAlloc, safepoint: 2 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &gc_dyn, false), 2);
        let small_exit = [MachOp::FrameExit { frame: 40 }, MachOp::Ret, MachOp::Trap];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &small_exit, false), 0);
        let large_exit = [MachOp::FrameExit { frame: 136 }, MachOp::Ret, MachOp::Trap];
        assert_eq!(emit(&mut e, &mut relocs, &mut prims, &mut pcs, &large_exit, false), 3);
        assert_eq!(pcs, [5, 10, 15]);
        resolve(&mut e, &mut relocs).unwrap();
        assert_eq!(relocs.len(), 3);
        assert_eq!(relocs[0].symbol, "beamrt_make_fun_thunk");
        assert_eq!(relocs[1].symbol, "beamrt_bs_match_thunk");
        assert_eq!(relocs[2].symbol, "beamrt_gc_alloc_thunk");
    }

    #[test]
    fn mem_pair_fuses_dead_scratch_store_imm_and_mem_compares() {
        let mut e = X86Emitter::new();
        // 1. movq $0x80, 0(%r13) -> 49 C7 45 00 80 00 00 00
        let store_imm = [
            MachOp::MovRI { dst: X86_REGS.s0, imm: 0x80 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 0 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &store_imm, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x49, 0xC7, 0x45, 0x00, 0x80, 0x00, 0x00, 0x00]);

        // Live scratch on fallthrough OR at Jcc target must NOT fuse.
        let store_live = [
            MachOp::MovRI { dst: X86_REGS.s0, imm: 0x80 },
            MachOp::Store { src: X86_REGS.s0, base: X86_REGS.heap, off: 0 },
            MachOp::MovRR { dst: X86_REGS.rets[0], src: X86_REGS.s0 },
        ];
        assert_eq!(emit_mem_pair(&mut e, &store_live, 0, &[]), 0);

        let jcc_live_target = [
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.ctx, off: 8 },
            MachOp::CmpRI { a: X86_REGS.s0, imm: 0x13 },
            MachOp::Jcc { cond: crate::mach::Cond::Eq, label: 0 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::MovRR { dst: X86_REGS.rets[0], src: X86_REGS.s0 },
        ];
        assert_eq!(emit_mem_pair(&mut e, &jcc_live_target, 0, &[4]), 0);

        // 2. cmpq $0x13, 8(%r15) -> 49 83 7F 08 13
        e.buf.clear();
        let load_cmpi8 = [
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.ctx, off: 8 },
            MachOp::CmpRI { a: X86_REGS.s0, imm: 0x13 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &load_cmpi8, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x49, 0x83, 0x7F, 0x08, 0x13]);

        // 3. cmpq 24(%r15), %r10 (flags = r10 - [r15+24]) -> 4D 3B 57 18
        e.buf.clear();
        let load_cmpr_b = [
            MachOp::Load { dst: X86_REGS.s1, base: X86_REGS.ctx, off: 24 },
            MachOp::CmpRR { a: X86_REGS.s0, b: X86_REGS.s1 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &load_cmpr_b, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x4D, 0x3B, 0x57, 0x18]);

        // 4. cmpq %r10, 24(%r15) (flags = [r15+24] - r10) -> 4D 39 57 18
        e.buf.clear();
        let load_cmpr_a = [
            MachOp::Load { dst: X86_REGS.s1, base: X86_REGS.ctx, off: 24 },
            MachOp::CmpRR { a: X86_REGS.s1, b: X86_REGS.s0 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &load_cmpr_a, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x4D, 0x39, 0x57, 0x18]);

        // 5. Stack-check pattern: Jcc to GrowStack + fallthrough FrameEnter fuses Load+CmpRR
        e.buf.clear();
        let stack_check = [
            MachOp::Load { dst: X86_REGS.s1, base: X86_REGS.ctx, off: 24 },
            MachOp::CmpRR { a: X86_REGS.s0, b: X86_REGS.s1 },
            MachOp::Jcc { cond: crate::mach::Cond::Ult, label: 0 },
            MachOp::FrameEnter { frame: 32 },
            MachOp::Ret,
            MachOp::Label(0),
            MachOp::GrowStack { frame: 32 },
        ];
        assert_eq!(emit_mem_pair(&mut e, &stack_check, 0, &[5]), 2);
        assert_eq!(&e.buf, &[0x4D, 0x3B, 0x57, 0x18]);

        // 6. Load + AluRR -> aluq [base+off], adst (andq 8(%rsp), %rax -> 48 23 44 24 08)
        e.buf.clear();
        let load_and = [
            MachOp::Load { dst: X86_REGS.s0, base: X86_REGS.sp, off: 8 },
            MachOp::AluRR { op: AluOp::And, dst: X86_REGS.rets[0], src: X86_REGS.s0 },
            MachOp::Ret,
        ];
        assert_eq!(emit_mem_pair(&mut e, &load_and, 0, &[]), 2);
        assert_eq!(&e.buf, &[0x48, 0x23, 0x44, 0x24, 0x08]);

        // 7. CmpRI(a, 0) -> testq a, a (3 B): rax -> 48 85 C0, r10 -> 4D 85 D2
        e.buf.clear();
        assert_eq!(emit_mem_pair(&mut e, &[MachOp::CmpRI { a: 0, imm: 0 }], 0, &[]), 1);
        assert_eq!(&e.buf, &[0x48, 0x85, 0xC0]);
        e.buf.clear();
        assert_eq!(emit_mem_pair(&mut e, &[MachOp::CmpRI { a: X86_REGS.s0, imm: 0 }], 0, &[]), 1);
        assert_eq!(&e.buf, &[0x4D, 0x85, 0xD2]);

        // 8. MovRI(dst, 0) -> xor r32, r32 when flags are dead, NOT when Jcc/SetCC follows.
        e.buf.clear();
        assert_eq!(emit_mem_pair(&mut e, &[MachOp::MovRI { dst: 0, imm: 0 }, MachOp::Ret], 0, &[]), 1);
        assert_eq!(&e.buf, &[0x31, 0xC0]);
        e.buf.clear();
        assert_eq!(
            emit_mem_pair(&mut e, &[MachOp::MovRI { dst: X86_REGS.s0, imm: 0 }, MachOp::Ret], 0, &[]),
            1
        );
        assert_eq!(&e.buf, &[0x45, 0x31, 0xD2]);
        e.buf.clear();
        assert_eq!(
            emit_mem_pair(
                &mut e,
                &[MachOp::MovRI { dst: 0, imm: 0 }, MachOp::Jcc { cond: crate::mach::Cond::Eq, label: 0 }],
                0,
                &[]
            ),
            0
        );
        // Count-0 shift does not modify RFLAGS (Intel SDM), so a following Jcc still reads flags.
        assert_eq!(
            emit_mem_pair(
                &mut e,
                &[
                    MachOp::MovRI { dst: 0, imm: 0 },
                    MachOp::Shift { op: crate::mach::ShiftOp::Shl, dst: 1, amt: 0 },
                    MachOp::Jcc { cond: crate::mach::Cond::Eq, label: 0 },
                ],
                0,
                &[]
            ),
            0
        );
        // 9. MovRR(s0, src) + And(s0, imm7) + Jcc(Eq/Ne) -> testb $imm7, src_lo8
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
                    MachOp::MovRR { dst: X86_REGS.s0, src: 7 }, // rdi -> 40 F6 C7 07
                    MachOp::AluRI { op: AluOp::And, dst: X86_REGS.s0, imm: 0x07 },
                    MachOp::Jcc { cond: Cond::Ne, label: 0 },
                    MachOp::Ret,
                    MachOp::Label(0),
                    MachOp::Ret,
                ],
                0,
                &[4],
            ),
            2
        );
        assert_eq!(&e.buf, &[0x40, 0xF6, 0xC7, 0x07]);

        // 10. MovRR(dst, src) + Add/Sub(dst, imm) -> lea disp(src), dst when flags dead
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
    }
}
