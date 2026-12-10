//! Shared architecture-independent cold setup matching and relocation codec.
//!
//! Both x86-64 (`x64_setup.rs`) and AArch64 (`a64_setup.rs`) match the same
//! `MachOp` patterns (parameterized by `RegInfo`) and carry them through the
//! function cache as `$beamc.s2.*` relocations resolved at assembly time.

use alloc::{format, string::String};

use crate::abi::TERM_THE_NON_VALUE;
use crate::abi_names::native_thunk::NativeThunk;
use crate::mach::{AluOp, MachOp, RegInfo, RtSym, A64_CSR, A64_REGS, FPR_BASE, X86_CSR, X86_REGS};

pub(in crate::encode) const PREFIX: &str = "$beamc.s2.";
const MAX_PACKED_MFA: u64 = 0xFFFF_FFFF_FFFF;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Setup {
    GrowStack(u32),
    Propagate(u32, u8),
    FrameExitRet(u32, u8),
    Yield,
    CallWithCtx(NativeThunk),
    CallImm { thunk: NativeThunk, with_ctx: bool, arg_idx: u8, imm: u64 },
    CallImm2 { thunk: NativeThunk, with_ctx: bool, a1: u8, v1: u32, a2: u8, v2: u32 },
    BsMatch(u32),
    BifCmpFromRet(u8),
    RaiseReg(u8, u8),
    RaiseTuple(u8, u8),
    RaiseTuple2(u8, u8, u8),
    RaiseTuple2Spill(u8, u8, u16),
    PrimOpcode { opcode: u16, nargs: u16 },
}

pub(super) struct MatchedSite {
    pub(super) setup: Setup,
    pub(super) consumed: usize,
    pub(super) safepoint: Option<u32>,
    pub(super) caller_reason: Option<u64>,
    pub(super) caller_prim_local: Option<u32>,
}

impl MatchedSite {
    fn plain(setup: Setup, consumed: usize, safepoint: Option<u32>) -> Self {
        Self { setup, consumed, safepoint, caller_reason: None, caller_prim_local: None }
    }
}

#[derive(Clone, Copy)]
pub(super) struct MatchCfg {
    pub(super) is_a64: bool,
    pub(super) in_cold: bool,
    /// Active callee-saved GPR bitmask of the enclosing function (`0` when no CSRs are saved).
    pub(super) saved_csr_mask: u8,
}

impl MatchCfg {
    fn regs(self) -> &'static RegInfo {
        if self.is_a64 { &A64_REGS } else { &X86_REGS }
    }

    fn raise_allowed(self, _rest: &[MachOp]) -> bool {
        // `Raise` never returns normally on either architecture; outline its setup
        // (any trailing `Jmp`/`Trap` remains in the caller).
        true
    }
}

fn valid_caller_saved_tmp(reg: u8, is_a64: bool) -> bool {
    if is_a64 { reg < 18 } else { matches!(reg, 0 | 1 | 2 | 6 | 7 | 8 | 9 | 10 | 11) }
}

fn valid_raise_elem_reg(reg: u8, is_a64: bool) -> bool {
    if is_a64 {
        A64_REGS.alloc.contains(&reg)
    } else {
        reg < FPR_BASE && reg != X86_REGS.heap && reg != X86_REGS.sp
    }
}

fn valid_raise_src_reg(reg: u8, is_a64: bool) -> bool {
    if is_a64 {
        A64_REGS.alloc.contains(&reg) && reg != A64_REGS.args[2]
    } else {
        reg < FPR_BASE && reg != X86_REGS.args[2]
    }
}

#[derive(Clone, Copy)]
enum CallTarget {
    Rt(RtSym),
    Thunk(NativeThunk),
}

impl CallTarget {
    fn matches_op(self, op: &MachOp) -> Option<u32> {
        match (self, op) {
            (Self::Rt(e), MachOp::CallRt { sym, safepoint }) if *sym == e => Some(*safepoint),
            (Self::Thunk(e), MachOp::CallFunc { func, safepoint }) if *func == e.func_id() => {
                Some(*safepoint)
            }
            _ => None,
        }
    }

    fn thunk(self) -> NativeThunk {
        match self {
            Self::Rt(sym) => NativeThunk::from_rt(sym),
            Self::Thunk(t) => t,
        }
    }
}

#[derive(Clone, Copy)]
enum CtxMode {
    Require,
    Optional,
    Never,
    ArchBifDirect,
}

struct Imm1Rule {
    target: CallTarget,
    arg_idx: u8,
    max_imm: u64,
    tag_0xf: bool,
    ctx_mode: CtxMode,
}

const fn imm1(target: CallTarget, arg_idx: u8, max_imm: u64, tag_0xf: bool, ctx_mode: CtxMode) -> Imm1Rule {
    Imm1Rule { target, arg_idx, max_imm, tag_0xf, ctx_mode }
}

const IMM1_RULES: &[Imm1Rule] = &[
    imm1(CallTarget::Rt(RtSym::BifCmp), 3, 1, false, CtxMode::Optional),
    imm1(CallTarget::Thunk(NativeThunk::ApplyMfaPacked), 1, MAX_PACKED_MFA, false, CtxMode::Never),
    imm1(CallTarget::Thunk(NativeThunk::CallBifDirect), 1, u32::MAX as u64, false, CtxMode::ArchBifDirect),
    imm1(CallTarget::Rt(RtSym::ApplyFun), 2, 0xFFFF, false, CtxMode::Never),
    imm1(CallTarget::Rt(RtSym::ApplyMfa), 3, 0xFFFF, false, CtxMode::Never),
    imm1(CallTarget::Rt(RtSym::BifAdd), 2, 0xFFF, true, CtxMode::Optional),
    imm1(CallTarget::Rt(RtSym::BifSub), 2, 0xFFF, true, CtxMode::Optional),
    imm1(CallTarget::Rt(RtSym::BifMul), 2, 0xFFF, true, CtxMode::Optional),
    imm1(CallTarget::Rt(RtSym::Send), 3, 1, false, CtxMode::Never),
    imm1(CallTarget::Rt(RtSym::RecvWait), 2, 1, false, CtxMode::Never),
    imm1(CallTarget::Rt(RtSym::GcAlloc), 1, u32::MAX as u64, false, CtxMode::Require),
];

/// Match `[MovRR(args[2], tup)?, MovRR(args[0], ctx), MovRI(args[1], class), CallRt(Raise)]`.
fn match_tuple_raise_tail(rest: &[MachOp], tup: u8, regs: &RegInfo, cfg: MatchCfg) -> Option<(u8, u32, usize)> {
    let (after_move, extra) = if tup == regs.args[2] {
        (rest, 0)
    } else if let [MachOp::MovRR { dst, src }, tail @ ..] = rest {
        if *dst == regs.args[2] && *src == tup { (tail, 1) } else { return None }
    } else {
        return None;
    };
    let [
        MachOp::MovRR { dst: cdst, src: csrc },
        MachOp::MovRI { dst: kdst, imm: class },
        MachOp::CallRt { sym: RtSym::Raise, safepoint },
        after_call @ ..,
    ] = after_move
    else {
        return None;
    };
    if *cdst == regs.args[0]
        && *csrc == regs.ctx
        && *kdst == regs.args[1]
        && *class <= 0xFF
        && cfg.raise_allowed(after_call)
    {
        Some((*class as u8, *safepoint, 3 + extra))
    } else {
        None
    }
}

fn match_raise(ops: &[MachOp], regs: &RegInfo, cfg: MatchCfg) -> Option<MatchedSite> {
    let is_a64 = cfg.is_a64;
    match ops {
        [
            MachOp::Store { src: r1, base: b1, off: 8 },
            MachOp::Load { dst: tmp, base: spb, off: sp_off },
            MachOp::Store { src: tmp2, base: b2, off: 16 },
            MachOp::MovRI { dst: hreg, imm: 0x80 },
            MachOp::Store { src: sreg, base: sbase, off: 0 },
            MachOp::Lea { dst: tup, base: lbase, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: hdst, imm: 24 },
            rest @ ..,
        ] if *b1 == regs.heap
            && *spb == regs.sp
            && *b2 == regs.heap
            && tmp == tmp2
            && (*tmp == regs.s0 || *tmp == regs.s1)
            && valid_raise_elem_reg(*r1, is_a64)
            && (0..=504).contains(sp_off)
            && sp_off % 8 == 0
            && (*hreg == regs.s0 || *hreg == regs.s1)
            && hreg == sreg
            && *sbase == regs.heap
            && *lbase == regs.heap
            && *hdst == regs.heap
            && valid_caller_saved_tmp(*tup, is_a64) =>
        {
            let (class, sp, tail_len) = match_tuple_raise_tail(rest, *tup, regs, cfg)?;
            return Some(MatchedSite::plain(
                Setup::RaiseTuple2Spill(class, *r1, *sp_off as u16),
                7 + tail_len,
                Some(sp),
            ));
        }
        [
            MachOp::Store { src: sa, base: ba, off: oa },
            MachOp::Store { src: sb, base: bb, off: ob },
            MachOp::MovRI { dst: hreg, imm: 0x80 },
            MachOp::Store { src: sreg, base: sbase, off: 0 },
            MachOp::Lea { dst: tup, base: lbase, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: hdst, imm: 24 },
            rest @ ..,
        ] if *ba == regs.heap
            && *bb == regs.heap
            && ((*oa == 8 && *ob == 16) || (*oa == 16 && *ob == 8))
            && valid_raise_elem_reg(*sa, is_a64)
            && valid_raise_elem_reg(*sb, is_a64)
            && (*hreg == regs.s0 || *hreg == regs.s1)
            && hreg == sreg
            && *sbase == regs.heap
            && *lbase == regs.heap
            && *hdst == regs.heap
            && valid_caller_saved_tmp(*tup, is_a64) =>
        {
            let (class, sp, tail_len) = match_tuple_raise_tail(rest, *tup, regs, cfg)?;
            let (r1, r2) = if *oa == 8 { (*sa, *sb) } else { (*sb, *sa) };
            return Some(MatchedSite::plain(Setup::RaiseTuple2(class, r1, r2), 6 + tail_len, Some(sp)));
        }
        [
            MachOp::MovRI { dst: hreg, imm: hdr },
            MachOp::Store { src: sreg, base: sbase, off: 0 },
            MachOp::Lea { dst: tup, base: lbase, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: hdst, imm: bytes },
            rest @ ..,
        ] if (*hreg == regs.s0 || *hreg == regs.s1)
            && hreg == sreg
            && *sbase == regs.heap
            && *lbase == regs.heap
            && *hdst == regs.heap
            && (*hdr & 0x3F) == 0
            && (1..=15).contains(&(*hdr >> 6))
            && *bytes == (((*hdr >> 6) + 1) * 8) as i32
            && valid_caller_saved_tmp(*tup, is_a64) =>
        {
            let (class, sp, tail_len) = match_tuple_raise_tail(rest, *tup, regs, cfg)?;
            return Some(MatchedSite::plain(
                Setup::RaiseTuple(class, (*hdr >> 6) as u8),
                4 + tail_len,
                Some(sp),
            ));
        }
        [
            MachOp::MovRI { dst: r, imm: reason },
            MachOp::MovRR { dst: rdst, src: rsrc },
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: kdst, imm: class },
            MachOp::CallRt { sym: RtSym::Raise, safepoint },
            after_call @ ..,
        ] if r == rsrc
            && valid_caller_saved_tmp(*r, is_a64)
            && *rdst == regs.args[2]
            && *reason <= 0xFFFF
            && *cdst == regs.args[0]
            && *csrc == regs.ctx
            && *kdst == regs.args[1]
            && *class <= 0xFF
            && cfg.raise_allowed(after_call) =>
        {
            return Some(MatchedSite::plain(
                Setup::CallImm2 {
                    thunk: NativeThunk::Raise, with_ctx: true,
                    a1: 1, v1: *class as u32, a2: 2, v2: *reason as u32,
                },
                5,
                Some(*safepoint),
            ));
        }
        [
            MachOp::MovRR { dst: rdst, src: rsrc },
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: kdst, imm: class },
            MachOp::CallRt { sym: RtSym::Raise, safepoint },
            after_call @ ..,
        ] if *rdst == regs.args[2]
            && valid_raise_src_reg(*rsrc, is_a64)
            && *cdst == regs.args[0]
            && *csrc == regs.ctx
            && *kdst == regs.args[1]
            && *class <= 0xFF
            && cfg.raise_allowed(after_call) =>
        {
            return Some(MatchedSite::plain(Setup::RaiseReg(*class as u8, *rsrc), 4, Some(*safepoint)));
        }
        [
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: kdst, imm: class },
            rest @ ..,
        ] if *cdst == regs.args[0] && *csrc == regs.ctx && *kdst == regs.args[1] => {
            let (reason, rest) = match rest {
                [MachOp::MovRI { dst, imm }, tail @ ..] if *dst == regs.args[2] => (Some(*imm), tail),
                _ => (None, rest),
            };
            if let [MachOp::CallRt { sym: RtSym::Raise, safepoint }, after_call @ ..] = rest {
                if cfg.raise_allowed(after_call) {
                    let consumed = 3 + usize::from(reason.is_some());
                    if let Some(imm) = reason {
                        if *class <= 0xFF && imm <= 0xFFFF {
                            return Some(MatchedSite::plain(
                                Setup::CallImm2 {
                                    thunk: NativeThunk::Raise, with_ctx: true,
                                    a1: 1, v1: *class as u32, a2: 2, v2: imm as u32,
                                },
                                consumed,
                                Some(*safepoint),
                            ));
                        }
                    }
                    return Some(MatchedSite {
                        setup: Setup::CallImm {
                            thunk: NativeThunk::Raise, with_ctx: true, arg_idx: 1, imm: *class,
                        },
                        consumed,
                        safepoint: Some(*safepoint),
                        caller_reason: reason,
                        caller_prim_local: None,
                    });
                }
            }
        }
        _ => {}
    }
    None
}

pub(super) fn match_site(ops: &[MachOp], cfg: MatchCfg) -> Option<MatchedSite> {
    let regs = cfg.regs();
    let is_a64 = cfg.is_a64;

    // 1. Frame exits & GrowStack.
    match ops {
        [MachOp::GrowStack { frame }, ..] if !is_a64 && cfg.in_cold => {
            return Some(MatchedSite::plain(Setup::GrowStack(*frame), 1, None));
        }
        // x64 4-op arm retained for callers/tests with a trailing `Trap`.
        [MachOp::MovRI { dst, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame }, MachOp::Ret, MachOp::Trap]
            if !is_a64 && *dst == regs.rets[0] =>
        {
            return Some(MatchedSite::plain(Setup::Propagate(*frame, cfg.saved_csr_mask), 4, None));
        }
        [MachOp::MovRI { dst, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame }, MachOp::Ret]
            if *dst == regs.rets[0] =>
        {
            return Some(MatchedSite::plain(Setup::Propagate(*frame, cfg.saved_csr_mask), 3, None));
        }
        [MachOp::FrameExit { frame }, MachOp::Ret, MachOp::Trap, ..]
            if !is_a64
                && (*frame >= 128
                    || (cfg.saved_csr_mask != 0
                        && (*frame > cfg.saved_csr_mask.count_ones() * 8
                            || cfg.saved_csr_mask.count_ones() >= 2))) =>
        {
            return Some(MatchedSite::plain(Setup::FrameExitRet(*frame, cfg.saved_csr_mask), 3, None));
        }
        [MachOp::FrameExit { frame }, MachOp::Ret, ..]
            if is_a64 && (*frame > 16 || cfg.saved_csr_mask != 0) =>
        {
            return Some(MatchedSite::plain(Setup::FrameExitRet(*frame, cfg.saved_csr_mask), 2, None));
        }
        _ => {}
    }

    // 2. Multi-op specialized setups (Prim, BifCmpFromRet, MakeFun, RecvWaitInf, BsMatch, Yield).
    match ops {
        [
            MachOp::MovRR { dst, src },
            MachOp::PrimDesc { dst: desc, local },
            MachOp::MovRI { dst: nargs, imm },
            MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ..,
        ] if [*dst, *desc, *nargs] == regs.args[..3] && *src == regs.ctx => {
            return Some(MatchedSite {
                setup: Setup::CallImm {
                    thunk: NativeThunk::Prim, with_ctx: true, arg_idx: 2, imm: *imm,
                },
                consumed: 4,
                safepoint: Some(*safepoint),
                caller_reason: None,
                caller_prim_local: Some(*local),
            });
        }
        [
            MachOp::PrimDesc { dst: desc, local },
            MachOp::MovRI { dst: nargs, imm },
            MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ..,
        ] if !is_a64 && *desc == regs.args[1] && *nargs == regs.args[2] => {
            return Some(MatchedSite {
                setup: Setup::CallImm {
                    thunk: NativeThunk::Prim, with_ctx: true, arg_idx: 2, imm: *imm,
                },
                consumed: 3,
                safepoint: Some(*safepoint),
                caller_reason: None,
                caller_prim_local: Some(*local),
            });
        }
        [
            MachOp::MovRR { dst: rdst, src: rsrc },
            MachOp::MovRR { dst: cdst, src: csrc },
            MachOp::MovRI { dst: edst, imm: exact },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint },
            ..,
        ] if *rdst == regs.args[2]
            && *rsrc == regs.rets[0]
            && *cdst == regs.args[0]
            && *csrc == regs.ctx
            && *edst == regs.args[3]
            && *exact <= 1 =>
        {
            return Some(MatchedSite::plain(Setup::BifCmpFromRet(*exact as u8), 4, Some(*safepoint)));
        }
        [
            MachOp::MovRI { dst: d2, imm: arity },
            MachOp::MovRI { dst: d3, imm: num_free },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint },
            ..,
        ] if *d2 == regs.args[2] && *d3 == regs.args[3] && *arity <= 0xFFFF && *num_free <= 0xFFFF => {
            return Some(MatchedSite::plain(
                Setup::CallImm2 {
                    thunk: NativeThunk::MakeFun, with_ctx: false,
                    a1: 2, v1: *arity as u32, a2: 3, v2: *num_free as u32,
                },
                3,
                Some(*safepoint),
            ));
        }
        [
            MachOp::MovRI { dst: d2, imm: arity },
            MachOp::MovRR { dst: d3, src: s3 },
            MachOp::CallRt { sym: RtSym::MakeFun, safepoint },
            ..,
        ] if *d2 == regs.args[2] && *d3 == regs.args[3] && *s3 == *d2 && *arity <= 0xFFFF => {
            return Some(MatchedSite::plain(
                Setup::CallImm2 {
                    thunk: NativeThunk::MakeFun, with_ctx: false,
                    a1: 2, v1: *arity as u32, a2: 3, v2: *arity as u32,
                },
                3,
                Some(*safepoint),
            ));
        }
        [
            MachOp::MovRI { dst: d1, imm: TERM_THE_NON_VALUE },
            MachOp::MovRI { dst: d2, imm },
            MachOp::CallRt { sym: RtSym::RecvWait, safepoint },
            ..,
        ] if *d1 == regs.args[1] && *d2 == regs.args[2] && *imm <= 1 => {
            return Some(MatchedSite::plain(
                Setup::CallImm2 {
                    thunk: NativeThunk::RecvWait, with_ctx: false,
                    a1: 1, v1: TERM_THE_NON_VALUE as u32, a2: 2, v2: *imm as u32,
                },
                3,
                Some(*safepoint),
            ));
        }
        [
            MachOp::MovRI { dst: d2, imm: code },
            MachOp::MovRI { dst: d3, imm: bits },
            MachOp::MovRI { dst: d4, imm: flags },
            MachOp::CallRt { sym: RtSym::BsMatch, safepoint },
            ..,
        ] if *d2 == regs.args[2]
            && *d3 == regs.args[3]
            && *d4 == regs.args[4]
            && *code <= 0xFF
            && *bits <= 0xFFFF
            && *flags <= 0xFF =>
        {
            let packed = ((*code as u32) << 24) | ((*bits as u32) << 8) | (*flags as u32);
            return Some(MatchedSite::plain(Setup::BsMatch(packed), 4, Some(*safepoint)));
        }
        [MachOp::MovRR { dst, src }, MachOp::CallRt { sym: RtSym::Yield, safepoint }, ..]
            if *dst == regs.args[0] && *src == regs.ctx =>
        {
            return Some(MatchedSite::plain(Setup::Yield, 2, Some(*safepoint)));
        }
        _ => {}
    }

    // 3. Raise family (tuple2-spill, tuple2, tuple, imm, reg, plain).
    if let Some(m) = match_raise(ops, regs, cfg) {
        return Some(m);
    }

    // 4. Table-driven single-immediate calls (with or without leading `MovRR(args[0], ctx)`).
    let (with_ctx, rest) = match ops {
        [MachOp::MovRR { dst, src }, tail @ ..] if *dst == regs.args[0] && *src == regs.ctx => (true, tail),
        _ => (false, ops),
    };
    if let [MachOp::MovRI { dst, imm }, call_op, ..] = rest {
        for rule in IMM1_RULES {
            let ctx_ok = match rule.ctx_mode {
                CtxMode::Require => with_ctx,
                CtxMode::Optional => true,
                CtxMode::Never => !with_ctx,
                CtxMode::ArchBifDirect => with_ctx == is_a64,
            };
            if !ctx_ok || *dst != regs.args[rule.arg_idx as usize] || *imm > rule.max_imm {
                continue;
            }
            if rule.tag_0xf && (*imm & 0xF) != 0xF {
                continue;
            }
            if let Some(safepoint) = rule.target.matches_op(call_op) {
                return Some(MatchedSite::plain(
                    Setup::CallImm {
                        thunk: rule.target.thunk(), with_ctx, arg_idx: rule.arg_idx, imm: *imm,
                    },
                    2 + usize::from(with_ctx),
                    Some(safepoint),
                ));
            }
        }
    }

    // 5. Generic `[MovRR(args[0], ctx), CallRt(sym)]` outlining (saves 3 B on x86-64, 4 B on AArch64).
    // Explicitly exclude `GrowStack` which uses its own dedicated frame-size ABI.
    if with_ctx {
        if let [MachOp::CallRt { sym, safepoint }, ..] = rest {
            let thunk = NativeThunk::from_rt(*sym);
            if thunk != NativeThunk::GrowStack {
                return Some(MatchedSite::plain(
                    Setup::CallWithCtx(thunk),
                    2,
                    Some(*safepoint),
                ));
            }
        }
    }
    None
}

fn decode_frame_csr(raw: u64, is_a64: bool) -> Option<(u32, u8)> {
    let csr_count = if is_a64 { A64_CSR.len() } else { X86_CSR.len() };
    let max_mask = (1u64 << csr_count) - 1;
    let mask = raw >> 32;
    if mask > max_mask {
        return None;
    }
    let frame = raw as u32;
    let mask = mask as u8;
    if mask != 0 && frame < (mask.count_ones() + u32::from(is_a64)) * 8 {
        return None;
    }
    Some((frame, mask))
}

impl Setup {
    pub(super) fn is_tail_jump(self) -> bool {
        matches!(self, Self::Propagate(_, _) | Self::FrameExitRet(_, _))
    }

    pub(super) fn allows_a64_saves(self) -> bool {
        matches!(
            self,
            Self::Yield
                | Self::CallWithCtx(_)
                | Self::CallImm { thunk: NativeThunk::GcAlloc | NativeThunk::BifCmp, with_ctx: true, .. }
        )
    }

    pub(super) fn encode_reloc(self, saves: u64) -> (String, i64) {
        let (base, addend) = match self {
            Self::GrowStack(f) => (String::from("$beamc.s2.gs"), i64::from(f)),
            Self::Propagate(f, mask) => (
                String::from("$beamc.s2.pr"),
                ((u64::from(mask) << 32) | u64::from(f)) as i64,
            ),
            Self::FrameExitRet(f, mask) => (
                String::from("$beamc.s2.fr"),
                ((u64::from(mask) << 32) | u64::from(f)) as i64,
            ),
            Self::Yield => (String::from("$beamc.s2.y"), 0),
            Self::CallWithCtx(thunk) => (format!("{PREFIX}cw.{:02x}", thunk as u8), 0),
            Self::BifCmpFromRet(exact) => (String::from("$beamc.s2.cr"), i64::from(exact)),
            Self::BsMatch(packed) => (String::from("$beamc.s2.bs"), i64::from(packed)),
            Self::CallImm { thunk, with_ctx, arg_idx, imm } => (
                format!("{PREFIX}i1.{:02x}{}{arg_idx}", thunk as u8, u8::from(with_ctx)),
                imm as i64,
            ),
            Self::CallImm2 { thunk, with_ctx, a1, v1, a2, v2 } => (
                format!("{PREFIX}i2.{:02x}{}{a1}{a2}", thunk as u8, u8::from(with_ctx)),
                ((u64::from(v1) << 32) | u64::from(v2)) as i64,
            ),
            Self::RaiseReg(c, reg) => (String::from("$beamc.s2.rr"), ((u64::from(c) << 8) | u64::from(reg)) as i64),
            Self::RaiseTuple(c, arity) => (String::from("$beamc.s2.rt"), ((u64::from(c) << 8) | u64::from(arity)) as i64),
            Self::RaiseTuple2(c, r1, r2) => (
                String::from("$beamc.s2.r2"),
                ((u64::from(c) << 16) | (u64::from(r1) << 8) | u64::from(r2)) as i64,
            ),
            Self::RaiseTuple2Spill(c, r1, off) => (
                String::from("$beamc.s2.rs"),
                ((u64::from(c) << 24) | (u64::from(r1) << 16) | u64::from(off)) as i64,
            ),
            Self::PrimOpcode { opcode, nargs } => (
                String::from("$beamc.s2.po"),
                ((u64::from(opcode) << 16) | u64::from(nargs)) as i64,
            ),
        };
        let symbol = if saves == 0 { base } else { format!("{base}.{saves:x}") };
        (symbol, addend)
    }

    pub(super) fn decode_reloc(symbol: &str, addend: i64, is_a64: bool) -> Option<(Self, u64)> {
        let rest = symbol.strip_prefix(PREFIX)?;
        let (head, saves_hex) = match rest.split_once('.') {
            Some((tag @ ("i1" | "i2" | "cw"), after)) => match after.split_once('.') {
                Some((spec, sv)) => ((tag, spec), Some(sv)),
                None => ((tag, after), None),
            },
            Some((tag, sv)) => ((tag, ""), Some(sv)),
            None => ((rest, ""), None),
        };
        let saves = match saves_hex {
            None => 0,
            Some(sv) if is_a64 && !sv.is_empty() => u64::from_str_radix(sv, 16).ok()?,
            Some(_) => return None,
        };
        let raw = addend as u64;
        let setup = match head {
            ("gs", "") => Self::GrowStack(u32::try_from(addend).ok()?),
            ("pr", "") => {
                let (frame, mask) = decode_frame_csr(raw, is_a64)?;
                Self::Propagate(frame, mask)
            }
            ("fr", "") => {
                let (frame, mask) = decode_frame_csr(raw, is_a64)?;
                Self::FrameExitRet(frame, mask)
            }
            ("y", "") if addend == 0 => Self::Yield,
            ("cw", spec) if spec.len() == 2 && addend == 0 => {
                let thunk = NativeThunk::from_index(u8::from_str_radix(spec, 16).ok()?)?;
                Self::CallWithCtx(thunk)
            }
            ("cr", "") if (0..=1).contains(&addend) => Self::BifCmpFromRet(addend as u8),
            ("bs", "") => Self::BsMatch(u32::try_from(addend).ok()?),
            ("i1", spec) if spec.len() == 4 => {
                let b = spec.as_bytes();
                let thunk = NativeThunk::from_index(u8::from_str_radix(&spec[..2], 16).ok()?)?;
                let with_ctx = match b[2] { b'0' => false, b'1' => true, _ => return None };
                let arg_idx = b[3].checked_sub(b'0')?;
                if usize::from(arg_idx) >= X86_REGS.args.len() { return None; }
                Self::CallImm { thunk, with_ctx, arg_idx, imm: raw }
            }
            ("i2", spec) if spec.len() == 5 => {
                let b = spec.as_bytes();
                let thunk = NativeThunk::from_index(u8::from_str_radix(&spec[..2], 16).ok()?)?;
                let with_ctx = match b[2] { b'0' => false, b'1' => true, _ => return None };
                let (a1, a2) = (b[3].checked_sub(b'0')?, b[4].checked_sub(b'0')?);
                if usize::from(a1) >= X86_REGS.args.len() || usize::from(a2) >= X86_REGS.args.len() {
                    return None;
                }
                Self::CallImm2 { thunk, with_ctx, a1, v1: (raw >> 32) as u32, a2, v2: raw as u32 }
            }
            ("rr", "") if raw <= 0xFFFF => {
                let (c, reg) = ((raw >> 8) as u8, (raw & 0xFF) as u8);
                if !valid_raise_src_reg(reg, is_a64) { return None; }
                Self::RaiseReg(c, reg)
            }
            ("rt", "") if raw <= 0xFFFF => {
                let (c, arity) = ((raw >> 8) as u8, (raw & 0xFF) as u8);
                if !(1..=15).contains(&arity) { return None; }
                Self::RaiseTuple(c, arity)
            }
            ("r2", "") if raw <= 0xFF_FFFF => {
                let (c, r1, r2) = ((raw >> 16) as u8, ((raw >> 8) & 0xFF) as u8, (raw & 0xFF) as u8);
                if !valid_raise_elem_reg(r1, is_a64) || !valid_raise_elem_reg(r2, is_a64) { return None; }
                Self::RaiseTuple2(c, r1, r2)
            }
            ("rs", "") if raw <= 0xFFFF_FFFF => {
                let (c, r1, off) = ((raw >> 24) as u8, ((raw >> 16) & 0xFF) as u8, (raw & 0xFFFF) as u16);
                if !valid_raise_elem_reg(r1, is_a64) || off > 504 || off % 8 != 0 { return None; }
                Self::RaiseTuple2Spill(c, r1, off)
            }
            ("po", "") if raw <= 0xFFFF_FFFF => {
                Self::PrimOpcode { opcode: (raw >> 16) as u16, nargs: (raw & 0xFFFF) as u16 }
            }
            _ => return None,
        };
        if saves != 0 && !setup.allows_a64_saves() { return None; }
        Some((setup, saves))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn setup_reloc_round_trips_for_both_arches() {
        let cases = [
            (Setup::GrowStack(48), 0u64, false),
            (Setup::Propagate(32, 0), 0, true),
            (Setup::Propagate(48, 0x07), 0, false),
            (Setup::Propagate(80, 0x3f), 0, true),
            (Setup::FrameExitRet(144, 0), 0, false),
            (Setup::FrameExitRet(64, 0x05), 0, false),
            (Setup::FrameExitRet(48, 0x13), 0, true),
            (Setup::PrimOpcode { opcode: 11, nargs: 2 }, 0, false),
            (Setup::PrimOpcode { opcode: 11, nargs: 2 }, 0, true),
            (Setup::Yield, 0x0001_0002, true),
            (Setup::CallWithCtx(NativeThunk::RecvRemove), 0, false),
            (Setup::CallWithCtx(NativeThunk::BsStartMatch), 0x0001_0002, true),
            (Setup::CallImm { thunk: NativeThunk::Prim, with_ctx: true, arg_idx: 2, imm: (1u64 << 32) | 2 }, 0, false),
            (Setup::CallImm { thunk: NativeThunk::GcAlloc, with_ctx: true, arg_idx: 1, imm: 12 }, 0x1234, true),
            (Setup::CallImm { thunk: NativeThunk::Raise, with_ctx: true, arg_idx: 1, imm: 0x1234_5678_9abc_def0 }, 0, false),
            (Setup::CallImm2 { thunk: NativeThunk::MakeFun, with_ctx: false, a1: 2, v1: 3, a2: 3, v2: 5 }, 0, false),
            (Setup::BsMatch(0x0100_0802), 0, true),
            (Setup::BifCmpFromRet(1), 0, false),
            (Setup::RaiseReg(2, 0), 0, true),
            (Setup::RaiseTuple(2, 3), 0, false),
            (Setup::RaiseTuple2(2, 0, 1), 0, true),
            (Setup::RaiseTuple2Spill(2, 0, 24), 0, true),
        ];
        for (setup, saves, is_a64) in cases {
            let (sym, addend) = setup.encode_reloc(saves);
            assert_eq!(Setup::decode_reloc(&sym, addend, is_a64), Some((setup, saves)));
        }
        let (sym, addend) = Setup::GrowStack(32).encode_reloc(0x12);
        assert_eq!(Setup::decode_reloc(&sym, addend, true), None);
        let (sym, addend) = Setup::Yield.encode_reloc(0x12);
        assert_eq!(Setup::decode_reloc(&sym, addend, false), None);

        // Target-specific CSR mask bounds and minimum frame-size validation.
        for make in [Setup::Propagate, Setup::FrameExitRet] {
            let (sym, addend) = make(24, 0x07).encode_reloc(0);
            assert_eq!(Setup::decode_reloc(&sym, addend, false), Some((make(24, 0x07), 0)));
            let (sym, addend) = make(32, 0x08).encode_reloc(0);
            assert_eq!(Setup::decode_reloc(&sym, addend, false), None);
            let (sym, addend) = make(16, 0x07).encode_reloc(0);
            assert_eq!(Setup::decode_reloc(&sym, addend, false), None);

            let (sym, addend) = make(64, 0x7f).encode_reloc(0);
            assert_eq!(Setup::decode_reloc(&sym, addend, true), Some((make(64, 0x7f), 0)));
            let (sym, addend) = make(80, 0x80).encode_reloc(0);
            assert_eq!(Setup::decode_reloc(&sym, addend, true), None);
            let (sym, addend) = make(56, 0x7f).encode_reloc(0);
            assert_eq!(Setup::decode_reloc(&sym, addend, true), None);
        }
    }

    #[test]
    fn x64_matches_three_op_prim_without_leading_ctx_move() {
        let ops = [
            MachOp::PrimDesc { dst: X86_REGS.args[1], local: 7 },
            MachOp::MovRI { dst: X86_REGS.args[2], imm: 3 },
            MachOp::CallRt { sym: RtSym::Prim, safepoint: 9 },
        ];
        let cfg = MatchCfg { is_a64: false, in_cold: true, saved_csr_mask: 0 };
        let site = match_site(&ops, cfg).expect("3-op Prim should match on x86-64");
        assert_eq!(site.consumed, 3);
        assert_eq!(site.caller_prim_local, Some(7));
        assert_eq!(site.safepoint, Some(9));
        assert_eq!(
            site.setup,
            Setup::CallImm {
                thunk: NativeThunk::Prim,
                with_ctx: true,
                arg_idx: 2,
                imm: 3,
            }
        );
    }
}
