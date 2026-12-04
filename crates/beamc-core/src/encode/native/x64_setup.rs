//! Share cold call setup and exception exits across x86-64 functions.

use alloc::{string::String, vec::Vec};

use crate::abi::TERM_THE_NON_VALUE;
use crate::abi_names::native_thunk::{NativeThunk, X86_GROW_FRAME};
use crate::mach::{AluOp, MachOp, RtSym, X86_REGS};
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
const APPLY_MFA_PACKED: &str = "$beamc.x86.setup.apply_mfa_packed.v1";
const MAKE_FUN: &str = "$beamc.x86.setup.make_fun.v1";
const APPLY_FUN: &str = "$beamc.x86.setup.apply_fun.v1";
const APPLY_MFA: &str = "$beamc.x86.setup.apply_mfa.v1";
const BIF_ADD: &str = "$beamc.x86.setup.bif_add.v1";
const BIF_SUB: &str = "$beamc.x86.setup.bif_sub.v1";

const MAX_PACKED_MFA: u64 = 0xFFFF_FFFF_FFFF;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Setup {
    GrowStack(u32),
    Propagate(u32),
    Prim(u32),
    BifCmp(u32),
    BifCmpWithCtx(u32),
    ApplyMfaPacked(u64),
    MakeFun(u32),
    ApplyFun(u32),
    ApplyMfa(u32),
    BifAdd(u32),
    BifSub(u32),
}

impl Setup {
    fn marker(self) -> (&'static str, i64) {
        match self {
            Self::GrowStack(frame) => (GROW_STACK, i64::from(frame)),
            Self::Propagate(frame) => (PROPAGATE, i64::from(frame)),
            Self::Prim(nargs) => (PRIM, i64::from(nargs)),
            Self::BifCmp(exact) => (BIF_CMP, i64::from(exact)),
            Self::BifCmpWithCtx(exact) => (BIF_CMP_CTX, i64::from(exact)),
            Self::ApplyMfaPacked(packed) => (APPLY_MFA_PACKED, packed as i64),
            Self::MakeFun(packed) => (MAKE_FUN, i64::from(packed)),
            Self::ApplyFun(arity) => (APPLY_FUN, i64::from(arity)),
            Self::ApplyMfa(arity) => (APPLY_MFA, i64::from(arity)),
            Self::BifAdd(imm) => (BIF_ADD, i64::from(imm)),
            Self::BifSub(imm) => (BIF_SUB, i64::from(imm)),
        }
    }

    fn record(self, e: &mut X86Emitter, relocs: &mut Vec<Relocation>) {
        let (marker, addend) = self.marker();
        let pos = if matches!(self, Self::Propagate(_)) {
            let pos = e.jmp32();
            e.ud2();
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
        [MachOp::MovRI { dst, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame },
            MachOp::Ret, MachOp::Trap] if in_cold && *dst == X86_REGS.rets[0] =>
        {
            (Setup::Propagate(*frame), 4, None)
        }
        [MachOp::MovRR { dst, src }, MachOp::PrimDesc { dst: desc, local },
            MachOp::MovRI { dst: nargs, imm }, MachOp::CallRt { sym: RtSym::Prim, safepoint }, ..]
            if [*dst, *desc, *nargs] == X86_REGS.args[..3] && *src == X86_REGS.ctx =>
        {
            let Ok(nargs) = u32::try_from(*imm) else { return 0 };
            emit_primitive_id(e, prim_fixups, *desc, *local);
            (Setup::Prim(nargs), 4, Some(*safepoint))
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
        _ => return 0,
    };
    setup.record(e, relocs);
    if let Some(pc) = safepoint.and_then(|id| pcs.get_mut(id as usize)) {
        *pc = e.buf.len() as u32;
    }
    width
}

pub(in crate::encode) fn resolve(e: &mut X86Emitter, relocs: &mut Vec<Relocation>) -> Result<(), CompileError> {
    let mut entries = Vec::new();
    let mut invalid = false;
    relocs.retain_mut(|r| {
        let setup = match r.symbol.as_str() {
            GROW_STACK => Setup::GrowStack(r.addend as u32),
            PROPAGATE => Setup::Propagate(r.addend as u32),
            PRIM => Setup::Prim(r.addend as u32),
            BIF_CMP => Setup::BifCmp(r.addend as u32),
            BIF_CMP_CTX => Setup::BifCmpWithCtx(r.addend as u32),
            APPLY_MFA_PACKED => Setup::ApplyMfaPacked(r.addend as u64),
            MAKE_FUN => Setup::MakeFun(r.addend as u32),
            APPLY_FUN => Setup::ApplyFun(r.addend as u32),
            APPLY_MFA => Setup::ApplyMfa(r.addend as u32),
            BIF_ADD => Setup::BifAdd(r.addend as u32),
            BIF_SUB => Setup::BifSub(r.addend as u32),
            _ => return true,
        };
        invalid |= r.kind != RelocKind::X86PcRel32;
        if matches!(setup, Setup::ApplyMfaPacked(_)) {
            invalid |= r.addend < 0 || (r.addend as u64) > MAX_PACKED_MFA;
        } else {
            invalid |= u32::try_from(r.addend).is_err();
        }
        invalid |= matches!(setup, Setup::BifCmp(exact) | Setup::BifCmpWithCtx(exact) if exact > 1);
        invalid |= matches!(setup, Setup::ApplyFun(a) | Setup::ApplyMfa(a) if a > 0xFFFF);
        invalid |= matches!(setup, Setup::BifAdd(imm) | Setup::BifSub(imm) if imm > 0xFFF);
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
        let opcode = if matches!(setup, Setup::Propagate(_)) { 0xe9 } else { 0xe8 };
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
            let jump = 15 + 7 * i;
            assert_eq!(e.buf[call], 0xe8);
            assert_eq!(e.buf[jump], 0xe9);
            assert_eq!(&e.buf[jump + 5..jump + 7], &[0x0f, 0x0b]);
            let growth = target(&e, call);
            let exit = target(&e, jump);
            assert_eq!(&e.buf[growth..growth + 2], &[0x41, 0xba]);
            assert_eq!(e.buf[growth + 2], frame);
            assert_eq!(e.buf[growth + 6], 0xe9);
            assert_eq!(&e.buf[exit..exit + 12],
                &[0xb8, 0x13, 0, 0, 0, 0x48, 0x83, 0xc4, frame, 0xc3, 0x0f, 0x0b]);
        }
        assert_eq!(target(&e, 0), target(&e, 10));
        assert_eq!(target(&e, 15), target(&e, 29));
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
}
