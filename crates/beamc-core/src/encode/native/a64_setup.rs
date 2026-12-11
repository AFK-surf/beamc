//! Share argument setup for AArch64 runtime calls that have constant inputs.

use alloc::{string::String, vec::Vec};

use crate::abi::TERM_THE_NON_VALUE;
use crate::abi_names::native_thunk::{NativeThunk, A64_GROW_FRAME, A64_GROW_LINK};
use crate::mach::{MachOp, RtSym, A64_REGS};
use crate::CompileError;

use crate::encode::aarch64::{addsub_imm, b, bl, mov_reg, stp_off, A64Emitter, BRK0, LR, RET};
use crate::encode::{enc_err, FuncFixup, FuncLayout, RelocKind, Relocation};
use super::setup::{match_site, MatchCfg, Setup, PREFIX};

// Keep the relocation key bounded. Longer runs can still use the frame-move pool.
const MAX_SAVES: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Saves(u64);

impl Saves {
    fn take(ops: &[MachOp]) -> (Self, usize) {
        let mut items = [(0u8, 0i32); MAX_SAVES];
        let mut count = 0;
        for op in ops.iter().take(MAX_SAVES) {
            let MachOp::Store { src, base, off } = *op else { break };
            // The island may use IP0 and S0 before reaching the stub. Only
            // use allocatable GP registers and keep the original frame SP.
            if base != A64_REGS.sp
                || !A64_REGS.alloc.contains(&src)
                || !(0..=504).contains(&off)
                || off % 8 != 0
            {
                break;
            }
            if items[..count].iter().any(|&(_, prev_off)| prev_off == off) {
                break;
            }
            items[count] = (src, off);
            count += 1;
        }
        items[..count].sort_unstable_by_key(|&(src, off)| (off, src));
        let mut key = 0;
        for (idx, &(src, off)) in items[..count].iter().enumerate() {
            let slot = (u64::from(src) + 1) | ((off as u64 / 8) << 5);
            key |= slot << (16 * idx);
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

fn site_branch(setup: Setup) -> u32 {
    if setup.is_tail_jump() { b(0) } else { bl(0) }
}

fn emit_site(e: &mut A64Emitter, relocs: &mut Vec<Relocation>, setup: Setup, saves: Saves) {
    let (symbol, addend) = setup.encode_reloc(saves.0);
    relocs.push(Relocation {
        offset: e.pos(),
        kind: RelocKind::AArch64Call26,
        addend,
        symbol,
    });
    e.w(site_branch(setup));
}

fn emit_raise_tuple_finalize(e: &mut A64Emitter, class: u8, arity: u8) -> NativeThunk {
    e.mov_imm(A64_REGS.s0, u64::from(arity) << 6);
    e.store(A64_REGS.s0, A64_REGS.heap, 0);
    e.w(addsub_imm(false, false, A64_REGS.args[2], A64_REGS.heap, 2, false));
    e.w(addsub_imm(false, false, A64_REGS.heap, A64_REGS.heap, u32::from(arity + 1) * 8, false));
    e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
    e.mov_imm(A64_REGS.args[1], u64::from(class));
    NativeThunk::Raise
}

fn emit_stub(
    setup: Setup,
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    prims: &super::super::PrimTable,
) -> Result<(), CompileError> {
    let thunk = match setup {
        Setup::Propagate(frame, mask) => {
            e.mov_imm(A64_REGS.rets[0], TERM_THE_NON_VALUE);
            super::super::aarch64::emit_frame_exit(e, frame, mask);
            e.w(RET);
            return Ok(());
        }
        Setup::FrameExitRet(frame, mask) => {
            super::super::aarch64::emit_frame_exit(e, frame, mask);
            e.w(RET);
            return Ok(());
        }
        Setup::GrowStack(frame) => {
            e.mov_imm(A64_GROW_FRAME, u64::from(frame));
            NativeThunk::GrowStack
        }
        Setup::Yield => {
            e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
            NativeThunk::Yield
        }
        Setup::CallWithCtx(thunk) => {
            e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
            thunk
        }
        Setup::CallImm { thunk, with_ctx, arg_idx, imm } => {
            if with_ctx {
                e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
            }
            e.mov_imm(A64_REGS.args[arg_idx as usize], imm);
            thunk
        }
        Setup::CallImm2 { thunk, with_ctx, a1, v1, a2, v2 } => {
            if with_ctx {
                e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
            }
            e.mov_imm(A64_REGS.args[a1 as usize], u64::from(v1));
            e.mov_imm(A64_REGS.args[a2 as usize], u64::from(v2));
            thunk
        }
        Setup::BsMatch(packed) => {
            e.mov_imm(A64_REGS.args[2], u64::from(packed >> 24));
            e.mov_imm(A64_REGS.args[3], u64::from((packed >> 8) & 0xFFFF));
            e.mov_imm(A64_REGS.args[4], u64::from(packed & 0xFF));
            NativeThunk::BsMatch
        }
        Setup::BifCmpFromRet(exact) => {
            e.w(mov_reg(A64_REGS.args[2], A64_REGS.rets[0]));
            e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
            e.mov_imm(A64_REGS.args[3], u64::from(exact));
            NativeThunk::BifCmp
        }
        Setup::RaiseReg(class, reg) => {
            e.w(mov_reg(A64_REGS.args[2], reg));
            e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
            e.mov_imm(A64_REGS.args[1], u64::from(class));
            NativeThunk::Raise
        }
        Setup::RaiseTuple(class, arity) => emit_raise_tuple_finalize(e, class, arity),
        Setup::RaiseTuple2(class, r1, r2) => {
            e.w(stp_off(r1, r2, A64_REGS.heap, 8));
            emit_raise_tuple_finalize(e, class, 2)
        }
        Setup::RaiseTuple2Spill(class, r1, sp_off) => {
            e.load(A64_REGS.s0, A64_REGS.sp, i32::from(sp_off));
            e.w(stp_off(r1, A64_REGS.s0, A64_REGS.heap, 8));
            emit_raise_tuple_finalize(e, class, 2)
        }
        Setup::PrimOpcode { opcode, nargs } => {
            let id = prims
                .payload_free_id(u32::from(opcode))
                .ok_or_else(|| enc_err("missing payload-free primitive descriptor"))?;
            e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
            e.mov_imm(A64_REGS.args[1], u64::from(id));
            e.mov_imm(A64_REGS.args[2], u64::from(nargs));
            NativeThunk::Prim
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

pub(in crate::encode) fn emit_grow_stack(e: &mut A64Emitter, relocs: &mut Vec<Relocation>, frame: u32) {
    // Save the function's original LR before BL records the cold continuation.
    e.w(mov_reg(A64_GROW_LINK, LR));
    emit_site(e, relocs, Setup::GrowStack(frame), Saves(0));
}

pub(in crate::encode) fn emit_propagate(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    ops: &[MachOp],
    saved_csr_mask: u8,
) -> usize {
    let [MachOp::MovRI { dst, imm: TERM_THE_NON_VALUE }, MachOp::FrameExit { frame }, MachOp::Ret] = ops
    else {
        return 0;
    };
    if *dst != A64_REGS.rets[0] {
        return 0;
    }
    emit_site(e, relocs, Setup::Propagate(*frame, saved_csr_mask), Saves(0));
    ops.len()
}

pub(in crate::encode) fn prim_site(ops: &[MachOp]) -> Option<(u32, u64, u32, usize)> {
    match ops {
        [
            MachOp::MovRR { dst: ctx, src },
            MachOp::PrimDesc { dst: desc, local },
            MachOp::MovRI { dst: args, imm },
            MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ..
        ] if [*ctx, *desc, *args] == A64_REGS.args[..3] && *src == A64_REGS.ctx => {
            Some((*local, *imm, *safepoint, 4))
        }
        [
            MachOp::PrimDesc { dst: desc, local },
            MachOp::MovRI { dst: args, imm },
            MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ..
        ] if *desc == A64_REGS.args[1] && *args == A64_REGS.args[2] => {
            Some((*local, *imm, *safepoint, 3))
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
    emit_site(
        e,
        relocs,
        Setup::CallImm { thunk: NativeThunk::Prim, with_ctx: true, arg_idx: 2, imm: nargs },
        Saves(0),
    );
    if let Some(slot) = pcs.get_mut(safepoint as usize) {
        *slot = e.pos();
    }
}

pub(in crate::encode) fn emit_prim_opcode(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    pcs: &mut [u32],
    opcode: u16,
    nargs: u16,
    safepoint: u32,
) {
    emit_site(
        e,
        relocs,
        Setup::PrimOpcode { opcode, nargs },
        Saves(0),
    );
    if let Some(slot) = pcs.get_mut(safepoint as usize) {
        *slot = e.pos();
    }
}

pub(in crate::encode) fn emit(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    pcs: &mut [u32],
    ops: &[MachOp],
    saved_csr_mask: u8,
) -> usize {
    let cfg = MatchCfg { is_a64: true, in_cold: true, saved_csr_mask };
    if ops.len() == 3 {
        let prop = emit_propagate(e, relocs, ops, saved_csr_mask);
        if prop != 0 {
            return prop;
        }
    }
    let (saves, count) = Saves::take(ops);
    let Some(site) = match_site(&ops[count..], cfg) else { return 0 };
    if site.caller_prim_local.is_some() {
        return 0;
    }
    if count != 0 && !site.setup.allows_a64_saves() {
        return 0;
    }
    if let Some(reason) = site.caller_reason {
        e.mov_imm(A64_REGS.args[2], reason);
    }
    emit_site(e, relocs, site.setup, saves);
    if let Some(slot) = site.safepoint.and_then(|id| pcs.get_mut(id as usize)) {
        *slot = e.pos();
    }
    count + site.consumed
}

/// The stub `resolve` places for the setup relocation `symbol`/`addend` (for the verifier).
pub(in crate::encode) fn expected_stub(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    symbol: &str,
    addend: i64,
    prims: &super::super::PrimTable,
) -> bool {
    match Setup::decode_reloc(symbol, addend, true) {
        Some((setup, saves)) => Saves(saves).emit(e).is_ok() && emit_stub(setup, e, relocs, prims).is_ok(),
        None => false,
    }
}

pub(in crate::encode) fn resolve(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    fixups: &mut Vec<FuncFixup>,
    layouts: &mut Vec<FuncLayout>,
    prims: &super::super::PrimTable,
) -> Result<(), CompileError> {
    let mut sites = Vec::new();
    let mut valid = true;
    relocs.retain_mut(|r| {
        if !r.symbol.starts_with(PREFIX) {
            return true;
        }
        if r.kind != RelocKind::AArch64Call26 {
            valid = false;
            return false;
        }
        match Setup::decode_reloc(&r.symbol, r.addend, true) {
            Some((setup, saves)) => sites.push(((setup, Saves(saves)), r.offset)),
            None => valid = false,
        }
        false
    });
    if !valid {
        return Err(enc_err("invalid AArch64 setup-stub relocation"));
    }
    sites.sort_unstable();
    let text_end = e.pos();
    let mut previous = None;
    let mut func = 0;
    for ((setup, saves), pos) in sites {
        if !pos.is_multiple_of(4) || pos >= text_end || e.read(pos) != site_branch(setup) {
            return Err(enc_err("invalid AArch64 setup stub branch"));
        }
        if previous != Some((setup, saves)) {
            if matches!(setup, Setup::CallImm { thunk: NativeThunk::CallBifDirect, .. }) {
                while !e.pos().is_multiple_of(16) {
                    e.w(BRK0);
                }
            }
            func = layouts.len() as u32;
            let start = e.pos();
            saves.emit(e)?;
            emit_stub(setup, e, relocs, prims)?;
            layouts.push(FuncLayout {
                start,
                len: e.pos() - start,
                safepoint_pcs: Vec::new(),
            });
            previous = Some((setup, saves));
        }
        fixups.push(FuncFixup { pos, func });
    }
    fixups.sort_unstable_by_key(|fixup| fixup.pos);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::AluOp;

    #[test]
    fn propagation_growth_and_prim_share_stubs() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        let mut pcs = [u32::MAX; 2];
        for frame in [32, 48, 32] {
            let ops = [
                MachOp::MovRI { dst: A64_REGS.rets[0], imm: TERM_THE_NON_VALUE },
                MachOp::FrameExit { frame },
                MachOp::Ret,
            ];
            assert_eq!(emit_propagate(&mut e, &mut relocs, &ops, 0), 3);
            emit_grow_stack(&mut e, &mut relocs, frame);
        }
        for (local, safepoint) in [(3, 0), (7, 1)] {
            let ops = [
                MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
                MachOp::PrimDesc { dst: A64_REGS.args[1], local },
                MachOp::MovRI { dst: A64_REGS.args[2], imm: 2 },
                MachOp::CallRt { sym: RtSym::Prim, safepoint },
            ];
            assert_eq!(prim_site(&ops), Some((local, 2, safepoint, 4)));
            e.mov_imm(A64_REGS.args[1], u64::from(local));
            emit_prim(&mut e, &mut relocs, &mut pcs, 2, safepoint);
        }
        let empty_prims = crate::encode::PrimTable::build(&[]).unwrap();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts, &empty_prims).unwrap();
        // 2 Propagate + 2 GrowStack + 1 Prim = 5 unique stubs
        assert_eq!(layouts.len(), 5);
        assert_eq!(relocs.len(), 3);
    }

    #[test]
    fn saves_yield_gc_bif_direct_and_raise_tuple_share_stubs() {
        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 6];
        let mut yield_saves = [
            MachOp::Store { src: 2, base: A64_REGS.sp, off: 8 },
            MachOp::Store { src: 3, base: A64_REGS.sp, off: 16 },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::CallRt { sym: RtSym::Yield, safepoint: 0 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &yield_saves, 0), 4);
        yield_saves[3] = MachOp::CallRt { sym: RtSym::Yield, safepoint: 1 };
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &yield_saves, 0), 4);

        let bif_direct = [
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 0x1234_abcd },
            MachOp::CallFunc { func: NativeThunk::CallBifDirect.func_id(), safepoint: 2 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &bif_direct, 0), 3);

        let raise_reg = [
            MachOp::MovRR { dst: A64_REGS.args[2], src: A64_REGS.args[0] },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 3 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &raise_reg, 0), 4);

        let tup2_spill = [
            MachOp::Store { src: 1, base: A64_REGS.heap, off: 8 },
            MachOp::Load { dst: A64_REGS.s0, base: A64_REGS.sp, off: 16 },
            MachOp::Store { src: A64_REGS.s0, base: A64_REGS.heap, off: 16 },
            MachOp::MovRI { dst: A64_REGS.s0, imm: 0x80 },
            MachOp::Store { src: A64_REGS.s0, base: A64_REGS.heap, off: 0 },
            MachOp::Lea { dst: 0, base: A64_REGS.heap, off: 2 },
            MachOp::AluRI { op: AluOp::Add, dst: A64_REGS.heap, imm: 24 },
            MachOp::MovRR { dst: A64_REGS.args[2], src: 0 },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::CallRt { sym: RtSym::Raise, safepoint: 4 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &tup2_spill, 0), 11);

        let cmp_ret = [
            MachOp::MovRR { dst: A64_REGS.args[2], src: A64_REGS.rets[0] },
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[3], imm: 1 },
            MachOp::CallRt { sym: RtSym::BifCmp, safepoint: 5 },
        ];
        assert_eq!(emit(&mut e, &mut relocs, &mut pcs, &cmp_ret, 0), 4);

        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        let empty_prims = crate::encode::PrimTable::build(&[]).unwrap();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts, &empty_prims).unwrap();
        assert_eq!(layouts.len(), 5);
        assert_eq!(fixups[0].func, fixups[1].func);
        assert_eq!(relocs.len(), 5);
    }

    #[test]
    fn prim_opcode_emits_shared_aarch64_stub_with_interned_id_and_reloc() {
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
            safepoint_owners: Vec::new(),
            regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: 0, assignments: Vec::new() },
            regalloc_source: RegAllocSource::Baseline,
            prims: alloc::vec![PrimOp::TestArity(3), PrimOp::MapGetElements],
        };
        let table = crate::encode::PrimTable::build(&[f]).unwrap();
        let opcode = crate::encode::payload_free_prim_opcode(&PrimOp::MapGetElements).unwrap() as u16;

        let mut e = A64Emitter::new();
        let mut relocs = Vec::new();
        let mut pcs = [u32::MAX; 2];
        emit_prim_opcode(&mut e, &mut relocs, &mut pcs, opcode, 2, 0);
        emit_prim_opcode(&mut e, &mut relocs, &mut pcs, opcode, 2, 1);
        assert_eq!(e.pos(), 8);
        assert_eq!(pcs, [4, 8]);

        let mut layouts = Vec::new();
        let mut fixups = Vec::new();
        resolve(&mut e, &mut relocs, &mut fixups, &mut layouts, &table).unwrap();
        assert_eq!(layouts.len(), 1);
        assert_eq!(fixups.len(), 2);
        assert_eq!(fixups[0].func, fixups[1].func);
        assert_eq!(relocs.len(), 1);
        assert_eq!(relocs[0].symbol, "beamrt_prim_thunk");
        assert_eq!(relocs[0].kind, RelocKind::AArch64Call26);

        let stub_start = layouts[0].start as usize;
        let word = |idx: usize| {
            u32::from_le_bytes(e.buf[stub_start + idx * 4..stub_start + (idx + 1) * 4].try_into().unwrap())
        };
        // Stub: `mov x0, x28; movz x1, #1; movz x2, #2; b beamrt_prim_thunk`
        assert_eq!(word(0), mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        assert_eq!(word(1), crate::encode::aarch64::movz(A64_REGS.args[1], 1, 0));
        assert_eq!(word(2), crate::encode::aarch64::movz(A64_REGS.args[2], 2, 0));
        assert_eq!(word(3), b(0));
    }
}
