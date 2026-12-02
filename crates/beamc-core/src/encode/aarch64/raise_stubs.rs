//! Share the context and exception-class setup of an AArch64 Raise call.

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::NativeThunk;
use crate::mach::{MachOp, RtSym, A64_REGS};
use crate::CompileError;

use super::{addsub_imm, adrp, bl, br, mov_reg, A64Emitter, BRK0, IP0};
use crate::encode::{enc_err, FuncFixup, FuncLayout, RelocKind, Relocation};

// Local to the encoder and its cached function fragments. The addend carries the
// class bits until assembly replaces the marker with a text-local fixup.
const SITE: &str = "$beamc.raise.setup.v1";

struct Site {
    class: u64,
    reason: Option<u64>,
    safepoint: u32,
    consumed: usize,
}

fn site(ops: &[MachOp]) -> Option<Site> {
    let [MachOp::MovRR { dst, src }, MachOp::MovRI { dst: arg, imm: class }, rest @ ..] = ops else {
        return None;
    };
    if *dst != A64_REGS.args[0] || *src != A64_REGS.ctx || *arg != A64_REGS.args[1] {
        return None;
    }
    let (reason, rest) = match rest {
        [MachOp::MovRI { dst, imm }, tail @ ..] if *dst == A64_REGS.args[2] => (Some(*imm), tail),
        _ => (None, rest),
    };
    let Some(MachOp::CallRt { sym: RtSym::Raise, safepoint }) = rest.first() else {
        return None;
    };
    // Keep the return PC at the original caller, which owns the stack map.
    let consumed = 3 + usize::from(reason.is_some());
    Some(Site { class: *class, reason, safepoint: *safepoint, consumed })
}

pub(super) fn emit(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    pcs: &mut [u32],
    ops: &[MachOp],
) -> usize {
    let Some(site) = site(ops) else { return 0 };
    if let Some(reason) = site.reason {
        e.mov_imm(A64_REGS.args[2], reason);
    }
    relocs.push(Relocation {
        offset: e.pos(),
        kind: RelocKind::AArch64Call26,
        addend: site.class as i64,
        symbol: String::from(SITE),
    });
    e.w(bl(0));
    if let Some(slot) = pcs.get_mut(site.safepoint as usize) {
        *slot = e.pos();
    }
    site.consumed
}

fn take_sites(relocs: &mut Vec<Relocation>) -> Result<Vec<(u64, u32)>, CompileError> {
    let mut sites = Vec::new();
    let mut valid = true;
    relocs.retain_mut(|r| {
        if r.symbol != SITE {
            return true;
        }
        valid &= r.kind == RelocKind::AArch64Call26;
        sites.push((r.addend as u64, r.offset));
        false
    });
    if !valid {
        return Err(enc_err("invalid raise-stub relocation"));
    }
    sites.sort_unstable();
    Ok(sites)
}

fn raise_symbol() -> Result<String, CompileError> {
    NativeThunk::func_symbol(NativeThunk::Raise.func_id())
        .map(String::from)
        .ok_or_else(|| enc_err("missing raise thunk symbol"))
}

pub(super) fn resolve(
    e: &mut A64Emitter,
    relocs: &mut Vec<Relocation>,
    fixups: &mut Vec<FuncFixup>,
    layouts: &mut Vec<FuncLayout>,
) -> Result<(), CompileError> {
    let sites = take_sites(relocs)?;
    let text_end = e.pos();
    let mut previous = None;
    let mut func = 0;
    for (class, pos) in sites {
        if !pos.is_multiple_of(4) || pos >= text_end || e.read(pos) != bl(0) {
            return Err(enc_err("invalid AArch64 raise stub call"));
        }
        if previous != Some(class) {
            while !e.pos().is_multiple_of(16) {
                e.w(BRK0);
            }
            func = layouts.len() as u32;
            let start = e.pos();
            e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
            e.mov_imm(A64_REGS.args[1], class);
            let symbol = raise_symbol()?;
            relocs.push(Relocation {
                offset: e.pos(), kind: RelocKind::AArch64AdrpPage21, addend: 0, symbol: symbol.clone(),
            });
            e.w(adrp(IP0, 0));
            relocs.push(Relocation {
                offset: e.pos(), kind: RelocKind::AArch64AddLo12, addend: 0, symbol,
            });
            e.w(addsub_imm(false, false, IP0, IP0, 0, false));
            e.w(br(IP0));
            layouts.push(FuncLayout { start, len: e.pos() - start, safepoint_pcs: Vec::new() });
            previous = Some(class);
        }
        fixups.push(FuncFixup { pos, func });
    }
    fixups.sort_unstable_by_key(|fixup| fixup.pos);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(safepoint: u32) -> [MachOp; 4] {
        [
            MachOp::MovRR { dst: A64_REGS.args[0], src: A64_REGS.ctx },
            MachOp::MovRI { dst: A64_REGS.args[1], imm: 2 },
            MachOp::MovRI { dst: A64_REGS.args[2], imm: 0x14b },
            MachOp::CallRt { sym: RtSym::Raise, safepoint },
        ]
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
        assert_eq!(pcs, [8, 16]);
        assert_eq!(layouts.len(), 1);
        assert_eq!(fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(), [(4, 0), (12, 0)]);
        assert_eq!(emitter.read(emitter.pos() - 4), br(IP0));
        assert_eq!(relocs.len(), 2);
        assert_eq!(relocs[0].symbol, raise_symbol().unwrap());
    }
}
