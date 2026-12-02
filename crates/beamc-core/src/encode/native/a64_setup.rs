//! Share argument setup for AArch64 runtime calls that have constant inputs.

use alloc::string::String;
use alloc::vec::Vec;

use crate::abi_names::native_thunk::NativeThunk;
use crate::mach::{MachOp, RtSym, A64_REGS};
use crate::CompileError;

use crate::encode::aarch64::{b, bl, mov_reg, A64Emitter, BRK0};
use crate::encode::{enc_err, FuncFixup, FuncLayout, RelocKind, Relocation};

// These markers are local to cached function fragments. Assembly replaces
// them with text-local fixups to stubs keyed by their constant argument.
const RAISE: &str = "$beamc.raise.setup.v1";
const YIELD: &str = "$beamc.yield.setup.v1";
const GC_ALLOC: &str = "$beamc.gc_alloc.setup.v1";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Setup {
    Raise(u64),
    Yield,
    GcAlloc(u64),
}

impl Setup {
    fn marker(self) -> (&'static str, i64) {
        match self {
            Self::Raise(class) => (RAISE, class as i64),
            Self::Yield => (YIELD, 0),
            Self::GcAlloc(words) => (GC_ALLOC, words as i64),
        }
    }

    fn emit(self, e: &mut A64Emitter, relocs: &mut Vec<Relocation>) -> Result<(), CompileError> {
        e.w(mov_reg(A64_REGS.args[0], A64_REGS.ctx));
        let thunk = match self {
            Self::Raise(class) => {
                e.mov_imm(A64_REGS.args[1], class);
                NativeThunk::Raise
            }
            Self::Yield => NativeThunk::Yield,
            Self::GcAlloc(words) => {
                e.mov_imm(A64_REGS.args[1], words);
                NativeThunk::GcAlloc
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

struct Site {
    setup: Setup,
    reason: Option<u64>,
    safepoint: u32,
    consumed: usize,
}

fn site(ops: &[MachOp]) -> Option<Site> {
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
                setup: Setup::Yield,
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
                setup: Setup::GcAlloc(*imm),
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
    Some(Site {
        setup: Setup::Raise(*class),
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
    let Some(site) = site(ops) else { return 0 };
    if let Some(reason) = site.reason {
        e.mov_imm(A64_REGS.args[2], reason);
    }
    let (marker, addend) = site.setup.marker();
    relocs.push(Relocation {
        offset: e.pos(),
        kind: RelocKind::AArch64Call26,
        addend,
        symbol: String::from(marker),
    });
    e.w(bl(0));
    if let Some(slot) = pcs.get_mut(site.safepoint as usize) {
        *slot = e.pos();
    }
    site.consumed
}

fn take_sites(relocs: &mut Vec<Relocation>) -> Result<Vec<(Setup, u32)>, CompileError> {
    let mut sites = Vec::new();
    let mut valid = true;
    relocs.retain_mut(|r| {
        let setup = match r.symbol.as_str() {
            RAISE => Setup::Raise(r.addend as u64),
            YIELD => Setup::Yield,
            GC_ALLOC => Setup::GcAlloc(r.addend as u64),
            _ => return true,
        };
        valid &= r.kind == RelocKind::AArch64Call26;
        valid &= !matches!(setup, Setup::Yield) || r.addend == 0;
        sites.push((setup, r.offset));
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
        if !pos.is_multiple_of(4) || pos >= text_end || e.read(pos) != bl(0) {
            return Err(enc_err("invalid AArch64 setup stub call"));
        }
        if previous != Some(setup) {
            while !e.pos().is_multiple_of(16) {
                e.w(BRK0);
            }
            func = layouts.len() as u32;
            let start = e.pos();
            setup.emit(e, relocs)?;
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
        assert_eq!(
            fixups.iter().map(|f| (f.pos, f.func)).collect::<Vec<_>>(),
            [(4, 0), (12, 0)]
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
}
