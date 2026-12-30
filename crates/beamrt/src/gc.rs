//! Precise per-process generational copying GC (Cheney), compiled-code stack maps,
//! stack walking and lazy `PclnEntry` stacktraces.
//!
//! * Strictly per process: a GC touches only the collecting process's young heap, old heap
//!   and fragments — no global stop-the-world, no locks besides the read-mostly code map.
//! * Roots: `ctx.x_regs[0..live_x]` (and `x_extra[0..live_x - 16]`), the Rust root stack, the process dictionary, the
//!   pending exception, and every compiled frame found by walking the process stack from
//!   `ctx.saved_pc`/`ctx.saved_sp` with `StackMap[pc]` (`TaggedTerm`, `RawHeapPtr`,
//!   `BinaryMatchBase` roots; `PhysReg` roots for the topmost frame live in
//!   `Process::cs_regs`).
//! * Minor GC: young objects below the high-water mark (survived one GC) and earlier
//!   spill survivors are promoted to the old heap; the rest is copied into a fresh young
//!   block. Major GC (fullsweep): everything is copied into a fresh young block and the old
//!   heap is dropped. Fragments (received messages, BIF overflow) are always evacuated.
//! * Refc binaries / resources: the MSO list is swept after copying; unreachable handles
//!   release their off-heap reference.
//!
//! Frame layout contract (compiled code): at a GC-capable call, `saved_sp` is the caller's
//! stack pointer after the call returns and `saved_pc` the return address. A frame of
//! `frame_size` bytes starts at `sp`; `StackSlot(off)` is the word at byte offset `sp + off`
//! (beamc `encode` contract). The caller's
//! return address is at `sp + frame_size` (x86-64; next `sp = sp + frame_size + 8`) or at
//! `sp + frame_size - 8` (AArch64, saved `x30` at the top of the frame; next
//! `sp = sp + frame_size`). The walk stops at the first pc without a stack map (process
//! entry trampoline or Rust code). Wasm walks a SiteDesc table indexed by the
//! saved site id, using frame headers and synthetic chunk links.

pub(crate) mod steps;

use crate::binary::BsMatchState;
use crate::heap::{self, Block, HeapFrag, TermAlloc};
use crate::ets::pterm;
use crate::pad::StripedCounter;
#[cfg(not(target_arch = "wasm32"))]
use crate::pcln::{CompactLines, PackedLines};
use crate::process::{
    next_heap_size, prev_heap_size, Process, YOUNG_ADAPT_MAX, YOUNG_GROW_GCS_PER_SLICE,
};
use crate::term::{header_arity, header_subtag, Eterm};
use beamc_core::abi::{self, GcRootKind};
#[cfg(not(target_arch = "wasm32"))]
use beamc_core::abi::{GcLocKind, PclnEntry, StackMapEntry, StackMapRoot};
#[cfg(not(target_arch = "wasm32"))]
use beamc_core::abi_names::tables::{
    PclnFunction, PclnParent, PclnTableEntry, StackMapTableRoot, PCLN_INLINE_LIMIT,
    SCALED_STACK_MAP_BINARY_BASE, SCALED_V2_BINARY_BASE, SCALED_V2_CSR_MASK_BASE,
    SCALED_V2_REG_BINARY_BASE, SCALED_V2_REG_TERM_BASE, STACK_MAP_SLOT_SCALE,
};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::AtomicU64;
use std::sync::atomic::Ordering;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::{Arc, RwLock};
#[cfg(target_arch = "wasm32")]
use beamc_wasm_abi::{ChunkLink, FrameHeader, SiteDesc, SITE_CHUNK_LINK, SITE_NONE, SITE_ROOT};

/// Global GC statistics (all processes). Striped per scheduler thread (Track 12B): a
/// minor GC is frequent (every few microseconds per scheduler in allocation-heavy loops)
/// and these used to be four shared atomics every scheduler wrote on every collection.
pub static GC_MINOR: StripedCounter = StripedCounter::new();
pub static GC_MAJOR: StripedCounter = StripedCounter::new();
pub static GC_WORDS_COPIED: StripedCounter = StripedCounter::new();
pub static GC_WORDS_RECLAIMED: StripedCounter = StripedCounter::new();

// ------------------------------------------------------------------------------------------
// Code map (stack maps + pc→line tables per compiled module)
// ------------------------------------------------------------------------------------------

#[cfg(not(target_arch = "wasm32"))]
pub struct CodeModule {
    pub name: Eterm,
    pub base: usize,
    pub len: usize,
    /// Sorted by `pc_offset` (= return address - base).
    pub stack_maps: Vec<StackMapEntry>,
    /// Sorted by `pc_offset`; `inline_parent` indexes this vector (-1 = none).
    pub pcln: Vec<PclnEntry>,
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) enum PclnTable {
    Flat(&'static [PclnTableEntry]),
    Packed(Box<PackedLines>),
    Compact {
        lines: CompactLines,
        functions: &'static [PclnFunction],
        parents: &'static [PclnParent],
    },
}

#[cfg(not(target_arch = "wasm32"))]
enum CodeTables {
    Owned {
        stack_maps: Vec<StackMapEntry>,
        pcln: Vec<PclnEntry>,
    },
    Static {
        stack_maps: crate::stackmap::StaticStackMaps,
        pcln: PclnTable,
    },
}

#[cfg(not(target_arch = "wasm32"))]
struct RegisteredCodeModule {
    base: usize,
    len: usize,
    tables: CodeTables,
}

#[cfg(not(target_arch = "wasm32"))]
enum FrameRoots<'a> {
    Owned(core::slice::Iter<'a, StackMapRoot>),
    Static(core::slice::Iter<'a, StackMapTableRoot>),
    Scaled(core::slice::Iter<'a, u8>),
    ScaledV2(core::slice::Iter<'a, u8>),
}

#[cfg(not(target_arch = "wasm32"))]
impl Iterator for FrameRoots<'_> {
    type Item = StackMapRoot;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Owned(roots) => roots.next().copied(),
            Self::Static(roots) => roots.next().map(|raw| StackMapRoot {
                loc_kind: match raw.loc_kind {
                    k if k == GcLocKind::PhysReg as u8 => GcLocKind::PhysReg,
                    k if k == GcLocKind::SavedCsrMask as u8 => GcLocKind::SavedCsrMask,
                    _ => GcLocKind::StackSlot,
                },
                root_kind: match raw.root_kind {
                    k if k == GcRootKind::RawHeapPtr as u8 => GcRootKind::RawHeapPtr,
                    k if k == GcRootKind::BinaryMatchBase as u8 => GcRootKind::BinaryMatchBase,
                    _ => GcRootKind::TaggedTerm,
                },
                reg_or_slot: raw.reg_or_slot,
            }),
            Self::Scaled(roots) => roots.next().map(|&raw| {
                let (kind, units) = if raw < SCALED_STACK_MAP_BINARY_BASE {
                    (GcRootKind::TaggedTerm, raw)
                } else {
                    (
                        GcRootKind::BinaryMatchBase,
                        raw - SCALED_STACK_MAP_BINARY_BASE,
                    )
                };
                StackMapRoot {
                    loc_kind: GcLocKind::StackSlot,
                    root_kind: kind,
                    reg_or_slot: i16::from(units) * STACK_MAP_SLOT_SCALE as i16,
                }
            }),
            Self::ScaledV2(roots) => roots.next().map(|&raw| {
                if raw >= SCALED_V2_CSR_MASK_BASE {
                    StackMapRoot {
                        loc_kind: GcLocKind::SavedCsrMask,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: i16::from(raw - SCALED_V2_CSR_MASK_BASE) + 1,
                    }
                } else if raw >= SCALED_V2_REG_BINARY_BASE {
                    StackMapRoot {
                        loc_kind: GcLocKind::PhysReg,
                        root_kind: GcRootKind::BinaryMatchBase,
                        reg_or_slot: i16::from(raw - SCALED_V2_REG_BINARY_BASE),
                    }
                } else if raw >= SCALED_V2_REG_TERM_BASE {
                    StackMapRoot {
                        loc_kind: GcLocKind::PhysReg,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: i16::from(raw - SCALED_V2_REG_TERM_BASE),
                    }
                } else if raw >= SCALED_V2_BINARY_BASE {
                    StackMapRoot {
                        loc_kind: GcLocKind::StackSlot,
                        root_kind: GcRootKind::BinaryMatchBase,
                        reg_or_slot: i16::from(raw - SCALED_V2_BINARY_BASE)
                            * STACK_MAP_SLOT_SCALE as i16,
                    }
                } else {
                    StackMapRoot {
                        loc_kind: GcLocKind::StackSlot,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: i16::from(raw) * STACK_MAP_SLOT_SCALE as i16,
                    }
                }
            }),
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
enum StackMapFrame<'a> {
    Owned(&'a StackMapEntry),
    Static(crate::stackmap::StaticStackMapFrame),
}

#[cfg(not(target_arch = "wasm32"))]
impl<'a> StackMapFrame<'a> {
    fn frame_size(&self) -> usize {
        match self {
            Self::Owned(entry) => entry.frame_size as usize,
            Self::Static(entry) => entry.frame_size as usize,
        }
    }

    fn roots(&self) -> FrameRoots<'a> {
        match self {
            Self::Owned(entry) => FrameRoots::Owned(entry.roots.iter()),
            Self::Static(entry) => match entry.roots {
                crate::stackmap::StaticRoots::Wide(roots) => FrameRoots::Static(roots.iter()),
                crate::stackmap::StaticRoots::Scaled(roots) => FrameRoots::Scaled(roots.iter()),
                crate::stackmap::StaticRoots::ScaledV2(roots) => {
                    FrameRoots::ScaledV2(roots.iter())
                }
            },
        }
    }
}

/// Decodes a static stack-map frame's roots via the production `StackMapFrame::roots()`
/// iterator for cross-crate roundtrip tests.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn decode_static_frame_roots(
    frame: crate::stackmap::StaticStackMapFrame,
) -> Vec<(u8, u8, i16)> {
    StackMapFrame::Static(frame)
        .roots()
        .map(|r| (r.loc_kind as u8, r.root_kind as u8, r.reg_or_slot))
        .collect()
}

#[cfg(not(target_arch = "wasm32"))]
impl CodeTables {
    fn stack_map_index(&self, off: u32) -> Option<usize> {
        match self {
            Self::Owned { stack_maps, .. } => {
                stack_maps.binary_search_by_key(&off, |e| e.pc_offset).ok()
            }
            Self::Static { stack_maps, .. } => stack_maps.index(off),
        }
    }

    #[inline]
    fn stack_map_at(&self, index: usize, pc_offset: u32) -> Option<StackMapFrame<'_>> {
        match self {
            Self::Owned { stack_maps, .. } => Some(StackMapFrame::Owned(stack_maps.get(index)?)),
            Self::Static { stack_maps, .. } => stack_maps.frame(index, pc_offset).map(StackMapFrame::Static),
        }
    }

    fn line_index(&self, off: u32) -> Option<usize> {
        match self {
            Self::Owned { pcln, .. } => pcln.partition_point(|e| e.pc_offset <= off),
            Self::Static {
                pcln: PclnTable::Flat(rows),
                ..
            } => rows.partition_point(|e| e.pc_offset <= off),
            Self::Static {
                pcln: PclnTable::Compact { lines, .. },
                ..
            } => lines.partition_at(off),
            Self::Static { pcln: PclnTable::Packed(lines), .. } => lines.partition_at(off)?,
        }
        .checked_sub(1)
    }

    fn line(&self, idx: usize) -> Option<(Frame, i32)> {
        let (module, function, arity, line, parent) = match self {
            Self::Owned { pcln, .. } => {
                let e = pcln.get(idx)?;
                (e.mod_atom, e.fun_atom, e.arity, e.line, e.inline_parent)
            }
            Self::Static {
                pcln: PclnTable::Flat(rows),
                ..
            } => {
                let e = rows.get(idx)?;
                (e.mod_atom, e.fun_atom, e.arity, e.line, e.inline_parent)
            }
            Self::Static {
                pcln:
                    PclnTable::Compact {
                        lines,
                        functions,
                        parents,
                    },
                ..
            } => {
                let line = lines.line(idx)?;
                let index = idx as u32;
                let function = functions.get(
                    functions
                        .partition_point(|f| f.first_row <= index)
                        .checked_sub(1)?,
                )?;
                let parent = parents
                    .binary_search_by_key(&index, |e| e.row)
                    .map_or(-1, |i| parents[i].parent);
                (
                    function.mod_atom,
                    function.fun_atom,
                    function.arity,
                    line,
                    parent,
                )
            }
            Self::Static { pcln: PclnTable::Packed(lines), .. } => return lines.line(idx),
        };
        Some((
            Frame {
                module,
                function,
                arity,
                line,
            },
            parent,
        ))
    }
}

#[cfg(all(test, not(target_arch = "wasm32")))]
mod code_table_tests {
    use super::*;

    #[test]
    fn zero_cache_slot_becomes_a_negative_entry_on_lookup() {
        let cache = [const { std::cell::Cell::new(EMPTY_STACK_MAP) }; STACK_MAP_CACHE_SIZE];
        let empty = cache[0].get();
        assert_eq!(
            (empty.generation, empty.pc, empty.module, empty.record),
            (0, 0, 0, 0)
        );
        // PC zero hashes to slot zero. A generation-one reader must miss even
        // though the stored PC matches, and publish a real negative entry.
        assert!(stack_map_for_with_cache(Some(&cache), 1, &[], 0).is_none());
        let negative = cache[0].get();
        assert_eq!((negative.generation, negative.module), (1, STACK_MAP_NONE));
    }

    #[test]
    fn stack_map_cache_tracks_replacement_and_negative_entries() {
        let storage = Box::leak(Box::new([0u8; 64]));
        let base = storage.as_ptr() as usize;
        let module = |frame_size, off| CodeModule {
            name: crate::atom!("stack_map_cache_test"),
            base,
            len: storage.len(),
            stack_maps: vec![StackMapEntry {
                pc_offset: off,
                frame_size,
                roots: Vec::new(),
            }],
            pcln: Vec::new(),
        };
        let frame = |off| {
            with_code(|generation, mods| {
                stack_map_for(generation, mods, base + off).map(|frame| frame.frame_size())
            })
        };
        register_code_module(module(16, 8));
        assert_eq!(frame(8), Some(16));
        assert_eq!(frame(8), Some(16));
        assert_eq!(frame(16), None);
        let replacement = module(32, 16);
        std::thread::spawn(move || register_code_module(replacement))
            .join()
            .expect("code published");
        assert_eq!(frame(8), None);
        assert_eq!(frame(16), Some(32));
    }

    #[test]
    fn scaled_v2_stack_roots_decode_slots_phys_regs_and_csr_masks() {
        let raw = [
            0,
            SCALED_V2_BINARY_BASE - 1,
            SCALED_V2_BINARY_BASE + 3,
            SCALED_V2_REG_TERM_BASE + 2,
            SCALED_V2_REG_BINARY_BASE + 6,
            SCALED_V2_CSR_MASK_BASE,
            SCALED_V2_CSR_MASK_BASE + 6,
            SCALED_V2_CSR_MASK_BASE + 126,
        ];
        let roots: Vec<_> = FrameRoots::ScaledV2(raw.iter())
            .map(|root| (root.loc_kind, root.root_kind, root.reg_or_slot))
            .collect();
        use GcLocKind::{PhysReg, SavedCsrMask, StackSlot};
        use GcRootKind::{BinaryMatchBase, TaggedTerm};
        assert_eq!(
            roots,
            [
                (StackSlot, TaggedTerm, 0),
                (StackSlot, TaggedTerm, 95 * 8),
                (StackSlot, BinaryMatchBase, 24),
                (PhysReg, TaggedTerm, 2),
                (PhysReg, BinaryMatchBase, 6),
                (SavedCsrMask, TaggedTerm, 1),
                (SavedCsrMask, TaggedTerm, 7),
                (SavedCsrMask, TaggedTerm, 127),
            ]
        );
    }

    #[test]
    fn scaled_stack_roots_preserve_order_and_binary_match_bases() {
        let raw = [SCALED_STACK_MAP_BINARY_BASE + 3, 0, 191, 255, 5];
        let roots: Vec<_> = FrameRoots::Scaled(raw.iter())
            .map(|root| (root.loc_kind, root.root_kind, root.reg_or_slot))
            .collect();
        use GcLocKind::StackSlot;
        use GcRootKind::{BinaryMatchBase, TaggedTerm};
        assert_eq!(
            roots,
            [
                (StackSlot, BinaryMatchBase, 24),
                (StackSlot, TaggedTerm, 0),
                (StackSlot, TaggedTerm, 1528),
                (StackSlot, BinaryMatchBase, 504),
                (StackSlot, TaggedTerm, 40),
            ]
        );
    }

    #[test]
    fn static_table_lookup_preserves_root_kinds_and_inline_parents() {
        use beamc_core::abi_names::tables::{PclnLine, StackMapTableEntry, PCLN_LINE_BITS};
        static MAPS: &[StackMapTableEntry] = &[
            StackMapTableEntry {
                pc_offset: 8,
                frame_size: 16,
                root_count: 1,
                first_root: 0,
                reserved: 0,
            },
            StackMapTableEntry {
                pc_offset: 24,
                frame_size: 32,
                root_count: 2,
                first_root: 1,
                reserved: 0,
            },
        ];
        static ROOTS: &[StackMapTableRoot] = &[
            StackMapTableRoot {
                loc_kind: GcLocKind::StackSlot as u8,
                root_kind: GcRootKind::TaggedTerm as u8,
                reg_or_slot: 8,
            },
            StackMapTableRoot {
                loc_kind: GcLocKind::PhysReg as u8,
                root_kind: GcRootKind::RawHeapPtr as u8,
                reg_or_slot: 3,
            },
            StackMapTableRoot {
                loc_kind: GcLocKind::StackSlot as u8,
                root_kind: GcRootKind::BinaryMatchBase as u8,
                reg_or_slot: -16,
            },
        ];
        static LINES: &[PclnTableEntry] = &[
            PclnTableEntry {
                pc_offset: 8,
                mod_atom: 10,
                fun_atom: 11,
                arity: 0,
                reserved: 0,
                line: 4,
                inline_parent: -1,
            },
            PclnTableEntry {
                pc_offset: 8,
                mod_atom: 12,
                fun_atom: 13,
                arity: 2,
                reserved: 0,
                line: 5,
                inline_parent: 0,
            },
        ];
        static COMPACT_LINES: &[PclnLine] = &[
            PclnLine {
                pc_offset: 8,
                line: 4,
            },
            PclnLine {
                pc_offset: 8,
                line: 5,
            },
        ];
        static FUNCTIONS: &[PclnFunction] = &[
            PclnFunction {
                first_row: 0,
                mod_atom: 10,
                fun_atom: 11,
                arity: 0,
                reserved: 0,
            },
            PclnFunction {
                first_row: 1,
                mod_atom: 12,
                fun_atom: 13,
                arity: 2,
                reserved: 0,
            },
        ];
        static PARENTS: &[PclnParent] = &[PclnParent { row: 1, parent: 0 }];
        for pcln in [
            PclnTable::Flat(LINES),
            PclnTable::Compact {
                lines: CompactLines::Legacy(COMPACT_LINES),
                functions: FUNCTIONS,
                parents: PARENTS,
            },
            PclnTable::Compact {
                lines: CompactLines::Paged {
                    starts: &[0, 2],
                    rows: &[(8 << PCLN_LINE_BITS) | 4, (8 << PCLN_LINE_BITS) | 5],
                },
                functions: FUNCTIONS,
                parents: PARENTS,
            },
        ] {
            let tables = CodeTables::Static {
                stack_maps: crate::stackmap::StaticStackMaps::Flat { rows: MAPS, roots: ROOTS },
                pcln,
            };
            assert!(tables.stack_map_index(23).is_none());
            let index = tables.stack_map_index(24).expect("safepoint present");
            let frame = tables.stack_map_at(index, 24).expect("valid stack map");
            assert_eq!(frame.frame_size(), 32);
            assert_eq!(
                frame.roots().collect::<Vec<_>>(),
                [
                    StackMapRoot {
                        loc_kind: GcLocKind::PhysReg,
                        root_kind: GcRootKind::RawHeapPtr,
                        reg_or_slot: 3,
                    },
                    StackMapRoot {
                        loc_kind: GcLocKind::StackSlot,
                        root_kind: GcRootKind::BinaryMatchBase,
                        reg_or_slot: -16,
                    },
                ]
            );
            let mods = [Arc::new(RegisteredCodeModule {
                base: 128,
                len: 64,
                tables,
            })];
            let expected = [
                Frame {
                    module: 12,
                    function: 13,
                    arity: 2,
                    line: 5,
                },
                Frame {
                    module: 10,
                    function: 11,
                    arity: 0,
                    line: 4,
                },
            ];
            assert_eq!(symbolize_in(&mods, &[136]), expected);
            assert_eq!(symbolize_in(&mods, &[137]), expected);
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
static CODE: RwLock<Option<CodeMap>> = RwLock::new(None);
/// Bumped by every registration; readers keep a per-thread snapshot of the code map and
/// only take the lock when it changed (Track 9C: stack walks for GC and exceptions run on
/// every scheduler, and the `RwLock` reader count was one cache line they all bounced).
#[cfg(not(target_arch = "wasm32"))]
pub(crate) static CODE_GEN: crate::pad::CachePadded<AtomicU64> = crate::pad::CachePadded::new(AtomicU64::new(1));

#[cfg(not(target_arch = "wasm32"))]
type CodeMap = Arc<Vec<Arc<RegisteredCodeModule>>>;

#[cfg(not(target_arch = "wasm32"))]
thread_local! {
    static CODE_SNAPSHOT: std::cell::RefCell<(u64, Option<CodeMap>)> =
        const { std::cell::RefCell::new((0, None)) };
}

/// Runs `f` on the current code map (sorted by base address), from this thread's snapshot
/// (no lock and no shared refcount touched unless a module was registered since).
#[cfg(not(target_arch = "wasm32"))]
fn with_code<R>(f: impl FnOnce(u64, &[Arc<RegisteredCodeModule>]) -> R) -> R {
    let gen = CODE_GEN.load(Ordering::Acquire);
    let fresh = || {
        let modules = CODE.read().unwrap_or_else(|e| e.into_inner());
        (CODE_GEN.load(Ordering::Relaxed), modules.clone())
    };
    let mut f = Some(f);
    let r = CODE_SNAPSHOT.try_with(|c| {
        if c.borrow().0 != gen {
            if let Ok(mut c) = c.try_borrow_mut() {
                *c = fresh();
            }
        }
        let c = c.borrow();
        if c.0 != gen {
            return None;
        }
        let f = f.take().expect("unused");
        Some(f(c.0, c.1.as_deref().map(Vec::as_slice).unwrap_or(&[])))
    });
    match r {
        Ok(Some(r)) => r,
        _ => {
            let (version, modules) = fresh();
            let f = f.take().expect("unused");
            f(
                version,
                modules.as_deref().map(Vec::as_slice).unwrap_or(&[]),
            )
        }
    }
}

/// Registers a compiled module's code range and tables.
#[cfg(not(target_arch = "wasm32"))]
pub fn register_code_module(mut m: CodeModule) {
    m.stack_maps.sort_by_key(|e| e.pc_offset);
    // Keep pcln indices stable because inline_parent refers to them.
    debug_assert!(m.pcln.windows(2).all(|w| w[0].pc_offset <= w[1].pc_offset));
    register_module(RegisteredCodeModule {
        base: m.base,
        len: m.len,
        tables: CodeTables::Owned {
            stack_maps: m.stack_maps,
            pcln: m.pcln,
        },
    });
}

/// Registers executable tables already ordered by the encoder.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn register_static_code_module(
    base: usize,
    len: usize,
    stack_maps: crate::stackmap::StaticStackMaps,
    pcln: PclnTable,
) {
    register_module(RegisteredCodeModule {
        base,
        len,
        tables: CodeTables::Static { stack_maps, pcln },
    });
}

#[cfg(not(target_arch = "wasm32"))]
fn register_module(m: RegisteredCodeModule) {
    let mut c = CODE.write().unwrap_or_else(|e| e.into_inner());
    let mut v = c.as_deref().cloned().unwrap_or_default();
    v.push(Arc::new(m));
    v.sort_by_key(|m| m.base);
    *c = Some(Arc::new(v));
    CODE_GEN.fetch_add(1, Ordering::Release);
}

#[cfg(not(target_arch = "wasm32"))]
fn module_index(mods: &[Arc<RegisteredCodeModule>], pc: usize) -> Option<usize> {
    let index = mods.partition_point(|m| m.base <= pc).checked_sub(1)?;
    let m = &mods[index];
    (pc - m.base < m.len).then_some(index)
}

#[cfg(not(target_arch = "wasm32"))]
fn module_for(mods: &[Arc<RegisteredCodeModule>], pc: usize) -> Option<&RegisteredCodeModule> {
    Some(&mods[module_index(mods, pc)?])
}

#[derive(Clone, Copy)]
#[cfg(not(target_arch = "wasm32"))]
struct CachedStackMap {
    generation: u64,
    pc: usize,
    /// `u32::MAX` encodes a cached negative lookup (no stack map at `pc`).
    module: u32,
    record: u32,
}

#[cfg(not(target_arch = "wasm32"))]
const STACK_MAP_CACHE_SIZE: usize = 1024;
#[cfg(not(target_arch = "wasm32"))]
const STACK_MAP_NONE: u32 = u32::MAX;
// CODE_GEN starts at one, so an all-zero slot cannot be a hit. This keeps the
// cache in zero-fill TLS until a lookup publishes an entry for a generation.
#[cfg(not(target_arch = "wasm32"))]
const EMPTY_STACK_MAP: CachedStackMap = CachedStackMap {
    generation: 0,
    pc: 0,
    module: 0,
    record: 0,
};

#[cfg(not(target_arch = "wasm32"))]
thread_local! {
    static STACK_MAP_CACHE: [std::cell::Cell<CachedStackMap>; STACK_MAP_CACHE_SIZE] =
        const { [const { std::cell::Cell::new(EMPTY_STACK_MAP) }; STACK_MAP_CACHE_SIZE] };
}

#[cfg(not(target_arch = "wasm32"))]
fn find_stack_map(mods: &[Arc<RegisteredCodeModule>], pc: usize) -> Option<(usize, usize)> {
    let module = module_index(mods, pc)?;
    let record = mods[module]
        .tables
        .stack_map_index((pc - mods[module].base) as u32)?;
    Some((module, record))
}

#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn stack_map_for_with_cache<'a>(
    cache: Option<&[std::cell::Cell<CachedStackMap>; STACK_MAP_CACHE_SIZE]>,
    generation: u64,
    mods: &'a [Arc<RegisteredCodeModule>],
    pc: usize,
) -> Option<StackMapFrame<'a>> {
    let (module, record) = match cache {
        Some(cache) => {
            let slot = &cache[((pc >> 3) ^ (pc >> 15)) & (STACK_MAP_CACHE_SIZE - 1)];
            let entry = slot.get();
            if entry.generation == generation && entry.pc == pc {
                if entry.module == STACK_MAP_NONE {
                    return None;
                }
                (entry.module as usize, entry.record as usize)
            } else {
                let indices = find_stack_map(mods, pc);
                match indices {
                    Some((m, r)) if m < STACK_MAP_NONE as usize && r < STACK_MAP_NONE as usize => {
                        slot.set(CachedStackMap {
                            generation,
                            pc,
                            module: m as u32,
                            record: r as u32,
                        });
                        (m, r)
                    }
                    Some(pair) => pair,
                    None => {
                        slot.set(CachedStackMap {
                            generation,
                            pc,
                            module: STACK_MAP_NONE,
                            record: 0,
                        });
                        return None;
                    }
                }
            }
        }
        None => find_stack_map(mods, pc)?,
    };
    let module = mods.get(module)?;
    module.tables.stack_map_at(record, (pc - module.base) as u32)
}

#[cfg(not(target_arch = "wasm32"))]
fn stack_map_for(
    generation: u64,
    mods: &[Arc<RegisteredCodeModule>],
    pc: usize,
) -> Option<StackMapFrame<'_>> {
    STACK_MAP_CACHE
        .try_with(|cache| stack_map_for_with_cache(Some(cache), generation, mods, pc))
        .unwrap_or_else(|_| stack_map_for_with_cache(None, generation, mods, pc))
}

/// Validates that a frame at `sp` with size `frame_size` lies completely within
/// `[lo, hi)`, is 8-byte aligned, and contains a valid return-PC slot.
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn frame_in_bounds(sp: usize, frame_size: usize, lo: usize, hi: usize) -> bool {
    if sp < lo || sp >= hi || !sp.is_multiple_of(8) || !frame_size.is_multiple_of(8) {
        return false;
    }
    #[cfg(target_arch = "x86_64")]
    {
        sp.checked_add(frame_size)
            .and_then(|ret_slot| ret_slot.checked_add(8))
            .is_some_and(|end| end <= hi)
    }
    #[cfg(target_arch = "aarch64")]
    {
        frame_size >= 8 && sp.checked_add(frame_size).is_some_and(|end| end <= hi)
    }
}

#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn next_frame(sp: usize, frame_size: usize) -> (usize, usize) {
    #[cfg(target_arch = "x86_64")]
    {
        let ret = unsafe { *((sp + frame_size) as *const usize) };
        (ret, sp + frame_size + 8)
    }
    #[cfg(target_arch = "aarch64")]
    {
        let ret = unsafe { *((sp + frame_size - 8) as *const usize) };
        (ret, sp + frame_size)
    }
}

/// Visits every compiled frame of `p` from its walk anchor: `f(entry, sp, is_top)`.
#[cfg(not(target_arch = "wasm32"))]
fn walk_frame_views(p: &Process, mut f: impl FnMut(StackMapFrame<'_>, usize, bool)) {
    walk_frame_views_while(p, |frame, sp, top| {
        f(frame, sp, top);
        true
    });
}

/// [`walk_frame_views`] that stops as soon as `f` returns `false`.
#[cfg(not(target_arch = "wasm32"))]
fn walk_frame_views_while(p: &Process, mut f: impl FnMut(StackMapFrame<'_>, usize, bool) -> bool) {
    let mut top = true;
    walk_frame_views_from(p, (p.ctx.saved_pc(), p.ctx.saved_sp()), |frame, _, sp| {
        f(frame, sp, core::mem::replace(&mut top, false))
    });
}

/// Visits the compiled frames from the one at `(pc, sp)` on, as `f(frame, pc, sp)`, until it
/// returns `false`.
#[inline(always)]
#[cfg(not(target_arch = "wasm32"))]
fn walk_frame_views_from(
    p: &Process,
    (mut pc, mut sp): (usize, usize),
    mut f: impl FnMut(StackMapFrame<'_>, usize, usize) -> bool,
) {
    if pc == 0 {
        return;
    }
    with_code(|generation, mods| {
        if mods.is_empty() {
            return;
        }
        let mut walk = |cache: Option<&[std::cell::Cell<CachedStackMap>; STACK_MAP_CACHE_SIZE]>| {
            let (lo, hi) = (p.stack_lo(), p.stack_hi());
            while let Some(e) = stack_map_for_with_cache(cache, generation, mods, pc) {
                let frame_size = e.frame_size();
                if !frame_in_bounds(sp, frame_size, lo, hi) {
                    break;
                }
                if !f(e, pc, sp) {
                    break;
                }
                (pc, sp) = next_frame(sp, frame_size);
            }
        };
        if STACK_MAP_CACHE.try_with(|cache| walk(Some(cache))).is_err() {
            walk(None);
        }
    })
}

/// Visits every compiled frame, materializing its roots for the caller.
#[cfg(not(target_arch = "wasm32"))]
pub fn walk_frames(p: &Process, mut f: impl FnMut(&StackMapEntry, usize, bool)) {
    walk_frame_views(p, |frame, sp, top| match frame {
        StackMapFrame::Owned(entry) => f(entry, sp, top),
        StackMapFrame::Static(ref entry) => f(
            &StackMapEntry {
                pc_offset: entry.pc_offset,
                frame_size: entry.frame_size,
                roots: frame.roots().collect(),
            },
            sp,
            top,
        ),
    });
}

/// Visits Wasm sites from the saved anchor, following links in decreasing
/// chunk order. Each frame or link stays within its owning allocation.
#[cfg(target_arch = "wasm32")]
fn walk_site_frames(p: &Process, mut visit: impl FnMut(u32, &SiteDesc, usize) -> bool) {
    walk_site_frames_from(p, &SiteAt::anchor(p), |site, desc, at| visit(site, desc, at.sp));
}

/// A place in the walk of [`walk_site_frames`].
#[cfg(target_arch = "wasm32")]
#[derive(Clone, Copy)]
struct SiteAt {
    site: u32,
    sp: usize,
    /// Chunks behind, from the current one down.
    chunks: usize,
    top: bool,
}

#[cfg(target_arch = "wasm32")]
impl SiteAt {
    fn anchor(p: &Process) -> Self {
        let site = beamc_wasm_abi::site_id(p.ctx.saved_pc() as u32);
        SiteAt { site, sp: p.ctx.saved_sp(), chunks: 0, top: true }
    }
}

/// [`walk_site_frames`] from the frame `at` on.
#[cfg(target_arch = "wasm32")]
fn walk_site_frames_from(p: &Process, at: &SiteAt, mut visit: impl FnMut(u32, &SiteDesc, SiteAt) -> bool) {
    let Some(stack) = p.stack.as_ref() else { return };
    let SiteAt { mut site, mut sp, chunks: mut behind, mut top } = *at;
    let mut chunks = stack.chunk_bounds().rev().skip(behind);
    let Some(mut chunk) = chunks.next() else { return };
    loop {
        if sp < chunk.start
            || sp > chunk.end - core::mem::size_of::<FrameHeader>()
            || !sp.is_multiple_of(core::mem::align_of::<u64>())
        {
            break;
        }
        let link_sp = chunk.end - core::mem::size_of::<ChunkLink>();
        match site {
            SITE_NONE | SITE_ROOT => break,
            SITE_CHUNK_LINK => {
                if sp != link_sp {
                    break;
                }
                let Some(previous) = chunks.next() else { break };
                behind += 1;
                sp = unsafe { (*(sp as *const ChunkLink)).prev_sp as usize };
                chunk = previous;
            }
            _ => {
                let Some(desc) = crate::program::site_desc(site as usize) else { break };
                let bytes = desc.frame_bytes as usize;
                let Some(next_sp) = sp.checked_add(bytes) else { break };
                // A frame-less saved site may sit on the caller's header. It
                // can occur only at the walk anchor, so it cannot cause a cycle.
                let here = SiteAt { site, sp, chunks: behind, top };
                if next_sp > link_sp || (bytes == 0 && !top) || !visit(site, desc, here) {
                    break;
                }
                sp = next_sp;
            }
        }
        site = if chunk.contains(&sp)
            && sp <= chunk.end - core::mem::size_of::<FrameHeader>()
            && sp.is_multiple_of(core::mem::align_of::<u64>())
        {
            unsafe { (*(sp as *const FrameHeader)).site }
        } else {
            break;
        };
        top = false;
    }
}

// ------------------------------------------------------------------------------------------
// Collector
// ------------------------------------------------------------------------------------------

struct ToSpace {
    block: Block,
    top: *mut u64,
    end: *mut u64,
    spill: HeapFrag,
    mso: crate::heap::FragMso,
}

impl ToSpace {
    #[inline(always)]
    fn alloc(&mut self, words: usize) -> *mut u64 {
        let free = (self.end as usize - self.top as usize) >> 3;
        if words <= free {
            let p = self.top;
            self.top = unsafe { self.top.add(words) };
            p
        } else {
            self.alloc_spill(words)
        }
    }

    #[cold]
    #[inline(never)]
    fn alloc_spill(&mut self, words: usize) -> *mut u64 {
        self.spill.alloc_words(words)
    }
}

impl TermAlloc for ToSpace {
    fn alloc_words(&mut self, words: usize) -> *mut u64 {
        self.alloc(words)
    }

    fn track_offheap(&mut self, object: *mut u64) {
        // The collector transfers these entries to the process MSO before
        // installing either to-space block.
        self.mso.push(object);
    }
}

/// How much a collection does before it stops: all of it, or a turn's worth.
trait Budget {
    /// Whether it stops at all. Where not, what is about stopping is left out of the code.
    const STEPS: bool;
    /// Notes work that is as much as copying `words`, and that the collection has copied
    /// `copied` until now; whether to go on.
    fn spend(&mut self, copied: usize, words: usize) -> bool;
    /// [`Self::spend`] for one more slot looked at.
    #[inline(always)]
    fn go_on(&mut self, copied: usize) -> bool {
        self.spend(copied, 1)
    }
    /// How far to look into the words from `from` to `to`.
    fn reach(&self, from: *mut u64, to: *mut u64) -> *mut u64;
}

/// A small heap is collected at once.
struct Whole;

impl Budget for Whole {
    const STEPS: bool = false;
    #[inline(always)]
    fn spend(&mut self, _: usize, _: usize) -> bool {
        true
    }
    #[inline(always)]
    fn reach(&self, _: *mut u64, to: *mut u64) -> *mut u64 {
        to
    }
}

/// Visits `items` from the one numbered `at` on; whether all have been.
#[inline(always)]
fn visit_from<B: Budget, T>(
    c: &mut Collector,
    items: &mut [T],
    at: &mut usize,
    budget: &mut B,
    mut visit: impl FnMut(&mut Collector, &mut T),
) -> bool {
    if !B::STEPS {
        for item in items {
            visit(c, item);
        }
        return true;
    }
    while let Some(item) = items.get_mut(*at) {
        visit(c, item);
        *at += 1;
        if !budget.go_on(c.copied) {
            return false;
        }
    }
    *at = 0;
    true
}

/// How far [`Collector::scan`] has come.
struct ScanAt {
    young: *mut u64,
    old: *mut u64,
    spilled: heap::FragCursor,
    /// Words of the spill that the cursor is past but the scan is not.
    spill: (*mut u64, *mut u64),
}

/// Words of an object from which on it is copied in parts, where a collection stops at all.
const WIDE: usize = 4096;

struct Collector {
    /// Sorted from-space ranges `[start, end)`; `bool` = promote objects from this range
    /// (already masked to `false` during major GC).
    from: Vec<(usize, usize, bool)>,
    from_start: usize,
    from_bytes: usize,
    /// 2-slot MRU cache of the most recently matched `from` ranges (initialized to the two
    /// largest ranges in `from`). Consecutive pointers evacuated from message fragments or the
    /// old heap almost always stay within two active ranges, avoiding `lookup_from_many`.
    last_from_start: usize,
    last_from_bytes: usize,
    last_from_promote: bool,
    last_from2_start: usize,
    last_from2_bytes: usize,
    last_from2_promote: bool,
    /// Upper address bound for promoting young-heap objects (`high_water` in minor GC, `0` in
    /// major GC so `addr < promote_limit` is always false without branching on `minor`).
    promote_limit: usize,
    young_start: usize,
    young_bytes: usize,
    to_start: usize,
    to: ToSpace,
    old_top: *mut u64,
    old_end: *mut u64,
    old_start: usize,
    old_has_young: bool,
    copied: usize,
    retired: Option<Box<pterm::Sweep>>,
    /// Whether [`WIDE`] objects are left for later: parts still to be copied (from, to, words),
    /// before the scan comes to them.
    steps: bool,
    wide: Vec<(*const u64, *mut u64, usize)>,
}

impl Collector {
    #[inline(always)]
    fn lookup(&self, addr: usize) -> Option<bool> {
        if addr.wrapping_sub(self.young_start) < self.young_bytes {
            return Some(addr < self.promote_limit);
        }
        if addr.wrapping_sub(self.last_from_start) < self.last_from_bytes {
            return Some(self.last_from_promote);
        }
        if addr.wrapping_sub(self.last_from2_start) < self.last_from2_bytes {
            return Some(self.last_from2_promote);
        }
        if addr.wrapping_sub(self.from_start) >= self.from_bytes || self.from.len() <= 2 {
            return None;
        }
        if addr.wrapping_sub(self.old_start) < (self.old_top as usize).wrapping_sub(self.old_start) {
            return None;
        }
        if addr.wrapping_sub(self.to_start) < (self.to.top as usize).wrapping_sub(self.to_start) {
            return None;
        }
        self.lookup_from_many_ro(addr).map(|r| r.2)
    }

    #[inline(always)]
    fn lookup_mut(&mut self, addr: usize) -> Option<bool> {
        if addr.wrapping_sub(self.young_start) < self.young_bytes {
            return Some(addr < self.promote_limit);
        }
        if addr.wrapping_sub(self.last_from_start) < self.last_from_bytes {
            return Some(self.last_from_promote);
        }
        if addr.wrapping_sub(self.last_from2_start) < self.last_from2_bytes {
            return Some(self.last_from2_promote);
        }
        if addr.wrapping_sub(self.from_start) >= self.from_bytes || self.from.len() <= 2 {
            return None;
        }
        // Reject pointers into the surviving old generation (empty in major GC where
        // `old_start == old_top == 0`) or freshly evacuated to-space before searching
        // scattered message-fragment ranges.
        if addr.wrapping_sub(self.old_start) < (self.old_top as usize).wrapping_sub(self.old_start) {
            return None;
        }
        if addr.wrapping_sub(self.to_start) < (self.to.top as usize).wrapping_sub(self.to_start) {
            return None;
        }
        self.lookup_from_many(addr)
    }

    #[inline]
    fn lookup_from_many_ro(&self, addr: usize) -> Option<(usize, usize, bool)> {
        let from = self.from.as_slice();
        if from.len() <= 8 {
            for &r in from {
                if addr < r.1 {
                    return (addr >= r.0).then_some(r);
                }
            }
            return None;
        }
        let i = from.partition_point(|r| r.0 <= addr);
        if i == 0 {
            return None;
        }
        let r = from[i - 1];
        (addr < r.1).then_some(r)
    }

    #[inline(never)]
    fn lookup_from_many(&mut self, addr: usize) -> Option<bool> {
        let r = self.lookup_from_many_ro(addr)?;
        self.last_from2_start = self.last_from_start;
        self.last_from2_bytes = self.last_from_bytes;
        self.last_from2_promote = self.last_from_promote;
        self.last_from_start = r.0;
        self.last_from_bytes = r.1 - r.0;
        self.last_from_promote = r.2;
        Some(r.2)
    }

    #[inline(always)]
    fn dest_alloc(&mut self, promote: bool, words: usize) -> *mut u64 {
        debug_assert!(words > 0);
        self.copied += words;
        // Promote only into room the old block really has (checked in release builds too):
        // when `old_top` is null, `old_end` is also null so `free == 0 < words`, falling through
        // to young to-space without a separate null check.
        if promote {
            let free = (self.old_end as usize - self.old_top as usize) >> 3;
            if words <= free {
                let p = self.old_top;
                self.old_top = unsafe { self.old_top.add(words) };
                return p;
            }
        }
        self.to.alloc(words)
    }

    /// Evacuates the term stored in `slot`. The immediate check stays inline so callers skip
    /// immediates without a call while keeping `collect_inner` and `Collector::scan` compact.
    #[inline(always)]
    fn evacuate(&mut self, slot: &mut u64) {
        if !Eterm(*slot).is_immed() {
            self.evacuate_non_immed(slot);
        }
    }

    /// Evacuates a non-immediate term stored in `slot`. Kept out-of-line as a single L1i-hot
    /// body so `heap::scan_range_with` closures always inline the immediate fast-path check
    /// without bloating `Collector::scan` or `collect_inner`.
    #[inline(never)]
    fn evacuate_non_immed(&mut self, slot: &mut u64) {
        self.evacuate_non_immed_impl::<false>(slot);
    }

    #[inline(never)]
    fn evacuate_non_immed_to_old(&mut self, slot: &mut u64) {
        self.evacuate_non_immed_impl::<true>(slot);
    }

    #[inline(always)]
    fn evacuate_non_immed_impl<const FORCE_PROMOTE: bool>(&mut self, slot: &mut u64) {
        let raw = *slot;
        let tag = raw & abi::TAG_PRIMARY_MASK;
        if tag != abi::TAG_PRIMARY_LIST && tag != abi::TAG_PRIMARY_BOXED {
            return;
        }
        let src = (raw - tag) as *mut u64;
        let Some(promote) = self.lookup_mut(src as usize) else {
            if self.retired.is_some() {
                self.evacuate_retired(slot, Eterm(raw));
            }
            return;
        };
        let promote = FORCE_PROMOTE || promote;
        if tag == abi::TAG_PRIMARY_LIST {
            unsafe {
                let car = *src;
                if car == abi::TERM_THE_NON_VALUE {
                    *slot = *src.add(1);
                    return;
                }
                let dst = self.dest_alloc(promote, 2);
                *dst = car;
                *dst.add(1) = *src.add(1);
                let nt = Eterm::make_cons(dst).0;
                *src = abi::TERM_THE_NON_VALUE;
                *src.add(1) = nt;
                *slot = nt;
            }
        } else {
            unsafe {
                let h = *src;
                if h & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_BOXED {
                    *slot = h; // forwarding pointer
                    return;
                }
                let n = 1 + header_arity(h);
                let dst = self.dest_alloc(promote, n);
                heap::copy_boxed_words_or(src, dst, h, n, || self.copy_large(src, dst, n));
                let nt = Eterm::make_boxed(dst).0;
                *src = nt;
                *slot = nt;
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn evacuate_retired(&mut self, slot: &mut u64, term: Eterm) {
        let Some(moved) = self.retired.as_mut().and_then(|sweep| sweep.moved(term.ptr_addr())) else { return };
        if *moved == 0 {
            // The regular scan fixes children in to-space. The slab itself stays as it is.
            let words = if term.is_cons() { 2 } else { 1 + header_arity(term.header()) };
            self.copied += words;
            *moved = if self.steps && words > WIDE {
                let (src, dst) = (term.boxed_ptr(), self.to.alloc(words));
                // SAFETY: as in `copy_large`. An object with an off-heap reference is not wide.
                unsafe { *dst = *src };
                self.wide.push((unsafe { src.add(1) }, unsafe { dst.add(1) }, words - 1));
                Eterm::make_boxed(dst).0
            } else {
                heap::copy_shallow(term, &mut self.to).0
            };
        }
        *slot = *moved;
    }

    /// Copies all but the header of an object of more than 8 words, or notes it for later.
    ///
    /// # Safety
    /// As [`heap::copy_boxed_words`].
    #[cold]
    #[inline(never)]
    unsafe fn copy_large(&mut self, src: *mut u64, dst: *mut u64, words: usize) {
        unsafe {
            let (src, dst) = (src.add(1), dst.add(1));
            if self.steps && words > WIDE {
                self.wide.push((src, dst, words - 1));
            } else {
                core::ptr::copy_nonoverlapping(src, dst, words - 1);
            }
        }
    }

    #[inline]
    fn stable_root(&self, term: Eterm) -> bool {
        if term.is_immed() {
            return true;
        }
        self.stable_root_non_immed(term)
    }

    #[inline]
    fn stable_root_non_immed(&self, term: Eterm) -> bool {
        let addr = term.ptr_addr();
        addr.wrapping_sub(self.old_start) < self.old_top as usize - self.old_start
            || heap::is_literal(addr)
    }

    #[inline(always)]
    fn evacuate_child(&mut self, slot: &mut u64) {
        if !Eterm(*slot).is_immed() {
            self.evacuate_non_immed(slot);
        }
    }

    /// Where [`Self::scan`] is to start: to be taken before anything is moved.
    fn scan_start(&self) -> ScanAt {
        let null = core::ptr::null_mut();
        ScanAt { young: self.to.block.start(), old: self.old_top, spilled: heap::FragCursor::START, spill: (null, null) }
    }

    /// Scans all newly copied objects until fixpoint; whether it got there. What it finds is
    /// complete, so nothing [`WIDE`] may be left to copy when it starts, nor is any gone on to.
    #[inline(always)]
    fn scan<B: Budget>(&mut self, at: &mut ScanAt, budget: &mut B) -> bool {
        let (mut ys, mut os) = (at.young, at.old);
        let mut more = true;
        loop {
            let mut progress = false;
            // Scan newly promoted old-gen objects first and promote their unforwarded
            // children directly into `old`, preserving the old->old generational invariant
            // and avoiding unnecessary `old_has_young` fullsweep retries.
            // Legitimate `promoted -> promote=false` edges arise when objects in `survivors`
            // or below `high_water` reference attached message fragments (`frags`, `promote=false`)
            // or younger objects. `FORCE_PROMOTE` pulls that reachable unforwarded closure into
            // `old`; if it exceeds `promote_bound` and fills `old`, `dest_alloc`'s release-mode
            // capacity check falls back to `to`-space and `stable_root_non_immed` sets
            // `old_has_young = true` to trigger a safe fullsweep retry.
            while more && os < self.old_top {
                let upto = budget.reach(os, self.old_top);
                let from = os;
                os = unsafe {
                    heap::scan_range_while(os, upto, |w| {
                        if !Eterm(*w).is_immed() {
                            self.evacuate_non_immed_to_old(w);
                            // A child already forwarded to young to-space (or spilled out
                            // of a full old block) still triggers the safe fullsweep retry.
                            if !self.old_has_young && !self.stable_root_non_immed(Eterm(*w)) {
                                self.old_has_young = true;
                            }
                        }
                        budget.go_on(self.copied)
                    })
                };
                progress = true;
                more = self.goes_on(budget, from, os);
            }
            while more && ys < self.to.top {
                let upto = budget.reach(ys, self.to.top);
                let from = ys;
                ys = unsafe {
                    heap::scan_range_while(ys, upto, |w| {
                        self.evacuate_child(w);
                        budget.go_on(self.copied)
                    })
                };
                progress = true;
                more = self.goes_on(budget, from, ys);
            }
            while more {
                if !B::STEPS || at.spill.0 >= at.spill.1 {
                    // SAFETY: `spilled` has only been used with `to.spill`, which only allocates
                    // while the collector runs.
                    let Some(words) = (unsafe { self.to.spill.take_new(&mut at.spilled) }) else { break };
                    at.spill = words;
                }
                let upto = budget.reach(at.spill.0, at.spill.1);
                let from = at.spill.0;
                at.spill.0 = unsafe {
                    heap::scan_range_while(at.spill.0, upto, |w| {
                        self.evacuate(w);
                        budget.go_on(self.copied)
                    })
                };
                progress = true;
                more = self.goes_on(budget, from, at.spill.0);
            }
            if !progress || !more {
                break;
            }
        }
        if B::STEPS {
            (at.young, at.old) = (ys, os);
        }
        more
    }

    /// Between two ranges of a scan: whether to go on with the next.
    #[inline(always)]
    fn goes_on<B: Budget>(&self, budget: &mut B, from: *mut u64, to: *mut u64) -> bool {
        // Objects without children are passed over fast, but not for nothing.
        !B::STEPS || budget.spend(self.copied, 1 + (to as usize - from as usize) / 32) && self.wide.is_empty()
    }

    fn is_from(&self, addr: usize) -> bool {
        self.lookup(addr).is_some()
    }

    #[inline]
    fn is_old(&self, addr: usize) -> bool {
        addr.wrapping_sub(self.old_start) < (self.old_top as usize - self.old_start)
    }
}

/// Releases the off-heap objects of `mso` that nothing moved, and notes where the others are now.
/// Whatever it stops at, `mso` and `old_mso` are what the process owns.
fn sweep_young_mso<B: Budget>(p: &mut Process, c: &Collector, at: &mut usize, live: &mut usize, budget: &mut B) -> bool {
    let heap = &mut p.heap;
    while let Some(slot) = heap.mso.get_mut(*at) {
        let mut obj = *slot;
        let header = unsafe { *obj };
        if c.is_from(obj as usize) {
            if header & abi::TAG_PRIMARY_MASK != abi::TAG_PRIMARY_BOXED {
                heap.mso.swap_remove(*at);
                unsafe { heap::release_offheap_obj(obj) };
                if !budget.spend(c.copied, steps::OFFHEAP) {
                    return false;
                }
                continue;
            }
            obj = Eterm(header).boxed_ptr();
            *slot = obj;
        }
        let words = unsafe { heap::offheap_binary_words(obj) };
        if c.is_old(obj as usize) {
            heap.mso.swap_remove(*at);
            heap.old_mso.push(obj);
            heap.old_bin_vheap_words = heap.old_bin_vheap_words.saturating_add(words);
        } else {
            *live = live.saturating_add(words);
            *at += 1;
        }
        if !budget.spend(c.copied, steps::OFFHEAP) {
            return false;
        }
    }
    true
}

/// [`sweep_young_mso`] for those of the old generation, which a major leaves in the young one.
#[cold]
#[inline(never)]
fn sweep_old_mso<B: Budget>(p: &mut Process, c: &Collector, live: &mut usize, budget: &mut B) -> bool {
    while let Some(mut obj) = p.heap.old_mso.pop() {
        let mut lives = true;
        if c.is_from(obj as usize) {
            let header = unsafe { *obj };
            lives = header & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_BOXED;
            if lives {
                obj = Eterm(header).boxed_ptr();
            } else {
                unsafe { heap::release_offheap_obj(obj) };
            }
        }
        if lives {
            *live = live.saturating_add(unsafe { heap::offheap_binary_words(obj) });
            p.heap.mso.push(obj);
        }
        if !budget.spend(c.copied, steps::OFFHEAP) {
            return false;
        }
    }
    true
}

/// Gives the process the off-heap references of what was copied out of retired literals.
fn take_copied_mso<B: Budget>(p: &mut Process, c: &mut Collector, live: &mut usize, budget: &mut B) -> bool {
    while let Some(obj) = c.to.mso.pop() {
        *live = live.saturating_add(unsafe { heap::offheap_binary_words(obj) });
        p.heap.mso.push(obj);
        if !budget.spend(c.copied, steps::OFFHEAP) {
            return false;
        }
    }
    true
}

/// Collects `p`'s heap so that at least `need` words are free in the young heap afterwards,
/// without stopping: not for where other processes wait for the thread.
pub fn collect(p: &mut Process, need: usize, force_major: bool) {
    if !collect_small(p, need, force_major) {
        steps::collect_whole(p, need, force_major);
    }
}

/// Collects `p`'s heap so that at least `need` words are free in the young heap afterwards, if
/// that is at most about a turn's work. Whether it did: if not, the heap is as good as it was,
/// and a collection of it is to be made in steps, from where the process can be switched out.
pub(crate) fn collect_small(p: &mut Process, need: usize, force_major: bool) -> bool {
    if crate::trace::system::gc_enabled() {
        return crate::trace::system::collect(p, |p| collect_inner(p, need, force_major, 0, false));
    }
    collect_inner(p, need, force_major, 0, false)
}

/// [`collect_small`], or room for `need` words in a young block of its own: where the process
/// has to go on. The large heap is then collected at its next yield, which is close.
pub(crate) fn collect_or_make_room(p: &mut Process, need: usize) {
    if !collect_small(p, need, false) {
        steps::make_room(p, need);
    }
}

/// A collection a Rust body of the runtime asks for, with its terms among the process's roots.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn collect_or_switch_out(p: &mut Process, major: bool) {
    if collect_small(p, 0, major) {
        return;
    }
    if major {
        p.heap.minor_since_major = p.heap.fullsweep_after;
    }
    p.yield_reason = crate::process::Y_COLLECT;
    unsafe { crate::asm_ctx::beamrt_ctx_switch_out(p.ctx_ptr()) };
}

/// Runs the collection `p` asked for (`Process::gc_wanted`: a full young heap, large
/// fragments, or off-heap binaries past the virtual binary heap) at the entry of a runtime
/// call that may create off-heap binaries, before it does. Compiled code calls such entries at
/// a call safepoint: natively through its compiled thunk (`compiled_thunks!(@os_body)`), which
/// records `saved_pc`/`saved_sp` and saves the callee-saved registers the stack map may name
/// to `Process::cs_regs`, and reloads them from there on return (`return_to_compiled`), so the
/// collection updates register roots in place; on Wasm through a saved site, with no register
/// roots. The operands are in `x[0..live_x]`. OTP does the same at `bs_create_bin`
/// (`test_bin_vheap`, `erts/emulator/beam/jit/beam_jit_common.cpp:769-780` and `:816-846`).
/// Otherwise binary pressure only lowers `heap_limit`, and a loop whose compiled code
/// allocates nothing else collects at its next reduction yield: the binaries it builds and
/// drops pile up for a whole slice.
///
/// The caller handles `pending_exit` afterwards (`max_heap_size` can end the process).
pub(crate) fn collect_wanted_at_call(p: &mut Process, live_x: usize) {
    if p.gc_wanted() {
        collect_at_call(p, live_x);
    }
}

/// Collects at a dynamic-call safepoint (`beamrt_apply_mfa`, Track 9C) when the heap asks
/// for it: the call's arguments are in `x[0..arity]`, every other live value is in the
/// caller's StackMap'd frame slots (beamc records a safepoint for the resolver call itself,
/// because the resolved callee may GC). Without this, a loop whose compiled code never
/// allocates but whose runtime calls do (binary matching prims, BIFs building results)
/// grows its overflow fragment without bound until the next heap check — 100+ MB of fresh
/// pages per process in knucleotide's counting loops.
///
/// Conservative: does nothing (returns `false`) while a trapped BIF / dirty or NIF call is
/// being resumed, or unless `saved_pc` has a valid stack map (`compiled_thunks!(@os_body)`
/// and `return_to_compiled` preserve `Process::cs_regs`, so `GcLocKind::PhysReg` roots are
/// GC-safe at both dynamic calls and suspend points).
pub fn collect_at_call(p: &mut Process, arity: usize) -> bool {
    // A BIF continuation (`trap`), dirty call or NIF call in flight keeps terms in Rust
    // state the collector does not scan: the resolver is being re-entered to finish it.
    if !mapped_stack(p) {
        return false;
    }
    let saved = p.live_x;
    p.live_x = arity;
    if !collect_small(p, 0, false) {
        steps::request(p);
    }
    p.live_x = saved;
    true
}

/// Asks for a collection of `p` at the pause its running builtin makes now, if the heap is large.
/// A smaller one is collected at the next safepoint, before anything can tell.
pub(crate) fn request_if_large(p: &mut Process, major: bool) -> bool {
    if !steps::is_large(p, major) {
        return false;
    }
    if major {
        p.heap.minor_since_major = p.heap.fullsweep_after;
    }
    steps::request(p);
    true
}

/// Whether Rust state that is not looked through may hold terms of `p`.
fn holds_terms(p: &Process) -> bool {
    p.trap.as_ref().is_some_and(|trap| trap.bif != crate::bif::BIF_COLLECTED)
        || p.dirty.is_some()
        || p.nif_call.is_some()
}

fn mapped_stack(p: &Process) -> bool {
    if p.ctx.saved_pc() == 0 || holds_terms(p) {
        return false;
    }
    let (sp, lo, hi) = (p.ctx.saved_sp(), p.stack_lo(), p.stack_hi());
    if sp < lo || sp >= hi {
        return false;
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        with_code(|generation, mods| stack_map_for(generation, mods, p.ctx.saved_pc()).is_some())
    }
    #[cfg(target_arch = "wasm32")]
    {
        let site = p.ctx.saved_pc() as u32;
        matches!(site, SITE_ROOT | SITE_CHUNK_LINK)
            || crate::program::site_desc(site as usize).is_some()
    }
}

fn defer_gc(p: &mut Process, major: bool) {
    if major {
        p.heap.minor_since_major = p.heap.fullsweep_after;
    }
    p.ctx.set_heap_limit(p.ctx.heap_top());
}

/// What became of a collection of a process that is switched out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[must_use]
pub(crate) enum Collected {
    Now,
    /// It has begun (`Process::gc`): the scheduler has the process take its steps.
    Begun,
    /// It is not possible here. The process asks again at its next safepoint.
    Later,
}

/// Collects a heap whose roots are the process's own, or begins to.
pub(crate) fn collect_or_begin(p: &mut Process, major: bool) -> Collected {
    if p.gc.is_some() {
        return Collected::Begun;
    }
    if collect_small(p, 0, major) {
        p.pending_work &= !crate::process::WORK_COLLECT;
        return Collected::Now;
    }
    steps::begin(p, major);
    Collected::Begun
}

/// Runs or begins a collection while `p` is suspended between scheduler slices, if it is at a
/// GC-safe suspend point; otherwise requests a collection at the next safepoint so opaque Rust
/// state (trapped BIF, dirty/NIF call, or helper continuation with unmapped roots) is never
/// corrupted.
pub(crate) fn collect_at_suspend(p: &mut Process, major: bool) -> Collected {
    if holds_terms(p) {
        defer_gc(p, major);
        return Collected::Later;
    }
    // hibernate/3 discarded the previous stack. Its saved call in x0 is
    // already registered as a live root by reset_hibernating_process (`live_x = 1`).
    if p.hibernating
        && p.yield_reason == crate::process::Y_HIBERNATE
        && p.ctx.saved_pc() == 0
    {
        return collect_or_begin(p, major);
    }
    // Brand-new compiled process before its first slice: `spawn_compiled`
    // populated its live arguments in `x_regs` and left unused slots as NIL.
    if !p.started && p.yield_reason == crate::process::Y_NONE && p.ctx.saved_pc() == 0 {
        return collect_or_begin(p, major);
    }
    let reduction_yield = p.yield_reason == crate::process::Y_YIELD && p.resume_fn() == 0;
    let suspended_receive = is_suspended_receive(p);
    let suspended_hibernate0_bif = p.hibernating
        && p.yield_reason == crate::process::Y_WAIT
        && suspended_helper(p) == crate::exports::beamrt_call_bif as *const () as usize;
    // `garbage_collect` of the process itself looks at none of its arguments again.
    let collects_itself = p.trap.is_some();
    let suspend_live_x = if reduction_yield || suspended_receive || suspended_hibernate0_bif || collects_itself {
        Some(0)
    } else if p.hibernating
        && p.yield_reason == crate::process::Y_WAIT
        && suspended_helper(p) == crate::exports::beamrt_apply_mfa as *const () as usize
        && Eterm(p.resume_args[0]).is_immed()
        && Eterm(p.resume_args[1]).is_immed()
    {
        Some((p.resume_args[2] as usize).min(abi::CTX_X_MAX_ARGS))
    } else {
        None
    };
    // A reduction yield has no helper continuation; a suspended receive has
    // only an immediate timeout outside mapped roots; hibernate/0 keeps only
    // the active call_bif/apply_mfa argument prefix in x registers. Other
    // helpers may hold opaque arguments, so defer collection to the next safepoint.
    let Some(live_x) = suspend_live_x else {
        defer_gc(p, major);
        return Collected::Later;
    };
    if !mapped_stack(p) {
        defer_gc(p, major);
        return Collected::Later;
    }
    if p.gc.is_some() {
        return Collected::Begun;
    }
    let saved = p.live_x;
    p.live_x = live_x;
    if live_x < abi::CTX_X_REG_COUNT {
        p.ctx.x_regs[live_x..].fill(Eterm::NIL.0);
    }
    let collected = collect_or_begin(p, major);
    match &mut p.gc {
        // Until it is done, what the registers hold are roots.
        Some(gc) => gc.live_x = saved,
        None => p.live_x = saved,
    }
    collected
}

fn suspended_helper(p: &Process) -> usize {
    #[cfg(not(target_arch = "wasm32"))]
    {
        p.resume_fn()
    }
    #[cfg(target_arch = "wasm32")]
    {
        p.wasm.resume_helper
    }
}

fn is_suspended_receive(p: &Process) -> bool {
    p.yield_reason == crate::process::Y_WAIT
        && suspended_helper(p) == crate::exports::beamrt_recv_wait as *const () as usize
        && Eterm(p.resume_args[0]).is_immed()
}

pub(crate) fn idle_heap_gc_candidate(p: &Process) -> bool {
    // Small heaps and a stable live set do not pay for an idle collection.
    const MIN_UNCOLLECTED_WORDS: usize = 64 * 1024;
    let old = p.heap.old.as_ref();
    if p.heap.young.words() + old.map_or(0, Block::words) < MIN_UNCOLLECTED_WORDS {
        return false;
    }
    let young = (p.ctx.heap_top() as usize - p.heap.young.start() as usize) / 8;
    let old = old.map_or(0, |b| (p.heap.old_top - b.start() as usize) / 8);
    (young + old).saturating_sub(p.heap.last_live) >= MIN_UNCOLLECTED_WORDS
        && p.max_heap.size() == 0
        && !p.hibernating
        && is_suspended_receive(p)
        && mapped_stack(p)
}

pub(crate) fn collect_idle_heap(p: &mut Process) {
    if p.mbox.has_unexamined() {
        return;
    }
    match collect_at_suspend(p, true) {
        Collected::Now => shrink_idle_heap(p),
        Collected::Begun => steps::shrink_after(p),
        Collected::Later => {}
    }
}

fn shrink_idle_heap(p: &mut Process) {
    let target = p.heap.min_heap.max(p.heap.last_live.saturating_mul(2));
    p.heap.young.shrink_mapped(target);
    p.ctx.set_heap_limit(p.heap.young.end());
}

pub(crate) fn sweep_at_suspend(p: &mut Process) {
    if !p.literal_borrower
        || p.shared().literal_generation.load(Ordering::Acquire) >= p.scope.terms.generation()
    {
        p.pending_work &= !crate::process::WORK_LITERAL_SWEEP;
        return;
    }
    // The one way or the other: `gc` tells the caller, and what cannot be swept yet keeps the request.
    let _ = collect_at_suspend(p, true);
}

/// Allocation-rate adaptation of the young heap (Track 12B). The young heap is normally
/// sized by live data (`2 * last_live + need`, at least `min_heap`), so a process whose
/// live set is tiny but which allocates fast (nbody's planet tuples, fannkuchredux's
/// permutation lists) collected every few hundred words: ~1 us of fixed cost per GC
/// (stack walk, block swap), 50-70% of their run time. A process that collects
/// `YOUNG_GROW_GCS_PER_SLICE` times within one scheduling slice gets a young target one
/// heap-size step larger, up to `YOUNG_ADAPT_MAX`; the first GC of a later slice after a
/// slice with fewer than two GCs steps it back down (with `YOUNG_GROW_GCS_PER_SLICE = 2`, a
/// steady-state allocator alternating 2 GCs/slice and 1 GC/slice intentionally oscillates by
/// one bounded step without diverging, while idle/slow processes return to `min_heap`), and a requested fullsweep (`garbage_collect/0`,
/// hibernation, an idle-heap collection, `fullsweep_after`; a request deferred to the next
/// safepoint arrives as `fullsweep_after`) resets it. Fullsweeps the collector starts on
/// its own (binary heap pressure, a full old generation, a promotion that left an
/// old-to-young edge) say nothing about the allocation rate and keep the target. Processes that collect at most once per slice (message
/// passing rings, servers) never grow. A GC pause copies live data only, so a larger young
/// heap never lengthens a pause: soft real-time is unchanged.
/// Maximum scheduling-slice gap between allocation-exhausting minor GCs that keeps
/// `young_target` held at its adapted step before stepping back down toward `min_heap`.
const YOUNG_HOLD_SLICES: u64 = 8;
/// Maximum scheduling-slice gap between allocation-exhausting minor GCs that steps
/// `young_target` up by one Fibonacci step (up to `YOUNG_ADAPT_MAX`), preventing steady-state
/// allocators (~5k words/slice, e.g. JSON encode loops) from oscillating on a tiny young heap.
const YOUNG_GROW_MAX_GAP_SLICES: u64 = 2;

#[inline(always)]
fn adapt_young_target(p: &mut Process, requested_major: bool) {
    let slice = p.context_switches;
    let used_words = (p.ctx.heap_top() as usize).saturating_sub(p.heap.young.start() as usize) / 8;
    let h = &mut p.heap;
    if requested_major || h.minor_since_major >= h.fullsweep_after {
        h.young_target = h.min_heap;
        h.gc_slice = slice;
        h.slice_gcs = 0;
        return;
    }
    // True when this minor GC was triggered by exhausting young space (>= 75% full),
    // distinguishing steady-state allocators from manual/low-fill collections.
    let alloc_full = used_words.saturating_mul(4) >= h.young.words().saturating_mul(3);
    if h.gc_slice == slice {
        h.slice_gcs = h.slice_gcs.saturating_add(1);
        if h.slice_gcs >= YOUNG_GROW_GCS_PER_SLICE && h.young_target < YOUNG_ADAPT_MAX {
            h.young_target = next_heap_size(h.young_target + 1).min(YOUNG_ADAPT_MAX);
        }
    } else {
        let gap = slice.saturating_sub(h.gc_slice);
        if alloc_full
            && h.slice_gcs > 0
            && gap <= YOUNG_GROW_MAX_GAP_SLICES
            && h.young_target < YOUNG_ADAPT_MAX
        {
            h.young_target = next_heap_size(h.young_target + 1).min(YOUNG_ADAPT_MAX);
        } else if (!alloc_full || gap > YOUNG_HOLD_SLICES)
            && h.slice_gcs < YOUNG_GROW_GCS_PER_SLICE
            && h.young_target > h.min_heap
        {
            h.young_target = prev_heap_size(h.young_target).max(h.min_heap);
        }
        h.gc_slice = slice;
        h.slice_gcs = 1;
    }
}

/// Sizes the initial old-generation block on first promotion.
///
/// Grants speculative 2x headroom up to `SMALL_LADDER_MAX_WORDS` (staying inside the
/// small-block pool) or `LOCAL_LADDER_MAX_WORDS` (staying inside the per-scheduler TLS
/// large-block pool when `promote_bound` is already in the mapped tier). If `max_heap_size`
/// is configured and `coexisting_words + speculative` would exceed it, falls back to exact 1x
/// `promote_bound` so speculative headroom never causes spurious `max_heap_size` kills.
fn compute_new_old_words(
    promote_bound: usize,
    min_heap: usize,
    max_heap_size: usize,
    coexisting_words: usize,
) -> usize {
    let cap = if promote_bound <= crate::process::SMALL_LADDER_MAX_WORDS {
        crate::process::SMALL_LADDER_MAX_WORDS
    } else {
        crate::process::LOCAL_LADDER_MAX_WORDS
    };
    let old_headroom = promote_bound
        .saturating_mul(2)
        .min(cap)
        .max(promote_bound);
    let speculative = next_heap_size(old_headroom.max(min_heap));
    if max_heap_size != 0 && coexisting_words.saturating_add(speculative) > max_heap_size {
        next_heap_size(promote_bound.max(min_heap))
    } else {
        speculative
    }
}

/// Reclaim an overestimated nursery mapping without moving the live prefix.
#[cold]
#[inline(never)]
fn trim_stale_young_mapping(
    p: &Process,
    block: &mut Block,
    size: usize,
    live: usize,
    need: usize,
) {
    let retained = p
        .heap
        .min_heap
        .max(p.heap.young_target)
        .max(live.saturating_mul(2).saturating_add(need));
    if retained <= size / 2 {
        block.shrink_mapped(retained);
    }
}

/// What a pass over the heap is asked for.
#[derive(Clone, Copy)]
struct Pass {
    /// Words to be free in the young heap afterwards.
    need: usize,
    force_major: bool,
    /// Passes of the same collection before it.
    retries: u32,
    /// Only packs the young survivors of the pass before into a block of the right size.
    repack_minor: bool,
}

/// Which generations a pass collects.
struct Reach {
    major: bool,
    /// The words that a minor promotes, and whether the old generation is still to be made.
    promote_bound: usize,
    alloc_old: bool,
    /// Live words of the young objects the last time, at most.
    young_live: usize,
    young_start: usize,
    htop: usize,
    high_water: usize,
}

#[inline(always)]
fn reach(p: &Process, pass: &Pass, retired: bool) -> Reach {
    let young_start = p.heap.young.start() as usize;
    let htop = p.ctx.heap_top() as usize;
    let high_water = p.heap.high_water.clamp(young_start, htop);
    // A minor repack pass (`repack_minor`) re-evacuates young survivors after an undersized
    // initial minor pass at the same safepoint: age-1 objects were already promoted in pass 0,
    // so suppress promotion here to keep age-0 survivors in young space with accurate `last_live`.
    let mut promote_bound = if pass.repack_minor {
        0
    } else {
        (high_water - young_start) / 8 + p.heap.survivors.iter().map(|f| f.used_words()).sum::<usize>()
    };
    let mut young_live = p.heap.last_live;
    for aside in &p.heap.aside {
        let start = aside.block.start() as usize;
        young_live += (aside.top - start) / 8;
        if !pass.repack_minor {
            promote_bound += (aside.high_water - start) / 8;
        }
    }
    let mut major = pass.force_major
        || p.heap.old_binary_full()
        || retired
        || (!pass.repack_minor && p.heap.minor_since_major >= p.heap.fullsweep_after);
    let mut alloc_old = false;
    if !major && promote_bound > 0 {
        match &p.heap.old {
            None => alloc_old = true,
            Some(old) => major = (old.end() as usize - p.heap.old_top) / 8 < promote_bound,
        }
    }
    Reach { major, promote_bound, alloc_old, young_live, young_start, htop, high_water }
}

/// Decides how large the new young block is to be, and makes the old one if there is none;
/// `None` if the heap may not grow by them (`max_heap_size` ends the process).
#[inline(always)]
fn size_spaces(p: &mut Process, pass: &Pass, reach: &Reach, retired_words: usize) -> Option<usize> {
    // Forced Wasm safepoint collections still move live objects, but their
    // frequency does not measure allocation pressure. Keep the normal tuning
    // for demand-driven collections and explicitly requested fullsweeps.
    #[cfg(target_arch = "wasm32")]
    let stress_only = crate::wasm::stress_gc()
        && !pass.force_major
        && p.heap_free() >= pass.need
        && !p.gc_wanted()
        && p.heap.minor_since_major < p.heap.fullsweep_after;
    #[cfg(not(target_arch = "wasm32"))]
    let stress_only = false;
    if pass.retries == 0 && !stress_only {
        adapt_young_target(p, pass.force_major);
    }
    // A fullsweep needs room to evacuate the old generation. Its allocated words are
    // an upper bound on the copy, including garbage that accumulated between fullsweeps.
    // Reserve that bound once and use the observed young survivors to size growth headroom.
    let mut target = 2 * reach.young_live;
    if reach.major {
        target = target.max(reach.young_live + p.heap.old_used_words());
    }
    // A retry can find literals retired since the previous pass (another scheduler erased or
    // replaced a persistent term), whose copies `last_live` does not count: reserve their
    // slabs' words, a bound on what this pass copies out of them, so a retry never comes up
    // short again. `beamrt_gc_alloc` relies on the last one leaving `need` words free; if it
    // does not, that is a runtime bug, and it ends the instance as an internal error
    // (`fatal::collection_short`, Wasm kind 2), not as memory running out.
    if pass.retries > 0 {
        target = target.saturating_add(retired_words);
    }
    let size = next_heap_size(p.heap.min_heap.max(p.heap.young_target).max(target + pass.need));
    let new_old_words = if reach.alloc_old {
        let coexisting_words = if p.max_heap.size() != 0 {
            p.max_heap.base_words(p).saturating_add(size)
        } else {
            0
        };
        compute_new_old_words(reach.promote_bound, p.heap.min_heap, p.max_heap.size(), coexisting_words)
    } else {
        0
    };
    if p.max_heap.size() != 0
        && !p.max_heap.allow_collection(p, size.saturating_add(new_old_words))
    {
        return None;
    }
    if new_old_words != 0 {
        // Without the growth headroom, the promoted words still fit.
        let exact = next_heap_size(reach.promote_bound.max(p.heap.min_heap));
        let Some(block) = Block::try_new(new_old_words)
            .or_else(|| (exact < new_old_words).then(|| try_exact_block(exact)).flatten())
        else {
            crate::fatal::out_of_memory(new_old_words.min(exact).saturating_mul(8));
        };
        p.heap.old_top = block.start() as usize;
        p.heap.old = Some(block);
    }
    Some(size)
}

impl Collector {
    /// Notes the span of `from`, which is in order and not empty, and its two largest ranges.
    #[inline(always)]
    fn index_from_space(&mut self) {
        let [first, rest @ ..] = self.from.as_slice() else { return };
        let last = rest.last().unwrap_or(first);
        self.from_start = first.0;
        self.from_bytes = last.1 - first.0;
        let (mut best, mut second) = (*first, (0, 0, false));
        for &range in rest {
            let bytes = range.1 - range.0;
            if bytes > best.1 - best.0 {
                second = best;
                best = range;
            } else if bytes > second.1 - second.0 {
                second = range;
            }
        }
        (self.last_from_start, self.last_from_bytes, self.last_from_promote) = (best.0, best.1 - best.0, best.2);
        (self.last_from2_start, self.last_from2_bytes, self.last_from2_promote) =
            (second.0, second.1 - second.0, second.2);
    }
}

/// Makes the new young block and what moves the live objects into it.
#[inline(always)]
fn open(
    p: &Process,
    pass: &Pass,
    reach: &Reach,
    from: Vec<(usize, usize, bool)>,
    size: usize,
    before_words: usize,
    retired: Option<Box<pterm::Sweep>>,
) -> Collector {
    // `before_words` plus the words of retired literal slabs bounds what this pass copies,
    // so a to-space of that plus `need` never spills: the fallback when the growth-sized
    // space cannot be allocated (Wasm linear memory near its maximum). Counting whole
    // retired slabs, live or not, is a deliberately conservative bound.
    let block = match Block::try_new(size) {
        Some(block) => block,
        None => {
            let copied = before_words + retired.as_ref().map_or(0, |sweep| sweep.words());
            let exact = next_heap_size(p.heap.min_heap.max(copied.saturating_add(pass.need)));
            match (exact < size).then(|| try_exact_block(exact)).flatten() {
                Some(block) => block,
                None => crate::fatal::out_of_memory(size.min(exact).saturating_mul(8)),
            }
        }
    };
    let top = block.start();
    let end = block.end();
    let (old_top, old_end, old_start) = match (&p.heap.old, reach.major) {
        (Some(b), false) => (p.heap.old_top as *mut u64, b.end(), b.start() as usize),
        _ => (core::ptr::null_mut(), core::ptr::null_mut(), 0),
    };
    Collector {
        from,
        from_start: 0,
        from_bytes: 0,
        last_from_start: 0,
        last_from_bytes: 0,
        last_from_promote: false,
        last_from2_start: 0,
        last_from2_bytes: 0,
        last_from2_promote: false,
        promote_limit: if reach.major || pass.repack_minor { 0 } else { reach.high_water },
        young_start: reach.young_start,
        young_bytes: reach.htop - reach.young_start,
        to_start: top as usize,
        to: ToSpace {
            block,
            top,
            end,
            spill: HeapFrag::new(),
            mso: crate::heap::FragMso::Empty,
        },
        old_top,
        old_end,
        old_start,
        old_has_young: false,
        copied: 0,
        retired,
        steps: false,
        wide: Vec::new(),
    }
}

/// The roots that are few: the x registers and the pending exception.
#[inline(always)]
fn evacuate_registers(p: &mut Process, c: &mut Collector) {
    let live_x = p.live_x.min(abi::CTX_X_MAX_ARGS);
    let (live, stale) = p.ctx.x_regs.split_at_mut(live_x.min(abi::CTX_X_REG_COUNT));
    for x in live {
        c.evacuate(x);
    }
    // Clear un-evacuated x registers so stale from-space pointers can never
    // survive past a narrowed collection (`collect_at_call`, `gc_alloc_impl`).
    stale.fill(Eterm::NIL.0);
    // F2 overflow registers x[16..live_x].
    if live_x > abi::CTX_X_REG_COUNT {
        for x in p.x_extra().iter_mut().take(live_x - abi::CTX_X_REG_COUNT) {
            c.evacuate(x);
        }
    }
    c.evacuate(&mut p.ctx.exc_reason);
    c.evacuate(&mut p.ctx.exc_trace);
}

#[inline(always)]
fn evacuate_monitor(c: &mut Collector, monitor: &mut crate::process::MonEntry) {
    let term = match monitor {
        crate::process::MonEntry::Out { target, tag, .. } => {
            c.evacuate(&mut tag.0);
            target
        }
        crate::process::MonEntry::In { watcher, .. } => watcher,
    };
    c.evacuate(&mut term.0);
}

/// Match states are rebased once every object (incl. sub-binary originals) is fixed.
#[inline(always)]
fn rebase_match_states<B: Budget>(rebase: &mut Vec<(usize, u64, u64)>, copied: usize, budget: &mut B) -> bool {
    while let Some((s, rel, rel_end)) = rebase.pop() {
        let ms = unsafe { &mut *(s as *mut BsMatchState) };
        let (base, off, _) = crate::binary::parts(Eterm(ms.bin));
        ms.set_base(base);
        ms.offset = off + rel;
        ms.end = off + rel_end;
        if !budget.go_on(copied) {
            return false;
        }
    }
    true
}

/// Puts the new spaces in the place of the old, which are given back, or left in `dead` to be:
/// whether a full collection has to follow, as something old refers to something young. The
/// retired literals it has let go of stay with `c`.
#[inline(always)]
fn install(
    p: &mut Process,
    pass: &Pass,
    major: bool,
    c: &mut Collector,
    before_words: usize,
    mut dead: Option<&mut Vec<heap::FragmentCleanup>>,
) -> bool {
    let needs_old_rescan = c.old_has_young;
    if needs_old_rescan {
        p.mbox.reset_old_prefix();
    }
    let top = c.to.top;
    let copied = c.copied;
    let new_old_top = c.old_top;
    p.heap.gc_from = std::mem::take(&mut c.from);
    let young_live = (top as usize - c.to.block.start() as usize) / 8;
    let spill_words = c.to.spill.used_words();
    let live = young_live + spill_words;
    let size = c.to.block.words();
    if size > YOUNG_ADAPT_MAX {
        trim_stale_young_mapping(p, &mut c.to.block, size, live, pass.need);
    }
    // One lookup for the four counters.
    let stripe = crate::pad::stripe();
    if major {
        if let Some(old_block) = p.heap.old.take() {
            match &mut dead {
                Some(dead) => dead.push(heap::FragmentCleanup::block(old_block)),
                None => old_block.drop_large_now(),
            }
        }
        p.heap.old_top = 0;
        GC_MAJOR.add_at(stripe, 1);
        p.heap.minor_since_major = 0;
    } else {
        if !new_old_top.is_null() {
            p.heap.old_top = new_old_top as usize;
        }
        GC_MINOR.add_at(stripe, 1);
        if !pass.repack_minor {
            p.heap.minor_since_major += 1;
        }
    }
    p.heap.frag_words = 0;
    p.heap.frag_chunks = 0;
    match &mut dead {
        Some(dead) => {
            let heap = &mut p.heap;
            let frags = [core::mem::take(&mut heap.frags), core::mem::take(&mut heap.overflow)];
            dead.extend(frags.into_iter().chain(heap.survivors.drain(..)).map(heap::FragmentCleanup::new));
            dead.extend(heap.aside.drain(..).map(|aside| heap::FragmentCleanup::block(aside.block)));
        }
        None => {
            debug_assert!(p.heap.aside.is_empty());
            p.heap.frags.clear_attached_chunks();
            p.heap.overflow = HeapFrag::new();
            p.heap.survivors.clear();
        }
    }
    #[cfg(not(target_os = "wasi"))]
    p.clear_removed_inet_cache();
    if spill_words > 0 {
        p.heap.survivors.push(std::mem::take(&mut c.to.spill));
    }
    p.ctx.set_heap_top(top);
    p.ctx.set_heap_limit(c.to.block.end());
    p.heap.high_water = top as usize;
    let block = std::mem::replace(&mut c.to.block, Block::released());
    let prev_young = std::mem::replace(&mut p.heap.young, block);
    if let Some(dead) = &mut dead {
        dead.push(heap::FragmentCleanup::block(prev_young));
    } else if prev_young.words() != p.heap.young.words() {
        // Steady-state GC keeps the same ladder rung and reuses `prev_young` via the
        // block pool; drop immediately in both branches so a recursive retry below
        // sees the returned block in the pool.
        prev_young.drop_large_now();
    } else {
        drop(prev_young);
    }
    p.heap.last_live = live;
    p.heap.gc_count += 1;
    let reclaimed = before_words.saturating_sub(copied) as u64;
    p.heap.words_reclaimed += reclaimed;
    GC_WORDS_COPIED.add_at(stripe, copied as i64);
    GC_WORDS_RECLAIMED.add_at(stripe, reclaimed as i64);

    if let Some(sweep) = &c.retired {
        p.shared().literal_generation.store(sweep.generation, Ordering::Release);
        p.pending_work &= !crate::process::WORK_LITERAL_SWEEP;
        p.scope.terms.request_reap();
    }
    needs_old_rescan
}

/// The pass that has to follow `pass`, if one has to.
#[inline(always)]
fn next_pass(p: &Process, pass: &Pass, major: bool, needs_old_rescan: bool) -> Option<Pass> {
    if !needs_old_rescan && p.heap_free() >= pass.need || pass.retries >= 2 {
        return None;
    }
    // A promotion may leave an old-to-young edge. Fullsweep before exposing the
    // resulting heap to another minor collection, which does not scan old parents.
    // If pass 0 was already major, stay major; when `!major && !needs_old_rescan`,
    // a first retry (`retries == 0`) repacks young survivors into a properly sized
    // young block without premature promotion (`repack_minor = true`); the second
    // retry forces a fullsweep, into a growth-sized space (exact-size only when that
    // cannot be allocated), so callers (`beamrt_gc_alloc`) are guaranteed at least
    // `need` free words.
    let force_major = major || needs_old_rescan || pass.retries >= 1;
    Some(Pass { need: pass.need, force_major, retries: pass.retries + 1, repack_minor: !force_major })
}

/// The retired literals `p` may still hold terms of, if there are any.
#[inline(always)]
fn pending_sweep(p: &Process) -> Option<Box<pterm::Sweep>> {
    if !p.literal_borrower || p.trap.is_some() || p.dirty.is_some() || p.nif_call.is_some() {
        return None;
    }
    pterm::Sweep::pending(p.scope, p.shared().literal_generation.load(Ordering::Acquire))
}

/// Lists what is collected apart from the young block, in order; its words.
#[inline(always)]
fn list_from_space(
    p: &Process,
    from: &mut Vec<(usize, usize, bool)>,
    major: bool,
    promote_survivors: bool,
) -> usize {
    from.reserve(p.heap.frag_chunks);
    from.extend(p.heap.frags.ranges().map(|(s, e)| (s, e, false)));
    from.extend(p.heap.overflow.ranges().map(|(s, e)| (s, e, false)));
    for f in &p.heap.survivors {
        from.extend(f.ranges().map(|(s, e)| (s, e, promote_survivors)));
    }
    if major {
        if let Some(b) = &p.heap.old {
            from.push((b.start() as usize, p.heap.old_top, false));
        }
    }
    let mut words = 0;
    from.retain(|r| {
        words += (r.1 - r.0) / 8;
        r.1 > r.0
    });
    match from.as_mut_slice() {
        [] | [_] => {}
        [a, b] => {
            if a.0 > b.0 {
                core::mem::swap(a, b);
            }
        }
        ranges => ranges.sort_unstable_by_key(|r| r.0),
    }
    words
}

/// Collects at once, unless the heap is large ([`steps::is_large`]): whether it did.
fn collect_inner(
    p: &mut Process,
    need: usize,
    force_major: bool,
    retries: u32,
    repack_minor: bool,
) -> bool {
    let pass = Pass { need, force_major, retries, repack_minor };
    let mailbox_roots = p.mbox.has_heap_messages();
    if mailbox_roots {
        if p.mbox.len() >> steps::GLANCE != 0 && steps::is_large(p, false) {
            return false;
        }
        let heap = &mut p.heap;
        p.mbox.take_pending_fragments(|frag| {
            heap.attach_frag(frag);
            true
        });
    }
    let mut retired = pending_sweep(p);
    if let Some(sweep) = &mut retired {
        if !steps::list_few_retired(p.scope, sweep) {
            return false;
        }
    }
    let reach = reach(p, &pass, retired.is_some());
    let Reach { major, young_start, htop, .. } = reach;
    // Each of these below 2^13 has them, and what they weigh, well below a turn's work.
    let apart = p.heap.frag_words | p.heap.overflow.used_words() | (p.heap.frag_chunks << 4);
    let any = ((htop - young_start) / 8)
        | (p.heap.aside.len() << steps::GLANCE)
        | reach.promote_bound
        | apart
        | ((p.heap.mso.len() | p.heap.frag_offheap) << 2)
        | p.mbox.len()
        | (p.dict.allocated_bytes() / 8)
        | p.links.len()
        | p.monitors.len()
        | p.roots.len()
        | p.saved_stack();
    if (any >> steps::GLANCE != 0 || major && p.heap.old_used_words() >> steps::GLANCE != 0)
        && steps::is_large(p, major)
    {
        return false;
    }
    let retired_words = retired.as_ref().map_or(0, |sweep| sweep.words());
    let Some(size) = size_spaces(p, &pass, &reach, retired_words) else {
        return true;
    };

    if p.heap.frag_offheap != 0 {
        p.heap.frag_offheap = 0;
        p.heap.frags.take_mso_into(&mut p.heap.mso);
    }
    let mut from = std::mem::take(&mut p.heap.gc_from);
    from.clear();
    let mut before_words = (htop - young_start) / 8;
    if major || apart | p.heap.survivors.len() != 0 {
        before_words += list_from_space(p, &mut from, major, !major && !repack_minor);
    }
    let mut c = open(p, &pass, &reach, from, size, before_words, retired);
    if !c.from.is_empty() {
        c.index_from_space();
    }
    let mut scan = c.scan_start();

    // ---- roots ----
    evacuate_registers(p, &mut c);
    let budget = &mut Whole;
    let at = &mut 0;
    visit_from(&mut c, &mut p.roots, at, budget, |c, r| c.evacuate(&mut r.0));
    if major {
        p.mbox.reset_old_prefix();
    }
    if mailbox_roots {
        p.mbox.visit_roots(|term| {
            c.evacuate(&mut term.0);
            !major && c.stable_root(*term)
        });
    }
    p.dict.visit_roots(|term| c.evacuate(&mut term.0));
    // Boxed peers continue to be roots after a retired value has moved
    // from its slab onto the process heap.
    visit_from(&mut c, &mut p.links, at, budget, |c, link| c.evacuate(&mut link.peer.0));
    visit_from(&mut c, &mut p.monitors, at, budget, evacuate_monitor);
    let mut rebase = std::mem::take(&mut p.heap.gc_rebase);
    let mut frames = FramesAt::top(p);
    #[cfg(not(target_arch = "wasm32"))]
    scan_stack_roots(p, &mut c, &mut rebase, &mut frames, budget);
    #[cfg(target_arch = "wasm32")]
    scan_stack_roots(p, &mut c, &mut rebase, &mut frames, major, budget);
    c.scan(&mut scan, budget);
    rebase_match_states(&mut rebase, c.copied, budget);
    p.heap.gc_rebase = rebase;

    // ---- MSO sweep ----
    // Minor GC only sweeps young/fragment MSO entries and promotes survivors placed in `old`
    // into `old_mso`, avoiding O(total_old_mso) scanning on every minor collection.
    let mut young_live_binary_words = 0usize;
    if !p.heap.mso.is_empty() {
        sweep_young_mso(p, &c, at, &mut young_live_binary_words, budget);
    }
    if major && !p.heap.old_mso.is_empty() {
        sweep_old_mso(p, &c, &mut young_live_binary_words, budget);
        if p.heap.old_mso.capacity() > 256 {
            p.heap.old_mso = Vec::new();
        }
        p.heap.old_bin_vheap_words = 0;
    }
    take_copied_mso(p, &mut c, &mut young_live_binary_words, budget);
    p.heap.resize_binary_heap(young_live_binary_words, major);

    // ---- install new spaces ----
    let needs_old_rescan = install(p, &pass, major, &mut c, before_words, None);
    {
        // What little is left in it, each by itself: a drop of all together would be a call.
        let Collector { from: _from, to, retired, wide: _wide, .. } = c;
        if let Some(sweep) = retired {
            drop(sweep);
        }
        let ToSpace { block: _block, spill: _spill, mso: _mso, .. } = to;
    }
    if let Some(next) = next_pass(p, &pass, major, needs_old_rescan) {
        if !collect_inner(p, next.need, next.force_major, next.retries, next.repack_minor) {
            if next.force_major {
                p.heap.minor_since_major = p.heap.fullsweep_after;
            }
            return false;
        }
    }
    true
}

/// An exact-size collector space, after returning cached free blocks to the allocator if
/// the first attempt fails (on Wasm, whose linear memory never shrinks, the pools may hold
/// exactly the memory this needs).
#[cold]
#[inline(never)]
fn try_exact_block(words: usize) -> Option<Block> {
    Block::try_new(words).or_else(|| {
        crate::heap::release_idle_large_blocks();
        Block::try_new(words)
    })
}

/// Number of allocatable callee-saved GPRs tracked in `Process::cs_regs`.
#[cfg(target_arch = "x86_64")]
const CSR_COUNT: usize = 3; // rbx, rbp, r12
#[cfg(target_arch = "aarch64")]
const CSR_COUNT: usize = 7; // x19..x25
// A `PhysReg` root's number is an index into the compiler's CSR list (`csr_index`).
#[cfg(target_arch = "x86_64")]
const _: () = assert!(CSR_COUNT == beamc_core::mach::X86_CSR.len());
#[cfg(target_arch = "aarch64")]
const _: () = assert!(CSR_COUNT == beamc_core::mach::A64_CSR.len());

/// Byte offset from `sp` of the `k`-th saved CSR (0-based, ascending CSR index order)
/// out of `saved_count` CSRs saved by a frame of size `frame_size`.
///
/// Canonical save area layout (top of frame, just below return address / saved LR):
/// - x86-64: `[sp + frame_size - 8 * (saved_count - k)]`
/// - AArch64: `[sp + frame_size - 8 * (saved_count + 1 - k)]` (LR sits at `frame_size - 8`)
#[inline]
#[cfg(not(target_arch = "wasm32"))]
fn csr_save_slot_offset(frame_size: usize, saved_count: usize, k: usize) -> Option<usize> {
    debug_assert!(k < saved_count);
    #[cfg(target_arch = "x86_64")]
    let tail_words = saved_count;
    #[cfg(target_arch = "aarch64")]
    let tail_words = saved_count + 1;
    let need_bytes = tail_words.checked_mul(8)?;
    let base = frame_size.checked_sub(need_bytes)?;
    Some(base + k * 8)
}

/// A place in the walk of [`scan_stack_roots`]: the frame it goes on with.
struct FramesAt {
    #[cfg(not(target_arch = "wasm32"))]
    frame: (usize, usize),
    /// Maps canonical CSR index `0..CSR_COUNT` to the mutable storage currently holding
    /// that CSR's value for that frame: the register itself for the topmost frame, redirected
    /// to each callee's prologue save slot as we unwind toward the caller.
    #[cfg(not(target_arch = "wasm32"))]
    csr_locs: [*mut u64; 8],
    #[cfg(target_arch = "wasm32")]
    frame: SiteAt,
}

impl FramesAt {
    #[inline(always)]
    #[cfg(not(target_arch = "wasm32"))]
    fn top(p: &mut Process) -> Self {
        let registers = p.cs_regs.as_mut_ptr();
        FramesAt {
            frame: (p.ctx.saved_pc(), p.ctx.saved_sp()),
            csr_locs: core::array::from_fn(|i| registers.wrapping_add(i)),
        }
    }

    #[cfg(target_arch = "wasm32")]
    fn top(p: &mut Process) -> Self {
        FramesAt { frame: SiteAt::anchor(p) }
    }
}

/// Evacuates the roots in the compiled frames from `at` on; whether in all of them. `rebase`
/// takes what match states are to be rebased after the scan: slot, relative offset, relative end.
#[cfg(not(target_arch = "wasm32"))]
fn scan_stack_roots<B: Budget>(
    p: &mut Process,
    c: &mut Collector,
    rebase: &mut Vec<(usize, u64, u64)>,
    at: &mut FramesAt,
    budget: &mut B,
) -> bool {
    let stack_hi = p.stack_hi();
    let mut all = true;
    let FramesAt { frame, csr_locs } = at;
    walk_frame_views_from(p, *frame, |e, pc, sp| {
        if B::STEPS && !budget.go_on(c.copied) {
            (*frame, all) = ((pc, sp), false);
            return false;
        }
        let mut saved_csr_mask: u8 = 0;
        for r in e.roots() {
            let slot: *mut u64 = match r.loc_kind {
                GcLocKind::SavedCsrMask => {
                    // Defer updating `csr_locs` until after all roots of the current frame
                    // have been scanned so root ordering within a frame never matters.
                    if r.reg_or_slot >= 0 && r.reg_or_slot <= u8::MAX as i16 {
                        saved_csr_mask |= r.reg_or_slot as u8;
                    }
                    continue;
                }
                GcLocKind::StackSlot => (sp as isize + r.reg_or_slot as isize) as *mut u64,
                GcLocKind::PhysReg => {
                    // A physical register holds a single 8-byte word, never a 32-byte
                    // `BsMatchState`.
                    if r.root_kind == GcRootKind::BinaryMatchBase {
                        continue;
                    }
                    let idx = r.reg_or_slot as usize;
                    if r.reg_or_slot < 0 || idx >= CSR_COUNT {
                        continue; // malformed stack map: ignore rather than panic/OOB in GC
                    }
                    let ptr = csr_locs[idx];
                    if ptr.is_null() {
                        continue;
                    }
                    ptr
                }
            };
            unsafe { scan_stack_root(c, slot, r.root_kind, rebase) };
        }
        // After scanning all roots of this frame, advance `csr_locs` for its caller using
        // this frame's canonical prologue save area.
        let mask = saved_csr_mask & ((1u8 << CSR_COUNT) - 1);
        if mask != 0 {
            let frame_size = e.frame_size();
            let saved_count = mask.count_ones() as usize;
            let mut k = 0usize;
            for (i, loc) in csr_locs.iter_mut().enumerate().take(CSR_COUNT) {
                if (mask & (1u8 << i)) != 0 {
                    *loc = csr_save_slot_offset(frame_size, saved_count, k)
                        .and_then(|off| sp.checked_add(off))
                        .filter(|&addr| addr.checked_add(8).is_some_and(|end| end <= stack_hi))
                        .map_or(core::ptr::null_mut(), |addr| addr as *mut u64);
                    k += 1;
                }
            }
        }
        true
    });
    all
}

#[inline]
unsafe fn scan_stack_root(
    c: &mut Collector,
    slot: *mut u64,
    kind: GcRootKind,
    rebase: &mut Vec<(usize, u64, u64)>,
) {
    match kind {
        GcRootKind::TaggedTerm => c.evacuate(&mut *slot),
        GcRootKind::RawHeapPtr => {
            let raw = *slot;
            if raw != 0 {
                let mut t = Eterm::make_boxed(raw as *const u64).0;
                c.evacuate(&mut t);
                *slot = Eterm(t).boxed_ptr() as u64;
            }
        }
        GcRootKind::BinaryMatchBase => {
            let ms = &mut *(slot as *mut BsMatchState);
            let cur = Eterm(ms.bin);
            // The object may already be forwarded by an earlier root.
            let h = cur.header();
            let obj = if h & abi::TAG_PRIMARY_MASK == abi::TAG_PRIMARY_BOXED {
                Eterm(h)
            } else {
                cur
            };
            // `BsMatchState::start` always stores the root `HDR_HEAP_BIN` /
            // `HDR_REFC_BIN` (`unwrap_root`), so `off0` is invariant 0.
            debug_assert_ne!(
                obj.subtag(),
                abi::HDR_SUB_BIN,
                "BsMatchState.bin must be a root binary, not HDR_SUB_BIN"
            );
            let off0 = if obj.subtag() == abi::HDR_SUB_BIN {
                obj.word(1) & !crate::prim::MATCH_CTX_FLAG
            } else {
                0
            };
            let mut b = ms.bin;
            c.evacuate(&mut b);
            ms.bin = b;
            rebase.push((slot as usize, ms.offset - off0, ms.end - off0));
        }
    }
}

#[cfg(target_arch = "wasm32")]
fn scan_stack_roots<B: Budget>(
    p: &mut Process,
    c: &mut Collector,
    rebase: &mut Vec<(usize, u64, u64)>,
    at: &mut FramesAt,
    major: bool,
    budget: &mut B,
) -> bool {
    use beamc_wasm_abi::{
        site_id, ROOT_BINARY_MATCH_BASE, ROOT_RAW_HEAP_PTR, ROOT_TAGGED_TERM, SITE_OLD_ROOTS,
    };

    // An unchanged suffix of frames with exclusively old or immediate roots
    // cannot reference this minor collection's from-space. The compiler
    // clears the bit when publishing updated frame roots. A fullsweep
    // invalidates the cache before relocating the old generation. GC stress
    // revisits deep stacks at every safepoint, where remembering the suffix
    // amortizes scanning. Keep ordinary minor GCs off this bookkeeping path.
    let cache = !B::STEPS && !major && crate::wasm::stress_gc();
    let mut suffix = Vec::new();
    let from = at.frame;
    let mut all = true;
    walk_site_frames_from(p, &from, |word, site, here| {
        if B::STEPS && !budget.go_on(c.copied) {
            (at.frame, all) = (here, false);
            return false;
        }
        let sp = here.sp;
        if cache && word & SITE_OLD_ROOTS != 0 {
            return false;
        }
        let header = sp as *mut FrameHeader;
        let real_frame = site.frame_bytes != 0
            && unsafe { site_id((*header).site) == site_id(word) };
        if major && real_frame {
            unsafe { (*header).site = site_id(word) };
        }
        let mut stable = cache && real_frame;
        for root in crate::program::site_roots(site) {
            let kind = match root.kind {
                ROOT_TAGGED_TERM => GcRootKind::TaggedTerm,
                ROOT_RAW_HEAP_PTR => GcRootKind::RawHeapPtr,
                ROOT_BINARY_MATCH_BASE => GcRootKind::BinaryMatchBase,
                _ => unreachable!("root kind validated at program registration"),
            };
            let slot = (sp + root.byte_offset as usize) as *mut u64;
            unsafe { scan_stack_root(c, slot, kind, rebase) };
            if stable {
                let bits = unsafe { *slot };
                let tagged = kind != GcRootKind::RawHeapPtr;
                let tag = bits & abi::TAG_PRIMARY_MASK;
                stable = if tagged {
                    (tag != abi::TAG_PRIMARY_BOXED && tag != abi::TAG_PRIMARY_LIST)
                        || c.is_old((bits - tag) as usize)
                } else {
                    bits == 0 || c.is_old(bits as usize)
                };
            }
        }
        if stable {
            suffix.push((header, word));
        } else {
            suffix.clear();
        }
        true
    });
    for (header, word) in suffix {
        unsafe { (*header).site = word | SITE_OLD_ROOTS };
    }
    all
}

// ------------------------------------------------------------------------------------------
// Stacktraces
// ------------------------------------------------------------------------------------------

/// Captures raw return addresses (native) or site ids (Wasm) for up to
/// `limit` compiled frames, walking no further than that.
pub fn capture_trace(p: &Process, limit: usize) -> Vec<usize> {
    let mut v = Vec::with_capacity(limit.min(64));
    capture_trace_into(p, limit, &mut v);
    v
}

fn capture_trace_into(p: &Process, limit: usize, v: &mut Vec<usize>) {
    v.clear();
    if p.ctx.saved_pc() == 0 || limit == 0 {
        return;
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        v.push(p.ctx.saved_pc());
        walk_frame_views_while(p, |e, sp, _| {
            if v.len() >= limit {
                return false;
            }
            let (ret, _) = next_frame(sp, e.frame_size());
            v.push(ret);
            true
        });
    }
    #[cfg(target_arch = "wasm32")]
    walk_site_frames(p, |site, _, _| {
        v.push(beamc_wasm_abi::site_id(site) as usize);
        v.len() < limit
    });
}

/// Records the raw trace of a new exception in `p.raw_trace`, reusing its buffer, bounded
/// by `erlang:system_flag(backtrace_depth, _)` like an ERTS stacktrace.
pub(crate) fn record_exception_trace(p: &mut Process) {
    let mut v = std::mem::take(&mut p.raw_trace);
    capture_trace_into(p, crate::bif_apps::backtrace_depth(), &mut v);
    p.raw_trace = v;
}

/// A symbolic frame `{Module, Function, Arity, Line}`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Frame {
    pub module: u32,
    pub function: u32,
    pub arity: u16,
    pub line: u32,
}

/// Resolves native return addresses or Wasm site ids. Native line tables can
/// unfold inlined (virtual) frames.
pub fn symbolize(pcs: &[usize]) -> Vec<Frame> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        with_code(|_, mods| symbolize_in(mods, pcs))
    }
    #[cfg(target_arch = "wasm32")]
    {
        pcs.iter()
            .filter_map(|&site| crate::program::site_desc(site))
            .map(|desc| Frame {
                module: desc.mod_atom,
                function: desc.fun_atom,
                arity: desc.arity as u16,
                line: desc.line,
            })
            .collect()
    }
}

/// Resolve the module through the same site table as Wasm stacktraces.
#[cfg(target_arch = "wasm32")]
pub(crate) fn module_at(site: usize) -> Option<u32> {
    crate::program::site_desc(site).map(|desc| desc.mod_atom)
}

/// Resolve the module through the same return-PC code map as native stacktraces.
#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn module_at(pc: usize) -> Option<u32> {
    with_code(|_, mods| {
        let address = pc.checked_sub(1)?;
        let m = module_for(mods, address)?;
        if let CodeTables::Static { pcln: PclnTable::Packed(lines), .. } = &m.tables {
            return lines.owner((address - m.base) as u32);
        }
        symbolize_in(mods, &[pc]).last().map(|frame| frame.module)
    })
}

#[cfg(not(target_arch = "wasm32"))]
fn symbolize_in(mods: &[Arc<RegisteredCodeModule>], pcs: &[usize]) -> Vec<Frame> {
    let mut out = Vec::new();
    for &pc in pcs {
        let Some(address) = pc.checked_sub(1) else {
            continue;
        };
        let Some(m) = module_for(mods, address) else {
            continue;
        };
        // Compiled safepoint rows are keyed by the exact return PC.
        // The preceding address selects the owning module and remains the
        // fallback for addresses without an exact stack map.
        let return_off = (pc - m.base) as u32;
        let off = if m.tables.stack_map_index(return_off).is_some() {
            return_off
        } else {
            (address - m.base) as u32
        };
        let Some(mut idx) = m.tables.line_index(off) else {
            continue;
        };
        for _ in 0..PCLN_INLINE_LIMIT {
            let Some((frame, parent)) = m.tables.line(idx) else {
                break;
            };
            out.push(frame);
            let Ok(parent) = usize::try_from(parent) else {
                break;
            };
            idx = parent;
        }
    }
    out
}

/// Builds the Erlang stacktrace term `[{M, F, A, [{line, L}]}]`.
pub fn build_stacktrace<A: TermAlloc + ?Sized>(a: &mut A, pcs: &[usize]) -> Eterm {
    // Inlined calls unfold into extra frames: the depth bounds the symbolic trace.
    build_stacktrace_limited(a, pcs, crate::bif_apps::backtrace_depth())
}

/// [`build_stacktrace`] keeping at most `limit` symbolic frames.
pub fn build_stacktrace_limited<A: TermAlloc + ?Sized>(
    a: &mut A,
    pcs: &[usize],
    limit: usize,
) -> Eterm {
    let mut frames = symbolize(pcs);
    frames.truncate(limit);
    let line = crate::atom!("line");
    let mut terms = Vec::with_capacity(frames.len());
    for f in frames {
        let lt = heap::make_tuple(a, &[line, Eterm::small(f.line as i64)]);
        let loc = heap::make_list(a, &[lt]);
        terms.push(heap::make_tuple(
            a,
            &[
                Eterm::from_atom(f.module),
                Eterm::from_atom(f.function),
                Eterm::small(f.arity as i64),
                loc,
            ],
        ));
    }
    heap::make_list(a, &terms)
}

/// Heap words currently reachable is not tracked; this reports allocation footprint.
pub fn heap_object_words(t: Eterm) -> usize {
    if t.is_boxed() {
        1 + header_arity(t.header())
    } else if t.is_cons() {
        2
    } else {
        0
    }
}

/// Subtag of a boxed term (debug helper).
pub fn subtag_of(t: Eterm) -> u64 {
    header_subtag(t.header())
}

#[cfg(test)]
mod mailbox_collection_tests {
    use super::*;
    use crate::heap::OwnedTerm;
    use crate::mailbox::MessageQueueData;
    use crate::process::{Entry, MIN_HEAP_SIZE};

    fn test_process() -> Process {
        Process::new(
            1,
            Entry::Rust(None),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        )
    }

    fn message(id: i64) -> OwnedTerm {
        OwnedTerm::build(|heap| {
            let nested = heap::make_tuple(heap, &[Eterm::small(id), Eterm::NIL]);
            heap::make_tuple(heap, &[nested])
        })
    }

    /// When the growth-sized to-space cannot be allocated, the collection takes the exact
    /// size its copy needs, and the data survives.
    #[test]
    fn a_collection_takes_the_exact_space_when_the_growth_space_fails() {
        let mut p = test_process();
        let mut list = Eterm::NIL;
        for i in 0..50_000 {
            list = heap::make_list_with_tail(&mut p, &[Eterm::small(i)], list);
        }
        p.roots.push(list);
        // The second fullsweep is sized from the first one's live words: all of it in young.
        collect(&mut p, 0, true);
        collect(&mut p, 0, true);
        assert!(p.heap.survivors.is_empty() && p.heap.last_live >= 100_000);
        let before = (p.ctx.heap_top() as usize - p.heap.young.start() as usize) / 8;
        let exact = next_heap_size(p.heap.min_heap.max(before));
        assert!(next_heap_size(2 * p.heap.last_live) > exact, "growth asks for more");
        crate::fatal::fail_next::arm((exact + 1) * 8);
        collect(&mut p, 0, true);
        assert_eq!(p.heap.young.words(), exact);
        let mut t = p.roots[0];
        for i in (0..50_000).rev() {
            assert_eq!(t.head(), Eterm::small(i));
            t = t.tail();
        }
        assert!(t.is_nil());
    }

    /// `youngLo <= heap register` (`MachEv.Separated`, RT-YOUNG-BELOW-TOP): the young block
    /// starts at or below the heap top at process creation, after allocation, and after every
    /// minor and major collection (with garbage, survivors, promotion and growth).
    #[test]
    fn the_young_block_starts_at_or_below_the_heap_top() {
        let below = |p: &Process| p.heap.young.start() as usize <= p.ctx.heap_top() as usize;
        let mut p = test_process();
        assert!(below(&p), "at process creation");
        let mut kept = Eterm::NIL;
        for round in 0..8 {
            let mut garbage = Eterm::NIL;
            for i in 0..20_000 {
                garbage = heap::make_list_with_tail(&mut p, &[Eterm::small(i)], garbage);
                if i % 4 == 0 {
                    kept = heap::make_list_with_tail(&mut p, &[Eterm::small(i)], kept);
                }
            }
            let _ = garbage;
            assert!(below(&p), "after allocation, round {round}");
            p.roots.push(kept);
            let major = round % 3 == 2;
            collect(&mut p, 0, major);
            assert!(below(&p), "after a collection (major: {major}), round {round}");
            kept = p.roots.pop().unwrap();
        }
        // a collection that must grow the heap
        p.roots.push(kept);
        let words = p.heap.young.words();
        collect(&mut p, 1 << 20, false);
        assert!(p.heap.young.words() > words, "the collection grew the young block");
        assert!(below(&p), "after a growing collection");
    }

    /// The off-heap words and the refc binaries lie apart from the young generation
    /// `[youngLo, heap_limit)`, the process stack and `ctx` (`MachEv.OffSeparated` /
    /// `MachEv.BinsSeparated`, `RangeApart`; RT-OFF-APART-YOUNG): every word of the old generation, of the overflow, survivor and
    /// attached fragments and of the queued messages' fragments, and each refc binary's
    /// `RcBinary` record and payload, at process creation, after allocation (with overflow),
    /// after messages arrive, and after every minor, major and growing collection.
    #[test]
    fn off_heap_words_and_refc_binaries_lie_apart_from_the_young_generation() {
        use crate::binary::RcBinary;
        use core::mem::{offset_of, size_of};
        fn check(p: &mut Process, when: &str) -> usize {
            let lo = p.heap.young.start() as usize;
            let hi = p.ctx.heap_limit() as usize;
            assert!(lo <= hi, "{when}: youngLo above heap_limit");
            // `RangeApart`: apart from the young generation, the process stack and every ctx word
            // (here the whole `ProcessCtx`).
            let ctx = &p.ctx as *const crate::process::ProcessCtx as usize;
            let (slo, shi) = (p.stack_lo(), p.stack_hi());
            assert!(slo < shi, "{when}: no process stack");
            let banned = [
                ("the young generation", lo, hi),
                ("the process stack", slo, shi),
                ("ctx", ctx, ctx + size_of::<crate::process::ProcessCtx>()),
            ];
            let apart = |a: usize, b: usize| banned.iter().find(|&&(_, x, y)| !(b <= x || y <= a)).map(|&(w, _, _)| w);
            let mut ranges: Vec<(&str, usize, usize)> = Vec::new();
            if let Some(old) = p.heap.old.as_ref() {
                ranges.push(("old generation", old.start() as usize, old.end() as usize));
            }
            for (a, b) in p.heap.frags.ranges() {
                ranges.push(("attached fragment", a, b));
            }
            for (a, b) in p.heap.overflow.ranges() {
                ranges.push(("overflow", a, b));
            }
            for f in &p.heap.survivors {
                for (a, b) in f.ranges() {
                    ranges.push(("survivor fragment", a, b));
                }
            }
            let mut msgs = Vec::new();
            let mut mso: Vec<*mut u64> = p.heap.mso.iter().chain(p.heap.old_mso.iter()).copied().collect();
            for f in [&p.heap.frags, &p.heap.overflow].into_iter().chain(p.heap.survivors.iter()) {
                mso.extend(f.offheap());
            }
            p.mbox.visit_messages(|m| {
                msgs.extend(m.frag.ranges());
                mso.extend(m.frag.offheap());
            });
            for (a, b) in msgs {
                ranges.push(("message fragment", a, b));
            }
            for (what, a, b) in &ranges {
                assert!(a <= b, "{when}: {what} [{a:#x}, {b:#x})");
                assert_eq!(apart(*a, *b), None, "{when}: {what} [{a:#x}, {b:#x})");
            }
            let mut rcs = 0;
            for obj in mso {
                if header_subtag(unsafe { *obj }) != abi::HDR_REFC_BIN {
                    continue;
                }
                let rc = Eterm::make_boxed(obj).word(1) as usize;
                let len = unsafe { *((rc + offset_of!(RcBinary, len)) as *const u64) } as usize;
                let data = unsafe { *((rc + offset_of!(RcBinary, data)) as *const u64) } as usize;
                assert_eq!(apart(rc, rc + size_of::<RcBinary>()), None, "{when}: RcBinary record {rc:#x}");
                assert_eq!(apart(data, data + len), None, "{when}: payload [{data:#x}, +{len})");
                rcs += 1;
            }
            rcs
        }
        let mut p = test_process();
        check(&mut p, "at process creation");
        let mut seen = 0;
        let mut kept = Eterm::NIL;
        for round in 0..8 {
            for i in 0..4_000 {
                let garbage = heap::make_list(&mut p, &[Eterm::small(i)]);
                let _ = garbage;
                if i % 100 == 0 {
                    let b = heap::make_binary(&mut p, &[i as u8; 200]);
                    kept = heap::make_list_with_tail(&mut p, &[b], kept);
                }
            }
            for id in 0..4 {
                p.mbox.push(
                    OwnedTerm::build(|h| {
                        let b = heap::make_binary(h, &[id as u8; 300]);
                        heap::make_tuple(h, &[Eterm::small(id), b])
                    }),
                    false,
                );
            }
            seen += check(&mut p, &format!("after allocation and messages, round {round}"));
            p.roots.push(kept);
            let major = round % 3 == 2;
            collect(&mut p, 0, major);
            seen += check(&mut p, &format!("after a collection (major: {major}), round {round}"));
            kept = p.roots.pop().unwrap();
        }
        // allocation past the young block goes to the overflow fragment
        let free = (p.ctx.heap_limit() as usize - p.ctx.heap_top() as usize) / 8;
        let big = heap::make_tuple(&mut p, &vec![Eterm::small(7); free + 64]);
        assert!(p.heap.overflow.used_words() > 0, "the tuple went to the overflow fragment");
        check(&mut p, "with an overflow fragment");
        p.roots.push(kept);
        p.roots.push(big);
        let words = p.heap.young.words();
        collect(&mut p, 1 << 20, false);
        assert!(p.heap.young.words() > words, "the collection grew the young block");
        seen += check(&mut p, "after a growing collection");
        assert!(seen > 0, "no refc binary was checked");
    }

    #[test]
    fn fullsweep_after_promotion_fits_old_data_in_one_pass() {
        // A long-lived list promoted to the old generation, then a fullsweep: its to-space
        // must be sized for the old data too, not just the (tiny) young live set of the
        // last minor collection, or the copy spills into survivor fragments.
        let mut p = test_process();
        let mut list = Eterm::NIL;
        for i in 0..50_000 {
            list = heap::make_list_with_tail(&mut p, &[Eterm::small(i)], list);
        }
        p.roots.push(list);
        collect(&mut p, 0, false);
        collect(&mut p, 0, false);
        assert!(
            p.heap.old_used_words() >= 100_000,
            "list promoted to the old generation"
        );
        assert!(
            p.heap.last_live < 1_000,
            "young live set is small after promotion"
        );
        let evacuation_words = p.heap.old_used_words() + p.heap.last_live;
        collect(&mut p, 0, true);
        assert!(p.heap.survivors.is_empty(), "fullsweep spilled its copy");
        assert!(p.heap.old.is_none());
        assert_eq!(p.heap.young.words(), next_heap_size(evacuation_words));
        let mut t = p.roots[0];
        for i in (0..50_000).rev() {
            assert_eq!(t.head(), Eterm::small(i));
            t = t.tail();
        }
        assert!(t.is_nil());
    }

    /// A heap whose next minor collection leaves an old-to-young edge in an old generation
    /// with room to spare. `roots[1]`, a tuple that already survived once, is promoted and
    /// points to `roots[2]`, a new 100-cell list that the same pass evacuates to young
    /// to-space as a root; the collector then retries as a fullsweep. A 20,000-cell list
    /// promoted earlier (`roots[0]`) sized the old generation, so a later minor collection
    /// would not need a fullsweep to promote the small list.
    fn old_to_young_edge_process() -> Process {
        let mut p = test_process();
        let big = heap::make_list(&mut p, &vec![Eterm::TRUE; 20_000]);
        p.roots.push(big);
        collect(&mut p, 0, false);
        collect(&mut p, 0, false);
        assert!(p.heap.old.is_some(), "the big list was promoted");
        let parent = heap::make_tuple(&mut p, &[Eterm::NIL]);
        p.roots.push(parent);
        collect(&mut p, 0, false);
        let cells: Vec<Eterm> = (0..100).map(Eterm::small).collect();
        let list = heap::make_list(&mut p, &cells);
        unsafe { *p.roots[1].boxed_ptr().add(1) = list.0 };
        p.roots.push(list);
        p
    }

    /// Whether `roots[1]` is in the old generation and its list in young space.
    fn has_old_to_young_edge(p: &Process) -> bool {
        let old = p.heap.old.as_ref().expect("old generation");
        let young = &p.heap.young;
        let parent = p.roots[1].boxed_ptr();
        let child = p.roots[1].word_term(0).cons_ptr();
        (old.start()..old.end()).contains(&parent) && (young.start()..young.end()).contains(&child)
    }

    /// Drops the list's own root (only the old parent keeps it), collects as asked for
    /// minor, and checks that the list survived through its old parent.
    fn collect_and_check_through_old_parent(p: &mut Process) {
        p.roots.truncate(2);
        let free_old = p.heap.old.as_ref().map(|b| (b.end() as usize - p.heap.old_top) / 8);
        assert!(free_old.unwrap_or(0) >= 1_000, "a minor collection could promote the list");
        collect(p, 0, false);
        assert!(p.heap.old.is_none(), "a fullsweep ran");
        let mut t = p.roots[1].word_term(0);
        for i in 0..100 {
            assert_eq!(t.head(), Eterm::small(i));
            t = t.tail();
        }
        assert!(t.is_nil());
    }

    #[test]
    fn a_max_heap_kill_after_a_minor_pass_left_old_to_young_edges_forces_a_fullsweep() {
        use crate::max_heap::{MaxHeap, KILL};
        // The smallest cap that admits the minor pass refuses its fullsweep retry.
        let mut cap = 1_000usize;
        let mut p = loop {
            assert!(cap < 1 << 24, "no cap admits the minor pass and refuses the retry");
            let mut p = old_to_young_edge_process();
            let gcs = p.heap.gc_count;
            p.max_heap = MaxHeap::from_raw(cap as u64 | KILL);
            collect(&mut p, 0, false);
            if p.heap.gc_count == gcs + 1 {
                break p;
            }
            cap += cap / 16;
        };
        assert!(p.pending_exit.is_some(), "killed by max_heap_size");
        assert!(has_old_to_young_edge(&p), "the minor pass left an old-to-young edge");
        // Lift the cap so that a minor collection could run.
        p.max_heap = MaxHeap::from_raw(0);
        collect_and_check_through_old_parent(&mut p);
    }

    #[test]
    fn collection_releases_a_stale_young_reservation() {
        let mut p = test_process();
        let old_root = heap::make_list(&mut p, &vec![Eterm::TRUE; 50_000]);
        p.roots.push(old_root);
        collect(&mut p, 0, true);
        assert!(p.heap.last_live >= 100_000);

        let young_root = heap::make_list(&mut p, &[Eterm::FALSE; 3]);
        p.roots[0] = young_root;
        let need = 1_000;
        collect(&mut p, need, false);

        #[cfg(not(target_arch = "wasm32"))]
        assert!(p.heap.young.words() <= YOUNG_ADAPT_MAX);
        assert!(p.heap_free() >= need);
        assert_eq!(p.ctx.heap_limit(), p.heap.young.end());
        assert_eq!(p.roots[0].proper_list_len(), Some(3));
        assert!(p.roots[0].list_iter().all(|term| term == Eterm::FALSE));
    }

    #[test]
    fn exception_traces_reuse_the_raw_trace_buffer() {
        let mut p = test_process();
        p.raw_trace = Vec::with_capacity(32);
        p.raw_trace.extend([1, 2, 3]);
        let buffer = p.raw_trace.as_ptr();
        // No compiled frames (`saved_pc == 0`): an empty trace in the same allocation.
        record_exception_trace(&mut p);
        assert!(p.raw_trace.is_empty());
        assert_eq!(p.raw_trace.as_ptr(), buffer);
        assert!(p.raw_trace.capacity() >= 32);
        assert!(capture_trace(&p, 0).is_empty());
    }

    #[test]
    fn initial_old_heap_does_not_inherit_a_large_young_reservation() {
        let mut p = test_process();
        let list = heap::make_list(&mut p, &[Eterm::small(1), Eterm::small(2)]);
        p.roots.push(list);
        collect(&mut p, 100_000, true);
        assert!(p.heap.young.words() >= 100_000);

        collect(&mut p, 0, false);
        let old = p.heap.old.as_ref().expect("promoted live list");
        assert_eq!(old.words(), p.heap.min_heap);
        assert_eq!(p.roots[0].head(), Eterm::small(1));
        assert_eq!(p.roots[0].tail().head(), Eterm::small(2));
    }

    #[test]
    fn minor_mailbox_prefix_survives_unlink_and_is_revisited_on_fullsweep() {
        let mut p = test_process();
        for id in 0..256 {
            p.mbox.push(message(id), id < 16);
        }
        collect(&mut p, 0, false);
        collect(&mut p, 0, false);
        let old: Vec<_> = p.mbox.terms().collect();
        let mut visited = 0;
        p.mbox.visit_roots(|_| {
            visited += 1;
            false
        });
        assert_eq!(visited, 0, "all messages are stable after promotion");
        p.mbox.reset();
        for _ in 0..80 {
            assert!(p.mbox.peek().is_some());
            p.mbox.advance();
        }
        assert!(p.mbox.peek().is_some());
        assert_eq!(p.mbox.remove().expect("middle message").term, old[80]);
        p.mbox.push(message(256), false);
        p.mbox.push(message(257), true);
        for _ in 0..3 {
            collect(&mut p, 0, false);
        }
        let expected: Vec<_> = (0..16).chain([257]).chain(16..80).chain(81..=256).collect();
        let ids = |p: &Process| {
            p.mbox
                .terms()
                .map(|term| term.word_term(0).word_term(0).small_value())
                .collect::<Vec<_>>()
        };
        assert_eq!(ids(&p), expected);
        collect(&mut p, 0, true);
        assert_eq!(ids(&p), expected);
        let mut visited = 0;
        p.mbox.visit_roots(|_| {
            visited += 1;
            false
        });
        assert_eq!(visited, expected.len());
    }

    /// What `process_flag(message_queue_data, _)` finds in the queue it leaves where it is, whatever
    /// lane it is in, and a collection keeps it; what comes while the queue is `off_heap` is its own.
    #[test]
    fn a_switch_of_the_mailbox_copies_nothing() {
        let id = |term: Eterm| term.word_term(0).word_term(0).small_value();
        for collected in [false, true] {
            let mut p = test_process();
            for n in 0..64 {
                p.mbox.push(message(n), n < 8);
            }
            if collected {
                collect(&mut p, 0, false);
            }
            let before: Vec<_> = p.mbox.terms().collect();
            let mut expected: Vec<_> = (0..64).collect();
            for round in 0..4 {
                let data = [MessageQueueData::OffHeap, MessageQueueData::OnHeap][round % 2];
                p.mbox.set_data(data);
                if round == 0 {
                    assert_eq!(p.mbox.terms().collect::<Vec<_>>(), before, "the messages did not move");
                    // The nodes at the ends are no messages.
                    assert_eq!((p.mbox.len(), p.mbox.prio_len()), (64, 8));
                }
                let n = 100 + round as i64;
                p.mbox.push(message(n), false);
                expected.push(n);
                let own = p.mbox.terms().last().unwrap();
                for major in [false, false, true, false] {
                    collect(&mut p, 0, major);
                    assert_eq!(p.mbox.terms().map(id).collect::<Vec<_>>(), expected);
                }
                if data == MessageQueueData::OffHeap {
                    assert_eq!(p.mbox.terms().last(), Some(own), "no collection moves it");
                }
                // One from the middle of either lane, by way of the last of the priority lane.
                for skipped in [7 - round, 20] {
                    p.mbox.reset();
                    for _ in 0..skipped {
                        p.mbox.peek().unwrap();
                        p.mbox.advance();
                    }
                    p.mbox.peek().unwrap();
                    let got = p.mbox.remove().unwrap();
                    assert_eq!(id(got.term), expected.remove(skipped));
                }
            }
            p.mbox.reset();
            while p.mbox.peek().is_some() {
                assert_eq!(id(p.mbox.remove().unwrap().term), expected.remove(0));
            }
            assert!(expected.is_empty());
        }
    }

    #[test]
    fn mailbox_storage_changes_invalidate_the_old_prefix() {
        let mut p = test_process();
        p.mbox.push(message(42), false);
        collect(&mut p, 0, false);
        collect(&mut p, 0, false);
        p.mbox.set_data(MessageQueueData::OffHeap);
        collect(&mut p, 0, true);
        p.mbox.set_data(MessageQueueData::OnHeap);
        collect(&mut p, 0, false);
        let term = p.mbox.peek().expect("message after switching");
        assert_eq!(term.word_term(0).word_term(0), Eterm::small(42));
        assert_eq!(p.mbox.remove().expect("message").term, term);
    }

    #[test]
    fn promoted_parent_with_a_younger_child_forces_a_safe_fullsweep() {
        let mut p = test_process();
        let parent = heap::make_tuple(&mut p, &[Eterm::NIL]);
        p.heap.high_water = p.ctx.heap_top() as usize;
        let child = heap::make_tuple(&mut p, &[Eterm::small(42)]);
        // Deliberately manufacture a mixed-age reference where another root forwards `child`
        // into young to-space before `parent` is scanned in old-gen, verifying the safety-net
        // fullsweep rescan still fires.
        unsafe { *parent.boxed_ptr().add(1) = child.0 };
        p.roots.push(child);
        p.mbox.push(
            OwnedTerm {
                term: parent,
                frag: HeapFrag::new(),
            },
            false,
        );
        collect(&mut p, 0, false);
        assert_eq!(p.heap.gc_count, 2);
        assert!(p.heap.old.is_none());
        p.roots.clear();
        collect(&mut p, 0, false);
        let live = p.mbox.peek().expect("live composite message");
        assert_eq!(live.word_term(0).word_term(0), Eterm::small(42));
    }

    #[test]
    fn promotion_space_exhaustion_detects_an_old_to_young_edge() {
        let mut source = HeapFrag::with_capacity(8);
        let child = heap::make_tuple(&mut source, &[Eterm::small(42)]);
        let parent = heap::make_tuple(&mut source, &[child]);
        let (base, words) = source.chunk(0).expect("allocated source chunk");
        let old = Block::new(2);
        let block = Block::new(8);
        let top = block.start();
        let end = block.end();
        let mut c = Collector {
            from: Vec::new(),
            from_start: 0,
            from_bytes: 0,
            last_from_start: 0,
            last_from_bytes: 0,
            last_from_promote: false,
            last_from2_start: 0,
            last_from2_bytes: 0,
            last_from2_promote: false,
            promote_limit: base as usize + words * 8,
            young_start: base as usize,
            young_bytes: words * 8,
            to_start: top as usize,
            to: ToSpace {
                block,
                top,
                end,
                spill: HeapFrag::new(),
            mso: crate::heap::FragMso::Empty,
            },
            old_top: old.start(),
            old_end: old.end(),
            old_start: old.start() as usize,
            old_has_young: false,
            copied: 0,
            retired: None,
            steps: false,
            wide: Vec::new(),
        };
        let mut scan = c.scan_start();
        let mut root = parent.0;
        c.evacuate(&mut root);
        assert!(c.stable_root(Eterm(root)));
        c.scan(&mut scan, &mut Whole);
        assert!(c.old_has_young, "promotion of the child required fallback");
        let child = Eterm(root).word_term(0);
        assert!(!c.stable_root(child));
        assert_eq!(child.word_term(0), Eterm::small(42));
    }

    #[test]
    fn promoted_parent_promotes_young_child_directly_into_old_without_rescan() {
        let mut young = HeapFrag::new();
        let mut frag = HeapFrag::new();
        // Place parent below promote_limit, young_child above promote_limit, and frag_child
        // in an attached `promote = false` fragment (exercising `last_from_*`).
        let parent = heap::make_tuple(&mut young, &[Eterm::NIL, Eterm::NIL]);
        let young_child = heap::make_tuple(&mut young, &[Eterm::small(99)]);
        let frag_child = heap::make_tuple(&mut frag, &[Eterm::small(123)]);
        unsafe {
            *parent.boxed_ptr().add(1) = young_child.0;
            *parent.boxed_ptr().add(2) = frag_child.0;
        }
        let child_ptr = young_child.boxed_ptr();
        let (base, words) = young.chunks_info()[0];
        let (fbase, fwords) = frag.chunks_info()[0];
        let from = vec![(fbase as usize, fbase as usize + fwords * 8, false)];
        let old = Block::new(16);
        let block = Block::new(8);
        let top = block.start();
        let end = block.end();
        let mut c = Collector {
            from_start: from[0].0,
            from_bytes: from[0].1 - from[0].0,
            last_from_start: from[0].0,
            last_from_bytes: from[0].1 - from[0].0,
            last_from_promote: false,
            last_from2_start: 0,
            last_from2_bytes: 0,
            last_from2_promote: false,
            from,
            promote_limit: child_ptr as usize, // parent < promote_limit, young_child >= promote_limit
            young_start: base as usize,
            young_bytes: words * 8,
            to_start: top as usize,
            to: ToSpace {
                block,
                top,
                end,
                spill: HeapFrag::new(),
            mso: crate::heap::FragMso::Empty,
            },
            old_top: old.start(),
            old_end: old.end(),
            old_start: old.start() as usize,
            old_has_young: false,
            copied: 0,
            retired: None,
            steps: false,
            wide: Vec::new(),
        };
        let mut scan = c.scan_start();
        let mut root = parent.0;
        c.evacuate(&mut root);
        assert!(c.stable_root(Eterm(root)));
        c.scan(&mut scan, &mut Whole);
        assert!(
            !c.old_has_young,
            "unforwarded young and frag children of promoted parent should promote straight into old"
        );
        let yc = Eterm(root).word_term(0);
        let fc = Eterm(root).word_term(1);
        assert!(c.stable_root(yc));
        assert!(c.stable_root(fc));
        assert_eq!(yc.word_term(0), Eterm::small(99));
        assert_eq!(fc.word_term(0), Eterm::small(123));
    }

    #[test]
    fn compute_new_old_words_respects_small_and_local_ladder_boundaries() {
        use crate::process::{LOCAL_LADDER_MAX_WORDS, SMALL_LADDER_MAX_WORDS};

        // Small-block tier stays <= SMALL_LADDER_MAX_WORDS (10_946).
        assert_eq!(compute_new_old_words(10_946, 233, 0, 233), SMALL_LADDER_MAX_WORDS);
        // Crossing above SMALL_LADDER_MAX_WORDS enters mapped tier with 2x headroom inside local pool.
        assert_eq!(compute_new_old_words(10_947, 233, 0, 233), 28_657);
        // 60_696 * 2 = 121_392 <= LOCAL_LADDER_MAX_WORDS (121_393) -> stays on SIZES[13].
        assert_eq!(compute_new_old_words(60_696, 233, 0, 233), LOCAL_LADDER_MAX_WORDS);
        // 60_697 * 2 = 121_394 > 121_393 -> capped at LOCAL_LADDER_MAX_WORDS (never jumps to 196_418).
        assert_eq!(compute_new_old_words(60_697, 233, 0, 233), LOCAL_LADDER_MAX_WORDS);
        assert_eq!(compute_new_old_words(121_393, 233, 0, 233), LOCAL_LADDER_MAX_WORDS);
        // Above LOCAL_LADDER_MAX_WORDS, 1x promote_bound itself requires SIZES[14] (196_418).
        assert_eq!(compute_new_old_words(121_394, 233, 0, 233), 196_418);
    }

    #[test]
    fn speculative_old_headroom_falls_back_to_1x_under_max_heap_size() {
        let mut p = test_process();
        // Live data ~1_000 words -> promote_bound ~1_001, 1x old = 1_597, 2x speculative old = 2_584.
        let elems: Vec<Eterm> = (0..1_000).map(Eterm::small).collect();
        let tup = heap::make_tuple(&mut p, &elems);
        p.roots.push(tup);
        // Pass 1: move survivors into young and set high_water & last_live (~1_001 words).
        collect(&mut p, 0, false);
        assert!(p.heap.old.is_none());
        // Advance slice so `adapt_young_target` does not grow young_target on the second GC.
        p.context_switches += 1;
        let coexisting = p.max_heap.base_words(&p) + next_heap_size(2 * p.heap.last_live);
        let one_x_old = next_heap_size(p.heap.last_live); // 1_597
        let two_x_old = next_heap_size(p.heap.last_live * 2); // 2_584
        assert!(two_x_old > one_x_old);
        // Set max_heap_size so coexisting + 1x_old fits, while coexisting + 2x_old would exceed it.
        let limit = coexisting + one_x_old;
        crate::max_heap::process_flag(&mut p, Eterm::small(limit as i64)).expect("set max_heap");
        collect(&mut p, 0, false);
        assert!(
            p.pending_exit.is_none(),
            "speculative 2x old headroom must fall back to 1x instead of triggering max_heap_size kill"
        );
        let old = p.heap.old.as_ref().expect("old generation allocated at 1x");
        assert_eq!(old.words(), one_x_old);
    }

    #[test]
    fn narrowed_collection_clears_unevacuated_x_regs() {
        let mut p = test_process();
        let live = heap::make_tuple(&mut p, &[Eterm::small(1)]);
        let dead = heap::make_tuple(&mut p, &[Eterm::small(2)]);
        p.ctx.x_regs[0] = live.0;
        p.ctx.x_regs[10] = dead.0;
        p.live_x = 1;
        collect(&mut p, 0, false);
        p.live_x = abi::CTX_X_REG_COUNT;
        assert_eq!(Eterm(p.ctx.x_regs[0]).word_term(0), Eterm::small(1));
        assert_eq!(p.ctx.x_regs[10], Eterm::NIL.0);
        // Subsequent fullsweep with default live_x must stay safe.
        collect(&mut p, 0, true);
        assert_eq!(Eterm(p.ctx.x_regs[0]).word_term(0), Eterm::small(1));
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn collect_at_suspend_ignores_stale_x_regs_and_defers_opaque_states() {
        let fake_base = 0x7000_0000usize;
        register_code_module(CodeModule {
            name: crate::atom::atom("suspend_test"),
            base: fake_base,
            len: 64,
            stack_maps: vec![StackMapEntry {
                pc_offset: 16,
                frame_size: 0,
                roots: Vec::new(),
            }],
            pcln: Vec::new(),
        });
        let mut p = Process::new(
            2,
            Entry::Compiled(fake_base),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        );
        p.started = true;
        // Allocate a tuple whose interior payload word looks like a huge bogus boxed header.
        let holder = heap::make_tuple(&mut p, &[Eterm(0x00ff_ffff_ffff_0000)]);
        let bogus_ptr = unsafe { holder.boxed_ptr().add(1) };
        let bogus_boxed = Eterm::make_boxed(bogus_ptr).0;

        // 1. Suspended in receive wait with mapped stack: must clear stale x_regs[10].
        p.yield_reason = crate::process::Y_WAIT;
        p.set_resume_fn(crate::exports::beamrt_recv_wait as *const () as usize);
        p.resume_args = [Eterm::small(1000).0, 0, 0];
        p.ctx.set_saved_pc(fake_base + 16);
        p.ctx.set_saved_sp(p.stack_hi() - 64);
        p.live_x = abi::CTX_X_REG_COUNT;
        p.ctx.x_regs[10] = bogus_boxed;
        assert_eq!(collect_at_suspend(&mut p, true), Collected::Now);
        assert_eq!(p.ctx.x_regs[10], Eterm::NIL.0);

        // 2. Suspended in hibernate/0 via erlang:apply/3: preserves x_regs[0..3] and clears stale x_regs[10].
        let holder2 = heap::make_tuple(&mut p, &[Eterm(0x00ff_ffff_ffff_0000)]);
        let kept = heap::make_tuple(&mut p, &[Eterm::small(7)]);
        p.hibernating = true;
        p.set_resume_fn(crate::exports::beamrt_apply_mfa as *const () as usize);
        p.resume_args = [crate::atom!("erlang").0, crate::atom!("apply").0, 3];
        p.ctx.x_regs[0] = crate::atom!("erlang").0;
        p.ctx.x_regs[1] = crate::atom!("hibernate").0;
        p.ctx.x_regs[2] = kept.0;
        p.ctx.x_regs[10] = Eterm::make_boxed(unsafe { holder2.boxed_ptr().add(1) }).0;
        assert_eq!(collect_at_suspend(&mut p, true), Collected::Now);
        assert_eq!(Eterm(p.ctx.x_regs[2]).word_term(0), Eterm::small(7));
        assert_eq!(p.ctx.x_regs[10], Eterm::NIL.0);
        p.hibernating = false;

        // 3. Opaque helper continuation: must defer instead of collecting unsafely.
        p.yield_reason = crate::process::Y_WAIT;
        p.set_resume_fn(0xdead_beef);
        p.ctx.x_regs[10] = Eterm::make_boxed(unsafe { holder2.boxed_ptr().add(1) }).0;
        let before_gc = p.heap.gc_count;
        assert_eq!(collect_at_suspend(&mut p, true), Collected::Later);
        assert_eq!(p.heap.gc_count, before_gc);
        assert_eq!(p.ctx.heap_limit(), p.ctx.heap_top());
    }

    #[test]
    fn generational_mso_promotes_sweeps_and_releases() {
        let mut p = test_process();
        let b1 = heap::make_binary(&mut p, &[0xABu8; 128]);
        let b2 = heap::make_binary(&mut p, &[0xCDu8; 128]);
        p.ctx.x_regs[0] = b1.0;
        p.ctx.x_regs[1] = b2.0;
        p.live_x = 2;
        assert_eq!(p.heap.mso.len(), 2);
        assert!(p.heap.old_mso.is_empty());

        // 1st minor GC: survivors stay young below high_water.
        collect(&mut p, 0, false);
        assert_eq!(p.heap.mso.len(), 2);
        assert!(p.heap.old_mso.is_empty());
        assert_eq!(p.heap.binary_words(), 32);

        // 2nd minor GC: survivors below high_water promote into old + old_mso.
        collect(&mut p, 0, false);
        assert!(p.heap.mso.is_empty());
        assert_eq!(p.heap.old_mso.len(), 2);
        assert_eq!(p.heap.old_bin_vheap_words, 32);
        assert_eq!(p.heap.binary_words(), 32);
        assert_eq!(crate::binary::as_bytes(Eterm(p.ctx.x_regs[0])).unwrap(), &[0xABu8; 128]);
        assert_eq!(crate::binary::as_bytes(Eterm(p.ctx.x_regs[1])).unwrap(), &[0xCDu8; 128]);

        // 3rd minor GC with a fresh young refc binary: old_mso stays intact, young mso tracks b3.
        let b3 = heap::make_binary(&mut p, &[0xEFu8; 128]);
        p.ctx.x_regs[2] = b3.0;
        p.live_x = 3;
        collect(&mut p, 0, false);
        assert_eq!(p.heap.old_mso.len(), 2);
        assert_eq!(p.heap.mso.len(), 1);
        assert_eq!(p.heap.old_bin_vheap_words, 32);
        assert_eq!(p.heap.binary_words(), 48);

        // Drop one old-gen refc binary (x[0]) and the young one (x[2]); major GC sweeps both.
        p.ctx.x_regs[0] = Eterm::NIL.0;
        p.ctx.x_regs[2] = Eterm::NIL.0;
        collect(&mut p, 0, true);
        assert!(p.heap.old_mso.is_empty());
        assert_eq!(p.heap.old_bin_vheap_words, 0);
        assert_eq!(p.heap.mso.len(), 1);
        assert_eq!(p.heap.binary_words(), 16);
        assert_eq!(crate::binary::as_bytes(Eterm(p.ctx.x_regs[1])).unwrap(), &[0xCDu8; 128]);

        // Promote b2 back to old_mso, then verify that a heap lets go of both generations with it.
        collect(&mut p, 0, false);
        collect(&mut p, 0, false);
        let b4 = heap::make_binary(&mut p, &[0x12u8; 128]);
        assert_eq!((p.heap.mso.len(), p.heap.old_mso.len()), (1, 1));
        let (mut held, mut records) = (HeapFrag::new(), Vec::new());
        for binary in [Eterm(p.ctx.x_regs[1]), b4] {
            let rc = unsafe { heap::offheap_of(binary.boxed_ptr()).cast::<crate::binary::RcBinary>() };
            unsafe { crate::binary::RcBinary::inc(rc) };
            let _ = heap::make_refc_binary(&mut held, rc, 128);
            records.push(rc);
        }
        let counts = || records.iter().map(|&rc| unsafe { crate::binary::RcBinary::refcount(rc) }).collect::<Vec<_>>();
        assert_eq!(counts(), [2, 2]);
        p.heap = crate::process::ProcHeap::released();
        assert_eq!(counts(), [1, 1]);
    }

    /// Binaries that live through two minors are promoted and then die in the old
    /// generation, while only minors run (a process that buffers received chunks into
    /// blocks). The old generation's binaries must still be swept once they exceed the old
    /// budget: minors count promotions but never check them for liveness, so they must not
    /// raise the budget the major is measured against (OTP `erl_gc.c`: `bin_old_vheap_sz`
    /// changes only on fullsweep, and a minor runs only while `bin_old_vheap_sz >
    /// bin_old_vheap`). Before, each minor set the budget to 1.5 × (old + young) and the
    /// dead old binaries were never swept: 50 such blocks left 50 × 64 KiB in `old_mso`.
    #[test]
    fn minors_alone_never_raise_the_old_binary_budget() {
        let mut p = test_process();
        const BYTES: usize = 64 << 10;
        let budget = crate::process::MIN_BIN_VHEAP_SIZE;
        let mut max_old = 0usize;
        for _ in 0..50 {
            let b = heap::make_binary(&mut p, &[0x5Au8; BYTES]);
            p.ctx.x_regs[0] = b.0;
            p.live_x = 1;
            // Two minors promote it; then it dies, and minors keep running.
            collect(&mut p, 0, false);
            collect(&mut p, 0, false);
            p.ctx.x_regs[0] = Eterm::NIL.0;
            p.live_x = 0;
            collect(&mut p, 0, false);
            max_old = max_old.max(p.heap.old_bin_vheap_words);
        }
        // At most the budget plus what one minor promotes is ever held by the old generation.
        assert!(
            max_old <= budget + BYTES / 8,
            "old generation held {max_old} binary words over a {budget}-word budget"
        );
        assert!(p.heap.old_mso.len() <= budget / (BYTES / 8) + 1, "{} dead binaries kept", p.heap.old_mso.len());
    }

    #[test]
    fn boxed_inline_copy_preserves_all_arities_across_minor_promotion_and_major() {
        let mut p = test_process();
        // Build tuples of arity 0..=16 (total words 1..=17) so every inline copy size (1..=8)
        // and the bulk fallback (9..=17) are exercised, with shared references to test forwarding.
        let mut list = Eterm::NIL;
        for arity in 0usize..=16 {
            let elems: Vec<Eterm> = (0..arity)
                .map(|i| Eterm::small((arity * 100 + i) as i64))
                .collect();
            let tup = heap::make_tuple(&mut p, &elems);
            let pair = heap::make_tuple(&mut p, &[tup, tup]);
            list = heap::make_cons(&mut p, pair, list);
        }
        p.ctx.x_regs[0] = list.0;
        p.live_x = 1;

        let verify = |root: Eterm| {
            let mut cur = root;
            for arity in (0usize..=16).rev() {
                assert!(cur.is_cons());
                let pair = cur.head();
                let a = pair.word_term(0);
                let b = pair.word_term(1);
                // Shared tuple must forward to the exact same destination address.
                assert_eq!(a, b);
                assert_eq!(a.arity(), arity);
                for i in 0..arity {
                    assert_eq!(a.word_term(i), Eterm::small((arity * 100 + i) as i64));
                }
                cur = cur.tail();
            }
            assert!(cur.is_nil());
        };

        // 1st minor GC (young -> young), 2nd minor GC (young -> old), 3rd major GC (old -> young).
        collect(&mut p, 0, false);
        verify(Eterm(p.ctx.x_regs[0]));
        collect(&mut p, 0, false);
        assert!(p.heap.old.is_some());
        verify(Eterm(p.ctx.x_regs[0]));
        collect(&mut p, 0, true);
        assert!(p.heap.old.is_none());
        verify(Eterm(p.ctx.x_regs[0]));
    }

    #[test]
    fn collector_lookup_mru_handles_many_fragment_ranges() {
        let block = Block::new(64);
        let top = block.start();
        let end = block.end();
        let from: Vec<(usize, usize, bool)> = (0..12)
            .map(|i| {
                let start = 0x10_0000 + i * 0x1000;
                (start, start + 0x400, i % 2 == 0)
            })
            .collect();
        let mut c = Collector {
            from_start: from.first().unwrap().0,
            from_bytes: from.last().unwrap().1 - from.first().unwrap().0,
            last_from_start: from[0].0,
            last_from_bytes: from[0].1 - from[0].0,
            last_from_promote: from[0].2,
            last_from2_start: from[1].0,
            last_from2_bytes: from[1].1 - from[1].0,
            last_from2_promote: from[1].2,
            from,
            promote_limit: 0x2000,
            young_start: 0x1000,
            young_bytes: 0x2000,
            to_start: top as usize,
            to: ToSpace {
                block,
                top,
                end,
                spill: HeapFrag::new(),
            mso: crate::heap::FragMso::Empty,
            },
            old_top: core::ptr::null_mut(),
            old_end: core::ptr::null_mut(),
            old_start: 0,
            old_has_young: false,
            copied: 0,
            retired: None,
            steps: false,
            wide: Vec::new(),
        };

        // Young heap hit (below/above promote_limit)
        assert_eq!(c.lookup_mut(0x1000), Some(true));
        assert_eq!(c.lookup_mut(0x2800), Some(false));
        // Outside all ranges
        assert_eq!(c.lookup_mut(0x0fff), None);
        assert_eq!(c.lookup_mut(0x20_0000), None);
        // Repeated hits across >8 ranges (exercises binary search + MRU updates + gaps)
        for i in [11, 11, 5, 5, 0, 7, 7, 3] {
            let base = 0x10_0000 + i * 0x1000;
            assert_eq!(c.lookup_mut(base), Some(i % 2 == 0));
            assert_eq!(c.lookup_mut(base + 0x3f8), Some(i % 2 == 0));
            assert_eq!(c.lookup_mut(base + 0x400), None); // gap right after range
            assert_eq!(c.lookup(base + 0x100), Some(i % 2 == 0));
        }
        // Alternating hits across two ranges keep both slots warm in the 2-slot MRU cache.
        let r2 = 0x10_0000 + 2 * 0x1000;
        let r9 = 0x10_0000 + 9 * 0x1000;
        assert_eq!(c.lookup_mut(r2 + 0x10), Some(true));
        assert_eq!(c.lookup_mut(r9 + 0x10), Some(false));
        assert_eq!((c.last_from_start, c.last_from2_start), (r9, r2));
        for _ in 0..4 {
            assert_eq!(c.lookup_mut(r2 + 0x20), Some(true));
            assert_eq!(c.lookup_mut(r9 + 0x20), Some(false));
        }
        assert_eq!((c.last_from_start, c.last_from2_start), (r9, r2));
        // Old-gen and to-space ranges lying inside `[from_start, from_end)` must fast-reject.
        c.old_start = 0x10_2500;
        c.old_top = 0x10_2900 as *mut u64;
        assert_eq!(c.lookup_mut(0x10_2600), None);
        assert_eq!(c.lookup(0x10_2600), None);
        c.to_start = 0x10_4500;
        c.to.top = 0x10_4900 as *mut u64;
        assert_eq!(c.lookup_mut(0x10_4600), None);
        assert_eq!(c.lookup(0x10_4600), None);
    }

    #[test]
    fn minor_retry_repacks_young_without_premature_promotion() {
        use crate::process::{Entry, Process, SMALL_LADDER_MAX_WORDS};

        let mut p = Process::new(
            1,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        // Attach an incoming age-0 message fragment larger than the initial 233-word young heap.
        let mut frag = HeapFrag::new();
        let elems: Vec<Eterm> = (0..180)
            .map(|i| heap::make_tuple(&mut frag, &[Eterm::small(i), Eterm::small(-i)]))
            .collect();
        let msg = heap::make_tuple(&mut frag, &elems);
        let msg_words = frag.used_words();
        assert!(msg_words > 700 && msg_words * 2 <= SMALL_LADDER_MAX_WORDS);
        p.heap.attach_frag(frag);
        p.ctx.x_regs[0] = msg.0;
        p.live_x = 1;

        // Pass 0 spills on the initial 233-word target, then retries as a minor repack
        // (`repack_minor = true`) without prematurely promoting age-0 survivors into `old`,
        // without double-counting `minor_since_major`, and preserving accurate `last_live`.
        collect(&mut p, 32, false);
        assert!(p.heap.old.is_none());
        assert!(p.heap.last_live >= msg_words);
        assert_eq!(p.heap.minor_since_major, 1);
        assert!(p.heap.survivors.is_empty());
        assert!(p.heap_free() >= 32);
    }

    #[test]
    fn first_old_headroom_2x_and_small_ladder_cap() {
        use crate::process::{Entry, Process, SMALL_LADDER_MAX_WORDS};

        // Small age-1 promotion gets 2x headroom within the small-block pool.
        let mut p = Process::new(
            1,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let mut frag = HeapFrag::new();
        let elems: Vec<Eterm> = (0..180)
            .map(|i| heap::make_tuple(&mut frag, &[Eterm::small(i), Eterm::small(-i)]))
            .collect();
        let msg = heap::make_tuple(&mut frag, &elems);
        let msg_words = frag.used_words();
        assert!(msg_words > 700 && msg_words * 2 <= SMALL_LADDER_MAX_WORDS);
        p.heap.attach_frag(frag);
        p.ctx.x_regs[0] = msg.0;
        p.live_x = 1;

        collect(&mut p, 0, false);
        assert!(p.heap.old.is_none());
        collect(&mut p, 0, false);
        let old = p.heap.old.as_ref().expect("old generation allocated on age-1 promotion");
        assert!(
            old.words() >= msg_words * 2 && old.words() <= SMALL_LADDER_MAX_WORDS,
            "small first old block ({}) should get 2x headroom within small-block pool (msg={})",
            old.words(),
            msg_words
        );

        // Speculative 2x headroom must cap at `SMALL_LADDER_MAX_WORDS` (10,946) instead of
        // crossing into `mmap`ed large blocks (`POOL_MIN_WORDS = 16,384`).
        let mut p2 = Process::new(
            2,
            Entry::Rust(None),
            SMALL_LADDER_MAX_WORDS,
            crate::asm_ctx::alloc_stack(65536),
        );
        let mut big_frag = HeapFrag::new();
        let big_elems: Vec<Eterm> = (0..1600)
            .map(|i| heap::make_tuple(&mut big_frag, &[Eterm::small(i), Eterm::small(-i)]))
            .collect();
        let big_msg = heap::make_tuple(&mut big_frag, &big_elems);
        let big_words = big_frag.used_words();
        assert!(big_words > SMALL_LADDER_MAX_WORDS / 2 && big_words < SMALL_LADDER_MAX_WORDS);
        p2.heap.attach_frag(big_frag);
        p2.ctx.x_regs[0] = big_msg.0;
        p2.live_x = 1;

        collect(&mut p2, 0, false);
        assert!(p2.heap.old.is_none());
        collect(&mut p2, 0, false);
        let old2 = p2.heap.old.as_ref().expect("old generation allocated");
        assert_eq!(
            old2.words(),
            SMALL_LADDER_MAX_WORDS,
            "speculative 2x headroom must cap at SMALL_LADDER_MAX_WORDS ({})",
            SMALL_LADDER_MAX_WORDS
        );
    }

    #[test]
    fn major_spill_retry_stays_major_with_no_old_generation() {
        use crate::process::{Entry, Process};

        let mut p = Process::new(
            3,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let mut frag = HeapFrag::new();
        let elems: Vec<Eterm> = (0..180)
            .map(|i| heap::make_tuple(&mut frag, &[Eterm::small(i), Eterm::small(-i)]))
            .collect();
        let msg = heap::make_tuple(&mut frag, &elems);
        let msg_words = frag.used_words();
        assert!(msg_words > 700);
        p.heap.attach_frag(frag);
        p.ctx.x_regs[0] = msg.0;
        p.live_x = 1;

        // A forced major collection that spills on pass 0 must retry as major rather than
        // downgrading to a minor collection (which would allocate `old` and bump `minor_since_major`).
        collect(&mut p, 32, true);
        assert!(p.heap.old.is_none());
        assert_eq!(p.heap.minor_since_major, 0);
        assert!(p.heap.survivors.is_empty());
        assert!(p.heap.last_live >= msg_words);
        assert!(p.heap_free() >= 32);
    }

    /// Helper: writes a synthetic compiled frame's return address at the architecture's
    /// expected return-PC slot (`next_frame` inverse) and returns the caller's `sp`.
    #[cfg(not(target_arch = "wasm32"))]
    unsafe fn write_frame_ret(sp: usize, frame_size: usize, ret_pc: usize) -> usize {
        #[cfg(target_arch = "x86_64")]
        {
            *((sp + frame_size) as *mut usize) = ret_pc;
            sp + frame_size + 8
        }
        #[cfg(target_arch = "aarch64")]
        {
            *((sp + frame_size - 8) as *mut usize) = ret_pc;
            sp + frame_size
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn assert_pair_tuple(t: Eterm, a: i64, b: i64) {
        assert!(t.is_tuple(), "expected tuple, got {:#x}", t.0);
        assert_eq!(t.tuple_elems(), &[Eterm::small(a), Eterm::small(b)]);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn csr_top_frame_physreg_root_evacuates_in_place() {
        use crate::process::{Entry, Process};

        const BASE: usize = 0x7e00_0001_0000;
        register_code_module(CodeModule {
            name: Eterm::NIL,
            base: BASE,
            len: 0x1000,
            stack_maps: vec![StackMapEntry {
                pc_offset: 0x10,
                frame_size: 32,
                // Place `SavedCsrMask` BEFORE `PhysReg(0)` to verify two-phase scanning:
                // the mask must not redirect `csr_locs[0]` until AFTER this frame's roots.
                roots: vec![
                    StackMapRoot {
                        loc_kind: GcLocKind::SavedCsrMask,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: 0b001,
                    },
                    StackMapRoot {
                        loc_kind: GcLocKind::PhysReg,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: 0,
                    },
                ],
            }],
            pcln: vec![],
        });

        let mut p = Process::new(
            101,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let top_tuple = heap::make_tuple(&mut p, &[Eterm::small(111), Eterm::small(222)]);
        let old_top_bits = top_tuple.0;
        let sentinel_reg: u64 = 0xDEAD_BEEF_CAFE_0001;
        let sentinel_slot: u64 = 0x1111_2222_3333_4444;

        let sp0 = (p.stack_hi() - 128) & !15;
        let save_off = csr_save_slot_offset(32, 1, 0).expect("valid save slot");
        unsafe {
            write_frame_ret(sp0, 32, 0);
            *((sp0 + save_off) as *mut u64) = sentinel_slot;
        }
        p.ctx.set_saved_pc(BASE + 0x10);
        p.ctx.set_saved_sp(sp0);
        p.cs_regs[0] = old_top_bits;
        p.cs_regs[1] = sentinel_reg;
        p.live_x = 0;

        collect(&mut p, 0, true);

        assert_ne!(p.cs_regs[0], old_top_bits, "top PhysReg(0) must be evacuated");
        assert_pair_tuple(Eterm(p.cs_regs[0]), 111, 222);
        assert_eq!(p.cs_regs[1], sentinel_reg, "unreferenced CSR must be untouched");
        let after_slot = unsafe { *((sp0 + save_off) as *const u64) };
        assert_eq!(
            after_slot, sentinel_slot,
            "top frame's SavedCsrMask slot belongs to caller and must not be scanned as top root"
        );
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn csr_three_nested_frames_unwind_and_forward_in_place() {
        use crate::process::{Entry, Process};

        const BASE: usize = 0x7e00_0002_0000;
        // 3 nested frames:
        // - Frame 0 (top, pc+0x10): saves {r0} (mask 0b001), holds live T_top in PhysReg(0).
        // - Frame 1 (mid, pc+0x20): saves {r1} (mask 0b010), holds live T_mid in PhysReg(1)
        //   (untouched by Frame 0 -> still in cs_regs[1]) + T_slot in StackSlot(0).
        // - Frame 2 (bot, pc+0x30): saves {} (mask 0), holds:
        //   * T_c0 in PhysReg(0) (saved on Frame 0's stack!)
        //   * T_c1 in PhysReg(1) (saved on Frame 1's stack!)
        //   * T_c2 in PhysReg(2) (never saved -> still in cs_regs[2]!)
        register_code_module(CodeModule {
            name: Eterm::NIL,
            base: BASE,
            len: 0x1000,
            stack_maps: vec![
                StackMapEntry {
                    pc_offset: 0x10,
                    frame_size: 32,
                    roots: vec![
                        StackMapRoot {
                            loc_kind: GcLocKind::SavedCsrMask,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 0b001,
                        },
                        StackMapRoot {
                            loc_kind: GcLocKind::PhysReg,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 0,
                        },
                    ],
                },
                StackMapEntry {
                    pc_offset: 0x20,
                    frame_size: 32,
                    roots: vec![
                        StackMapRoot {
                            loc_kind: GcLocKind::SavedCsrMask,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 0b010,
                        },
                        StackMapRoot {
                            loc_kind: GcLocKind::PhysReg,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 1,
                        },
                        StackMapRoot {
                            loc_kind: GcLocKind::StackSlot,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 0,
                        },
                    ],
                },
                StackMapEntry {
                    pc_offset: 0x30,
                    frame_size: 32,
                    roots: vec![
                        StackMapRoot {
                            loc_kind: GcLocKind::PhysReg,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 0,
                        },
                        StackMapRoot {
                            loc_kind: GcLocKind::PhysReg,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 1,
                        },
                        StackMapRoot {
                            loc_kind: GcLocKind::PhysReg,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 2,
                        },
                    ],
                },
            ],
            pcln: vec![],
        });

        let mut p = Process::new(
            102,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let t_top = heap::make_tuple(&mut p, &[Eterm::small(10), Eterm::small(11)]).0;
        let t_mid = heap::make_tuple(&mut p, &[Eterm::small(20), Eterm::small(21)]).0;
        let t_slot = heap::make_tuple(&mut p, &[Eterm::small(40), Eterm::small(41)]).0;
        let t_c0 = heap::make_tuple(&mut p, &[Eterm::small(30), Eterm::small(31)]).0;
        let t_c1 = heap::make_tuple(&mut p, &[Eterm::small(31), Eterm::small(32)]).0;
        let t_c2 = heap::make_tuple(&mut p, &[Eterm::small(32), Eterm::small(33)]).0;

        let sp0 = (p.stack_hi() - 256) & !15;
        let f0_r0_off = csr_save_slot_offset(32, 1, 0).expect("f0 r0 slot");
        let f1_r1_off = csr_save_slot_offset(32, 1, 0).expect("f1 r1 slot");
        let sp1 = unsafe { write_frame_ret(sp0, 32, BASE + 0x20) };
        let sp2 = unsafe { write_frame_ret(sp1, 32, BASE + 0x30) };
        unsafe {
            write_frame_ret(sp2, 32, 0);
            *((sp0 + f0_r0_off) as *mut u64) = t_c0;
            *((sp1 + f1_r1_off) as *mut u64) = t_c1;
            *(sp1 as *mut u64) = t_slot;
        }

        p.ctx.set_saved_pc(BASE + 0x10);
        p.ctx.set_saved_sp(sp0);
        p.cs_regs[0] = t_top;
        p.cs_regs[1] = t_mid;
        p.cs_regs[2] = t_c2;
        p.live_x = 0;

        collect(&mut p, 0, true);

        let new_c0 = unsafe { *((sp0 + f0_r0_off) as *const u64) };
        let new_c1 = unsafe { *((sp1 + f1_r1_off) as *const u64) };
        let new_slot = unsafe { *(sp1 as *const u64) };

        assert_ne!(p.cs_regs[0], t_top);
        assert_ne!(p.cs_regs[1], t_mid);
        assert_ne!(p.cs_regs[2], t_c2);
        assert_ne!(new_c0, t_c0);
        assert_ne!(new_c1, t_c1);
        assert_ne!(new_slot, t_slot);

        assert_pair_tuple(Eterm(p.cs_regs[0]), 10, 11);
        assert_pair_tuple(Eterm(p.cs_regs[1]), 20, 21);
        assert_pair_tuple(Eterm(p.cs_regs[2]), 32, 33);
        assert_pair_tuple(Eterm(new_c0), 30, 31);
        assert_pair_tuple(Eterm(new_c1), 31, 32);
        assert_pair_tuple(Eterm(new_slot), 40, 41);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn csr_collect_at_suspend_accepts_physreg_and_updates_cs_regs() {
        use crate::process::{Entry, Process, Y_YIELD};

        const BASE: usize = 0x7e00_0003_0000;
        register_code_module(CodeModule {
            name: Eterm::NIL,
            base: BASE,
            len: 0x1000,
            stack_maps: vec![StackMapEntry {
                pc_offset: 0x10,
                frame_size: 32,
                roots: vec![StackMapRoot {
                    loc_kind: GcLocKind::PhysReg,
                    root_kind: GcRootKind::TaggedTerm,
                    reg_or_slot: 0,
                }],
            }],
            pcln: vec![],
        });

        let mut p = Process::new(
            103,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let term = heap::make_tuple(&mut p, &[Eterm::small(77), Eterm::small(88)]).0;
        let sp0 = (p.stack_hi() - 128) & !15;
        unsafe {
            write_frame_ret(sp0, 32, 0);
        }
        p.started = true;
        p.yield_reason = Y_YIELD;
        p.set_resume_fn(0);
        p.ctx.set_saved_pc(BASE + 0x10);
        p.ctx.set_saved_sp(sp0);
        p.cs_regs[0] = term;
        p.live_x = 0;

        assert!(mapped_stack(&p), "PhysReg root must be accepted by mapped_stack");
        assert!(
            collect_at_suspend(&mut p, true) == Collected::Now,
            "collect_at_suspend must run with live PhysReg roots"
        );
        assert_ne!(p.cs_regs[0], term);
        assert_pair_tuple(Eterm(p.cs_regs[0]), 77, 88);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn csr_malformed_mask_and_oob_physreg_ignored_safely() {
        use crate::process::{Entry, Process};

        const BASE: usize = 0x7e00_0004_0000;
        // Frame 0 claims `frame_size = 8` with `SavedCsrMask = 0b111` (3 saved CSRs = 24B > 8B):
        // bounds check must reject the save area (setting csr_locs[0..3] = null) instead of
        // underflowing or letting Frame 1 corrupt Frame 0's `cs_regs`.
        register_code_module(CodeModule {
            name: Eterm::NIL,
            base: BASE,
            len: 0x1000,
            stack_maps: vec![
                StackMapEntry {
                    pc_offset: 0x10,
                    frame_size: 8,
                    roots: vec![
                        StackMapRoot {
                            loc_kind: GcLocKind::SavedCsrMask,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: 0b111,
                        },
                        StackMapRoot {
                            loc_kind: GcLocKind::PhysReg,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: -1,
                        },
                        StackMapRoot {
                            loc_kind: GcLocKind::PhysReg,
                            root_kind: GcRootKind::TaggedTerm,
                            reg_or_slot: CSR_COUNT as i16,
                        },
                    ],
                },
                StackMapEntry {
                    pc_offset: 0x20,
                    frame_size: 32,
                    roots: vec![StackMapRoot {
                        loc_kind: GcLocKind::PhysReg,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: 0,
                    }],
                },
            ],
            pcln: vec![],
        });

        let mut p = Process::new(
            104,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let sp0 = (p.stack_hi() - 128) & !15;
        let sp1 = unsafe { write_frame_ret(sp0, 8, BASE + 0x20) };
        unsafe {
            write_frame_ret(sp1, 32, 0);
        }
        let sentinel: u64 = 0xCAFE_BABE_1234_5678;
        p.ctx.set_saved_pc(BASE + 0x10);
        p.ctx.set_saved_sp(sp0);
        p.cs_regs[0] = sentinel;
        p.live_x = 0;

        collect(&mut p, 0, true);
        assert_eq!(p.cs_regs[0], sentinel, "malformed mask must not corrupt cs_regs[0]");
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn static_table_decodes_saved_csr_mask_root() {
        use beamc_core::abi_names::tables::{StackMapTableEntry, StackMapTableRoot};
        static MAPS: &[StackMapTableEntry] = &[StackMapTableEntry {
            pc_offset: 16,
            frame_size: 48,
            root_count: 2,
            first_root: 0,
            reserved: 0,
        }];
        static ROOTS: &[StackMapTableRoot] = &[
            StackMapTableRoot {
                loc_kind: GcLocKind::SavedCsrMask as u8,
                root_kind: 0,
                reg_or_slot: 0b101,
            },
            StackMapTableRoot {
                loc_kind: GcLocKind::PhysReg as u8,
                root_kind: GcRootKind::TaggedTerm as u8,
                reg_or_slot: 2,
            },
        ];
        let tables = CodeTables::Static {
            stack_maps: crate::stackmap::StaticStackMaps::Flat {
                rows: MAPS,
                roots: ROOTS,
            },
            pcln: PclnTable::Flat(&[]),
        };
        let idx = tables.stack_map_index(16).expect("safepoint present");
        let frame = tables.stack_map_at(idx, 16).expect("valid frame");
        assert_eq!(
            frame.roots().collect::<Vec<_>>(),
            [
                StackMapRoot {
                    loc_kind: GcLocKind::SavedCsrMask,
                    root_kind: GcRootKind::TaggedTerm,
                    reg_or_slot: 0b101,
                },
                StackMapRoot {
                    loc_kind: GcLocKind::PhysReg,
                    root_kind: GcRootKind::TaggedTerm,
                    reg_or_slot: 2,
                },
            ]
        );
    }

    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    unsafe extern "C" fn yield_csr_test_entry(ctx: *mut crate::process::ProcessCtx) -> u64 {
        core::arch::naked_asm!(
            "sub rsp, 8",
            "mov rbx, [rdi + {x0}]",
            "call {yield_fn}",
            "mov rax, rbx",
            "add rsp, 8",
            "ret",
            x0 = const abi::CTX_OFF_X_REGS,
            yield_fn = sym crate::exports::beamrt_yield,
        )
    }

    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    unsafe extern "C" fn yield_csr_test_entry(ctx: *mut crate::process::ProcessCtx) -> u64 {
        core::arch::naked_asm!(
            "sub sp, sp, #16",
            "str x30, [sp, #8]",
            "ldr x19, [x0, #{x0}]",
            "bl {yield_fn}",
            "mov x0, x19",
            "ldr x30, [sp, #8]",
            "add sp, sp, #16",
            "ret",
            x0 = const abi::CTX_OFF_X_REGS,
            yield_fn = sym crate::exports::beamrt_yield,
        )
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn csr_direct_beamrt_yield_suspend_gc_resume_forwards_live_register() {
        use crate::process::{Entry, Process, Y_EXIT, Y_YIELD};

        let mut p = Process::new(
            105,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let term = heap::make_tuple(&mut p, &[Eterm::small(900), Eterm::small(901)]).0;
        p.ctx.x_regs[0] = term;
        p.started = true;

        let stack = p.stack.as_ref().expect("process stack");
        let entry = yield_csr_test_entry as *const () as usize;
        let sp = unsafe { crate::asm_ctx::init_stack(stack, &mut p.ctx, entry) };
        p.set_switch_sp(sp);

        // First slice: enters `yield_csr_test_entry`, loads `term` into rbx/x19, calls `beamrt_yield`.
        unsafe { crate::asm_ctx::beamrt_ctx_switch_in(&mut p.ctx) };
        assert_eq!(p.yield_reason, Y_YIELD);
        assert_eq!(p.cs_regs[0], term, "beamrt_yield must spill live rbx/x19 to cs_regs[0]");

        // Register a StackMap for the exact return PC after `call beamrt_yield`, clearing x_regs[0]
        // so ONLY `PhysReg(0)` keeps `term` alive across `collect_at_suspend`.
        let ret_pc = p.ctx.saved_pc();
        #[cfg(target_arch = "x86_64")]
        let frame_size: u16 = 8;
        #[cfg(target_arch = "aarch64")]
        let frame_size: u16 = 16;
        register_code_module(CodeModule {
            name: Eterm::NIL,
            base: ret_pc - 16,
            len: 64,
            stack_maps: vec![StackMapEntry {
                pc_offset: 16,
                frame_size,
                roots: vec![StackMapRoot {
                    loc_kind: GcLocKind::PhysReg,
                    root_kind: GcRootKind::TaggedTerm,
                    reg_or_slot: 0,
                }],
            }],
            pcln: vec![],
        });
        p.ctx.x_regs[0] = Eterm::NIL.0;
        p.live_x = 0;

        assert_eq!(collect_at_suspend(&mut p, true), Collected::Now);
        let forwarded = p.cs_regs[0];
        assert_ne!(forwarded, term, "GC must evacuate term in cs_regs[0]");
        assert_pair_tuple(Eterm(forwarded), 900, 901);

        // Resume: `beamrt_yield` reloads rbx/x19 from `cs_regs[0]` and returns it in `ret_val`.
        unsafe { crate::asm_ctx::beamrt_ctx_switch_in(&mut p.ctx) };
        assert_eq!(p.yield_reason, Y_EXIT);
        assert_eq!(
            p.ret_val, forwarded,
            "resumed caller must observe GC-forwarded pointer in rbx/x19"
        );
        assert_pair_tuple(Eterm(p.ret_val), 900, 901);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn csr_rejects_physreg_binary_match_base_and_oob_frame() {
        use crate::process::{Entry, Process};

        const BASE: usize = 0x7e00_0005_0000;
        register_code_module(CodeModule {
            name: Eterm::NIL,
            base: BASE,
            len: 0x1000,
            stack_maps: vec![
                StackMapEntry {
                    pc_offset: 0x10,
                    frame_size: 32,
                    roots: vec![StackMapRoot {
                        loc_kind: GcLocKind::PhysReg,
                        root_kind: GcRootKind::BinaryMatchBase,
                        reg_or_slot: 0,
                    }],
                },
                StackMapEntry {
                    pc_offset: 0x20,
                    frame_size: 64,
                    roots: vec![StackMapRoot {
                        loc_kind: GcLocKind::PhysReg,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: 0,
                    }],
                },
            ],
            pcln: vec![],
        });

        let mut p = Process::new(
            106,
            Entry::Rust(None),
            233,
            crate::asm_ctx::alloc_stack(65536),
        );
        let sentinel: u64 = 0x1234_5678_9ABC_DEF0;
        let sp0 = (p.stack_hi() - 128) & !15;
        unsafe {
            write_frame_ret(sp0, 32, 0);
        }
        p.ctx.set_saved_pc(BASE + 0x10);
        p.ctx.set_saved_sp(sp0);
        p.cs_regs[0] = sentinel;
        p.live_x = 0;

        // Malformed (PhysReg, BinaryMatchBase) must be skipped without UAF or touching cs_regs.
        collect(&mut p, 0, true);
        assert_eq!(p.cs_regs[0], sentinel);

        // Truncated frame (sp + frame_size exceeds stack_hi) and unaligned sp must stop cleanly.
        p.ctx.set_saved_pc(BASE + 0x20);
        p.ctx.set_saved_sp(p.stack_hi() - 16);
        collect(&mut p, 0, true);
        assert_eq!(p.cs_regs[0], sentinel);

        p.ctx.set_saved_sp(sp0 + 4); // misaligned
        collect(&mut p, 0, true);
        assert_eq!(p.cs_regs[0], sentinel);
    }

    #[test]
    fn adapt_young_target_grows_holds_for_steady_allocators_and_shrinks_when_slow() {
        let mut p = test_process();
        // Simulate filling >=75% of young space before each minor GC.
        let fill_young = |p: &mut Process| {
            let start = p.heap.young.start() as usize;
            let words = p.heap.young.words();
            p.ctx.set_heap_top((start + (words * 4 / 5) * 8) as *mut u64);
        };

        // 1. First GC on slice 1 must not grow (no prior GC in slice 0).
        p.context_switches = 1;
        fill_young(&mut p);
        collect(&mut p, 0, false);
        assert_eq!(p.heap.young_target, p.heap.min_heap);

        // 2. Steady-state allocation exhausting young space every 1-2 slices grows to YOUNG_ADAPT_MAX.
        for step in 1..=20u64 {
            p.context_switches += if step % 2 == 0 { 2 } else { 1 };
            fill_young(&mut p);
            collect(&mut p, 0, false);
        }
        assert_eq!(p.heap.young_target, YOUNG_ADAPT_MAX);

        // 3. Exhausting young space every 5 slices (<= YOUNG_HOLD_SLICES) holds at YOUNG_ADAPT_MAX.
        for _ in 0..5 {
            p.context_switches += 5;
            fill_young(&mut p);
            collect(&mut p, 0, false);
            assert_eq!(p.heap.young_target, YOUNG_ADAPT_MAX);
        }

        // 4. Slow allocation (> YOUNG_HOLD_SLICES between GCs) steps back down toward min_heap.
        let before = p.heap.young_target;
        p.context_switches += YOUNG_HOLD_SLICES + 1;
        fill_young(&mut p);
        collect(&mut p, 0, false);
        assert!(p.heap.young_target < before);
    }
}
