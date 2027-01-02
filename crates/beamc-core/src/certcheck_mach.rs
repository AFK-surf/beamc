//! The small checker, SSA → Mach side (`Side::SsaMach`): the target state and the walk of one
//! target path through a `seg::Segment` (engine plan P1; certificate format `certfmt`, interface
//! draft r1+; segment contract `opt_verify::seg`, Front K `6a4868a2`).
//!
//! The target side is data: the producer (E2, `mach_verify`) translated every `MachOp` into
//! `SymStep`s in advance, building values on the read leaves `InReg` / `InFlags` / `InMem`. This
//! module resolves those leaves against the target state of the path being checked:
//!
//! * **Registers** and **flags** hold nodes; a location the path has not written holds what the
//!   start contract binds there, or a fresh node (equal to nothing).
//! * **Memory is versioned by the path**: writes since the last epoch boundary are a list;
//!   `InMem(addr, w)` reads the latest write to an equal address node and width. A write between
//!   that the checker cannot prove disjoint makes the read **reject** (no alias guessing). With
//!   none, the read is `Load(addr, epoch)` (8-byte reads) of the epoch's entry memory.
//!   Disjointness (`disjoint`): same base node and non-overlapping byte ranges, or two different
//!   *region* bases (`SpEntry`: the frame, `Ctx`: the process context), which `DenoteW` places in
//!   disjoint memory (rule `W-REGION`, L2 table).
//! * **Within a step every node is read in the state before the step** (read, then write).
//! * **Flags** (`FlagsW`): a branch `SetCC(c, InFlags, InFlags)` becomes `SetCC(c, a, b)` when
//!   the flags are `Sub(a, b)`; any other flags give the uninterpreted literal
//!   `Opaque(OPQ_FLAGS_COND, c, flags)` (decided, if at all, by a word rule the certificate names).
//! * **Epochs**: every `Barrier` and `Gc` step starts a new epoch: the write list is dropped,
//!   except the frame slots a collection carries.
//! * **Collections** (a `Gc` step, a barrier that may collect) share one epoch boundary
//!   (`gc_boundary`): a root keeps a `Term`-lane value node (`is_term_value`: a term value
//!   denotes "the representation in the current heap", so it survives relocation) or an
//!   immediate word; a saved register (`Gc`'s `kept`, a barrier's unwritten registers) that is
//!   not a root keeps a GC-stable word; a root frame slot holding a `Term`-lane value node is
//!   carried; every other location becomes fresh or is dropped with the epoch.
//!
//! The walk follows the certificate's branch choices (`PathCert.g_arms`: 0 = `then`, 1 = `else`)
//! and stops at each event the path checker must see (`Ev`): a barrier (its arguments resolved;
//! the caller pairs it and rebinds its writes), a branch literal, a `Gc`, the end.

#![allow(
    clippy::match_like_matches_macro,
    clippy::manual_range_contains,
    clippy::vec_init_then_push,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::new_without_default,
    clippy::ptr_arg,
    clippy::manual_map,
    clippy::needless_bool
)]

use crate::mach::AluOp;
use crate::opt_verify::seg::{Loc, SegEnd, Segment, StepKind, Write};
use crate::ssa_sym::sym::{Arena, Node, NONE};
use alloc::vec::Vec;
use alloc::string::String;

/// `Opaque` code of a branch condition on flags that are not a compare (`Add` flags, clobbered
/// flags): `Opaque(OPQ_FLAGS_COND, Imm(c), flags)`.
pub const OPQ_FLAGS_COND: u32 = 0xF1A6;
/// `Opaque` code of a non-8-byte memory read with no write to resolve it:
/// `Opaque(OPQ_LOAD_NARROW + w, addr, Imm(epoch))`.
pub const OPQ_LOAD_NARROW: u32 = 0x10AD_0000;

/// Read leaves of a segment (`opt_verify::seg`): the content of register `r`, the flags, or `w`
/// bytes of memory at address node `addr`, in the state just before the step whose node it is.
/// Producers build values on these and the walk substitutes the current state for them. They
/// are `Opaque` nodes with reserved codes (not new `Node` variants, so the shared arena type of
/// the extracted slices stays as it is): `Opaque(OPQ_IN_REG + r, NONE, NONE)`,
/// `Opaque(OPQ_IN_FLAGS, NONE, NONE)`, `Opaque(OPQ_IN_MEM + w, addr, NONE)`.
pub const OPQ_IN_REG: u32 = 0x1E60_0000;
pub const OPQ_IN_FLAGS: u32 = 0xF1A7;
pub const OPQ_IN_MEM: u32 = 0x1E30_0000;
/// Registers `in_reg` can name (`OPQ_IN_REG + r` stays below the next code range).
pub const IN_REG_LIMIT: u32 = 0x1_0000;

pub fn in_reg(r: u32) -> Node {
    Node::Opaque(OPQ_IN_REG + (r % IN_REG_LIMIT), NONE, NONE)
}

pub fn in_flags() -> Node {
    Node::Opaque(OPQ_IN_FLAGS, NONE, NONE)
}

pub fn in_mem(addr: u32, w: u8) -> Node {
    Node::Opaque(OPQ_IN_MEM + w as u32, addr, NONE)
}

/// **Term comparison** (`beamrt_bif_cmp`, R-RT-BifCmp: the sign of its result is the term order
/// of its two operands, `exact` the `=:=` order; it neither collects garbage nor writes the heap).
/// A segment writes the result as `Opaque(OPQ_TERM_CMP_SEG + exact, a, b)` (`exact` 0 or 1;
/// `a`, `b` machine trees), only as the direct value of a register write of a `Float` step. The
/// walk resolves it to `Opaque(OPQ_TERM_CMP + 2 * (e * TERM_CMP_WRITES + n) + exact, a', b')`:
/// `TermCmp(exact, a, b, e, n)`, the comparison in the current memory, i.e. the entry memory of
/// epoch `e` with the first `n` writes of the epoch's write list applied
/// (`applyWrites (memAt e) (st.mem.take n)`; the list is in program order and only appended to).
/// No epoch boundary: nothing is collected or written, so every other read keeps its epoch.
/// `e >= TERM_CMP_EPOCHS` or `n >= TERM_CMP_WRITES` fails closed.
pub const OPQ_TERM_CMP_SEG: u32 = 0x7C00_0000;
pub const OPQ_TERM_CMP: u32 = 0x7D00_0000;
pub const TERM_CMP_EPOCHS: u32 = 0x200;
pub const TERM_CMP_WRITES: u32 = 0x1_0000;
// The term-comparison codes are apart from every other `Opaque` code: the read leaves, the
// checker's own, and the producer's float / rotate codes (`0x0E00_0000 ..= 0x0E00_FFFF`).
const _: () = assert!(OPQ_TERM_CMP_SEG + 2 <= OPQ_TERM_CMP);
const _: () = assert!(OPQ_TERM_CMP_SEG > OPQ_IN_REG + IN_REG_LIMIT);
const _: () = assert!(OPQ_TERM_CMP_SEG > OPQ_IN_MEM + 256 && OPQ_TERM_CMP_SEG > OPQ_LOAD_NARROW + 256);
const _: () = assert!(OPQ_TERM_CMP_SEG > OPQ_FLAGS_COND && OPQ_TERM_CMP_SEG > OPQ_IN_FLAGS && OPQ_TERM_CMP_SEG > 0x0E01_0000);
const _: () = assert!((OPQ_TERM_CMP as u64) + 2 * (TERM_CMP_EPOCHS as u64) * (TERM_CMP_WRITES as u64) <= u32::MAX as u64);

pub fn term_cmp_seg(exact: u32, a: u32, b: u32) -> Node {
    Node::Opaque(OPQ_TERM_CMP_SEG + (exact & 1), a, b)
}

/// `exact` of a segment's term comparison `n`, if it is one.
pub fn term_cmp_seg_of(n: Node) -> Option<u32> {
    match n {
        Node::Opaque(k, _, _) => {
            if k == OPQ_TERM_CMP_SEG || k == OPQ_TERM_CMP_SEG + 1 {
                Some(k - OPQ_TERM_CMP_SEG)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub use crate::certcheck_word::term_cmp_of;

/// A read leaf, decoded (`in_reg` / `in_flags` / `in_mem`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Leaf {
    Reg(u32),
    Flags,
    Mem(u32, u8),
}

pub fn leaf(n: Node) -> Option<Leaf> {
    match n {
        Node::Opaque(k, a, b) => {
            if k == OPQ_IN_FLAGS && a == NONE && b == NONE {
                Some(Leaf::Flags)
            } else if k >= OPQ_IN_REG && k - OPQ_IN_REG < IN_REG_LIMIT && a == NONE && b == NONE {
                Some(Leaf::Reg(k - OPQ_IN_REG))
            } else if k >= OPQ_IN_MEM && k - OPQ_IN_MEM < 256 && b == NONE {
                Some(Leaf::Mem(a, (k - OPQ_IN_MEM) as u8))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Reject codes of the walk (continuing `certcheck`'s range).
pub const CM_ALIAS: u8 = 60;
pub const CM_SEGMENT: u8 = 61;
pub const CM_CHOICE: u8 = 62;
pub const CM_DEPTH: u8 = 63;

/// Bound on the nodes one substitution visits (a producer builds small trees per step).
const MAX_SUBST: usize = 4096;

/// Target state of one path.
#[derive(Debug, Clone)]
pub struct MState {
    /// `(register, node)`, sorted by register.
    pub regs: Vec<(u32, u32)>,
    pub flags: u32,
    /// Writes of the current epoch in program order: `(address node, width, value node)`.
    pub mem: Vec<(u32, u8, u32)>,
    pub epoch: u32,
    /// The registers when the current epoch began (`new_epoch`, or the path's start state).
    pub epoch_regs: Vec<(u32, u32)>,
    /// The stack region `[SpEntry - stack_lo, SpEntry + stack_hi)` (`region_of`); `stack_lo ==
    /// stack_hi == 0`: no stack region.
    pub stack_lo: i64,
    pub stack_hi: i64,
    /// Term words (`region_of`): the function's `Term`-lane src values (`Val`) and barrier
    /// results (`finish_barrier`).
    pub terms: Vec<u32>,
    /// `unboxed[u]`: src value `u` has an unboxed lane (`I64`, `F64`, `Bool`; not `Term`, not
    /// `RawHeapPtr`), so its word is no heap reference and a collection cannot change it
    /// (`gc_stable`, GC-STABLE-UNBOXED). Filled from `f.val_types`, never from the certificate;
    /// empty: no value is unboxed.
    pub unboxed: Vec<bool>,
    /// `raw[u]`: src value `u` is a raw stack trace (EXC-RAW, `raw_vals`). A collection moves its
    /// word like a term's (`terms`), but the tuple it points at is not the value's: no size fact
    /// (`branch_facts`) and no term comparison (`cmp_operands_ok`) may be about it. Filled from the
    /// SSA, never from the certificate; empty: no value is one.
    pub raw: Vec<bool>,
    /// `(word, primary tag)`: this path's branches showed `word & 3 == tag` (`branch_facts`).
    pub tags: Vec<(u32, u64)>,
    /// `(word, words)`: this path's branches showed the header at `word - 2` is exactly a
    /// header of arity `words - 1` (`branch_facts`).
    pub sizes: Vec<(u32, i64)>,
    /// The heap-top register (`Abi.heap_reg`; `NONE`: none) and the fresh young-heap region of
    /// the current epoch, `[heap0, heap0 + room)` with `heap0` the register's node when the
    /// epoch began (a `Gc` step's `room`; `room == 0`: none known).
    pub heap_reg: u32,
    pub heap0: u32,
    pub room: i64,
    /// `(r, a)`: callee-saved register `r`'s save slot at address node `a` (`Abi.csr_slots`,
    /// trusted ABI data, premise `CHECKMACH-CSR-SLOTS`). At a collection inside the frame the
    /// slot is r's home, at the stack-growth one `Reg r` is (`csr_home_slot`; aims to match
    /// `MachEv.frameLoc` / `youngerFrames`, no Lean soundness yet: `SEGPROD-GROW-UNENTERED`).
    pub csr_homes: Vec<(u32, u32)>,
    /// The first `mem_facts` entries of `mem` are facts about the epoch's entry memory, not
    /// writes: the start contract's memory locations, or the frame slots a collection carried
    /// into this epoch. They already hold in `memAt epoch`, so applying them changes nothing,
    /// and a read at any other address still reads the entry memory (`mem_read`).
    pub mem_facts: usize,
    /// MOVED-OK: `(e, w, k)`: the collection that opened epoch `e` had a root holding the word
    /// `w` (a node of epoch `e - 1`), and `k` is that location's word after it. A term `w`
    /// represents at the end of epoch `e - 1` is represented by `k` in epoch `e` (`moved_words`).
    pub moved: Vec<(u32, u32, u32)>,
    /// What `W_ALLOC` reads of the epochs a collection closed (`gc_boundary`).
    pub past: Vec<Past>,
    /// Boxed pointer nodes of live mutable `MatchCtx` objects (`RG_CURSOR`): established in
    /// `RG_ALLOC` when a `HDR_SUB_BIN` with `MATCH_CTX_FLAG` (bit 62) set is written, carried
    /// across GC only for live-root cursor words (Option 3 red lines 2–4).
    pub ctx_slots: Vec<u32>,
    /// Dominating unsigned lower bounds `(ctx, epoch, min_rem)` established in `branch_facts`
    /// from `Load(ctx + SUB_BIN_SIZE, epoch) >= min_rem` (`min_rem < MATCH_CTX_FLAG`). Cleared on
    /// `new_epoch` and `gc_filter_facts` so stale bounds never leak across epochs.
    pub ctx_rem_bounds: Vec<(u32, u32, u64)>,
}

/// The end of an epoch a collection closed: its writes, the heap-top register's node, and its
/// fresh young-heap region (`heap0 == NONE` / `room == 0`: none), as `P` has them of the path's
/// last epoch.
#[derive(Debug, Clone)]
pub struct Past {
    pub epoch: u32,
    pub mem: Vec<(u32, u8, u32)>,
    pub heap: u32,
    pub heap0: u32,
    pub room: i64,
}

impl MState {
    pub fn new() -> MState {
        MState {
            regs: Vec::new(),
            flags: NONE,
            mem: Vec::new(),
            epoch: 0,
            epoch_regs: Vec::new(),
            stack_lo: 0,
            stack_hi: 0,
            terms: Vec::new(),
            unboxed: Vec::new(),
            raw: Vec::new(),
            tags: Vec::new(),
            sizes: Vec::new(),
            heap_reg: NONE,
            heap0: NONE,
            room: 0,
            csr_homes: Vec::new(),
            mem_facts: 0,
            moved: Vec::new(),
            past: Vec::new(),
            ctx_slots: Vec::new(),
            ctx_rem_bounds: Vec::new(),
        }
    }
}

fn find_reg(regs: &[(u32, u32)], r: u32) -> usize {
    let mut lo = 0;
    let mut hi = regs.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if regs[mid].0 < r {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The node register `r` holds, `NONE` where the path never bound it.
fn reg_held(st: &MState, r: u32) -> u32 {
    let i = find_reg(&st.regs, r);
    if i < st.regs.len() && st.regs[i].0 == r {
        st.regs[i].1
    } else {
        NONE
    }
}

/// The node register `r` holds; a register the path never bound gets a fresh node (recorded,
/// so two reads agree).
pub fn reg_get(ar: &mut Arena, st: &mut MState, r: u32) -> u32 {
    let i = find_reg(&st.regs, r);
    if i < st.regs.len() && st.regs[i].0 == r {
        st.regs[i].1
    } else {
        let x = ar.fresh();
        crate::certcheck_word::insert_pair(&mut st.regs, i, (r, x));
        x
    }
}

pub fn reg_set(st: &mut MState, r: u32, x: u32) {
    let i = find_reg(&st.regs, r);
    if i < st.regs.len() && st.regs[i].0 == r {
        st.regs[i].1 = x;
    } else {
        crate::certcheck_word::insert_pair(&mut st.regs, i, (r, x));
    }
}

/// `(base, byte offset)` of an address node: `Add(b, Imm k)` / `Sub(b, Imm k)` give `(b, ±k)`,
/// anything else `(addr, 0)`.
pub fn base_off(ar: &Arena, addr: u32) -> (u32, i64) {
    match ar.get(addr) {
        Node::Add(b, k) => match ar.get(k) {
            Node::Imm(c) => (b, c as i64),
            _ => (addr, 0),
        },
        Node::Sub(b, k) => match ar.get(k) {
            Node::Imm(c) => (b, (c as i64).wrapping_neg()),
            _ => (addr, 0),
        },
        _ => (addr, 0),
    }
}

/// Are `[a, a + wa)` and `[b, b + wb)` provably disjoint (same base and disjoint offsets)?
/// Different bases are never assumed apart (no region model clause: removing the `SpEntry` /
/// `Ctx` region branch costs 5 of 28,238 accepted OTP functions, none in the narrow build). Addresses are words mod 2^64, so the offsets are compared mod
/// 2^64: the byte ranges `ka + [0, wa)` and `kb + [0, wb)` are disjoint iff `kb - ka` and
/// `ka - kb` (mod 2^64) are at least `wa` and `wb`.
pub fn disjoint(ar: &Arena, a: u32, wa: u8, b: u32, wb: u8) -> bool {
    let (ba, ka) = base_off(ar, a);
    let (bb, kb) = base_off(ar, b);
    if ba == bb {
        let d_ab = (kb as u64).wrapping_sub(ka as u64);
        let d_ba = (ka as u64).wrapping_sub(kb as u64);
        d_ab >= wa as u64 && d_ba >= wb as u64
    } else {
        false
    }
}

/// Memory regions of `region_of`.
pub const RG_NONE: u8 = 0;
pub const RG_STACK: u8 = 1;
pub const RG_CTX: u8 = 2;
pub const RG_HEAP: u8 = 3;
/// This epoch's allocation `[heap0, heap0 + room)` (SEP clause 4, `ALLOC`): the unallocated tail
/// of the current young block, apart from every object of the heap view (`HEAP`: the young
/// allocated part below `heap0`, the old generation, the literal and static areas, off-heap
/// objects), from the stack and from the process context. So an initializing write into the new
/// allocation is apart from a field read of an old term.
pub const RG_ALLOC: u8 = 6;
/// Live mutable `MatchCtx` cursor words (`SUB_BIN_SIZE` at boxed `+6`, `SUB_BIN_OFFSET` at boxed
/// `+14`) on nodes in `MState.ctx_slots` (Option 3 `heapView.stable ⊥ ctxView`): disjoint from
/// every `FullRepr`-readable word (`heapView.stable` excludes `[c, c + 32)`).
pub const RG_CURSOR: u8 = 7;
/// The runtime static region table (SEP clause 5, `RULES.md`), one row today, `nif_modules`:
/// * its anchor word `Process.nif_modules` at `Ctx + NIF_MODULES_PTR`: compiled code never writes
///   it (`writes_static`). It is read as ordinary memory (`Load`) and has no region of its own
///   (`RG_NONE`): no read of it is proved apart from another write (census cost 0, 12-17).
/// * the loaded-module bitmap that word points at: every access whose base is a **bitmap base**
///   (`Load(Ctx + NIF_MODULES_PTR, e)`, any epoch `e`: the anchor's address does not move,
///   NODE-ID 2), whatever its offset, width or alignment. Its contents may change concurrently
///   (another process's `load_nif` sets a bit at any moment, with no barrier on this path), so it
///   is **not memory-modelled**: a read of it does not resolve (`mem_read` gives `NONE`,
///   SEP-STATIC-FRESH) and every write is refused (`writes_static`). The checker needs no bounds
///   for it and uses no apartness of it.
fn is_nif_bitmap_base(ar: &Arena, b: u32) -> bool {
    match ar.get(b) {
        Node::Load(p, _) => nif_modules_ptr(ar, p),
        _ => false,
    }
}

/// Does `addr` hold a bitmap base (`holds_bitmap_base`)? Then an access at it is an access of
/// the bitmap, whatever arithmetic derives the address from the base (BITMAP-PROVENANCE).
fn in_nif_bitmap(ar: &Arena, addr: u32) -> bool {
    holds_bitmap_base(ar, addr)
}

/// Most nodes `holds_bitmap_base` visits (more: answered `true`, fail-closed).
pub const BITMAP_WALK_MAX: usize = 256;

/// **BITMAP-PROVENANCE** (`RULES.md`): does node `x` reach a bitmap base (`is_nif_bitmap_base`)
/// through its operands? A value that does is used only inside a load address: it is never
/// stored (`apply_writes`), held in a register at an epoch boundary (`gc_boundary`), passed to a
/// barrier or out of the segment (`next_event`). Otherwise its provenance could be lost (a
/// register bound fresh, a slot reread as `Load(slot, e')`) and a read through it taken as
/// epoch-stable memory. A work list over the operands (`children`), at most `BITMAP_WALK_MAX`
/// nodes; a longer walk answers `true`.
pub fn holds_bitmap_base(ar: &Arena, x: u32) -> bool {
    let mut work: Vec<u32> = Vec::new();
    work.push(x);
    let mut found = false;
    let mut i = 0;
    while i < work.len() && !found {
        if work.len() > BITMAP_WALK_MAX {
            found = true;
        } else {
            let n = work[i];
            if n != NONE && (n as usize) < ar.nodes.len() {
                if is_nif_bitmap_base(ar, n) {
                    found = true;
                } else {
                    let ks = children(ar.get(n));
                    if ks[0] != NONE {
                        gc_list(&mut work, ks[0]);
                    }
                    if ks[1] != NONE {
                        gc_list(&mut work, ks[1]);
                    }
                    if ks[2] != NONE {
                        gc_list(&mut work, ks[2]);
                    }
                }
            }
        }
        i += 1;
    }
    found
}

/// BIFCMP-NOT-LIVE-AT-CUT (lead 12-18 07:30 via P1, scope narrowing): does `x` reach a term
/// comparison result (a segment's `term_cmp_seg` or the walk's resolved `TermCmp`), itself or
/// through any operand (`children`)? A value derived from the comparison counts too. A work list,
/// at most `BITMAP_WALK_MAX` nodes; a longer walk answers `true` (fail closed).
pub fn holds_term_cmp(ar: &Arena, x: u32) -> bool {
    let mut work: Vec<u32> = Vec::new();
    work.push(x);
    let mut found = false;
    let mut i = 0;
    while i < work.len() && !found {
        if work.len() > BITMAP_WALK_MAX {
            found = true;
        } else {
            let n = work[i];
            if n != NONE && (n as usize) < ar.nodes.len() {
                let nd = ar.get(n);
                if term_cmp_seg_of(nd).is_some() || term_cmp_of(nd).is_some() {
                    found = true;
                } else {
                    let ks = children(nd);
                    if ks[0] != NONE {
                        gc_list(&mut work, ks[0]);
                    }
                    if ks[1] != NONE {
                        gc_list(&mut work, ks[1]);
                    }
                    if ks[2] != NONE {
                        gc_list(&mut work, ks[2]);
                    }
                }
            }
        }
        i += 1;
    }
    found
}

/// Does any of `xs` reach a term comparison result (`holds_term_cmp`)?
fn any_holds_term_cmp(ar: &Arena, xs: &[u32]) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < xs.len() && !found {
        found = holds_term_cmp(ar, xs[i]);
        i += 1;
    }
    found
}

/// Does any of `xs` hold a bitmap base (`holds_bitmap_base`)?
fn any_holds_bitmap_base(ar: &Arena, xs: &[u32]) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < xs.len() && !found {
        found = holds_bitmap_base(ar, xs[i]);
        i += 1;
    }
    found
}

/// Is `p` the address of `Process.nif_modules`, `Ctx + NIF_MODULES_PTR`?
fn nif_modules_ptr(ar: &Arena, p: u32) -> bool {
    let (b, k) = base_off(ar, p);
    k == crate::abi_names::nif::NIF_MODULES_PTR as i64 && matches!(ar.get(b), Node::Ctx)
}

/// The process-context words `MachEv.Separated` keeps apart from the other regions (`CtxReal`:
/// every named field and the in-ctx x registers `0..CTX_X_REG_COUNT`), by offset.
fn ctx_real_offset(k: i64) -> bool {
    use crate::abi::*;
    let named = [
        CTX_OFF_SAVED_PC,
        CTX_OFF_SAVED_SP,
        CTX_OFF_HEAP_TOP,
        CTX_OFF_HEAP_LIMIT,
        CTX_OFF_STACK_LIMIT,
        CTX_OFF_REDS_LEFT,
        CTX_OFF_EXC_CLASS,
        CTX_OFF_EXC_REASON,
        CTX_OFF_EXC_TRACE,
    ];
    let mut found = false;
    let mut i = 0;
    while i < named.len() && !found {
        found = named[i] as i64 == k;
        i += 1;
    }
    let x0 = CTX_OFF_X_REGS as i64;
    found || (k >= x0 && (k - x0) % 8 == 0 && (k - x0) / 8 < CTX_X_REG_COUNT as i64)
}

/// **Region of `[addr, addr + width)`** (class 8, region separation): `RG_STACK` when the base is
/// `SpEntry` and the bytes lie in `[-lo, stack_hi)`, `lo = min(stack_lo, STACK_GUARD + 16)`
/// (`MachEv.Init`: the guard and two words below the entry stack pointer are in the stack
/// reservation); `RG_CTX` when the base is `Ctx` and the bytes are one aligned 8-byte
/// `CtxReal` word (`ctx_real_offset`); `RG_ALLOC` when the base is this epoch's `heap0` and the
/// bytes lie in `[heap0, heap0 + room)`; `RG_HEAP` when the base is a term (`st.terms`: a
/// `Term`-lane src value or a barrier result) whose primary tag this path's branches
/// established (`branch_facts`), and the 8-byte word is inside the object it points at: a
/// boxed object's header `term - 2`, or its word `term - 2 + 8k` for `k` below the size a
/// header compare established; a cons cell's `term - 1` / `term + 7`. Such an object lies in
/// the young heap, the off-heap area or the literal area (`FullRepr`), none of which meets the
/// stack or the process context (`MachEv.Separated` / `OffSeparated`). `RG_NONE` otherwise.
/// Does `b + k` (`width` bytes) name a mutable field of a live `MatchCtx` cursor (`RG_CURSOR`)?
/// Kept in a helper so Aeneas does not duplicate `ctx_slots` checks across all `Node` variants
/// in `region_of`.
fn cursor_region_of(st: &MState, b: u32, k: i64, width: u8) -> u8 {
    if width == 8 && contains(&st.ctx_slots, b) && cursor_offset_ok(k) {
        RG_CURSOR
    } else {
        RG_NONE
    }
}

pub fn region_of(ar: &Arena, st: &MState, addr: u32, width: u8) -> u8 {
    let (b, k) = base_off(ar, addr);
    if b != st.heap0 && !matches!(ar.get(b), Node::SpEntry | Node::Ctx) {
        let cr = cursor_region_of(st, b, k, width);
        if cr == RG_CURSOR {
            return cr;
        }
    }
    let end = k.saturating_add(width as i64);
    match ar.get(b) {
        Node::SpEntry => {
            let guard = crate::mach_verify::cert::STACK_GUARD as i64 + 16;
            let lo = if st.stack_lo < guard { st.stack_lo } else { guard };
            if (st.stack_lo > 0 || st.stack_hi > 0) && k >= -lo && end <= st.stack_hi {
                RG_STACK
            } else {
                RG_NONE
            }
        }
        Node::Ctx => {
            if width == 8 && ctx_real_offset(k) {
                RG_CTX
            } else {
                RG_NONE
            }
        }

        _ if b == st.heap0 && st.room > 0 => {
            // The fresh young-heap region of this epoch (`[heap0, heap0 + room)`): above the
            // heap top when the epoch began and below the heap limit, inside the young
            // generation, which never meets the stack or the process context
            // (`MachEv.Separated`), and outside every object of the heap view (`RG_ALLOC`).
            if k >= 0 && end <= st.room {
                RG_ALLOC
            } else {
                RG_NONE
            }
        }
        _ => {
            // A term whose primary tag this path established: a boxed object's words up to
            // its established size (the header alone without one), or a cons cell's two.
            let tag = fact_of(&st.tags, b);
            let boxed = tag == crate::abi::TAG_PRIMARY_BOXED && k >= -2 && (k + 2) % 8 == 0 && (k + 2) / 8 < size_of_obj(&st.sizes, b);
            let cons = tag == crate::abi::TAG_PRIMARY_LIST && (k == -1 || k == 7);
            if contains(&st.terms, b) && width == 8 && (boxed || cons) {
                RG_HEAP
            } else {
                RG_NONE
            }
        }
    }
}

fn contains(xs: &[u32], x: u32) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < xs.len() && !found {
        found = xs[i] == x;
        i += 1;
    }
    found
}

/// Facts a taken / not-taken branch establishes on this path for `region_of`: `c` is
/// `SetCC(cc, p, q)` (`p == q` holds iff `cc == Eq` taken or `cc == Ne` not taken), with
/// `p = And(w, Imm(3))`, `q = Imm(tag)`: `w`'s primary tag (`tags`); or `p = Load(w - 2)` (the
/// header word, read in the current epoch), `q = Imm(h)` a tuple header and `w` a boxed pointer
/// (`tags`): the object at `w` has `1 + arity(h)` words (`sizes`). A size is recorded for tuples
/// only: it then says what `w`'s value is, a tuple of `arity(h)` elements, which a collection
/// keeps, not only what the heap held when the header was read. So none is recorded for a raw stack
/// trace, a tuple in memory whose value is not one.
fn branch_facts(ar: &mut Arena, st: &mut MState, c: u32, taken: bool) {
    let (cc, p, q) = match ar.get(c) {
        Node::SetCC(cc, p, q) => (cc, p, q),
        _ => return,
    };
    use crate::ssa_sym::sym::cond_code;
    let eq = (cc == cond_code(crate::mach::Cond::Eq) && taken) || (cc == cond_code(crate::mach::Cond::Ne) && !taken);
    let uge = (cc == cond_code(crate::mach::Cond::Uge) && taken) || (cc == cond_code(crate::mach::Cond::Ult) && !taken);
    if !eq && !uge {
        return;
    }
    let k = match ar.get(q) {
        Node::Imm(k) => k,
        _ => return,
    };
    if uge {
        let flag = crate::abi_names::term_layout::MATCH_CTX_FLAG;
        let size_off = crate::abi_names::term_layout::SUB_BIN_SIZE as i64 * 8 - 2;
        if k < flag {
            if let Node::Load(a, e) = ar.get(p) {
                let (b, off) = base_off(ar, a);
                if e == st.epoch
                    && off == size_off
                    && contains(&st.ctx_slots, b)
                    && mem_unmodified_base_off(ar, st, b, size_off, 8)
                {
                    st.ctx_rem_bounds.push((b, st.epoch, k));
                }
            }
        }
        return;
    }
    match ar.get(p) {
        Node::And(x, y) => {
            // Operands in either order (the arena orders commutative operands by id).
            let (w, m) = if ar.imm_of(y).is_some() { (x, y) } else { (y, x) };
            if ar.imm_of(m) == Some(crate::abi::TAG_PRIMARY_MASK) && (k == crate::abi::TAG_PRIMARY_BOXED || k == crate::abi::TAG_PRIMARY_LIST) {
                name_field(ar, st, w);
                st.tags.push((w, k));
            }
        }
        Node::Load(a, e) => {
            let (w, off) = base_off(ar, a);
            if off == -2 && e == st.epoch && is_tuple_header(k) && fact_of(&st.tags, w) == crate::abi::TAG_PRIMARY_BOXED && !raw_word(ar, st, w) {
                st.sizes.push((w, 1 + (k >> crate::abi::HDR_ARITY_SHIFT) as i64));
            }
        }
        _ => {}
    }
}

/// Is `x` a word read this epoch from a field of an object a term names: the head or tail of a cons
/// cell, or an element of a tuple (`region_of`, less the header at offset -2)? A field of a term is a
/// term (`FullRepr`), and the epoch's entry memory holds every word of the object.
fn is_field(ar: &Arena, st: &MState, x: u32) -> bool {
    match ar.get(x) {
        Node::Load(a, e) => {
            let (_, k) = base_off(ar, a);
            e == st.epoch && k != -2 && region_of(ar, st, a, 8) == RG_HEAP
        }
        _ => false,
    }
}

/// Is `w` the word of a raw stack trace (`MState.raw`)?
fn raw_word(ar: &Arena, st: &MState, w: u32) -> bool {
    match ar.get(w) {
        Node::Val(u) => is_raw(&st.raw, crate::ssa::ValId(u)),
        _ => false,
    }
}

/// A field `x` of a term whose tag a branch establishes becomes a base of `region_of` (`st.terms`),
/// for the fields of the object it points at. Before any fact is about it: the facts of a word of
/// `st.terms` are read as facts of the term.
fn name_field(ar: &Arena, st: &mut MState, x: u32) {
    if is_field(ar, st, x) && !contains(&st.terms, x) && !has_tag(&st.tags, x) && !has_size(&st.sizes, x) {
        st.terms.push(x);
    }
}

/// Is a tag fact about `x`?
fn has_tag(xs: &[(u32, u64)], x: u32) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < xs.len() && !found {
        found = xs[i].0 == x;
        i += 1;
    }
    found
}

/// Is a size fact about `x`?
fn has_size(xs: &[(u32, i64)], x: u32) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < xs.len() && !found {
        found = xs[i].0 == x;
        i += 1;
    }
    found
}

/// Is `k` the header word of a tuple (`make_header(HDR_TUPLE, n)`)?
fn is_tuple_header(k: u64) -> bool {
    k & (crate::abi::TAG_PRIMARY_MASK | crate::abi::HDR_SUBTAG_MASK) == crate::abi::HDR_TUPLE | crate::abi::TAG_PRIMARY_HEADER
}

fn fact_of(xs: &[(u32, u64)], x: u32) -> u64 {
    let mut i = 0;
    let mut out = u64::MAX;
    while i < xs.len() && out == u64::MAX {
        if xs[i].0 == x {
            out = xs[i].1;
        }
        i += 1;
    }
    out
}

fn size_of_obj(xs: &[(u32, i64)], x: u32) -> i64 {
    let mut i = 0;
    let mut out = 1;
    while i < xs.len() {
        if xs[i].0 == x && xs[i].1 > out {
            out = xs[i].1;
        }
        i += 1;
    }
    out
}

/// `disjoint`, or the two ranges lie in two different regions (`region_of`).
pub fn disjoint_in(ar: &Arena, st: &MState, a: u32, wa: u8, b: u32, wb: u8) -> bool {
    if disjoint(ar, a, wa, b, wb) {
        return true;
    }
    let ra = region_of(ar, st, a, wa);
    let rb = region_of(ar, st, b, wb);
    ra != RG_NONE && rb != RG_NONE && ra != rb
}

/// The value of `width` bytes at `addr` (both already resolved) in `st`: the latest equal write,
/// else the epoch's entry memory; `NONE` when a write in between may alias it. A word of a
/// bitmap base (`is_nif_bitmap_base`, concurrently mutable) is `NONE`: it has no word to name.
/// An entry-memory fact (`st.mem_facts`) is no write: it gives its value at its own address
/// **BITMAP-RT-LEAK** (`RULES.md`): does `addr` reach, through its operands, a word the runtime
/// may have left: a `Fresh` that is not a term of this path (a register a barrier clobbered or a
/// collection bound fresh, a register unbound at the path start), or a frame word reread after
/// a boundary that did not carry it (`Load(SpEntry + k, e)`, not a term), or a context word
/// (`Load(Ctx + k, e)`, not a term: the runtime writes the context, a pointer field there such as
/// the scheduler's may point anywhere; an address base comes only from a term), or the entry word of a
/// callee-saved register (`Csr(r)`, not a term: whoever entered the function left it, for one the
/// runtime enters the runtime)? Such a word may point
/// into memory another process writes (the `nif_modules` bitmap: the x86-64 call-cache fast path
/// returns with it in `r10`), so a read through it is not taken as epoch-stable memory. A term
/// result of a barrier (in `st.terms`) is a term, read as one. A work list over `children`, at
/// most `BITMAP_WALK_MAX` nodes; a longer walk answers yes.
pub fn runtime_left_addr(ar: &Arena, st: &MState, addr: u32) -> bool {
    let mut work: Vec<u32> = Vec::new();
    work.push(addr);
    let mut found = false;
    let mut i = 0;
    while i < work.len() && !found {
        if work.len() > BITMAP_WALK_MAX {
            found = true;
        } else {
            let n = work[i];
            if n != NONE && (n as usize) < ar.nodes.len() {
                if runtime_left_leaf(ar, st, n) {
                    found = true;
                } else {
                    let ks = children(ar.get(n));
                    if ks[0] != NONE {
                        gc_list(&mut work, ks[0]);
                    }
                    if ks[1] != NONE {
                        gc_list(&mut work, ks[1]);
                    }
                    if ks[2] != NONE {
                        gc_list(&mut work, ks[2]);
                    }
                }
            }
        }
        i += 1;
    }
    found
}

/// One node of `runtime_left_addr`.
fn runtime_left_leaf(ar: &Arena, st: &MState, n: u32) -> bool {
    match ar.get(n) {
        Node::Fresh(_) => !contains(&st.terms, n),
        Node::Csr(_) => !contains(&st.terms, n),
        Node::Load(a, _) => {
            let (ab, _) = base_off(ar, a);
            if matches!(ar.get(ab), Node::SpEntry) || matches!(ar.get(ab), Node::Ctx) {
                !contains(&st.terms, n)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// only, and never stops a read elsewhere from reading the entry memory.
pub fn mem_read(ar: &mut Arena, st: &MState, addr: u32, width: u8) -> u32 {
    // A region whose contents may change concurrently is not memory-modelled: the read does not
    // resolve, as any read the checker cannot name (SEP-STATIC-FRESH; lead ruling 12-17 (iii),
    // census cost 0).
    if in_nif_bitmap(ar, addr) {
        return NONE;
    }
    // BITMAP-RT-LEAK: an address built on a word the runtime may have left is not
    // memory-modelled either (`runtime_left_addr`).
    if runtime_left_addr(ar, st, addr) {
        return NONE;
    }
    let mut i = st.mem.len();
    let mut out = NONE;
    let mut done = false;
    while i > 0 && !done {
        i -= 1;
        let (a, w, v) = st.mem[i];
        if (a == addr || base_off(ar, a) == base_off(ar, addr)) && w == width {
            out = v;
            done = true;
        } else if i >= st.mem_facts && !disjoint_in(ar, st, a, w, addr, width) {
            done = true;
        }
    }
    if done {
        return out;
    }
    let e = ar.imm(st.epoch as u64);
    if width == 8 {
        ar.intern(Node::Load(addr, st.epoch))
    } else {
        ar.intern(Node::Opaque(OPQ_LOAD_NARROW + width as u32, addr, e))
    }
}

/// Substitute the state for the read leaves of `n` (read-then-write: `st` is the state before
/// the step). Iterative post-order over the node DAG below `n` with a memo; `NONE` when a memory
/// read may alias, or the DAG is larger than `MAX_SUBST`.
pub fn subst(ar: &mut Arena, st: &mut MState, n: u32) -> u32 {
    if n == NONE {
        return NONE;
    }
    // memo: (node, result), sorted by node. Explicit work stack (`stack[..len]`).
    let mut memo: Vec<(u32, u32)> = Vec::new();
    let mut stack: Vec<u32> = Vec::new();
    stack.push(n);
    let mut len = 1usize;
    let mut bad = false;
    let mut visits = 0usize;
    while len > 0 && !bad {
        let top = stack[len - 1];
        visits += 1;
        if visits > MAX_SUBST {
            bad = true;
        } else if memo_get(&memo, top) != NONE {
            len -= 1;
        } else {
            let kids = children(ar.get(top));
            let mut pending = false;
            let mut k = 0;
            while k < 3 {
                let c = kids[k];
                if c != NONE && memo_get(&memo, c) == NONE {
                    if len < stack.len() {
                        stack[len] = c;
                    } else {
                        stack.push(c);
                    }
                    len += 1;
                    pending = true;
                }
                k += 1;
            }
            if !pending {
                let r = rebuild(ar, st, &memo, top);
                if r == NONE {
                    bad = true;
                } else {
                    memo_put(&mut memo, top, r);
                    len -= 1;
                }
            }
        }
    }
    if bad {
        NONE
    } else {
        memo_get(&memo, n)
    }
}

fn memo_find(memo: &[(u32, u32)], x: u32) -> usize {
    let mut lo = 0;
    let mut hi = memo.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        if memo[mid].0 < x {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

fn memo_get(memo: &[(u32, u32)], x: u32) -> u32 {
    let i = memo_find(memo, x);
    if i < memo.len() && memo[i].0 == x {
        memo[i].1
    } else {
        NONE
    }
}

fn memo_put(memo: &mut Vec<(u32, u32)>, x: u32, r: u32) {
    let i = memo_find(memo, x);
    crate::certcheck_word::insert_pair(memo, i, (x, r));
}

/// The arena facts `check_mach_listed` relies on (LV, StartOb's `faEnd`), checked once at the
/// end in one linear pass: (1) every operand of node `i` is `NONE` or `< i` (children below
/// their parent, not just below the arena's length); (2) the keys of the `Fresh` nodes are
/// pairwise distinct (a bitmap over the keys; a key above `MAX_NODES` is refused, the
/// arena's counter never gets there); (3) `len <= MAX_NODES`; (4) the keys of the `Val` nodes are
/// pairwise distinct (`val_keys_distinct`).
#[allow(clippy::slow_vector_initialization)] // `Vec::resize`: in the Aeneas stdlib, `vec!` is not.
pub fn arena_facts_ok(ar: &Arena) -> bool {
    use crate::ssa_sym::sym::MAX_NODES;
    let len = ar.nodes.len();
    if len > MAX_NODES {
        return false;
    }
    let mut bits: Vec<u64> = Vec::new();
    bits.resize(MAX_NODES / 64 + 1, 0);
    let mut ok = true;
    let mut i = 0usize;
    while i < len && ok {
        let n = ar.nodes[i];
        let k = children(n);
        let need = kids_needed(n);
        let mut j = 0;
        while j < 3 {
            if k[j] == NONE {
                if j < 2 && (need >> j) & 1 == 1 {
                    ok = false;
                }
            } else if (k[j] as usize) >= i {
                ok = false;
            }
            j += 1;
        }
        if let Node::Fresh(key) = n {
            let kk = key as usize;
            if kk > MAX_NODES {
                ok = false;
            } else {
                let w = kk / 64;
                let m = 1u64 << (kk % 64);
                if bits[w] & m != 0 {
                    ok = false;
                } else {
                    bits[w] |= m;
                }
            }
        }
        i += 1;
    }
    if ok {
        val_keys_distinct(ar)
    } else {
        false
    }
}

/// No two `Val` nodes of the arena have one key (`arena_facts_ok` (4)), so the node a start
/// location binds is the node `start_alive` lists for the same value (WORD-ALIVE, B3
/// `ALIVE-LIVE`). Hash-consing gives it for every arena `intern` built; it is checked because the
/// hash table's probe is not proved. A bitmap over the keys; a key above `MAX_NODES` is refused.
#[allow(clippy::slow_vector_initialization)] // `Vec::resize`: in the Aeneas stdlib, `vec!` is not.
fn val_keys_distinct(ar: &Arena) -> bool {
    use crate::ssa_sym::sym::MAX_NODES;
    let mut bits: Vec<u64> = Vec::new();
    bits.resize(MAX_NODES / 64 + 1, 0);
    let mut ok = true;
    let mut i = 0usize;
    while i < ar.nodes.len() && ok {
        if let Node::Val(key) = ar.nodes[i] {
            let kk = key as usize;
            if kk > MAX_NODES {
                ok = false;
            } else {
                let w = kk / 64;
                let m = 1u64 << (kk % 64);
                if bits[w] & m != 0 {
                    ok = false;
                } else {
                    bits[w] |= m;
                }
            }
        }
        i += 1;
    }
    ok
}

/// Every register read leaf (`in_reg`: `Opaque(OPQ_IN_REG + r, NONE, NONE)`) of the arena names a
/// register of `roles` (BAR-NC-KEEP, lead 12-20 17:20): a read of a register outside the target's
/// roles would put it in the walk's register file (`reg_get`), where a barrier's clobbers
/// (`segprod::call_clobbers`) and the runtime row (`MachEv.RowSat`) do not account for it.
pub fn reg_leaves_ok(ar: &Arena, roles: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < ar.nodes.len() {
        if let Node::Opaque(c, a, b) = ar.nodes[i] {
            if c >= OPQ_IN_REG && c < OPQ_IN_REG + IN_REG_LIMIT && a == NONE && b == NONE {
                let r = c - OPQ_IN_REG;
                let mut found = false;
                let mut j = 0;
                while j < roles.len() {
                    if roles[j] == r {
                        found = true;
                    }
                    j += 1;
                }
                if !found {
                    ok = false;
                }
            }
        }
        i += 1;
    }
    ok
}

/// `n` is not a `Literal` node, or names a literal of `lits`.
fn lit_leaf_ok(n: Node, lits: &[u32]) -> bool {
    if let Node::Literal(l) = n {
        let mut found = false;
        let mut j = 0;
        while j < lits.len() {
            if lits[j] == l {
                found = true;
            }
            j += 1;
        }
        found
    } else {
        true
    }
}

/// Every literal address `Literal(n)` of the arena is of `lits`, the literals the function's code
/// takes the address of (LITS-IN). `certcheck_word::wexpand` interns `Literal(n)` for any source
/// literal; one no code takes the address of has no symbol in the image, so no address, and its
/// node would name a word that means nothing.
pub fn lit_leaves_ok(ar: &Arena, lits: &[u32]) -> bool {
    let mut ok = true;
    let mut i = 0usize;
    while i < ar.nodes.len() {
        if !lit_leaf_ok(ar.nodes[i], lits) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Lane codes of `typed_ops_ok`: the SSA type a value node's value has (0: a node with none).
const LANE_NONE: u8 = 0;
const LANE_TERM: u8 = 1;
const LANE_I64: u8 = 2;
const LANE_F64: u8 = 3;
const LANE_BOOL: u8 = 4;
const LANE_RAW: u8 = 5;

fn type_lane(t: crate::ssa::ValType) -> u8 {
    match t {
        crate::ssa::ValType::Term => LANE_TERM,
        crate::ssa::ValType::I64 => LANE_I64,
        crate::ssa::ValType::F64 => LANE_F64,
        crate::ssa::ValType::Bool => LANE_BOOL,
        crate::ssa::ValType::RawHeapPtr => LANE_RAW,
    }
}

/// Private op code for the inline fast path of `PrimOp::IsFunctionArity` (outside `ssa_sym`'s
/// `OP_*` range so the shared symbolic layer stays untouched).
const OP_IS_FUN_ARITY: u16 = 0x7001;

/// The lanes of an operation code: its first operand, its second (`LANE_NONE`: it has none) and
/// its result. `None`: no operation the source side gives a value (Lean `opSig`).
fn op_lanes(o: u16) -> Option<(u8, u8, u8)> {
    use crate::ssa_sym::ssa as sy;
    if o >= sy::OP_TYPE_TEST && o < sy::OP_CMP {
        Some((LANE_TERM, LANE_NONE, LANE_BOOL))
    } else if o >= sy::OP_CMP && o < 300 {
        Some((LANE_TERM, LANE_TERM, LANE_BOOL))
    } else if o == sy::OP_ADD_TERM
        || o == sy::OP_SUB_TERM
        || o == sy::OP_MUL_TERM
        || o == sy::OP_TUPLE_GET
        || o == sy::OP_MAKE_TUPLE
        || o == sy::OP_MAKE_CONS
        || o == sy::OP_LIST
    {
        Some((LANE_TERM, LANE_TERM, LANE_TERM))
    } else if o == sy::OP_ADD_I64
        || o == sy::OP_SUB_I64
        || o == sy::OP_MUL_I64
        || o == sy::OP_ADD_I64_WRAP
        || o == sy::OP_SUB_I64_WRAP
        || o == sy::OP_MUL_I64_WRAP
    {
        Some((LANE_I64, LANE_I64, LANE_I64))
    } else if o == sy::OP_EQ_I64 || o == sy::OP_LT_I64 {
        Some((LANE_I64, LANE_I64, LANE_BOOL))
    } else if o == sy::OP_CONS_HEAD || o == sy::OP_CONS_TAIL {
        Some((LANE_TERM, LANE_NONE, LANE_TERM))
    } else if o == sy::OP_TEST_ARITY || o == sy::OP_IS_TAGGED_TUPLE || o == OP_IS_FUN_ARITY {
        Some((LANE_TERM, LANE_TERM, LANE_BOOL))
    } else if o == sy::OP_BOX_I64 {
        Some((LANE_I64, LANE_NONE, LANE_TERM))
    } else if o == sy::OP_UNBOX_I64 {
        Some((LANE_TERM, LANE_NONE, LANE_I64))
    } else if o == sy::OP_FLOAT_BOX {
        Some((LANE_F64, LANE_NONE, LANE_TERM))
    } else if o == sy::OP_FLOAT_UNBOX {
        Some((LANE_TERM, LANE_NONE, LANE_F64))
    } else if o == sy::OP_BOX_BOOL {
        Some((LANE_BOOL, LANE_NONE, LANE_TERM))
    } else {
        None
    }
}

/// EXC-RAW: the raw stack trace, the third result of `GetException`, is no term of the source (a
/// tuple in memory, `.rawStacktrace` in Lean), so its SSA type `Term` does not say what its word
/// holds. `raw_vals(f)[v]`: value `v` is one, or a block parameter some edge passes one to.
fn raw_vals(f: &crate::ssa::SsaFunction) -> Vec<bool> {
    let mut raw = Vec::new();
    raw.resize(f.val_types.len(), false);
    let mut b = 0;
    while b < f.blocks.len() {
        raw_defs(&f.blocks[b].instrs, &mut raw);
        b += 1;
    }
    // (Most functions have none; this runs once per path.)
    if !any_true(&raw) {
        return raw;
    }
    let edges = arg_edges(f);
    let mut grew = true;
    while grew {
        grew = false;
        let mut e = 0;
        while e < edges.len() {
            if raw_pass(f, &edges[e], &mut raw) {
                grew = true;
            }
            e += 1;
        }
    }
    raw
}

fn any_true(xs: &[bool]) -> bool {
    let mut any = false;
    let mut i = 0;
    while i < xs.len() {
        if xs[i] {
            any = true;
        }
        i += 1;
    }
    any
}

fn is_raw(raw: &[bool], v: crate::ssa::ValId) -> bool {
    let i = v.0 as usize;
    if i < raw.len() {
        raw[i]
    } else {
        false
    }
}

fn raw_defs(instrs: &[crate::ssa::SsaInstr], raw: &mut Vec<bool>) {
    let mut i = 0;
    while i < instrs.len() {
        raw_def(&instrs[i], raw);
        i += 1;
    }
}

/// Mark the raw trace `ins` defines, if any. (A helper outside the loop of `raw_defs`, for Aeneas.)
fn raw_def(ins: &crate::ssa::SsaInstr, raw: &mut Vec<bool>) {
    if let crate::ssa::SsaInstr::Prim { op: crate::ssa::PrimOp::GetException, dsts, .. } = ins {
        if dsts.len() > 2 && (dsts[2].0 as usize) < raw.len() {
            raw[dsts[2].0 as usize] = true;
        }
    }
}

/// The edges of `f` that pass arguments to block parameters (a failure edge passes none).
fn arg_edges(f: &crate::ssa::SsaFunction) -> Vec<(u32, Vec<crate::ssa::ValId>)> {
    let mut out = Vec::new();
    let mut b = 0;
    while b < f.blocks.len() {
        term_edges(&f.blocks[b].term, &mut out);
        b += 1;
    }
    out
}

fn term_edges(t: &crate::ssa::SsaTerm, out: &mut Vec<(u32, Vec<crate::ssa::ValId>)>) {
    match t {
        crate::ssa::SsaTerm::Jump { target, args } => out.push((target.0, args.clone())),
        crate::ssa::SsaTerm::Branch { then_bb, then_args, else_bb, else_args, .. } => {
            out.push((then_bb.0, then_args.clone()));
            out.push((else_bb.0, else_args.clone()));
        }
        crate::ssa::SsaTerm::Switch { cases, default, default_args, .. } => {
            let mut k = 0;
            while k < cases.len() {
                out.push((cases[k].target.0, cases[k].args.clone()));
                k += 1;
            }
            out.push((default.0, default_args.clone()));
        }
        _ => {}
    }
}

/// Mark the parameters edge `e` passes a raw trace to. `true`: one was not marked yet.
fn raw_pass(f: &crate::ssa::SsaFunction, e: &(u32, Vec<crate::ssa::ValId>), raw: &mut Vec<bool>) -> bool {
    let mut grew = false;
    if (e.0 as usize) < f.blocks.len() {
        let ps = &f.blocks[e.0 as usize].params;
        let mut i = 0;
        while i < ps.len() && i < e.1.len() {
            let p = ps[i].0 as usize;
            if is_raw(raw, e.1[i]) && p < raw.len() && !raw[p] {
                raw[p] = true;
                grew = true;
            }
            i += 1;
        }
    }
    grew
}

/// Edge `e` passes a raw trace exactly to the parameters marked as one.
fn raw_edge_ok(f: &crate::ssa::SsaFunction, e: &(u32, Vec<crate::ssa::ValId>), raw: &[bool]) -> bool {
    if (e.0 as usize) < f.blocks.len() {
        let ps = &f.blocks[e.0 as usize].params;
        let mut ok = ps.len() == e.1.len();
        let mut i = 0;
        while i < ps.len() && ok {
            ok = is_raw(raw, ps[i]) == is_raw(raw, e.1[i]);
            i += 1;
        }
        ok
    } else {
        false
    }
}

fn none_raw(vs: &[crate::ssa::ValId], from: usize, raw: &[bool]) -> bool {
    let mut ok = true;
    let mut i = from;
    while i < vs.len() {
        if is_raw(raw, vs[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// `v` is of type `Term`.
fn is_term(f: &crate::ssa::SsaFunction, v: crate::ssa::ValId) -> bool {
    let i = v.0 as usize;
    if i < f.val_types.len() {
        match f.val_types[i] {
            crate::ssa::ValType::Term => true,
            _ => false,
        }
    } else {
        false
    }
}

/// The trace and the reason `ReRaise` reads (`args`, two of them) are terms: the runtime reads both
/// words as terms, and `wf` asks no type of them.
fn raise_terms(f: &crate::ssa::SsaFunction, args: &[crate::ssa::ValId]) -> bool {
    is_term(f, args[0]) && is_term(f, args[1])
}

/// Every operand in `args` is a term (`UpdateRecord`: the runtime reads all words as terms, and
/// `wf` asks no type of them).
fn all_terms(f: &crate::ssa::SsaFunction, args: &[crate::ssa::ValId]) -> bool {
    let mut i = 0;
    while i < args.len() {
        if !is_term(f, args[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every index in `idxs` is strictly below `size`.
fn idxs_below(idxs: &[u32], size: u32) -> bool {
    let mut i = 0;
    while i < idxs.len() {
        if idxs[i] >= size {
            return false;
        }
        i += 1;
    }
    true
}

fn bs_create_bin_args_ok(segments: &[crate::ssa::BsSegment], mut rem: usize) -> bool {
    let mut i = 0usize;
    while i < segments.len() {
        match segments[i].kind {
            crate::ssa::BsKind::String => {}
            _ => {
                if rem < 2 {
                    return false;
                }
                rem -= 2;
            }
        }
        i += 1;
    }
    rem == 0
}

/// `ReRaise` reads a raw trace first and nowhere else (the runtime would take a tuple of the same
/// shape apart, the source would not), then a term; `UpdateRecord` reads `1 + idxs.len()` terms
/// with all indices below `size`; `BsCreateBin` reads 2 terms per non-string segment; any other
/// instruction reads no raw trace.
fn raw_instr_ok(f: &crate::ssa::SsaFunction, ins: &crate::ssa::SsaInstr, raw: &[bool]) -> bool {
    match ins {
        crate::ssa::SsaInstr::Prim { op: crate::ssa::PrimOp::ReRaise, args, .. } => {
            if args.len() == 2 && is_raw(raw, args[0]) && raise_terms(f, args) {
                none_raw(args, 1, raw)
            } else {
                false
            }
        }
        crate::ssa::SsaInstr::Prim {
            op: crate::ssa::PrimOp::UpdateRecord { size, idxs, .. },
            args,
            ..
        } => {
            if args.len() == 1 + idxs.len() && idxs_below(idxs, *size) && all_terms(f, args) {
                none_raw(args, 0, raw)
            } else {
                false
            }
        }
        crate::ssa::SsaInstr::Prim {
            op: crate::ssa::PrimOp::BsCreateBin { segments, .. },
            args,
            ..
        } => {
            if bs_create_bin_args_ok(segments, args.len()) && all_terms(f, args) {
                none_raw(args, 0, raw)
            } else {
                false
            }
        }
        _ => {
            let mut us = Vec::new();
            crate::ssa::verify::instr_uses(ins, &mut us);
            none_raw(&us, 0, raw)
        }
    }
}

/// A terminator reads no raw trace but as an edge argument (`raw_edge_ok`).
fn raw_term_ok(t: &crate::ssa::SsaTerm, raw: &[bool]) -> bool {
    match t {
        crate::ssa::SsaTerm::Jump { .. } => true,
        crate::ssa::SsaTerm::Branch { cond, .. } => !is_raw(raw, *cond),
        crate::ssa::SsaTerm::Switch { val, .. } => !is_raw(raw, *val),
        _ => {
            let mut us = Vec::new();
            crate::ssa::verify::term_uses(t, &mut us);
            none_raw(&us, 0, raw)
        }
    }
}

/// The failure or exception edge of `ins`, if any, passes no argument: no parameter of its target
/// is a raw trace.
fn raw_exit_ok(f: &crate::ssa::SsaFunction, ins: &crate::ssa::SsaInstr, raw: &[bool]) -> bool {
    match crate::ssa::verify::instr_edge(ins) {
        Some(h) => {
            let t = h.0 as usize;
            if t < f.blocks.len() {
                none_raw(&f.blocks[t].params, 0, raw)
            } else {
                false
            }
        }
        None => true,
    }
}

fn raw_block_ok(f: &crate::ssa::SsaFunction, b: &crate::ssa::SsaBlock, raw: &[bool]) -> bool {
    let mut ok = raw_term_ok(&b.term, raw);
    let mut i = 0;
    while i < b.instrs.len() {
        if !raw_instr_ok(f, &b.instrs[i], raw) || !raw_exit_ok(f, &b.instrs[i], raw) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// **EXC-RAW**: a raw stack trace (`raw = raw_vals(f)`) is only passed on to a block parameter that
/// holds nothing else, or read by `ReRaise`, which reads nothing else as its trace. A parameter of
/// `f` (block 0) is none. Block 0 is no handler landing either: a function
/// entered by a call has no exception to land with.
fn raw_flow_ok(f: &crate::ssa::SsaFunction, raw: &[bool]) -> bool {
    let mut ok = f.blocks.is_empty() || none_raw(&f.blocks[0].params, 0, raw);
    if path_check::handler_at(f, 0) {
        ok = false;
    }
    let mut b = 0;
    while b < f.blocks.len() {
        if !raw_block_ok(f, &f.blocks[b], raw) {
            ok = false;
        }
        b += 1;
    }
    let edges = arg_edges(f);
    let mut e = 0;
    while e < edges.len() {
        if !raw_edge_ok(f, &edges[e], raw) {
            ok = false;
        }
        e += 1;
    }
    ok
}

/// The lane of node `x` (`LANE_NONE`: no node, or one that is no value; Lean `laneOf`).
fn node_lane(ar: &Arena, f: &crate::ssa::SsaFunction, raw: &[bool], x: u32) -> u8 {
    let i = x as usize;
    if i >= ar.nodes.len() {
        return LANE_NONE;
    }
    match ar.nodes[i] {
        Node::Val(v) => {
            let vi = v as usize;
            if is_raw(raw, crate::ssa::ValId(v)) {
                LANE_RAW
            } else if vi < f.val_types.len() {
                type_lane(f.val_types[vi])
            } else {
                LANE_NONE
            }
        }
        Node::Int(_) | Node::AtomC(_) | Node::NilC | Node::FloatC(_) | Node::LitC(_) => LANE_TERM,
        Node::I64C(_) => LANE_I64,
        Node::BoolC(_) => LANE_BOOL,
        Node::F64C(_) => LANE_F64,
        Node::Op(o, _, _) => match op_lanes(o) {
            Some((_, _, r)) => r,
            None => LANE_NONE,
        },
        _ => LANE_NONE,
    }
}

/// Operation `o` on `x` and `y` (`NONE`: absent) has the operand lanes its code asks.
fn op_fits(ar: &Arena, f: &crate::ssa::SsaFunction, raw: &[bool], o: u16, x: u32, y: u32) -> bool {
    match op_lanes(o) {
        Some((la, lb, _)) => {
            if node_lane(ar, f, raw, x) != la {
                false
            } else if y == NONE {
                true
            } else if lb == LANE_NONE {
                false
            } else {
                node_lane(ar, f, raw, y) == lb
            }
        }
        None => false,
    }
}

/// `Op(OP_MAKE_TUPLE, list, Int(n))` is read with its operands swapped, as in `kids_needed`.
fn node_typed(ar: &Arena, f: &crate::ssa::SsaFunction, raw: &[bool], n: Node) -> bool {
    match n {
        Node::Op(o, a, b) => {
            if o == crate::ssa_sym::ssa::OP_MAKE_TUPLE {
                op_fits(ar, f, raw, o, b, a)
            } else {
                op_fits(ar, f, raw, o, a, b)
            }
        }
        Node::Fails(o, a, b) => op_fits(ar, f, raw, o, a, b),
        _ => true,
    }
}

/// Every operation node (`Op`, `Fails`) of the arena is of a known code, on operands of the lanes
/// that code asks (SRC-TYPED, Lean `TypedOps`), and the raw stack traces of `f`, which no operation
/// takes, flow as EXC-RAW allows. The meaning of a value node, and so every word
/// rule about one, is read at these lanes; an operation outside them has no value.
/// O(delta) tail check for `advance_smf_after_branch`'s local arena snapshot: checks that every
/// node in `start..ar.nodes.len()` has operands `NONE` or `< i` (mirroring `arena_facts_ok`) and
/// satisfies `node_typed` (mirroring `typed_ops_ok`), and that `ar.nodes.len() <= MAX_NODES`.
pub fn smf_tail_ok(ar: &Arena, f: &crate::ssa::SsaFunction, start: usize) -> bool {
    use crate::ssa_sym::sym::MAX_NODES;
    let len = ar.nodes.len();
    if len > MAX_NODES {
        return false;
    }
    let raw = raw_vals(f);
    let mut ok = true;
    let mut i = start;
    while i < len && ok {
        let n = ar.nodes[i];
        let k = children(n);
        let need = kids_needed(n);
        let mut j = 0;
        while j < 3 {
            if k[j] == NONE {
                if j < 2 && (need >> j) & 1 == 1 {
                    ok = false;
                }
            } else if (k[j] as usize) >= i {
                ok = false;
            }
            j += 1;
        }
        if matches!(n, Node::Literal(_)) {
            ok = false;
        }
        if !node_typed(ar, f, &raw, n) {
            ok = false;
        }
        i += 1;
    }
    ok
}

pub fn typed_ops_ok(ar: &Arena, f: &crate::ssa::SsaFunction) -> bool {
    let raw = raw_vals(f);
    let mut ok = raw_flow_ok(f, &raw);
    let mut i = 0usize;
    while i < ar.nodes.len() {
        if !node_typed(ar, f, &raw, ar.nodes[i]) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Every register a segment step writes is of `roles` (BAR-NC-KEEP, with `reg_leaves_ok`): the
/// walk's register file only ever holds role registers, the ones a barrier's clobbers and the
/// runtime row account for.
pub fn seg_writes_ok(segs: &[Segment], roles: &[u32]) -> bool {
    let mut ok = true;
    let mut s = 0;
    while s < segs.len() {
        let mut j = 0;
        while j < segs[s].steps.len() {
            let mut k = 0;
            while k < segs[s].steps[j].writes.len() {
                if let Loc::Reg(r) = segs[s].steps[j].writes[k].loc {
                    let mut found = false;
                    let mut i = 0;
                    while i < roles.len() {
                        if roles[i] == r {
                            found = true;
                        }
                        i += 1;
                    }
                    if !found {
                        ok = false;
                    }
                }
                k += 1;
            }
            j += 1;
        }
        s += 1;
    }
    ok
}

/// Every register a cut contract names (`MachLoc::Reg`, bound by `start_loc` / read by
/// `end_loc`) is of `roles` (BAR-NC-KEEP, with `reg_leaves_ok` / `seg_writes_ok`: the walk's
/// register file starts with role registers only; reviewer B on #2039).
pub fn contract_regs_ok(cert: &crate::certfmt::Cert, roles: &[u32]) -> bool {
    let mut ok = true;
    let mut c = 0;
    while c < cert.contracts.len() {
        let mut i = 0;
        while i < cert.contracts[c].mach_locs.len() {
            if let crate::certfmt::MachLoc::Reg(r) = cert.contracts[c].mach_locs[i].0 {
                let mut found = false;
                let mut j = 0;
                while j < roles.len() {
                    if roles[j] == r {
                        found = true;
                    }
                    j += 1;
                }
                if !found {
                    ok = false;
                }
            }
            i += 1;
        }
        c += 1;
    }
    ok
}

/// No node at index `>= n0` is a source-value node (`Val`, the constants, `Op`, `Fails`): a
/// target step interns machine-side nodes only, so the source vocabulary a walk compares
/// against is exactly what existed before the step (LV). Checked after every target step of
/// `check_mach_listed`'s target walk; a step that made one is refused (`REJECT_SIZE`).
pub fn no_value_since(ar: &Arena, n0: usize) -> bool {
    let mut ok = true;
    let mut i = n0;
    while i < ar.nodes.len() && ok {
        match ar.nodes[i] {
            Node::Val(_)
            | Node::Int(_)
            | Node::AtomC(_)
            | Node::NilC
            | Node::FloatC(_)
            | Node::LitC(_)
            | Node::I64C(_)
            | Node::BoolC(_)
            | Node::F64C(_)
            | Node::Op(_, _, _)
            | Node::Fails(_, _, _) => ok = false,
            _ => {}
        }
        i += 1;
    }
    ok
}

/// A target step's verdict `c` after the `no_value_since` check from `n0` (`REJECT_SIZE` when
/// the step made a source-value node).
fn step_code(ar: &Arena, n0: usize, c: u8) -> u8 {
    if c != crate::opt_verify::VALID {
        c
    } else if no_value_since(ar, n0) {
        crate::opt_verify::VALID
    } else {
        crate::opt_verify::REJECT_SIZE
    }
}

/// The operand slots node `n`'s word shape reads (bit 0: `a`, bit 1: `b`), which
/// `arena_facts_ok` requires to be a real earlier node (LV, P1 12-16 04:10: a slot may be `NONE`
/// iff the shape does not read it; Lean `Arena.WF`, `SsaSym/DenoteW.lean`). `Op` / `Fails` need
/// their first operand, the second being the absent operand of a one-operand operation, except
/// `Op(OP_MAKE_TUPLE, list, Int(n))`, whose element list is `NONE` for an empty tuple and whose
/// arity is always there (the value side's `Arena.WF`, `SsaSym/Mirror.lean`, which reads it with
/// its operands swapped; LV 12-19 FIN-PRE-OF-FACTS); the read leaves `in_reg` / `in_flags` read
/// neither, `in_mem` reads `a`; `Add`..`Mul`, `SetCC` and any other `Opaque` read both; `Shift` /
/// `Load` read `a`; the rest have no operands.
fn kids_needed(n: Node) -> u32 {
    match n {
        Node::Add(_, _) | Node::Sub(_, _) | Node::And(_, _) => 3,
        Node::Or(_, _) | Node::Xor(_, _) | Node::Mul(_, _) => 3,
        Node::SetCC(_, _, _) => 3,
        Node::Shift(_, _, _) => 1,
        Node::Load(_, _) => 1,
        Node::Op(o, _, _) => {
            if o == crate::ssa_sym::ssa::OP_MAKE_TUPLE {
                2
            } else {
                1
            }
        }
        Node::Fails(_, _, _) => 1,
        Node::Opaque(_, _, _) => match leaf(n) {
            Some(Leaf::Reg(_)) => 0,
            Some(Leaf::Flags) => 0,
            Some(Leaf::Mem(_, _)) => 1,
            None => 3,
        },
        _ => 0,
    }
}

/// Operand nodes of a node (`NONE` where absent).
fn children(n: Node) -> [u32; 3] {
    match n {
        Node::Op(_, a, b) => [a, b, NONE],
        Node::Fails(_, a, b) => [a, b, NONE],
        Node::Add(a, b) => [a, b, NONE],
        Node::Sub(a, b) => [a, b, NONE],
        Node::And(a, b) => [a, b, NONE],
        Node::Or(a, b) => [a, b, NONE],
        Node::Xor(a, b) => [a, b, NONE],
        Node::Mul(a, b) => [a, b, NONE],
        Node::Shift(_, a, _) => [a, NONE, NONE],
        Node::Load(a, _) => [a, NONE, NONE],
        Node::SetCC(_, a, b) => [a, b, NONE],
        Node::Opaque(_, a, b) => [a, b, NONE],
        _ => [NONE, NONE, NONE],
    }
}

fn m(memo: &[(u32, u32)], x: u32) -> u32 {
    if x == NONE {
        NONE
    } else {
        memo_get(memo, x)
    }
}

/// Node `x` with its operands replaced by their substitutions (`memo`) and leaves resolved.
fn rebuild(ar: &mut Arena, st: &mut MState, memo: &[(u32, u32)], x: u32) -> u32 {
    let n = ar.get(x);
    match leaf(n) {
        Some(Leaf::Reg(r)) => return reg_get(ar, st, r),
        Some(Leaf::Flags) => {
            if st.flags == NONE {
                st.flags = ar.fresh();
            }
            return st.flags;
        }
        Some(Leaf::Mem(a, w)) => return mem_read(ar, st, m(memo, a), w),
        None => {}
    }
    match n {
        Node::SetCC(c, a, b) => {
            // `SetCC(c, InFlags, InFlags)`: a branch on the flags before the step.
            let fa = ar.get(a) == in_flags() && ar.get(b) == in_flags();
            if fa {
                let fl = m(memo, a);
                match ar.get(fl) {
                    Node::Sub(p, q) if c <= 11 => ar.intern(Node::SetCC(c, p, q)),
                    _ => {
                        let ci = ar.imm(c as u64);
                        ar.intern(Node::Opaque(OPQ_FLAGS_COND, ci, fl))
                    }
                }
            } else {
                ar.intern(Node::SetCC(c, m(memo, a), m(memo, b)))
            }
        }
        // Value-side operations are not machine nodes (`MachTree`): never rebuilt.
        Node::Op(..) | Node::Fails(..) => NONE,
        // Word arithmetic is rebuilt through the arena's canonical constructors (affine sums,
        // ordered commutative operands, constant folding), the same normal form the value side's
        // `wexpand` builds in; flags nodes are the exception (`subst_flags`).
        Node::Add(a, b) => ar.add(m(memo, a), m(memo, b), false),
        Node::Sub(a, b) => ar.add(m(memo, a), m(memo, b), true),
        Node::And(a, b) => ar.alu(AluOp::And, m(memo, a), m(memo, b)),
        Node::Or(a, b) => ar.alu(AluOp::Or, m(memo, a), m(memo, b)),
        Node::Xor(a, b) => ar.alu(AluOp::Xor, m(memo, a), m(memo, b)),
        Node::Mul(a, b) => ar.alu(AluOp::Mul, m(memo, a), m(memo, b)),
        Node::Shift(s, a, k) => ar.intern(Node::Shift(s, m(memo, a), k)),
        Node::Load(a, e) => ar.intern(Node::Load(m(memo, a), e)),
        Node::Opaque(o, a, b) => {
            if term_cmp_seg_of(n).is_some() {
                // The current memory: this epoch's entry memory and its writes so far.
                // Counted before the cast: a number of writes past 32 bits is refused, not truncated.
                if st.epoch >= TERM_CMP_EPOCHS || st.mem.len() >= TERM_CMP_WRITES as usize {
                    NONE
                } else {
                    let n = st.mem.len() as u32;
                    let k = OPQ_TERM_CMP + 2 * (st.epoch * TERM_CMP_WRITES + n) + (o - OPQ_TERM_CMP_SEG);
                    ar.intern(Node::Opaque(k, m(memo, a), m(memo, b)))
                }
            } else {
                ar.intern(Node::Opaque(o, m(memo, a), m(memo, b)))
            }
        }
        _ => x,
    }
}

/// A flags write (`FlagsW`): `Sub(a, b)` / `Add(a, b)` keep their raw shape (the compare's two
/// operands matter, not their difference), operands substituted; `InFlags` is the current flags.
fn subst_flags(ar: &mut Arena, st: &mut MState, n: u32) -> u32 {
    match ar.get(n) {
        Node::Sub(a, b) => {
            let x = subst(ar, st, a);
            let y = subst(ar, st, b);
            if x == NONE || y == NONE {
                NONE
            } else {
                ar.intern(Node::Sub(x, y))
            }
        }
        Node::Add(a, b) => {
            let x = subst(ar, st, a);
            let y = subst(ar, st, b);
            if x == NONE || y == NONE {
                NONE
            } else {
                ar.intern(Node::Add(x, y))
            }
        }
        Node::Mul(a, b) => {
            let x = subst(ar, st, a);
            let y = subst(ar, st, b);
            if x == NONE || y == NONE {
                NONE
            } else {
                ar.intern(Node::Mul(x, y))
            }
        }
        _ => subst(ar, st, n),
    }
}

/// The value a write stores, resolved before the step (`NONE`-valued writes clobber).
fn write_val(ar: &mut Arena, st: &mut MState, w: &Write) -> u32 {
    if w.val == NONE {
        ar.fresh()
    } else if w.loc == Loc::Flags {
        subst_flags(ar, st, w.val)
    } else {
        subst(ar, st, w.val)
    }
}

/// The address a memory write stores to, resolved before the step (`0` for other locations).
fn write_addr(ar: &mut Arena, st: &mut MState, w: &Write) -> u32 {
    match &w.loc {
        Loc::Mem { addr, .. } => subst(ar, st, *addr),
        _ => 0,
    }
}

/// A memory write narrower than a word. The model's stores are 8 bytes (`MachEv` `Store`); no
/// emitted segment writes fewer (census: 0 of 56,964 OTP `Loc::Mem` writes), so they are
/// refused, fail closed, rather than modelled.
fn narrow_mem(w: &Write) -> bool {
    match w.loc {
        Loc::Mem { width, .. } => width != 8,
        _ => false,
    }
}

/// Is `w`, a write at the resolved address `a`, into a runtime static region? (A helper outside
/// the loop of `apply_writes`, for Aeneas.)
fn writes_static(ar: &Arena, a: u32, w: &Write) -> bool {
    match &w.loc {
        Loc::Mem { width, .. } => {
            if in_nif_bitmap(ar, a) {
                true
            } else {
                *width == 8 && nif_modules_ptr(ar, a)
            }
        }
        _ => false,
    }
}

/// Is `w` a memory write of a value `v` that holds a bitmap base (BITMAP-PROVENANCE)? (A helper
/// outside the loop of `apply_writes`, for Aeneas.)
fn stores_bitmap_base(ar: &Arena, v: u32, w: &Write) -> bool {
    match &w.loc {
        Loc::Mem { .. } => holds_bitmap_base(ar, v),
        _ => false,
    }
}

/// Does a register of `st` hold a bitmap base (BITMAP-PROVENANCE)?
fn regs_hold_bitmap_base(ar: &Arena, st: &MState) -> bool {
    let mut found = false;
    let mut r = 0;
    while r < st.regs.len() && !found {
        found = holds_bitmap_base(ar, st.regs[r].1);
        r += 1;
    }
    found
}

/// The heap register's node before this step (`NONE`: no heap register, or not yet read).
fn heap_now(st: &MState) -> u32 {
    if st.heap_reg == NONE {
        return NONE;
    }
    let i = find_reg(&st.regs, st.heap_reg);
    if i < st.regs.len() && st.regs[i].0 == st.heap_reg {
        st.regs[i].1
    } else {
        NONE
    }
}

/// Is `k` a mutable field offset of a boxed `MatchCtx`: `SUB_BIN_SIZE` (`+6`, raw `+8`) or
/// `SUB_BIN_OFFSET` (`+14`, raw `+16`)?
fn cursor_offset_ok(k: i64) -> bool {
    let size_off = crate::abi_names::term_layout::SUB_BIN_SIZE as i64 * 8 - 2;
    let pos_off = crate::abi_names::term_layout::SUB_BIN_OFFSET as i64 * 8 - 2;
    k == size_off || k == pos_off
}

/// Option 3 red line 5/6: a write of `v` into `SUB_BIN_OFFSET` (`+14`) of a `MatchCtx` must keep
/// `MATCH_CTX_FLAG` (bit 62) set and never carry from bit 61 into bit 62. Fail-closed: accepts
/// only an immediate with bit 62 set (`Imm(c)` with `c & MATCH_CTX_FLAG != 0`), or an `Add` of an
/// immediate offset (with bit 62 set) and a bounded bit delta such that `(raw_pos + bits) <
/// MATCH_CTX_FLAG` (no bit 61→62 carry). Dynamic `Add(Load(b + 14, _), Imm(delta))` is deferred
/// until it is statically bound to a dominating `remaining >= delta` guard.
fn cursor_pos_ok(ar: &Arena, v: u32) -> bool {
    let flag = crate::abi_names::term_layout::MATCH_CTX_FLAG;
    match ar.get(v) {
        Node::Imm(c) => c & flag != 0,
        Node::Add(x, y) => match (ar.get(x), ar.get(y)) {
            (Node::Imm(cx), Node::Imm(cy)) => {
                if cx & flag != 0 {
                    let raw = cx & !flag;
                    raw < flag && cy < flag - raw
                } else if cy & flag != 0 {
                    let raw = cy & !flag;
                    raw < flag && cx < flag - raw
                } else {
                    false
                }
            }
            _ => false,
        },
        _ => false,
    }
}

/// Whether no write in the current epoch (`st.mem[st.mem_facts..]`) overlaps or may alias
/// `[target_b + target_off, target_b + target_off + width)`. Writes to `RG_STACK` or `RG_CTX`
/// are disjoint from heap `MatchCtx` cursors; any other base is conservatively treated as a
/// potential alias.
fn mem_unmodified_base_off(ar: &Arena, st: &MState, target_b: u32, target_off: i64, width: u8) -> bool {
    let mut i = st.mem.len();
    while i > st.mem_facts {
        i -= 1;
        let (a, w, _) = st.mem[i];
        let (ab, aoff) = base_off(ar, a);
        if ab == target_b {
            let a_end = aoff.saturating_add(w as i64);
            let t_end = target_off.saturating_add(width as i64);
            if aoff < t_end && target_off < a_end {
                return false;
            }
        } else {
            let r = region_of(ar, st, a, w);
            if r != RG_STACK && r != RG_CTX {
                return false;
            }
        }
    }
    true
}

/// Whether `st.ctx_rem_bounds` holds a dominating bound `(ctx, st.epoch, k)` with `delta <= k`.
fn has_ctx_rem_bound(st: &MState, ctx: u32, delta: u64) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < st.ctx_rem_bounds.len() && !found {
        let (b, ep, k) = st.ctx_rem_bounds[i];
        if b == ctx && ep == st.epoch && delta <= k {
            found = true;
        }
        i += 1;
    }
    found
}

/// Guarded cursor position check (`SUB_BIN_OFFSET` at `+14`): accepts static `cursor_pos_ok`
/// values, or `Add(Load(ctx + 14, ep_p), Imm(delta))` (either operand order) when:
/// - `ep_p == st.epoch` (no cross-epoch stale position load),
/// - `delta < MATCH_CTX_FLAG` (rules out `u64::MAX` and bit-62 overflow),
/// - a dominating `remaining >= k` bound for `(ctx, st.epoch)` exists with `delta <= k`, and
/// - neither `ctx + 6` (`SUB_BIN_SIZE`) nor `ctx + 14` (`SUB_BIN_OFFSET`) was overwritten or
///   potentially aliased in `st.mem[st.mem_facts..]`.
fn cursor_pos_guarded_ok(ar: &Arena, st: &MState, ctx: u32, v: u32) -> bool {
    if cursor_pos_ok(ar, v) {
        return true;
    }
    let flag = crate::abi_names::term_layout::MATCH_CTX_FLAG;
    let size_off = crate::abi_names::term_layout::SUB_BIN_SIZE as i64 * 8 - 2;
    let pos_off = crate::abi_names::term_layout::SUB_BIN_OFFSET as i64 * 8 - 2;
    let (x, y) = match ar.get(v) {
        Node::Add(x, y) => (x, y),
        _ => return false,
    };
    let (load_node, delta) = match (ar.get(x), ar.get(y)) {
        (Node::Load(a, ep), Node::Imm(d)) => ((a, ep), d),
        (Node::Imm(d), Node::Load(a, ep)) => ((a, ep), d),
        _ => return false,
    };
    let (a, ep_p) = load_node;
    if ep_p != st.epoch || delta >= flag {
        return false;
    }
    let (b, off) = base_off(ar, a);
    if b != ctx || off != pos_off {
        return false;
    }
    if !has_ctx_rem_bound(st, ctx, delta) {
        return false;
    }
    mem_unmodified_base_off(ar, st, ctx, pos_off, 8) && mem_unmodified_base_off(ar, st, ctx, size_off, 8)
}

/// Option 3 cursor write check (`RG_CURSOR`): `width == 8`, target address is a mutable field
/// (`SUB_BIN_SIZE` at `+6` or `SUB_BIN_OFFSET` at `+14`) of a live `MatchCtx` in `st.ctx_slots`,
/// and any write to `SUB_BIN_OFFSET` satisfies `cursor_pos_guarded_ok` (red lines 5 & 6).
fn cursor_write_ok(ar: &Arena, st: &MState, a: u32, v: u32, w: &Write) -> bool {
    let width = match &w.loc {
        Loc::Mem { width, .. } => *width,
        _ => return false,
    };
    if width != 8 || region_of(ar, st, a, width) != RG_CURSOR {
        return false;
    }
    let (b, k) = base_off(ar, a);
    let pos_off = crate::abi_names::term_layout::SUB_BIN_OFFSET as i64 * 8 - 2;
    if k == pos_off {
        cursor_pos_guarded_ok(ar, st, b, v)
    } else {
        true
    }
}

/// **STORE-REGION** (`RULES.md`; `StepPrem.vle`: the heap view only grows along a step without a
/// collection). `heapView` reads every word of `[youngLo, heap register)`, so a memory write must
/// lie outside the view as of this step: in the stack (`RG_STACK`), in a process-context word
/// (`RG_CTX`), or in this epoch's allocation (`RG_ALLOC`) **at or above the heap register's
/// current node** (initialise, then bump). Any other store is refused: an object of the heap
/// view (`RG_HEAP`), an unknown address (`RG_NONE`), an ALLOC address below the current register
/// (already in the view). Register and flag writes are not stores.
fn store_region_ok(ar: &Arena, st: &MState, a: u32, w: &Write) -> bool {
    let width = match &w.loc {
        Loc::Mem { width, .. } => *width,
        _ => return true,
    };
    let r = region_of(ar, st, a, width);
    if r == RG_STACK {
        return true;
    }
    if r == RG_CTX {
        // Compiled code writes only the ctx x registers; the runtime's own words (heap top and
        // limit, stack limit, saved pc / sp, reductions, the exception words) are not stores of
        // compiled code (`MachEv.Separated`'s remark, P1 ruling 12-16 16:22).
        let (_, k) = base_off(ar, a);
        return ctx_x_reg_offset(k);
    }
    if r != RG_ALLOC {
        return false;
    }
    at_or_above_heap(ar, st, a)
}

/// **SEG-NO-MAP-HDR**: a store into this epoch's allocation (`RG_ALLOC`) whose value is an
/// immediate map header (`Imm(c)`, `c & 0x3F == HDR_MAP`). Compiled code writes object headers as
/// immediates and builds no map object (maps come from runtime rows and literals), so such a
/// store is refused: every map object `FullRepr` reaches in the heap view is the runtime's.
fn stores_map_header(ar: &Arena, st: &MState, a: u32, v: u32, w: &Write) -> bool {
    let width = match &w.loc {
        Loc::Mem { width, .. } => *width,
        _ => return false,
    };
    if region_of(ar, st, a, width) != RG_ALLOC {
        return false;
    }
    match ar.get(v) {
        Node::Imm(c) => c & 0x3F == crate::abi::HDR_MAP,
        _ => false,
    }
}

/// Is `k` a ctx x register (`CTX_OFF_X_REGS + 8 i`, `i < CTX_X_REG_COUNT`)?
fn ctx_x_reg_offset(k: i64) -> bool {
    let x0 = crate::abi::CTX_OFF_X_REGS as i64;
    k >= x0 && (k - x0) % 8 == 0 && (k - x0) / 8 < crate::abi::CTX_X_REG_COUNT as i64
}

/// `x` is the heap register's current node plus a non-negative offset (same base node, offset at
/// least the register's).
fn at_or_above_heap(ar: &Arena, st: &MState, x: u32) -> bool {
    let cur = heap_now(st);
    if cur == NONE {
        return false;
    }
    let (bx, kx) = base_off(ar, x);
    let (bc, kc) = base_off(ar, cur);
    bx == bc && kx >= kc
}

/// **STORE-REGION**, the register half: inside an epoch the heap register only rises, within the
/// room a heap check gave. A write of the heap register is accepted only as `heap0 + k` with
/// `heap0` set and `kc <= k <= room` (`heap_bump_ok`); any other value (a reload, a decrease, a
/// different base, a rise past the room or without one) is refused. Other writes pass.
fn heap_reg_rises(ar: &Arena, st: &MState, v: u32, w: &Write) -> bool {
    match &w.loc {
        Loc::Reg(r) if st.heap_reg != NONE && *r == st.heap_reg => heap_bump_ok(ar, st, v),
        _ => true,
    }
}

/// A new heap-register value inside this epoch's allocation: `heap0 + k` with `heap0` set (a
/// heap check gave room) and `kc <= k <= room`, `kc` the current register's offset from `heap0`,
/// and `k - kc` a multiple of 8 (HEAP-BUMP-8: compiled code moves the heap register by whole
/// words, so it stays 8-aligned from an aligned `heap0`). So the register neither falls nor
/// passes the room the heap check gave (`Separated`, `vle`). The current offset `kc` must be
/// non-negative too (CUT-HEAP-BUMP, fail-closed): the heap check sets the register to `heap0`
/// itself and it only rises, so a register below `heap0` is never a compiled state; with
/// `0 <= kc <= k <= room` the new word `heap0 + k` is in `[heap0, heap0 + room]` as integers, with
/// no signed offset wrapping mod 2^64, and `k - kc` cannot overflow.
fn heap_bump_ok(ar: &Arena, st: &MState, v: u32) -> bool {
    if st.heap0 == NONE || st.room <= 0 {
        return false;
    }
    let cur = heap_now(st);
    if cur == NONE {
        return false;
    }
    let (bv, kv) = base_off(ar, v);
    let (bc, kc) = base_off(ar, cur);
    bv == st.heap0 && bc == st.heap0 && kc >= 0 && kv >= kc && kv <= st.room && (kv - kc) % 8 == 0
}

/// Is `w`, a write at the resolved address `a`, a stack write at or above the entry stack
/// pointer: base `SpEntry`, offset `k` with `k + width > 0` (C2: a function's stack writes stay
/// in its own frame, `[SpEntry - lo, SpEntry)`)? (A helper outside the loop of `apply_writes`.)
fn writes_outside_frame(ar: &Arena, a: u32, w: &Write) -> bool {
    match &w.loc {
        Loc::Mem { width, .. } => {
            let (b, k) = base_off(ar, a);
            match ar.get(b) {
                Node::SpEntry => k.saturating_add(*width as i64) > 0,
                // A stack address at a non-constant offset (`SpEntry` under a sum whose other
                // terms are not constants): which frame word it writes is unknown, so it may be
                // the caller's (C2, fail-closed; #1754 review P2-1).
                _ => sums_over_sp_entry(ar, b),
            }
        }
        _ => false,
    }
}

/// Does node `b` reach `SpEntry` through `Add` / `Sub` operands? A work list over the sum's
/// nodes, at most `MAX_SUM_WALK` of them; a longer walk answers `true` (fail-closed).
fn sums_over_sp_entry(ar: &Arena, b: u32) -> bool {
    // `push`, not `vec![b]`: the macro's boxed slice needs `MaybeUninit`, outside the Aeneas model.
    let mut work: Vec<u32> = Vec::new();
    work.push(b);
    let mut seen = 0usize;
    let mut found = false;
    while !work.is_empty() && !found {
        let last = work.len() - 1;
        let n = work[last];
        work.resize(last, 0);
        seen += 1;
        if seen > MAX_SUM_WALK {
            found = true;
        } else {
            match ar.get(n) {
                Node::SpEntry => found = true,
                Node::Add(x, y) | Node::Sub(x, y) => {
                    work.push(x);
                    work.push(y);
                }
                _ => {}
            }
        }
    }
    found
}

/// The most sum nodes `sums_over_sp_entry` visits.
const MAX_SUM_WALK: usize = 64;

/// Apply a step's writes: every value is resolved in the state before the step, then all are
/// written (`NONE`: clobber to a fresh node). `false` when a value cannot be resolved.
#[allow(clippy::if_same_then_else)] // Separate arms: the shape Aeneas translates (no `||` of calls).
pub fn apply_writes(ar: &mut Arena, st: &mut MState, ws: &[Write]) -> bool {
    let mut vals: Vec<u32> = Vec::new();
    let mut addrs: Vec<u32> = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < ws.len() && ok {
        let v = write_val(ar, st, &ws[i]);
        let a = write_addr(ar, st, &ws[i]);
        if v == NONE || a == NONE || narrow_mem(&ws[i]) {
            ok = false;
        } else if writes_static(ar, a, &ws[i]) {
            // Compiled code never writes a runtime static region (SEP clause 5).
            ok = false;
        } else if stores_bitmap_base(ar, v, &ws[i]) {
            // BITMAP-PROVENANCE: a bitmap pointer never goes to memory.
            ok = false;
        } else if !store_region_ok(ar, st, a, &ws[i]) && !cursor_write_ok(ar, st, a, v, &ws[i]) {
            ok = false;
        } else if !heap_reg_rises(ar, st, v, &ws[i]) {
            ok = false;
        } else if stores_map_header(ar, st, a, v, &ws[i]) {
            // SEG-NO-MAP-HDR: compiled code builds no map object.
            ok = false;
        } else if writes_outside_frame(ar, a, &ws[i]) {
            // C2: compiled code writes the stack only below the entry stack pointer (its own
            // frame); the entry SP and above are the caller's (return address and up).
            ok = false;
        }
        vals.push(v);
        addrs.push(a);
        i += 1;
    }
    let mut i = 0;
    while i < ws.len() && ok {
        match &ws[i].loc {
            Loc::Reg(r) => reg_set(st, *r, vals[i]),
            Loc::Flags => st.flags = vals[i],
            Loc::Mem { width, .. } => st.mem.push((addrs[i], *width, vals[i])),
        }
        i += 1;
    }
    ok
}

/// Start a new epoch: drop the write list.
pub fn new_epoch(st: &mut MState) {
    st.mem = Vec::new();
    st.mem_facts = 0;
    st.room = 0;
    st.heap0 = NONE;
    st.epoch += 1;
    st.epoch_regs = st.regs.clone();
    st.ctx_rem_bounds = Vec::new();
}

/// Is `x` a value-layer node (it denotes a value's representation in the current heap and so
/// survives a GC's relocation)?
pub fn is_value_node(ar: &Arena, x: u32) -> bool {
    match ar.get(x) {
        Node::Val(_) => true,
        Node::Int(_) => true,
        Node::AtomC(_) => true,
        Node::NilC => true,
        Node::LitC(_) => true,
        Node::I64C(_) => true,
        Node::BoolC(_) => true,
        Node::F64C(_) => true,
        Node::Op(_, _, _) => true,
        _ => false,
    }
}

/// Is `x` a **`Term`-lane** value node? Only a term is relocated with its value by a
/// collection (`MachEv.Relocated` keeps `FullRepr`); a raw-lane value (`I64C`, `BoolC`, `F64C`,
/// an `I64` / `Bool` / `F64` `Val`, an `Op` with a raw result) held at a root has no such
/// guarantee. A `Val` is a term when it is in `st.terms` (every `Term`-lane value of the
/// function at the path's start, kept by `gc_filter_facts` while a register or carried slot
/// holds it); the term constants (`Int`, `AtomC`, `NilC`, `FloatC`, `LitC`); an `Op` whose
/// result is a term (`term_result_op`). Anything else: not a term (fail-closed).
pub fn is_term_value(ar: &Arena, st: &MState, x: u32) -> bool {
    match ar.get(x) {
        Node::Val(_) => contains(&st.terms, x),
        Node::Int(_) => true,
        Node::AtomC(_) => true,
        Node::NilC => true,
        Node::FloatC(_) => true,
        Node::LitC(_) => true,
        Node::Op(op, _, _) => term_result_op(op),
        _ => false,
    }
}

/// The value operations (`ssa_sym::ssa::OP_*`) whose result is a `Term`: term arithmetic, tuple
/// and cons field reads, tuple / cons construction, and the boxings (`BoxI64`, `FloatBox`,
/// `BoxBool`). Every other operation's result is a raw lane (`I64`, `Bool`, `F64`), a match
/// context or an operand list.
fn term_result_op(op: u16) -> bool {
    use crate::ssa_sym::ssa::*;
    op == OP_ADD_TERM
        || op == OP_SUB_TERM
        || op == OP_MUL_TERM
        || op == OP_TUPLE_GET
        || op == OP_CONS_HEAD
        || op == OP_CONS_TAIL
        || op == OP_MAKE_TUPLE
        || op == OP_MAKE_CONS
        || op == OP_BOX_I64
        || op == OP_FLOAT_BOX
        || op == OP_BOX_BOOL
}

pub(crate) fn loc_in(ls: &[Loc], l: &Loc) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < ls.len() {
        if ls[i] == *l {
            found = true;
        }
        i += 1;
    }
    found
}

/// A one-sided GC step: the epoch boundary (`gc_boundary`) with `kept` as the saved locations,
/// then the flags become fresh, a new epoch starts holding the carried frame slots, and (with a
/// heap register and `room > 0`) the new allocation region. `false` when a callee-saved register's
/// home does not hold its entry word (`csr_homes_ok`), or the boundary refuses.
pub fn apply_gc(ar: &mut Arena, st: &mut MState, roots: &[Loc], kept: &[Loc], room: u32, entered: bool) -> bool {
    if !csr_homes_ok(ar, st, entered) {
        return false;
    }
    let saved = with_csrs(kept);
    let carry = match gc_boundary(ar, st, roots, &saved, entered) {
        Some(c) => c,
        None => return false,
    };
    st.flags = NONE;
    new_epoch(st);
    st.mem = carry;
    st.mem_facts = st.mem.len();
    if st.heap_reg != NONE && room > 0 {
        st.heap0 = reg_get(ar, st, st.heap_reg);
        st.room = room as i64;
    }
    true
}

/// The epoch boundary of a collection (a `Gc` step, or a barrier that may collect), before the
/// epoch changes. One rule for both (NODE-ID 2):
/// * **Memory** (the frame-slot roots): the slot's address must resolve and be GC-stable, and its
///   word must read, or the boundary is refused. A root slot is carried when it holds a
///   `Term`-lane value node (the collector relocates the root and the value's representation moves with it). Every
///   other memory word is dropped with the epoch: `saved` is read for registers only (no producer
///   emits a saved slot: the `kept` of `segprod`'s `Gc` steps names registers only, a barrier's
///   saved set is its unwritten registers), so a memory location in `saved` carries nothing.
/// * **Registers**: a root keeps its node when it is a `Term`-lane value node (`is_term_value`)
///   or an immediate word (the
///   collector rewrites a root's word as a term, so a GC-stable word that may be a heap pointer,
///   `Load(p, e_old)`, is not kept); a saved register that is not a root keeps a GC-stable word.
///   Every other register is bound to a fresh node.
/// * **Names** (MOVED-OK): the fresh node of a root register is recorded with the word the register
///   held (`record_moved`). A name is never shared, even by two roots that hold one word, and says
///   nothing else: it is in no fact list. A root slot whose word is not carried gets no name.
/// * The facts about nodes the collection may free are dropped (`gc_filter_facts`).
///
/// The carried slots, or `None` when refused.
#[allow(clippy::if_same_then_else)] // Separate arms: the shape Aeneas translates (no `||` of calls).
pub fn gc_boundary(ar: &mut Arena, st: &mut MState, roots: &[Loc], saved: &[Loc], entered: bool) -> Option<Vec<(u32, u8, u32)>> {
    // BITMAP-PROVENANCE: no register holds a bitmap pointer across the boundary (binding it
    // fresh would lose its provenance).
    if regs_hold_bitmap_base(ar, st) {
        return None;
    }
    let epoch = st.epoch;
    let mut ok = true;
    let mut carry: Vec<(u32, u8, u32)> = Vec::new();
    let known = known_terms(ar, st);
    let mut uncarried: Vec<(u32, u8, u32)> = Vec::new();
    let root_slots = mem_locs(roots);
    let mut i = 0;
    while i < root_slots.len() && ok {
        let (addr, w) = root_slots[i];
        let a = subst(ar, st, addr);
        // The slot does not move with the collection: its address must be GC-stable.
        if a == NONE {
            ok = false;
        } else if !gc_stable(ar, a, epoch, &st.unboxed) {
            ok = false;
        } else if !addr_tree(ar, a) {
            // SLOT-ADDR-NOVAL: a root slot's address is a stack address, nothing else.
            ok = false;
        } else {
            let v = mem_read(ar, st, a, w);
            if v == NONE {
                ok = false;
            } else if slot_carries(ar, st, v) {
                carry.push((a, w, v));
            } else if w == 8 && csr_leaf(ar, v) == NONE {
                uncarried.push((a, w, v));
            }
        }
        i += 1;
    }
    // A home save slot is carried with its entry word `Csr(r)` (the collector relocates the
    // caller's CSR word there, `csr_locs`), root or not, when it holds that word; a home slot
    // holding anything else carries nothing, and `Reg r` is not the home: the CSR fact is lost
    // on both (fail-closed).
    let mut h = 0;
    while h < st.csr_homes.len() {
        let r = st.csr_homes[h].0;
        let a = csr_home_slot(st, r, entered);
        if a != NONE {
            let v = mem_read(ar, st, a, 8);
            let c = ar.intern(Node::Csr(r as u8));
            if v == c {
                carry.push((a, 8, c));
            }
        }
        h += 1;
    }
    // A non-collecting stack-growth boundary (`!entered`, `GrowStack`) writes no `ctx` x register
    // slot, so those slots keep their current words across the boundary.
    if !entered {
        carry_ctx_x_slots(ar, st, epoch, &mut carry);
    }
    let closed = closed_epoch(st);
    let old = st.regs.clone();
    let mut r = 0;
    while r < st.regs.len() {
        let l = Loc::Reg(st.regs[r].0);
        let v = st.regs[r].1;
        let keep = reg_keeps(ar, st, roots, saved, &l, v, epoch, entered);
        if !keep {
            st.regs[r].1 = ar.fresh();
        }
        r += 1;
    }
    gc_filter_facts(ar, st, roots, &carry);
    record_moved(st, closed, roots, &old);
    carry_known_moved(st, &known);
    if ok {
        carry_moved_root_slots(ar, st, epoch, &uncarried, &mut carry);
        Some(carry)
    } else {
        None
    }
}

/// B2: a known-term word held in a register or slot before a collection, with its tag and size.
fn known_terms(ar: &Arena, st: &MState) -> Vec<(u32, u64, i64)> {
    let mut out: Vec<(u32, u64, i64)> = Vec::new();
    let mut i = 0;
    while i < st.regs.len() {
        let w = st.regs[i].1;
        record_known_word(ar, st, w, &mut out);
        i += 1;
    }
    let mut j = 0;
    while j < st.mem.len() {
        let w = st.mem[j].2;
        record_known_word(ar, st, w, &mut out);
        j += 1;
    }
    out
}

fn known_contains(xs: &[(u32, u64, i64)], w: u32) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if xs[i].0 == w {
            return true;
        }
        i += 1;
    }
    false
}

fn record_known_word(ar: &Arena, st: &MState, w: u32, out: &mut Vec<(u32, u64, i64)>) {
    if w != NONE
        && matches!(ar.get(w), Node::Load(..) | Node::Fresh(_))
        && is_known_term(ar, st, w)
        && (contains(&st.terms, w) || (!has_tag(&st.tags, w) && !has_size(&st.sizes, w)))
        && !known_contains(out, w)
    {
        out.push((w, fact_of(&st.tags, w), size_of_obj(&st.sizes, w)));
    }
}

/// B2: carry known-term membership, tag, and size onto the post-GC fresh names of `st.epoch + 1`.
fn carry_known_moved(st: &mut MState, known: &[(u32, u64, i64)]) {
    let target_ep = st.epoch + 1;
    let mut j = 0;
    while j < st.moved.len() {
        let (e, w, k) = st.moved[j];
        if e == target_ep && !contains(&st.terms, k) {
            let mut m = 0;
            let mut matched = false;
            while m < known.len() && !matched {
                if known[m].0 == w {
                    st.terms.push(k);
                    if known[m].1 != u64::MAX {
                        st.tags.push((k, known[m].1));
                    }
                    if known[m].2 > 1 {
                        st.sizes.push((k, known[m].2));
                    }
                    matched = true;
                }
                m += 1;
            }
        }
        j += 1;
    }
}

/// B2: before a boundary that does not collect, record live known terms in `st.terms`.
fn name_known(ar: &Arena, st: &mut MState) {
    let known = known_terms(ar, st);
    let mut i = 0;
    while i < known.len() {
        let w = known[i].0;
        if !contains(&st.terms, w) {
            st.terms.push(w);
        }
        i += 1;
    }
}

/// The epoch a collection is about to end (`MState.past`).
fn closed_epoch(st: &MState) -> Past {
    let i = find_reg(&st.regs, st.heap_reg);
    let heap = if i < st.regs.len() && st.regs[i].0 == st.heap_reg { st.regs[i].1 } else { NONE };
    if st.heap_reg == NONE || st.room <= 0 {
        Past { epoch: st.epoch, mem: st.mem.clone(), heap, heap0: NONE, room: 0 }
    } else {
        Past { epoch: st.epoch, mem: st.mem.clone(), heap, heap0: st.heap0, room: st.room }
    }
}

/// Give each uncarried 8-byte root stack slot a fresh node, record its name in `st.moved`
/// for the next epoch, and carry the slot with that new name (B3).
fn carry_moved_root_slots(ar: &mut Arena, st: &mut MState, epoch: u32, uncarried: &[(u32, u8, u32)], carry: &mut Vec<(u32, u8, u32)>) {
    let mut i = 0;
    while i < uncarried.len() {
        let (a, w, v) = uncarried[i];
        let k = ar.fresh();
        if k != NONE && k != v {
            st.moved.push((epoch + 1, v, k));
            carry.push((a, w, k));
        }
        i += 1;
    }
}

/// Record a collection: the epoch it ends, and the new node of each root register whose word it
/// did not keep (`old`: the registers before it, `st.regs` after it), a name of the next epoch.
fn record_moved(st: &mut MState, closed: Past, roots: &[Loc], old: &[(u32, u32)]) {
    st.past.push(closed);
    let mut i = 0;
    while i < old.len() && i < st.regs.len() {
        let (r, w) = old[i];
        let k = st.regs[i].1;
        if w != NONE && w != k && loc_in(roots, &Loc::Reg(r)) {
            st.moved.push((st.epoch + 1, w, k));
        }
        i += 1;
    }
}

/// `kept` and the target's callee-saved registers (`mach::X86_CSR`): a `Gc` step is a C call into
/// the runtime (yield, `GcAlloc`, stack growth), which preserves the CSRs (the C ABI), as a
/// barrier's unwritten CSRs are saved.
fn with_csrs(kept: &[Loc]) -> Vec<Loc> {
    let mut out: Vec<Loc> = kept.to_vec();
    let csrs = crate::mach::X86_CSR;
    let mut i = 0;
    while i < csrs.len() {
        out.push(Loc::Reg(csrs[i] as u32));
        i += 1;
    }
    out
}

/// Most nodes `gc_stable` visits (more: not stable, fail-closed).
pub const GC_STABLE_MAX: usize = 256;

/// Is node `x` (kept unchanged across a GC in epoch `epoch`) a word the collection cannot change:
/// built only from the leaves `Imm`, `Fresh`, `SpEntry`, `Ctx`, `XRet`, `XEntry`,
/// `PrimDesc`, `Literal`, unboxed-lane values (`Val(u)` with `unboxed[u]` and the constants
/// `I64C`/`BoolC`/`F64C`: GC-STABLE-UNBOXED) and loads of an earlier epoch, through word
/// arithmetic (`Add`, `Sub`, `And`, `Or`, `Xor`, `Mul`, `Shift`, `SetCC`)? Any other value node
/// (a `Term`/`RawHeapPtr`-lane `Val`, `Op`, `Fails`, a term constant) depends on the heap the GC moves (an interior pointer `Add(Val x, 8)`), and so does
/// a load of the current epoch; anything else (`CallRet`, `CallExc`, `Opaque`) is not known
/// stable. An entry-word leaf `Csr(r)` is not stable either: its word moves when `Reg r` is a
/// root (`csr_leaf_kept` decides where it survives). Iterative (an explicit work list, children first in arena order), bounded by
/// `GC_STABLE_MAX`.
pub fn gc_stable(ar: &Arena, x: u32, epoch: u32, unboxed: &[bool]) -> bool {
    let mut work: Vec<u32> = Vec::new();
    work.push(x);
    let mut ok = true;
    let mut i = 0;
    while i < work.len() && ok {
        if work.len() > GC_STABLE_MAX {
            ok = false;
        } else {
            ok = gc_stable_node(ar, work[i], epoch, unboxed, &mut work);
        }
        i += 1;
    }
    ok
}

/// One node of `gc_stable`: false if it is not allowed; its operands (not yet listed) are
/// appended to `work`.
fn gc_stable_node(ar: &Arena, n: u32, epoch: u32, unboxed: &[bool], work: &mut Vec<u32>) -> bool {
    if n == NONE || (n as usize) >= ar.nodes.len() {
        return false;
    }
    match ar.get(n) {
        Node::Imm(_) | Node::Fresh(_) | Node::SpEntry | Node::Ctx | Node::XRet => true,
        Node::XEntry(_) | Node::PrimDesc(_) | Node::Literal(_) => true,
        // GC-STABLE-UNBOXED: an unboxed-lane value (`I64`, `F64`, `Bool`) is a raw word, no
        // heap reference, and so is an unboxed constant; the collection changes neither.
        Node::I64C(_) | Node::BoolC(_) | Node::F64C(_) => true,
        Node::Val(u) => {
            let ui = u as usize;
            if ui < unboxed.len() {
                unboxed[ui]
            } else {
                false
            }
        }
        // A load of an earlier epoch reads memory the collection did not change, but only at an
        // address that did not move: its address must be stable too.
        Node::Load(a, e) => {
            if e < epoch {
                gc_list(work, a);
                true
            } else {
                false
            }
        }
        Node::Add(a, b) | Node::Sub(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Xor(a, b) | Node::Mul(a, b) => {
            gc_list(work, a);
            gc_list(work, b);
            true
        }
        Node::Shift(_, a, _) => {
            gc_list(work, a);
            true
        }
        Node::SetCC(_, a, b) => {
            gc_list(work, a);
            gc_list(work, b);
            true
        }
        _ => false,
    }
}

/// SLOT-ADDR-NOVAL (fail-closed): is `x` a stack-address tree, every node it reaches `SpEntry`,
/// `Imm`, `Add` or `Sub` (what `segprod`'s `sp_node` and `csr_home_nodes` build)? A general
/// invariant of a frame slot's address: it never depends on a value node, so the collection
/// cannot move it and no value node becomes live through it. Bounded like `gc_stable`.
pub fn addr_tree(ar: &Arena, x: u32) -> bool {
    let mut work: Vec<u32> = Vec::new();
    work.push(x);
    let mut ok = true;
    let mut i = 0;
    while i < work.len() && ok {
        if work.len() > GC_STABLE_MAX {
            ok = false;
        } else {
            ok = addr_tree_node(ar, work[i], &mut work);
        }
        i += 1;
    }
    ok
}

/// One node of `addr_tree`: false if it is not a stack-address node; its operands (not yet
/// listed) are appended to `work`.
fn addr_tree_node(ar: &Arena, n: u32, work: &mut Vec<u32>) -> bool {
    if n == NONE || (n as usize) >= ar.nodes.len() {
        return false;
    }
    match ar.get(n) {
        Node::Imm(_) | Node::SpEntry => true,
        Node::Add(a, b) | Node::Sub(a, b) => {
            gc_list(work, a);
            gc_list(work, b);
            true
        }
        _ => false,
    }
}

/// Append `n` to `work` unless it is already there.
fn gc_list(work: &mut Vec<u32>, n: u32) {
    let mut seen = false;
    let mut i = 0;
    while i < work.len() {
        seen |= work[i] == n;
        i += 1;
    }
    if !seen {
        work.push(n);
    }
}

/// Is `x` a constant word with an immediate primary tag (`0b11`: small, atom, pid, port, nil)?
/// A collection never moves such a root: its word is the same after the GC.
pub fn is_immediate_word(ar: &Arena, x: u32) -> bool {
    match ar.get(x) {
        Node::Imm(c) => c & crate::abi::TAG_PRIMARY_MASK == crate::abi::TAG_PRIMARY_IMMED,
        _ => false,
    }
}

/// Is `x` a constant that is a term: a small integer, a local pid or port, `[]`, or an atom whose id
/// is a `u32`? `is_immediate_word` reads the primary tag only, so it also takes the words with that
/// tag that are no term (`TERM_THE_NON_VALUE`, a catch).
pub fn is_immediate_term(ar: &Arena, x: u32) -> bool {
    use crate::abi::*;
    match ar.get(x) {
        Node::Imm(c) => {
            let t = c & TAG_IMMED2_MASK;
            c & TAG_SMALL_MASK == TAG_SMALL
                || t == TAG_PID
                || t == TAG_PORT
                || c == TERM_NIL
                || (t == TAG_ATOM && (c >> IMMED2_SHIFT) <= 0xFFFF_FFFF)
        }
        _ => false,
    }
}

/// Are the first two of `args` (the operands of a term comparison) words the walk knows to be terms:
/// a word of `st.terms` that is no raw stack trace, a field of an object one names (`is_field`), a
/// constant (`is_immediate_term`), or a literal's address (`is_literal`)? The runtime reads a boxed
/// operand's object, so a word that is no term (a raw constant, an entry register no contract names,
/// a stack address, `NONE`) must not reach it (CMP-OPERANDS).
pub fn cmp_operands_ok(ar: &Arena, st: &MState, args: &[u32]) -> bool {
    args.len() >= 2 && is_known_term(ar, st, args[0]) && is_known_term(ar, st, args[1])
}

fn is_known_term(ar: &Arena, st: &MState, x: u32) -> bool {
    x != NONE
        && (is_immediate_term(ar, x) || is_literal(ar, x) || is_field(ar, st, x) || (contains(&st.terms, x) && !raw_word(ar, st, x)))
}

/// Is `x` the address of a literal? Its object in the image is a term (`encode::verify::lits`), and a
/// literal the arena names is one the code takes the address of (`lit_leaves_ok`), so it is linked.
fn is_literal(ar: &Arena, x: u32) -> bool {
    matches!(ar.get(x), Node::Literal(_))
}

/// What the walk stops at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ev {
    /// Step `step` is a barrier: `args` resolved; the caller pairs it, then calls
    /// `finish_barrier` with the shared result nodes.
    Barrier { step: u32, op: u32, imm: Vec<u64>, args: Vec<u32> },
    /// A branch at step `step`: `cond` resolved, `taken` the certificate's choice.
    Branch { step: u32, cond: u32, taken: bool },
    /// A fallible float step's failure predicate (resolved) at `step`; `failed`: the choice
    /// took the failure exit (the path ends there).
    Fails { step: u32, fails: u32, failed: bool },
    /// A `Gc` step was applied.
    Gc { step: u32 },
    /// The segment ended: `end` with its nodes resolved.
    End { step: u32, end: SegEnd },
    /// Rejected with this code.
    Bad(u8),
}

/// Cursor of a walk: the next step and the next certificate choice.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Cursor {
    pub step: u32,
    pub choice: u32,
}

fn resolve_all(ar: &mut Arena, st: &mut MState, xs: &[u32]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < xs.len() {
        out.push(subst(ar, st, xs[i]));
        i += 1;
    }
    out
}

fn any_none(xs: &[u32]) -> bool {
    let mut i = 0;
    let mut found = false;
    while i < xs.len() {
        if xs[i] == NONE {
            found = true;
        }
        i += 1;
    }
    found
}

fn resolve_end(ar: &mut Arena, st: &mut MState, e: &SegEnd) -> Option<SegEnd> {
    match e {
        SegEnd::Edge { block, args } => {
            let a = resolve_all(ar, st, args);
            // BIFCMP-NOT-LIVE-AT-CUT: an edge's words are the next cut's contract; a term
            // comparison's result (or a word derived from it) is not carried there (fail closed;
            // CMPMEM-COH keeps only the in-segment branch).
            if any_none(&a) || any_holds_term_cmp(ar, &a) {
                None
            } else {
                Some(SegEnd::Edge { block: *block, args: a })
            }
        }
        SegEnd::Return { vals } => {
            let a = resolve_all(ar, st, vals);
            if any_none(&a) {
                None
            } else {
                Some(SegEnd::Return { vals: a })
            }
        }
        SegEnd::TailCall { callee, imm, args } => {
            let a = resolve_all(ar, st, args);
            let c = match callee {
                crate::opt_verify::seg::Callee::Ind(n) => {
                    let x = subst(ar, st, *n);
                    crate::opt_verify::seg::Callee::Ind(x)
                }
                other => other.clone(),
            };
            let cbad = match &c {
                crate::opt_verify::seg::Callee::Ind(x) => *x == NONE,
                _ => false,
            };
            if any_none(&a) || cbad {
                None
            } else {
                Some(SegEnd::TailCall { callee: c, imm: imm.clone(), args: a })
            }
        }
        SegEnd::Raise { class, reason } => {
            let c = subst(ar, st, *class);
            let r = subst(ar, st, *reason);
            if c == NONE || r == NONE {
                None
            } else {
                Some(SegEnd::Raise { class: c, reason: r })
            }
        }
        SegEnd::Unreachable => Some(SegEnd::Unreachable),
    }
}

/// Does a value of the resolved end `e`, or any register of `st`, hold a bitmap base
/// (BITMAP-PROVENANCE)? An `Edge`'s values are only the target contract's locations: a register
/// outside it would start the next path unbound (`reg_get` binds it fresh) and so lose the
/// pointer's provenance; every register is checked at every end (Fable, #1875 P1).
fn end_holds_bitmap_base(ar: &Arena, st: &MState, e: &SegEnd) -> bool {
    if regs_hold_bitmap_base(ar, st) {
        return true;
    }
    match e {
        SegEnd::Edge { args, .. } => any_holds_bitmap_base(ar, args),
        SegEnd::Return { vals } => any_holds_bitmap_base(ar, vals),
        SegEnd::TailCall { callee, args, .. } => {
            let cb = match callee {
                crate::opt_verify::seg::Callee::Ind(x) => holds_bitmap_base(ar, *x),
                _ => false,
            };
            if cb {
                true
            } else {
                any_holds_bitmap_base(ar, args)
            }
        }
        SegEnd::Raise { class, reason } => {
            if holds_bitmap_base(ar, *class) {
                true
            } else {
                holds_bitmap_base(ar, *reason)
            }
        }
        SegEnd::Unreachable => false,
    }
}

fn end_of(s: &Segment, step: u32) -> Option<SegEnd> {
    let mut out = None;
    let mut i = 0;
    while i < s.ends.len() {
        if s.ends[i].0 == step {
            out = Some(s.ends[i].1.clone());
        }
        i += 1;
    }
    out
}

/// Advance the walk of segment `s` from `cur` to the next event, following `choices`
/// (0 = `then` / no failure, 1 = `else` / failure exit). The segment must have passed
/// `seg::check_segment` (indices increase, so the walk terminates).
// Separate arms in the B_BIFCMP barrier (BITMAP-PROVENANCE, then the writes): two independent
// refusal reasons, and `apply_writes` runs only when the first is false; the shape Aeneas
// translates (no `||` of calls).
#[allow(clippy::if_same_then_else)]
pub fn next_event(ar: &mut Arena, s: &Segment, st: &mut MState, choices: &[u32], cur: &mut Cursor) -> Ev {
    let mut ev = Ev::Bad(CM_SEGMENT);
    let mut running = true;
    while running {
        let i = cur.step;
        if i == NONE || (i as usize) >= s.steps.len() {
            ev = Ev::Bad(CM_SEGMENT);
            running = false;
        } else {
            let stp = &s.steps[i as usize];
            match &stp.kind {
                StepKind::Stutter | StepKind::Join => {
                    if !apply_writes(ar, st, &stp.writes) {
                        ev = Ev::Bad(CM_ALIAS);
                        running = false;
                    } else {
                        cur.step = stp.next;
                    }
                }
                StepKind::Float => {
                    if stp.fails != NONE {
                        if (cur.choice as usize) >= choices.len() || choices[cur.choice as usize] > 1 {
                            ev = Ev::Bad(CM_CHOICE);
                        } else {
                            let failed = choices[cur.choice as usize] == 1;
                            cur.choice += 1;
                            let p = subst(ar, st, stp.fails);
                            if p == NONE {
                                ev = Ev::Bad(CM_ALIAS);
                            } else {
                                if !failed && !apply_writes(ar, st, &stp.writes) {
                                    ev = Ev::Bad(CM_ALIAS);
                                } else {
                                    ev = Ev::Fails { step: i, fails: p, failed };
                                    if !failed {
                                        cur.step = stp.next;
                                    } else {
                                        cur.step = NONE;
                                    }
                                }
                            }
                        }
                        running = false;
                    } else if !apply_writes(ar, st, &stp.writes) {
                        ev = Ev::Bad(CM_ALIAS);
                        running = false;
                    } else {
                        cur.step = stp.next;
                    }
                }
                StepKind::Barrier { op, imm, args, .. } => {
                    if barrier_is_boundary(*op) {
                        // A target-only epoch boundary (BIFCMP-FLOAT-NOT-BARRIER): the runtime's
                        // comparison runs on the scheduler's OS stack and may write the process
                        // context (`MachEv.osBodyRow`), but does not collect. Its writes (`cret` the
                        // comparison, the clobbers) are resolved in the state before the call; then a
                        // new epoch starts: memory facts are dropped, register nodes are kept, the
                        // flags are unknown. No source event pairs with it.
                        // BITMAP-PROVENANCE covers it as every barrier: no argument (`a`, `b`, the
                        // flag word, the call's stack pointer) may hold a bitmap base
                        // (`holds_bitmap_base` is NONE-safe: an unresolved argument holds nothing).
                        let a = resolve_all(ar, st, args);
                        if any_holds_bitmap_base(ar, &a) {
                            ev = Ev::Bad(CM_ALIAS);
                        } else if !cmp_operands_ok(ar, st, &a) {
                            // CMP-OPERANDS: both operands are terms.
                            ev = Ev::Bad(CM_ALIAS);
                        } else if !apply_writes(ar, st, &stp.writes) {
                            ev = Ev::Bad(CM_ALIAS);
                        } else {
                            st.flags = NONE;
                            // NONCOLLECT-FRAME-CARRY: the stack writes of the current frame
                            // survive a barrier whose row neither collects nor writes a slot.
                            let carry = noncollect_frame_carry(ar, st, *op, args);
                            name_known(ar, st);
                            new_epoch(st);
                            st.mem_facts = carry.len();
                            st.mem = carry;
                            ev = Ev::Gc { step: i };
                            cur.step = stp.next;
                        }
                        running = false;

                    } else {
                        let a = resolve_all(ar, st, args);
                        if any_none(&a) {
                            ev = Ev::Bad(CM_ALIAS);
                        } else if any_holds_bitmap_base(ar, &a) {
                            // BITMAP-PROVENANCE: no bitmap pointer is passed to a barrier.
                            ev = Ev::Bad(CM_ALIAS);
                        } else {
                            ev = Ev::Barrier { step: i, op: *op, imm: imm.clone(), args: a };
                        }
                        running = false;

                    }
                }
                StepKind::Gc { sp, roots, kept, room } => {
                    // The stack-growth step (`sp == NONE`) collects outside the frame.
                    if !apply_gc(ar, st, roots, kept, *room, *sp != NONE) {
                        ev = Ev::Bad(CM_ALIAS);
                    } else {
                        ev = Ev::Gc { step: i };
                        cur.step = stp.next;
                    }
                    running = false;
                }
                StepKind::Branch { cond, then_step, else_step } => {
                    if (cur.choice as usize) >= choices.len() || choices[cur.choice as usize] > 1 {
                        ev = Ev::Bad(CM_CHOICE);
                    } else {
                        let taken = choices[cur.choice as usize] == 0;
                        cur.choice += 1;
                        let c = subst(ar, st, *cond);
                        if c == NONE {
                            ev = Ev::Bad(CM_ALIAS);
                        } else {
                            ev = Ev::Branch { step: i, cond: c, taken };
                            branch_facts(ar, st, c, taken);
                            cur.step = if taken { *then_step } else { *else_step };
                        }
                    }
                    running = false;
                }
                StepKind::End => {
                    match end_of(s, i) {
                        Some(e) => match resolve_end(ar, st, &e) {
                            Some(r) => {
                                if end_holds_bitmap_base(ar, st, &r) {
                                    // BITMAP-PROVENANCE: no bitmap pointer leaves the segment.
                                    ev = Ev::Bad(CM_ALIAS);
                                } else {
                                    ev = Ev::End { step: i, end: r };
                                }
                            }
                            None => ev = Ev::Bad(CM_ALIAS),
                        },
                        None => ev = Ev::Bad(CM_SEGMENT),
                    }
                    running = false;
                }
            }
        }
    }
    ev
}

/// The runtime-entry row a target-only barrier stands for (BIFCMP-ROW-TRUSTED (a)): `B_BIFCMP`
/// is the call `CallRt BifCmp`, row `NativeThunk::BifCmp` of `RT_ENTRIES` (its checked mirror
/// `MachEv.entryOf (.rt .BifCmp)`). Every other barrier pairs with a source event and has none
/// here. The checker reads its facts from this row, not from the barrier's code.
pub(crate) fn barrier_rt_row(op: u32) -> Option<crate::mach_verify::linear::table::RtEntry> {
    if op == crate::mach_verify::segprod::B_BIFCMP {
        crate::mach_verify::linear::table::rt_row(crate::abi_names::native_thunk::NativeThunk::BifCmp)
    } else if op == crate::mach_verify::segprod::B_ADD {
        crate::mach_verify::linear::table::rt_row(crate::abi_names::native_thunk::NativeThunk::BifAdd)
    } else if op == crate::mach_verify::segprod::B_SUB {
        crate::mach_verify::linear::table::rt_row(crate::abi_names::native_thunk::NativeThunk::BifSub)
    } else if op == crate::mach_verify::segprod::B_MUL {
        crate::mach_verify::linear::table::rt_row(crate::abi_names::native_thunk::NativeThunk::BifMul)
    } else if op == crate::mach_verify::segprod::B_BS_START {
        crate::mach_verify::linear::table::rt_row(crate::abi_names::native_thunk::NativeThunk::BsStartMatch)
    } else if op == crate::mach_verify::segprod::B_BS_MATCH {
        crate::mach_verify::linear::table::rt_row(crate::abi_names::native_thunk::NativeThunk::BsMatch)
    } else {
        None
    }
}

/// Does row `e` describe a target-only, non-collecting epoch boundary (BIFCMP-ROW-TRUSTED 1-3,
/// read from the row)? Its kind is `SpecSign` (`RowSem.termCmp`: a function of the operands and
/// the raw memory, no trace event and the world unchanged), it does not collect, suspend, write
/// the heap or leave through a pending exit, and its source footprint is empty. Every row
/// `MachEv.osBodyRow` builds writes no frame slot (`writtenSlots = []`, R-RT-OSBODY), so such a
/// row keeps the frame (NONCOLLECT-FRAME-CARRY) and moves no value (BIFCMP-EPOCH-CARRY).
fn row_is_boundary(e: crate::mach_verify::linear::table::RtEntry) -> bool {
    if e.kind != crate::mach_verify::linear::table::RtKind::SpecSign {
        return false;
    }
    if e.collects || e.suspends || e.may_exit || e.writes_heap {
        return false;
    }
    e.footprint == 0
}

/// Is barrier `op` a target-only, non-collecting epoch boundary: no source event pairs with it,
/// no value moves, the frame is kept? Read from its runtime row (`barrier_rt_row`,
/// `row_is_boundary`); a barrier with no row, or whose row says otherwise, is not (fail-closed:
/// it then needs a paired source event). Today only `B_BIFCMP` (R-RT-BifCmp).
pub fn barrier_is_boundary(op: u32) -> bool {
    match barrier_rt_row(op) {
        Some(e) => row_is_boundary(e),
        None => false,
    }
}

/// The barriers whose runtime row neither collects nor writes a frame slot
/// (`MachEv.osBodyRow` with `collects = false`: `writtenSlots = []`, R-RT-OSBODY), read from the row
/// (BIFCMP-ROW-TRUSTED 2): `B_BIFCMP` (R-RT-BifCmp), `B_ADD` and `B_SUB`.
pub fn barrier_keeps_frame(op: u32) -> bool {
    match barrier_rt_row(op) {
        Some(e) => !e.collects && !e.suspends && e.kind != crate::mach_verify::linear::table::RtKind::RtBs,
        None => false,
    }
}

/// A barrier's arguments past its source operands: the stack pointer, where `B_ADD` / `B_SUB` keep the frame.
#[allow(clippy::if_same_then_else)] // one test a branch for the extraction
fn sp_args(op: u32) -> usize {
    if op == crate::mach_verify::segprod::B_ADD {
        1
    } else if op == crate::mach_verify::segprod::B_SUB {
        1
    } else {
        0
    }
}

/// NONCOLLECT-FRAME-CARRY: the stack writes a barrier that keeps the frame (`barrier_keeps_frame`)
/// carries into its new epoch as entry-memory facts (`mem_facts`). A write is carried when its
/// address is `SpEntry`-based, in the stack region (`region_of`), at or above the stack pointer at
/// the call (`args[3]`, `SpEntry + sp`), at an 8-aligned offset, and below `SpEntry + 8`, and no later write of the epoch
/// may overlap it (`disjoint_in`, region-aware). Writes to the process context, the heap or below the stack pointer
/// are dropped, as is everything for any other barrier.
pub fn noncollect_frame_carry(ar: &Arena, st: &MState, op: u32, args: &[u32]) -> Vec<(u32, u8, u32)> {
    let mut out: Vec<(u32, u8, u32)> = Vec::new();
    let at = if sp_args(op) == 0 { 3 } else { 2 };
    if !barrier_keeps_frame(op) || args.len() <= at {
        return out;
    }
    let (sb, sk) = base_off(ar, args[at]);
    if !is_sp_entry(ar, sb) {
        return out;
    }
    let mut i = 0;
    while i < st.mem.len() {
        let (a, w, v) = st.mem[i];
        if frame_write_kept(ar, st, i, a, w, v, sk) {
            out.push((a, w, v));
        }
        i += 1;
    }
    out
}

/// Is node `b` the entry stack pointer?
fn is_sp_entry(ar: &Arena, b: u32) -> bool {
    match ar.get(b) {
        Node::SpEntry => true,
        _ => false,
    }
}

/// Write `i` of `st.mem` (`(a, w, v)`) is carried by `noncollect_frame_carry` (stack pointer
/// offset `sk` at the call).
fn frame_write_kept(ar: &Arena, st: &MState, i: usize, a: u32, w: u8, v: u32, sk: i64) -> bool {
    if v == NONE {
        return false;
    }
    let (b, k) = base_off(ar, a);
    if !is_sp_entry(ar, b) {
        return false;
    }
    if region_of(ar, st, a, w) != RG_STACK {
        return false;
    }
    if k < sk {
        return false;
    }
    // CarryAligned (#2105, P1 12-21): only an 8-aligned offset from `SpEntry` is carried, the
    // words BifCmp's row keeps (`bifCmp_stack_kept`: aligned stack words); compiled frame slots
    // are aligned, so this drops nothing the producer emits (fail-closed otherwise).
    if k % 8 != 0 {
        return false;
    }
    if k.saturating_add(w as i64) > 8 {
        return false;
    }
    let mut keep = true;
    let mut j = i + 1;
    while keep && j < st.mem.len() {
        keep = disjoint_in(ar, st, a, w, st.mem[j].0, st.mem[j].1);
        j += 1;
    }
    keep
}

/// May the barrier `op` (Mach side) collect garbage? Every call barrier: a direct call to a
/// compiled function (T7), a BIF reached through the `CallBifDirect` thunk (the thunk itself
/// collects, `collect_wanted_at_call`) or through apply, an indirect call, a send. Without the
/// runtime-entry table (K2's `RT_ENTRIES`) nothing is known not to collect, so every barrier
/// does (fail-closed); a barrier that does not collect must carry no roots. A barrier with a
/// runtime row (`barrier_rt_row`) collects as its row says (BIFCMP-ROW-TRUSTED 1).
pub fn barrier_collects(op: u32) -> bool {
    match barrier_rt_row(op) {
        Some(e) => e.collects,
        None => true,
    }
}

/// `finish_barrier`'s collection rule for barrier step `kind` writing `ws`: a barrier that may
/// collect is an epoch boundary (`gc_boundary`) with its safepoint `roots` and, as the saved
/// locations, the registers it does not write (the callee-saved ones: the barrier's writes list
/// every caller-saved register as a clobber). A barrier that does not collect: `noncollect_ok`.
/// The carried frame slots, or `None` when refused.
pub fn barrier_gc_step(
    ar: &mut Arena,
    st: &mut MState,
    kind: &StepKind,
    ws: &[Write],
) -> Option<Vec<(u32, u8, u32)>> {
    match kind {
        StepKind::Barrier { op, roots, args, .. } => {
            if barrier_collects(*op) {
                if csr_homes_ok(ar, st, true) {
                    let saved = unwritten_regs(st, ws);
                    gc_boundary(ar, st, roots, &saved, true)
                } else {
                    None
                }
            } else if noncollect_ok(ar, st, roots) {
                Some(noncollect_frame_carry(ar, st, *op, args))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// A barrier that does not collect is taken with no roots and with every callee-saved register's entry word
/// in its home (`csr_homes_ok`): the call may fail, and the failure, folded by the producer, leaves the
/// function with them at no end of a path (`csr_exit_ok` reads the ends only).
fn noncollect_ok(ar: &Arena, st: &MState, roots: &[Loc]) -> bool {
    if roots.is_empty() {
        csr_homes_ok(ar, st, true)
    } else {
        false
    }
}

/// The registers of `st` that `ws` does not write, as locations.
fn unwritten_regs(st: &MState, ws: &[Write]) -> Vec<Loc> {
    let mut out: Vec<Loc> = Vec::new();
    let mut r = 0;
    while r < st.regs.len() {
        // A register the barrier writes is not saved: `gc_boundary` binds it to a fresh node, so
        // its old node keeps no facts (the write binds it afterwards anyway).
        let l = Loc::Reg(st.regs[r].0);
        if !written_at(ws, &l) {
            out.push(l);
        }
        r += 1;
    }
    out
}

/// A barrier step's writes are well formed (BAR-RES-HELD): a write with a value is to a register or
/// to a ctx x register (an `XRegs` primitive's result), memory is written nowhere else, and no
/// location is written twice (`call_clobbers` lists each clobbered register once).
pub fn barrier_writes_ok(ar: &Arena, writes: &[Write]) -> bool {
    let mut ok = true;
    let mut i = 0;
    while i < writes.len() {
        if !barrier_write_ok(ar, writes, i) {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// Write `i` of a barrier step: a register, or a ctx x register written with a value, that no
/// earlier write names; or the flags with no value. (A helper outside the loop of
/// `barrier_writes_ok`, for Aeneas.)
fn barrier_write_ok(ar: &Arena, writes: &[Write], i: usize) -> bool {
    match &writes[i].loc {
        Loc::Reg(_) => !written_before(writes, i, &writes[i].loc),
        Loc::Mem { addr, width } => {
            if writes[i].val != NONE && *width == 8 && ctx_x_reg_addr(ar, *addr) {
                !written_before(writes, i, &writes[i].loc)
            } else {
                false
            }
        }
        Loc::Flags => writes[i].val == NONE,
    }
}

/// Is node `a` the address of a ctx x register?
fn ctx_x_reg_addr(ar: &Arena, a: u32) -> bool {
    let (b, k) = base_off(ar, a);
    match ar.get(b) {
        Node::Ctx => ctx_x_reg_offset(k),
        _ => false,
    }
}

/// The memory a barrier's writes `ws` leave: `carry`, then the ctx x registers it wrote.
fn barrier_mem(carry: Vec<(u32, u8, u32)>, ws: &[Write]) -> Vec<(u32, u8, u32)> {
    let mut out = carry;
    let mut i = 0;
    while i < ws.len() {
        if let Loc::Mem { addr, width } = &ws[i].loc {
            out.push((*addr, *width, ws[i].val));
        }
        i += 1;
    }
    out
}

/// Does a write before `i` in `ws` write location `l`?
fn written_before(ws: &[Write], i: usize, l: &Loc) -> bool {
    let mut found = false;
    let mut j = 0;
    while j < i && j < ws.len() {
        if write_is_at(&ws[j], l) {
            found = true;
        }
        j += 1;
    }
    found
}

/// Does `ws` write location `l`?
fn written_at(ws: &[Write], l: &Loc) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < ws.len() {
        if write_is_at(&ws[i], l) {
            found = true;
        }
        i += 1;
    }
    found
}

/// Is `w` a write at location `l`? (A helper outside the loop of `written_at`, for Aeneas.)
fn write_is_at(w: &Write, l: &Loc) -> bool {
    w.loc == *l
}

/// `gc_boundary`'s register rule for register `l` holding `v`: a root keeps a `Term`-lane value
/// node or an immediate word; a saved register that is not a root keeps a GC-stable word;
/// nothing else is kept. (A helper outside the loop, each branch one expression, for Aeneas.)
fn reg_keeps(ar: &mut Arena, st: &MState, roots: &[Loc], saved: &[Loc], l: &Loc, v: u32, epoch: u32, entered: bool) -> bool {
    let c = csr_leaf(ar, v);
    if c != NONE {
        return csr_leaf_kept(st, saved, l, c, entered);
    }
    if loc_in(roots, l) {
        return root_word_kept(ar, st, v);
    }
    if loc_in(saved, l) {
        return gc_stable(ar, v, epoch, &st.unboxed);
    }
    false
}

/// A root frame slot holding `v` carries it: a `Term`-lane value node. An entry-word leaf
/// `Csr(r)` is carried only at its home slot (`gc_boundary` carries the homes), never as a root.
fn slot_carries(ar: &Arena, st: &MState, v: u32) -> bool {
    let c = csr_leaf(ar, v);
    if c != NONE {
        return false;
    }
    is_term_value(ar, st, v)
}

/// Whether `a` is a `ctx` x-register slot (`Ctx + CTX_OFF_X_REGS + 8 * i`).
fn is_ctx_x_slot(ar: &Arena, a: u32) -> bool {
    let (b, k) = base_off(ar, a);
    match ar.get(b) {
        Node::Ctx => ctx_x_reg_offset(k),
        _ => false,
    }
}

/// Whether a word stored in a `ctx` x-register slot may be carried across a non-collecting
/// stack-growth boundary: a `Term`-lane value node or a GC-stable node.
fn ctx_x_carry_ok(ar: &Arena, st: &MState, v: u32, epoch: u32) -> bool {
    if is_value_node(ar, v) {
        return is_term_value(ar, st, v);
    }
    gc_stable(ar, v, epoch, &st.unboxed)
}

/// Whether `st.mem[idx]` (`(addr, width, _)`) is not shadowed or potentially aliased by a later
/// entry of `st.mem`.
fn mem_is_latest(ar: &Arena, st: &MState, idx: usize, addr: u32, width: u8) -> bool {
    let mut i = st.mem.len();
    while i > idx + 1 {
        i -= 1;
        let (a, w, _) = st.mem[i];
        if (a == addr || base_off(ar, a) == base_off(ar, addr)) && w == width {
            return false;
        }
        if i >= st.mem_facts && !disjoint_in(ar, st, a, w, addr, width) {
            return false;
        }
    }
    true
}

/// Carry the latest 8-byte `ctx` x-register slots across a non-collecting stack-growth boundary
/// (`!entered`).
fn carry_ctx_x_slots(ar: &Arena, st: &MState, epoch: u32, carry: &mut Vec<(u32, u8, u32)>) {
    let mut j = 0;
    while j < st.mem.len() {
        let (a, w, v) = st.mem[j];
        if w == 8 && is_ctx_x_slot(ar, a) && ctx_x_carry_ok(ar, st, v, epoch) && mem_is_latest(ar, st, j, a, 8) {
            carry.push((a, w, v));
        }
        j += 1;
    }
}

/// The register `r` when `v` is the entry-word leaf `Csr(r)`, else `NONE`.
fn csr_leaf(ar: &Arena, v: u32) -> u32 {
    match ar.get(v) {
        Node::Csr(r) => r as u32,
        _ => NONE,
    }
}

/// `(r, a)` for each save slot `(r, off)` of `slots` (`Abi.csr_slots`): `a` the address node
/// `SpEntry + off`, as `segprod` builds frame addresses (`MState.csr_homes`).
pub fn csr_home_nodes(ar: &mut Arena, slots: &[(u32, i64)]) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < slots.len() {
        let base = ar.intern(Node::SpEntry);
        let a = if slots[i].1 == 0 {
            base
        } else {
            let k = ar.imm(slots[i].1 as u64);
            ar.add(base, k, false)
        };
        out.push((slots[i].0, a));
        i += 1;
    }
    out
}

/// The home slot of callee-saved register `r` at a collection: its save slot (`st.csr_homes`)
/// when the collection is inside the frame (`entered`) and the function saves r; `NONE` when
/// `Reg r` is the home. Whatever the slot holds does not decide it (P1 12-16 07:12; aims to match
/// `MachEv.frameLoc`, whose `youngerFrames` lists the current activation once `s.entered`; no
/// Lean soundness yet, rule 7 `gc_sound` is not written).
/// `entered` is the boundary's kind, which the checker reads off the segment: the stack-growth
/// `Gc` step (`sp == NONE`) is outside the frame, every other collection inside it. That the kind
/// is the machine's `s.entered` is the producer's (`segprod` refuses a growth inside the frame and
/// any other collection outside the frame of a function that saves CSRs; RULES.md
/// `SEGPROD-GROW-UNENTERED`).
pub fn csr_home_slot(st: &MState, r: u32, entered: bool) -> u32 {
    let mut out = NONE;
    if entered {
        let mut i = 0;
        while i < st.csr_homes.len() {
            if st.csr_homes[i].0 == r {
                out = st.csr_homes[i].1;
            }
            i += 1;
        }
    }
    out
}

/// The node the state holds register `r` at, `NONE` when the path never bound it (`reg_get` without
/// the fresh binding).
fn reg_bound(st: &MState, r: u32) -> u32 {
    let mut out = NONE;
    let mut i = 0;
    while i < st.regs.len() {
        if st.regs[i].0 == r {
            out = st.regs[i].1;
        }
        i += 1;
    }
    out
}

/// The node the state's writes hold the 8-byte word at `addr` at: the last write of that word, `NONE`
/// when none is known or a later write may alias it (`mem_read` without the read of the entry memory).
fn slot_bound(ar: &Arena, st: &MState, addr: u32) -> u32 {
    let mut i = st.mem.len();
    let mut out = NONE;
    let mut done = false;
    while i > 0 && !done {
        i -= 1;
        let (a, w, v) = st.mem[i];
        if (a == addr || base_off(ar, a) == base_off(ar, addr)) && w == 8 {
            out = v;
            done = true;
        } else if i >= st.mem_facts && !disjoint_in(ar, st, a, w, addr, 8) {
            done = true;
        }
    }
    out
}

/// **CSR-HOMES**: at a collection every callee-saved register `r` of the target has its entry word
/// `Csr(r)` in its home (`csr_home_slot`: its save slot inside a frame that saves it, else `Reg r`). The
/// caller may keep a root there, which the collector moves in that home: a home holding any other
/// word would hand it a wrong root, and a home the path knows nothing of would keep a stale fact
/// about the caller's word across the move. A term `+` / `-` call, which collects nothing, asks it too
/// (`noncollect_ok`): its failure leaves the function. Only looks up (it binds nothing); unknown is refused.
pub fn csr_homes_ok(ar: &Arena, st: &MState, entered: bool) -> bool {
    let csrs = crate::mach::X86_CSR;
    let mut ok = true;
    let mut i = 0;
    while i < csrs.len() {
        let r = csrs[i] as u32;
        let a = csr_home_slot(st, r, entered);
        let v = if a == NONE { reg_bound(st, r) } else { slot_bound(ar, st, a) };
        if v == NONE || csr_leaf(ar, v) != r {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// A register `l` holding the leaf `Csr(r)` ("the caller's CSR `r` word", which the collector
/// relocates at its home only: beamrt `scan_stack_roots`' `csr_locs`) keeps it iff `l` is
/// `Reg r` and `Reg r` is the home (no save slot holds the word). Any other register (a copy,
/// or `Reg r` once the frame saved r) becomes fresh (P1 12-15, ruling 2). `Reg r` must also be
/// a location the boundary preserves (`saved`: the step's kept registers and the CSRs,
/// `with_csrs`): a contract may claim `EntryWord` at any register (`entry_ok`), and a
/// caller-saved register is clobbered by the runtime call (CSR-LEAF-SAVED, V2 12-17).
fn csr_leaf_kept(st: &MState, saved: &[Loc], l: &Loc, r: u32, entered: bool) -> bool {
    if *l != Loc::Reg(r) {
        return false;
    }
    if !loc_in(saved, l) {
        return false;
    }
    csr_home_slot(st, r, entered) == NONE
}

/// A root keeps `v`: a `Term`-lane value node or an immediate word.
fn root_word_kept(ar: &Arena, st: &MState, v: u32) -> bool {
    if is_term_value(ar, st, v) {
        return true;
    }
    is_immediate_word(ar, v)
}

/// The memory locations among `ls`, as `(address node, width)`.
fn mem_locs(ls: &[Loc]) -> Vec<(u32, u8)> {
    let mut out: Vec<(u32, u8)> = Vec::new();
    let mut i = 0;
    while i < ls.len() {
        match &ls[i] {
            Loc::Mem { addr, width } => out.push((*addr, *width)),
            _ => {}
        }
        i += 1;
    }
    out
}

/// The facts of `st.tags` / `st.terms` / `st.sizes` that survive a collection (after its register
/// rule, before the epoch changes). A tag fact (a fact about a word) survives for a GC-stable
/// node or a node still held by a register or a carried memory word `carry`. A term
/// (`st.terms`) and its size fact survive only for a `Val` a root keeps (a root register or a
/// carried root slot): the collector relocates a root and copies its object whole, so its header
/// arity stays and its new word is the root's. A GC-stable term that no root holds (a barrier's
/// `Fresh` result in a saved register) keeps its pre-collection word, which may point at a block
/// the collection freed and the allocator reuses, so it is no longer a term (SEP clause 3).
pub fn gc_filter_facts(ar: &Arena, st: &mut MState, roots: &[Loc], carry: &[(u32, u8, u32)]) {
    let epoch = st.epoch;
    let mut tags: Vec<(u32, u64)> = Vec::new();
    let mut i = 0;
    while i < st.tags.len() {
        if gc_keeps_node(ar, st, carry, st.tags[i].0, epoch) {
            tags.push(st.tags[i]);
        }
        i += 1;
    }
    let mut terms: Vec<u32> = Vec::new();
    let mut j = 0;
    while j < st.terms.len() {
        if root_keeps_val(ar, st, roots, carry, st.terms[j]) {
            terms.push(st.terms[j]);
        }
        j += 1;
    }
    let mut sizes: Vec<(u32, i64)> = Vec::new();
    let mut k = 0;
    while k < st.sizes.len() {
        if root_keeps_val(ar, st, roots, carry, st.sizes[k].0) {
            sizes.push(st.sizes[k]);
        }
        k += 1;
    }
    let mut ctx_slots: Vec<u32> = Vec::new();
    let mut m = 0;
    while m < st.ctx_slots.len() {
        if root_keeps_val(ar, st, roots, carry, st.ctx_slots[m]) {
            ctx_slots.push(st.ctx_slots[m]);
        }
        m += 1;
    }
    st.tags = tags;
    st.terms = terms;
    st.sizes = sizes;
    st.ctx_slots = ctx_slots;
    st.ctx_rem_bounds = Vec::new();
}

/// Is `x` a `Val` a root keeps across the collection: held by a root register (`roots`) or by a
/// carried root slot (`carry`)?
fn root_keeps_val(ar: &Arena, st: &MState, roots: &[Loc], carry: &[(u32, u8, u32)], x: u32) -> bool {
    if !matches!(ar.get(x), Node::Val(_)) {
        return false;
    }
    let mut held = false;
    let mut r = 0;
    while r < st.regs.len() {
        if st.regs[r].1 == x && loc_in(roots, &Loc::Reg(st.regs[r].0)) {
            held = true;
        }
        r += 1;
    }
    let mut c = 0;
    while c < carry.len() {
        if carry[c].2 == x {
            held = true;
        }
        c += 1;
    }
    held
}

/// Does node `x` survive the collection: GC-stable, or held by a register or a carried word?
fn gc_keeps_node(ar: &Arena, st: &MState, carry: &[(u32, u8, u32)], x: u32, epoch: u32) -> bool {
    let mut held = false;
    let mut r = 0;
    while r < st.regs.len() {
        if st.regs[r].1 == x {
            held = true;
        }
        r += 1;
    }
    let mut c = 0;
    while c < carry.len() {
        if carry[c].2 == x {
            held = true;
        }
        c += 1;
    }
    held || gc_stable(ar, x, epoch, &st.unboxed)
}

/// Finish barrier step `step` after pairing: its writes take the shared result nodes `results`
/// (one per non-clobber write, in order; clobbers become fresh on this side only), then a new
/// epoch starts; `terms` (the results that are terms: `Term`-lane paired values and unpaired
/// fresh results) enter `st.terms`. `false` when the counts differ.
pub fn finish_barrier(ar: &mut Arena, s: &Segment, st: &mut MState, step: u32, results: &[u32], terms: &[u32], cur: &mut Cursor) -> bool {
    let stp = &s.steps[step as usize];
    // BAR-RES-HELD (fail-closed, lead 12-19 08:58): a barrier writes a value only to a register or
    // a ctx x register, and each at most once, so every result stays where it was written.
    if !barrier_writes_ok(ar, &stp.writes) {
        return false;
    }
    let mut ws: Vec<Write> = Vec::new();
    let mut k = 0;
    let mut i = 0;
    let mut ok = true;
    while i < stp.writes.len() && ok {
        let w = &stp.writes[i];
        if w.val == NONE {
            ws.push(Write { loc: w.loc.clone(), val: NONE });
        } else if k < results.len() {
            ws.push(Write { loc: w.loc.clone(), val: results[k] });
            k += 1;
        } else {
            ok = false;
        }
        i += 1;
    }
    if ok && k == results.len() {
        // A barrier that may collect: the registers it does not write keep their node only if
        // the collection cannot change their word (`gc_boundary`), before the epoch changes.
        let carry = match barrier_gc_step(ar, st, &stp.kind, &ws) {
            Some(c) => c,
            None => return false,
        };
        // Barrier writes go to registers / flags / ctx x registers (results are fresh shared nodes,
        // no leaves); other memory written by the callee is covered by the new epoch, except the
        // carried roots.
        // The callee may change the flags (both ABIs clobber them): unknown after the call, as
        // after a `Gc` step, whether or not the step lists a flags write.
        let nc = match &stp.kind {
            StepKind::Barrier { op, .. } => !barrier_collects(*op),
            _ => false,
        };
        if nc {
            name_known(ar, st);
        }
        new_epoch(st);
        st.mem = barrier_mem(carry, &ws);
        st.flags = NONE;
        st.mem_facts = st.mem.len();
        let mut t = 0;
        while t < terms.len() {
            st.terms.push(terms[t]);
            t += 1;
        }
        let mut j = 0;
        while j < ws.len() && ok {
            let v = if ws[j].val == NONE { ar.fresh() } else { ws[j].val };
            match &ws[j].loc {
                Loc::Reg(r) => reg_set(st, *r, v),
                Loc::Flags => st.flags = NONE,
                // In `barrier_mem`.
                Loc::Mem { .. } => {}
            }
            j += 1;
        }
        // The new epoch starts with the registers as the call returns them (its writes bound).
        st.epoch_regs = st.regs.clone();
        cur.step = stp.next;
        ok
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opt_verify::seg::{SymStep, Write};

    /// Every callee-saved register of the target at its entry word, as a function entry binds them
    /// (`csr_homes_ok` wants each in its home at a collection).
    fn bind_csrs(ar: &mut Arena, st: &mut MState) {
        for r in crate::mach::X86_CSR {
            let c = ar.intern(Node::Csr(r));
            reg_set(st, r as u32, c);
        }
    }

    /// `super::apply_gc` where every callee-saved register the test does not place is at its entry
    /// word, and one it uses for something else is saved by the frame (its slot has the word).
    fn apply_gc(ar: &mut Arena, st: &mut MState, roots: &[Loc], kept: &[Loc], room: u32, entered: bool) -> bool {
        let sp = ar.intern(Node::SpEntry);
        for r in crate::mach::X86_CSR {
            let c = ar.intern(Node::Csr(r));
            let held = reg_bound(st, r as u32);
            if held == NONE {
                reg_set(st, r as u32, c);
            } else if held != c {
                let k = ar.imm((-1024 - 8 * r as i64) as u64);
                let home = ar.add(sp, k, false);
                st.csr_homes.push((r as u32, home));
                st.mem.push((home, 8, c));
            }
        }
        super::apply_gc(ar, st, roots, kept, room, entered)
    }

    /// BAR-RES-HELD: a barrier's value goes only to a register, and no register twice.
    #[test]
    fn barrier_writes_ok_rejects_flag_values_and_twice_written_registers() {
        let ar = Arena::new();
        let r = |n: u32, v: u32| Write { loc: Loc::Reg(n), val: v };
        assert!(barrier_writes_ok(&ar, &[r(0, 7), r(1, NONE), Write { loc: Loc::Flags, val: NONE }]));
        assert!(!barrier_writes_ok(&ar, &[r(0, 7), Write { loc: Loc::Flags, val: 9 }]));
        assert!(!barrier_writes_ok(&ar, &[r(0, 7), r(2, NONE), r(0, NONE)]));
        assert!(barrier_writes_ok(&ar, &[]));
    }

    /// The only memory a barrier writes is a ctx x register, whole, once, with a result.
    #[test]
    fn a_barrier_writes_memory_only_at_the_ctx_x_registers() {
        let mut ar = Arena::new();
        let c = ar.intern(Node::Ctx);
        let sp = ar.intern(Node::SpEntry);
        let mut at = |b: u32, k: i32| {
            let k = ar.imm(k as u32 as u64);
            ar.add(b, k, false)
        };
        let x = crate::abi::CTX_OFF_X_REGS;
        let (x0, x1) = (at(c, x), at(c, x + 8));
        let end = at(c, x + 8 * crate::abi::CTX_X_REG_COUNT as i32);
        let (inside, before, stack) = (at(c, x + 4), at(c, x - 8), at(sp, x));
        let w = |addr: u32, width: u8, val: u32| Write { loc: Loc::Mem { addr, width }, val };
        assert!(barrier_writes_ok(&ar, &[w(x0, 8, 7), w(x1, 8, 7)]));
        assert!(!barrier_writes_ok(&ar, &[w(x0, 8, 7), w(x0, 8, 7)]), "written twice");
        assert!(!barrier_writes_ok(&ar, &[w(x0, 8, NONE)]), "no value");
        assert!(!barrier_writes_ok(&ar, &[w(x0, 4, 7)]), "half a word");
        for a in [end, inside, before, stack, c] {
            assert!(!barrier_writes_ok(&ar, &[w(a, 8, 7)]), "node {a}");
        }
    }

    fn step(kind: StepKind, writes: Vec<Write>, next: u32) -> SymStep {
        SymStep { kind, writes, fails: NONE, exit: NONE, next }
    }

    /// LITS-IN: a `Literal` node passes only when the code takes that literal's address.
    #[test]
    fn literal_nodes_are_the_functions_own() {
        let mut ar = Arena::new();
        ar.imm(5);
        ar.intern(Node::LitC(5));
        assert!(lit_leaves_ok(&ar, &[]));
        ar.intern(Node::Literal(5));
        assert!(!lit_leaves_ok(&ar, &[]));
        assert!(!lit_leaves_ok(&ar, &[4, 6]));
        assert!(lit_leaves_ok(&ar, &[4, 5]));
        ar.intern(Node::Literal(6));
        assert!(!lit_leaves_ok(&ar, &[5]));
        assert!(lit_leaves_ok(&ar, &[6, 5]));
    }

    /// SRC-TYPED: an operation passes only with a known code and operands of its lanes.
    #[test]
    fn typed_ops_only_on_operands_of_their_lanes() {
        use crate::ssa::ValType;
        use crate::ssa_sym::ssa as sy;
        let f = crate::ssa::SsaFunction {
            id: crate::ssa::FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 0,
            conv: crate::ssa::CallConv::Boxed,
            param_types: Vec::new(),
            ret_types: alloc::vec![ValType::Term],
            blocks: Vec::new(),
            val_types: alloc::vec![ValType::Term, ValType::I64, ValType::Bool, ValType::RawHeapPtr, ValType::F64],
        };
        // Nodes 0..=4 are the values above, 5 is a value past them, 6 a machine word, 7 `Int(1)`.
        fn base() -> Arena {
            let mut ar = Arena::new();
            for v in 0..5 {
                assert_eq!(ar.val(v), v);
            }
            assert_eq!(ar.val(9), 5);
            assert_eq!(ar.imm(1), 6);
            assert_eq!(ar.intern(Node::Int(1)), 7);
            ar
        }
        let with = |n: Node| {
            let mut ar = base();
            ar.nodes.push(n);
            typed_ops_ok(&ar, &f)
        };
        assert!(typed_ops_ok(&base(), &f));
        for n in [
            Node::Op(sy::OP_ADD_TERM, 0, 7),
            Node::Fails(sy::OP_ADD_TERM, 0, 7),
            Node::Op(sy::OP_LT_I64, 1, 1),
            Node::Op(sy::OP_BOX_BOOL, 2, NONE),
            Node::Op(sy::OP_FLOAT_BOX, 4, NONE),
            Node::Op(sy::OP_TYPE_TEST + 3, 0, NONE),
            Node::Op(sy::OP_CMP + 5, 0, 0),
            Node::Op(sy::OP_MAKE_TUPLE, NONE, 7),
            Node::Op(sy::OP_MAKE_TUPLE, 0, 7),
        ] {
            assert!(with(n), "{n:?}");
        }
        for n in [
            Node::Op(sy::OP_ADD_TERM, 1, 0),
            Node::Op(sy::OP_ADD_TERM, 0, 1),
            Node::Fails(sy::OP_ADD_I64, 1, 0),
            Node::Op(sy::OP_ADD_TERM, 5, 0),
            Node::Op(sy::OP_ADD_TERM, 6, 0),
            Node::Op(sy::OP_ADD_TERM, NONE, 0),
            Node::Op(sy::OP_BOX_BOOL, 2, 2),
            Node::Op(sy::OP_BOX_I64, 3, NONE),
            Node::Op(sy::OP_MAKE_TUPLE, 1, 7),
            Node::Op(sy::OP_MAKE_TUPLE, 0, NONE),
            Node::Op(sy::OP_BS_START, 0, NONE),
            Node::Op(0, 0, 0),
            Node::Op(99, 0, 0),
            Node::Op(300, 0, 0),
        ] {
            assert!(!with(n), "{n:?}");
        }
        // The result's lane is the operation's: a comparison is no term, a box is one.
        let mut ar = base();
        let c = ar.intern(Node::Op(sy::OP_CMP, 0, 0));
        let b = ar.intern(Node::Op(sy::OP_BOX_BOOL, c, NONE));
        ar.intern(Node::Op(sy::OP_CONS_HEAD, b, NONE));
        assert!(typed_ops_ok(&ar, &f));
        ar.intern(Node::Op(sy::OP_CONS_HEAD, c, NONE));
        assert!(!typed_ops_ok(&ar, &f));
    }

    /// EXC-RAW: `b1: (c, r, s) = GetException; jump b2(s, r)`, `b2(p, q): ReRaise p, q`, and the ways
    /// a raw stack trace may not go, or something else may not be taken for one.
    #[test]
    fn a_raw_stack_trace_only_reaches_reraise() {
        use crate::ssa::{BlockId, PrimOp, SsaBlock, SsaInstr, SsaTerm, ValId, ValType};
        let v = |xs: &[u32]| xs.iter().map(|x| ValId(*x)).collect::<Vec<_>>();
        let prim = |op, ds: &[u32], us: &[u32]| SsaInstr::Prim { dsts: v(ds), op, args: v(us), fail: None };
        let blk = |id, ps: &[u32], instrs, term| SsaBlock { id: BlockId(id), params: v(ps), instrs, term };
        let to = |t, us: &[u32]| SsaTerm::Jump { target: BlockId(t), args: v(us) };
        let ret = |x| SsaTerm::Return(v(&[x]));
        // Values: 0 the parameter, 1..=3 the results of `GetException`, 4 and 5 the parameters of `b2`.
        let func = |b0: SsaTerm, more: Vec<SsaInstr>, t1: SsaTerm, i2: Vec<SsaInstr>, t2: SsaTerm| {
            let mut i1 = alloc::vec![prim(PrimOp::GetException, &[1, 2, 3], &[])];
            i1.extend(more);
            crate::ssa::SsaFunction {
                id: crate::ssa::FuncId(0),
                mod_atom: 0,
                fun_atom: 0,
                arity: 1,
                conv: crate::ssa::CallConv::Boxed,
                param_types: alloc::vec![ValType::Term],
                ret_types: alloc::vec![ValType::Term],
                blocks: alloc::vec![blk(0, &[0], Vec::new(), b0), blk(1, &[], i1, t1), blk(2, &[4, 5], i2, t2)],
                val_types: alloc::vec![ValType::Term; 6],
            }
        };
        let raise = |a, b| prim(PrimOp::ReRaise, &[], &[a, b]);
        let ok = |f: &crate::ssa::SsaFunction| typed_ops_ok(&Arena::new(), f);
        let good = func(ret(0), Vec::new(), to(2, &[3, 2]), alloc::vec![raise(4, 5)], ret(5));
        assert!(ok(&good));
        assert_eq!(raw_vals(&good), [false, false, false, true, true, false]);
        // Read by nobody, and passed round a loop.
        assert!(ok(&func(ret(0), Vec::new(), ret(2), Vec::new(), ret(5))));
        assert!(ok(&func(ret(0), Vec::new(), to(2, &[3, 2]), Vec::new(), to(2, &[4, 5]))));
        // An ordinary branch into a landing is accepted: no rule asks for a pending exception there. The source has no step
        // at `GetException` without one, so `SafeFrom` leaves such a run out (Lean `CaughtPos`).
        let into = SsaTerm::Branch { cond: ValId(0), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(1), else_args: Vec::new() };
        assert!(ok(&func(into, Vec::new(), to(2, &[3, 2]), alloc::vec![raise(4, 5)], ret(5))));
        let tuple = SsaInstr::MakeTuple { dst: ValId(5), elems: v(&[3]), stack_alloc: false };
        let is = SsaTerm::Branch { cond: ValId(3), then_bb: BlockId(2), then_args: v(&[3, 2]), else_bb: BlockId(2), else_args: v(&[3, 2]) };
        let fail = SsaInstr::Prim { dsts: Vec::new(), op: PrimOp::IsFunctionArity, args: v(&[0, 0]), fail: Some(BlockId(2)) };
        for (what, f) in [
            ("returned", func(ret(0), Vec::new(), ret(3), Vec::new(), ret(5))),
            ("returned through a parameter", func(ret(0), Vec::new(), to(2, &[3, 2]), Vec::new(), ret(4))),
            ("put in a tuple", func(ret(0), alloc::vec![tuple], ret(2), Vec::new(), ret(2))),
            ("raised as the reason", func(ret(0), alloc::vec![raise(3, 3)], ret(2), Vec::new(), ret(5))),
            ("branched on", func(ret(0), Vec::new(), is, Vec::new(), ret(5))),
            ("a term raised as the trace", func(ret(0), alloc::vec![raise(0, 2)], ret(2), Vec::new(), ret(5))),
            ("a parameter that is one or a term", func(to(2, &[0, 0]), Vec::new(), to(2, &[3, 2]), Vec::new(), ret(5))),
            ("a parameter of the function", func(ret(0), Vec::new(), to(0, &[3]), Vec::new(), ret(5))),
            ("a parameter a failure edge fills", func(ret(0), alloc::vec![fail], to(2, &[3, 2]), Vec::new(), ret(5))),
            ("entered at a landing", func(to(1, &[]), Vec::new(), ret(2), Vec::new(), ret(5))),
            ("too many arguments", func(ret(0), Vec::new(), to(2, &[2, 2, 3]), Vec::new(), ret(5))),
        ] {
            assert!(!ok(&f), "{what}");
        }
        // The runtime reads both words as terms: neither is of another type.
        for (x, ty) in [(5, ValType::I64), (5, ValType::Bool), (4, ValType::I64)] {
            let mut f = good.clone();
            f.val_types[x] = ty;
            assert!(!ok(&f), "{x} {ty:?}");
        }
        // No operation takes one, in any node: its lane is not `Term`.
        for (x, want) in [(2, true), (3, false), (4, false)] {
            let mut ar = Arena::new();
            let n = ar.val(x);
            ar.intern(Node::Op(crate::ssa_sym::ssa::OP_CONS_HEAD, n, NONE));
            assert_eq!(typed_ops_ok(&ar, &good), want, "{x}");
        }
    }

    /// `arena_facts_ok`: a built arena passes; a kid at or above its node, two `Fresh` nodes
    /// with one key, or a key past `MAX_NODES` fails.
    #[test]
    fn arena_facts_kids_below_self_fresh_distinct() {
        fn built() -> (Arena, u32) {
            let mut ar = Arena::new();
            let a = ar.fresh();
            let b = ar.fresh();
            let s = ar.intern(Node::Add(a, b));
            let _ = ar.intern(Node::Op(3, s, NONE));
            (ar, a)
        }
        let (ar, _) = built();
        assert!(!ar.overflow && arena_facts_ok(&ar));

        let (mut self_kid, a) = built();
        let me = self_kid.nodes.len() as u32;
        self_kid.nodes.push(Node::Add(a, me));
        assert!(!arena_facts_ok(&self_kid));

        let (mut dup, a) = built();
        let k = match dup.nodes[a as usize] {
            Node::Fresh(k) => k,
            _ => panic!("fresh"),
        };
        dup.nodes.push(Node::Fresh(k));
        assert!(!arena_facts_ok(&dup));

        let (mut far, _) = built();
        far.nodes.push(Node::Fresh(u32::MAX));
        assert!(!arena_facts_ok(&far));

        // Two `Val` nodes with one key; `intern` returns the node it made before, also after the
        // table grew.
        let (mut vals, _) = built();
        let v = vals.val(7);
        for k in 0..3000 {
            vals.val(k);
        }
        assert_eq!(vals.val(7), v);
        assert!(!vals.overflow && arena_facts_ok(&vals));
        vals.nodes.push(Node::Val(7));
        assert!(!arena_facts_ok(&vals));
        let (mut far_val, _) = built();
        far_val.nodes.push(Node::Val(u32::MAX));
        assert!(!arena_facts_ok(&far_val));

        // A slot the shape reads may not be `NONE` (LV, P1 12-16 04:10; Lean `Arena.WF`).
        let (mut half_add, a) = built();
        half_add.nodes.push(Node::Add(a, NONE));
        assert!(!arena_facts_ok(&half_add));
        let (mut half_opq, a) = built();
        half_opq.nodes.push(Node::Opaque(1, a, NONE));
        assert!(!arena_facts_ok(&half_opq));
        let (mut mem_none, _) = built();
        mem_none.nodes.push(Node::Opaque(OPQ_IN_MEM + 8, NONE, NONE));
        assert!(!arena_facts_ok(&mem_none));
        let (mut shift_none, _) = built();
        shift_none.nodes.push(Node::Shift(0, NONE, 3));
        assert!(!arena_facts_ok(&shift_none));
        // Read leaves and one-operand value nodes keep their unread `NONE` slots.
        let (mut leaves, a) = built();
        leaves.nodes.push(Node::Opaque(OPQ_IN_REG + 3, NONE, NONE));
        leaves.nodes.push(Node::Opaque(OPQ_IN_FLAGS, NONE, NONE));
        leaves.nodes.push(Node::Opaque(OPQ_IN_MEM + 8, a, NONE));
        leaves.nodes.push(Node::Op(2, a, NONE));
        assert!(arena_facts_ok(&leaves));
        // A value node's operand that is always there may not be `NONE` (LV 12-19): `Op` /
        // `Fails` need their first operand, `Op(OP_MAKE_TUPLE, list, Int(n))` its arity; the
        // empty tuple's element list stays `NONE`.
        let mk = crate::ssa_sym::ssa::OP_MAKE_TUPLE;
        for bad in [Node::Op(2, NONE, NONE), Node::Op(2, NONE, a), Node::Fails(3, NONE, a), Node::Op(mk, a, NONE)] {
            let (mut v, _) = built();
            v.nodes.push(bad);
            assert!(!arena_facts_ok(&v), "{bad:?}");
        }
        let (mut tup, a) = built();
        let n = tup.intern(Node::Int(0));
        tup.nodes.push(Node::Op(mk, NONE, n));
        tup.nodes.push(Node::Op(mk, a, n));
        tup.nodes.push(Node::Fails(3, a, NONE));
        assert!(arena_facts_ok(&tup));
    }

    /// `no_value_since`: machine-side nodes after `n0` pass; a source-value node after `n0`
    /// fails; one before `n0` does not count.
    #[test]
    fn no_value_since_only_machine_nodes() {
        fn built() -> (Arena, u32, usize) {
            let mut ar = Arena::new();
            let v = ar.val(0);
            let n0 = ar.nodes.len();
            let a = ar.fresh();
            let _ = ar.intern(Node::Add(a, v));
            (ar, v, n0)
        }
        let (ar, v, n0) = built();
        assert!(no_value_since(&ar, n0));
        assert!(!no_value_since(&ar, 0));
        for n in [Node::Val(7), Node::Int(1), Node::NilC, Node::BoolC(true), Node::Op(3, v, NONE), Node::Fails(3, v, NONE)] {
            let (mut b, _, n0) = built();
            let _ = b.intern(n);
            assert!(!no_value_since(&b, n0));
            assert!(no_value_since(&b, b.nodes.len()));
        }
    }

    #[test]
    fn read_then_write_and_flags_compare() {
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let r1 = ar.intern(in_reg(1));
        let sum = ar.intern(Node::Add(r0, r1));
        let cmp = ar.intern(Node::Sub(r0, r1));
        let fl = ar.intern(in_flags());
        let cond = ar.intern(Node::SetCC(2, fl, fl));
        // swap r0/r1 in one step (read-then-write), then r2 = r0 + r1, flags = cmp r0 r1, branch.
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: r1 }, Write { loc: Loc::Reg(1), val: r0 }], 1),
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(2), val: sum }, Write { loc: Loc::Flags, val: cmp }], 2),
                step(StepKind::Branch { cond, then_step: 3, else_step: 4 }, alloc::vec![], NONE),
                step(StepKind::End, alloc::vec![], NONE),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(3, SegEnd::Return { vals: alloc::vec![r2(&mut ar)] }), (4, SegEnd::Unreachable)],
        };
        let a = ar.val(10);
        let b = ar.val(11);
        let mut st = MState::new();
        reg_set(&mut st, 0, a);
        reg_set(&mut st, 1, b);
        let mut cur = Cursor { step: 0, choice: 0 };
        let ev = next_event(&mut ar, &s, &mut st, &[0], &mut cur);
        let want = ar.intern(Node::SetCC(2, b, a));
        assert_eq!(ev, Ev::Branch { step: 2, cond: want, taken: true });
        let ev2 = next_event(&mut ar, &s, &mut st, &[0], &mut cur);
        let sum2 = ar.add(b, a, false);
        assert_eq!(ev2, Ev::End { step: 3, end: SegEnd::Return { vals: alloc::vec![sum2] } });
    }

    fn r2(ar: &mut Arena) -> u32 {
        ar.intern(in_reg(2))
    }
    /// A term comparison reads the current memory: the result is `TermCmp(exact, a, b, e, n)`
    /// with `n` the writes of the epoch so far; no epoch boundary, so reads before and after it
    /// keep their epoch, and the branch takes the sign test of exactly that node.
    /// BIFCMP-FLOAT-NOT-BARRIER: the `B_BIFCMP` barrier is a target-only, non-collecting epoch
    /// boundary: `cret` is the comparison resolved before it (epoch 0, after the one write), then
    /// the memory facts are gone (a new epoch: the slot reads the new epoch's entry memory) while
    /// the registers keep their nodes; the walk reports it as a boundary, not a pairable barrier.
    #[test]
    fn bifcmp_is_a_non_collecting_epoch_boundary() {
        let mut ar = Arena::new();
        let r1 = ar.intern(in_reg(1));
        let r2n = ar.intern(in_reg(2));
        let sp = ar.intern(Node::SpEntry);
        let k = ar.imm((-8i64) as u64);
        let slot = ar.add(sp, k, false);
        let tc = ar.intern(term_cmp_seg(0, r1, r2n));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: slot, width: 8 }, val: r1 }], 1),
                step(
                    StepKind::Barrier { op: crate::mach_verify::segprod::B_BIFCMP, imm: alloc::vec![0], args: alloc::vec![r1, r2n, r1], roots: Vec::new() },
                    alloc::vec![Write { loc: Loc::Reg(0), val: tc }, Write { loc: Loc::Reg(3), val: NONE }, Write { loc: Loc::Flags, val: NONE }],
                    2,
                ),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(2, SegEnd::Unreachable)],
        };
        let a = ar.val(10);
        let b = ar.val(11);
        let mut st = MState::new();
        // A stack region, so the frame-slot store passes STORE-REGION (`region_of`).
        st.stack_lo = 32;
        reg_set(&mut st, 1, a);
        reg_set(&mut st, 2, b);
        st.terms = alloc::vec![a, b];
        let mut cur = Cursor { step: 0, choice: 0 };
        let ev = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        assert_eq!(ev, Ev::Gc { step: 1 });
        assert_eq!(st.epoch, 1);
        let t = reg_get(&mut ar, &mut st, 0);
        assert_eq!(term_cmp_of(ar.get(t)), Some((0, a, b, 0, 1)));
        assert_eq!(reg_get(&mut ar, &mut st, 1), a);
        assert_ne!(mem_read(&mut ar, &st, slot, 8), a);
        assert!(!barrier_collects(crate::mach_verify::segprod::B_BIFCMP));
    }

    /// CMP-OPERANDS: the constants that are terms, by their whole tag; a word with the immediate
    /// primary tag that is no term, a header, a pointer and a raw word are none.
    #[test]
    fn immediate_terms_are_read_by_their_whole_tag() {
        use crate::abi::*;
        let mut ar = Arena::new();
        for c in [
            encode_small(0).unwrap(), encode_small(-1).unwrap(), encode_small(1 << 58).unwrap(),
            encode_atom(0), encode_atom(u32::MAX), TERM_NIL, TAG_PID, 7 << IMMED2_SHIFT | TAG_PID, TAG_PORT, 7 << IMMED2_SHIFT | TAG_PORT,
        ] {
            let x = ar.imm(c);
            assert!(is_immediate_term(&ar, x), "{c:#x}");
        }
        for c in [
            0, 0x1234_5678, 0x1001, 0x1002, TERM_THE_NON_VALUE, 1 << IMMED2_SHIFT | TAG_CATCH, 1 << IMMED2_SHIFT | TERM_NIL,
            0x23, 0x2B, 0x33, 0x3B, 0x27, 0x37, 1 << 38 | TAG_ATOM,
        ] {
            let x = ar.imm(c);
            assert!(!is_immediate_term(&ar, x), "{c:#x}");
        }
        let v = ar.val(1);
        assert!(!is_immediate_term(&ar, v));
    }

    /// CMP-OPERANDS: each operand is a word of `st.terms` or a constant term.
    #[test]
    fn cmp_operands_are_known_terms() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let (t, raw) = (ar.val(1), ar.val(2));
        st.terms.push(t);
        let small = ar.imm(crate::abi::encode_small(3).unwrap());
        assert!(cmp_operands_ok(&ar, &st, &[t, small]));
        assert!(cmp_operands_ok(&ar, &st, &[small, t, NONE]));
        let sp = ar.intern(Node::SpEntry);
        let junk = ar.imm(0x1234_5678);
        let lit = ar.intern(Node::Literal(7));
        assert!(cmp_operands_ok(&ar, &st, &[lit, t]));
        for bad in [raw, sp, junk, NONE] {
            assert!(!cmp_operands_ok(&ar, &st, &[t, bad]));
            assert!(!cmp_operands_ok(&ar, &st, &[bad, t]));
        }
        assert!(!cmp_operands_ok(&ar, &st, &[t]));
        // A raw stack trace is among `st.terms`, for the collector alone.
        st.terms.push(raw);
        assert!(cmp_operands_ok(&ar, &st, &[t, raw]));
        st.raw = alloc::vec![false, false, true];
        assert!(!cmp_operands_ok(&ar, &st, &[t, raw]));
        assert!(!cmp_operands_ok(&ar, &st, &[raw, t]));
    }

    /// WORD-ALIVE across the `B_BIFCMP` boundary: it does not collect, so a `Val` leaf no
    /// register or memory word holds stays alive (it would die at a collecting `Gc` step).
    #[test]
    fn word_alive_carries_across_bifcmp() {
        let mut ar = Arena::new();
        let r1 = ar.intern(in_reg(1));
        let s = Segment {
            steps: alloc::vec![
                step(
                    StepKind::Barrier { op: crate::mach_verify::segprod::B_BIFCMP, imm: alloc::vec![0], args: alloc::vec![r1, r1, r1], roots: Vec::new() },
                    alloc::vec![],
                    1,
                ),
                step(StepKind::Float, alloc::vec![], 2),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(2, SegEnd::Unreachable)],
        };
        let dead = ar.val(10);
        let st = MState::new();
        assert_eq!(path_check::gc_step_alive(&ar, &s, &st, 0, alloc::vec![dead]), alloc::vec![dead]);
        assert_eq!(path_check::gc_step_alive(&ar, &s, &st, 1, alloc::vec![dead]), Vec::<u32>::new());
    }

    /// NONCOLLECT-FRAME-CARRY: a barrier whose row neither collects nor writes a slot keeps the
    /// current frame's stack writes (at or above the stack pointer at the call, below SpEntry + 8,
    /// not overwritten later); a context word, a heap word and a slot below the stack pointer are
    /// dropped; a collecting barrier, or one without the stack-pointer argument, keeps nothing.
    #[test]
    fn noncollect_frame_carry_keeps_the_frame() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let at = |ar: &mut Arena, b: u32, k: i64| {
            let kk = ar.imm(k as u64);
            ar.add(b, kk, false)
        };
        let sp_call = at(&mut ar, sp, -32);
        let s16 = at(&mut ar, sp, -16);
        let s24 = at(&mut ar, sp, -24);
        let s40 = at(&mut ar, sp, -40);
        let ctx = ar.intern(Node::Ctx);
        let c8 = at(&mut ar, ctx, crate::abi::CTX_OFF_HEAP_TOP as i64);
        let t = ar.val(7);
        let h = at(&mut ar, t, -2);
        let (v1, v2, v3, v4, v5, v6) = (ar.val(1), ar.val(2), ar.val(3), ar.val(4), ar.val(5), ar.val(6));
        let mut st = MState::new();
        st.stack_lo = 64;
        st.stack_hi = 8;
        st.terms.push(t);
        st.tags.push((t, crate::abi::TAG_PRIMARY_BOXED));
        st.mem = alloc::vec![(s16, 8, v1), (s24, 8, v2), (s40, 8, v3), (c8, 8, v4), (h, 8, v5), (s24, 8, v6)];
        let r = ar.intern(in_reg(1));
        let bif = crate::mach_verify::segprod::B_BIFCMP;
        let kept = noncollect_frame_carry(&ar, &st, bif, &[r, r, r, sp_call]);
        // The frame slot at -16, and the later write of -24 (the earlier one is overwritten).
        assert_eq!(kept, alloc::vec![(s16, 8, v1), (s24, 8, v6)]);
        // Below the stack pointer, the context and the heap: not kept.
        assert!(!kept.iter().any(|e| e.0 == s40 || e.0 == c8 || e.0 == h));
        // A collecting barrier, or no stack-pointer argument: nothing.
        assert!(noncollect_frame_carry(&ar, &st, crate::mach_verify::segprod::B_SEND, &[r, r, r, sp_call]).is_empty());
        assert!(noncollect_frame_carry(&ar, &st, bif, &[r, r, r]).is_empty());
        assert!(barrier_keeps_frame(bif));
        assert!(!barrier_keeps_frame(crate::mach_verify::segprod::B_SEND));
        // `B_ADD`: the stack pointer follows its two operands. Its row does not collect, but it
        // is no target-only boundary: it pairs with the source row.
        let arith = crate::mach_verify::segprod::B_ADD;
        assert_eq!(noncollect_frame_carry(&ar, &st, arith, &[r, r, sp_call]), kept);
        assert!(noncollect_frame_carry(&ar, &st, arith, &[r, r]).is_empty());
        assert!(barrier_keeps_frame(arith) && !barrier_collects(arith) && !barrier_is_boundary(arith));
        // CarryAligned: a frame write at an offset that is not 8-aligned is not carried.
        let s4 = at(&mut ar, sp, -4);
        let v7 = ar.val(8);
        st.mem = alloc::vec![(s16, 8, v1), (s4, 4, v7)];
        let kept = noncollect_frame_carry(&ar, &st, bif, &[r, r, r, sp_call]);
        assert_eq!(kept, alloc::vec![(s16, 8, v1)]);
    }

    /// A `B_ADD` / `B_SUB` barrier: its call may fail, and no end of the path sees the failure leave the
    /// function, so every callee-saved register's entry word is in its home at the call. The function
    /// `mov [rsp], rbx; mov rbx, 7; call; <check>; mov rbx, [rsp]; ret` hands the caller 7 on the failure
    /// when its frame does not save `rbx`.
    #[test]
    fn an_arithmetic_barrier_wants_the_callers_registers_in_their_homes() {
        for op in [crate::mach_verify::segprod::B_ADD, crate::mach_verify::segprod::B_SUB] {
            let mut ar = Arena::new();
            let mut st = MState::new();
            st.stack_lo = 64;
            st.stack_hi = 8;
            bind_csrs(&mut ar, &mut st);
            let sp = ar.intern(Node::SpEntry);
            let k = ar.imm(-16i64 as u64);
            let slot = ar.add(sp, k, false);
            let r = ar.intern(in_reg(7));
            let step = |roots: Vec<Loc>| StepKind::Barrier { op, imm: Vec::new(), args: alloc::vec![r, r, slot], roots };
            assert_eq!(barrier_gc_step(&mut ar, &mut st, &step(Vec::new()), &[]), Some(Vec::new()));
            assert_eq!(barrier_gc_step(&mut ar, &mut st, &step(alloc::vec![Loc::Reg(3)]), &[]), None);
            // `rbx` kept in a slot the frame does not save it in.
            let csr = ar.intern(Node::Csr(3));
            let seven = ar.imm(7);
            st.mem = alloc::vec![(slot, 8, csr)];
            reg_set(&mut st, 3, seven);
            assert_eq!(barrier_gc_step(&mut ar, &mut st, &step(Vec::new()), &[]), None);
            // The slot is its home: the failure's `FrameExit` puts it back.
            st.csr_homes = alloc::vec![(3, slot)];
            assert_eq!(barrier_gc_step(&mut ar, &mut st, &step(Vec::new()), &[]), Some(alloc::vec![(slot, 8, csr)]));
        }
    }

    /// BIFCMP-ROW-TRUSTED (a): the boundary facts come from BifCmp's `RT_ENTRIES` row, not from
    /// the barrier's code. A row that collects, suspends, may exit, writes the heap, has a
    /// footprint or is not `SpecSign` is no boundary, and the barrier then collects as its row says.
    #[test]
    fn boundary_facts_come_from_the_runtime_row() {
        use crate::mach_verify::linear::table::RtKind;
        let bif = crate::mach_verify::segprod::B_BIFCMP;
        let row = barrier_rt_row(bif).expect("B_BIFCMP has the BifCmp row");
        assert_eq!(row.key, crate::abi_names::native_thunk::NativeThunk::BifCmp);
        assert!(row_is_boundary(row));
        assert!(barrier_is_boundary(bif) && !barrier_collects(bif));
        assert!(barrier_rt_row(crate::mach_verify::segprod::B_SEND).is_none());
        assert!(!barrier_is_boundary(crate::mach_verify::segprod::B_SEND));
        assert!(barrier_collects(crate::mach_verify::segprod::B_SEND));
        // A primitive's barrier too, whatever the thunk's own row says: `GetException` collects.
        assert!(barrier_collects(crate::mach_verify::linear::table::BAR_PRIM));
        let mut r = row;
        r.collects = true;
        assert!(!row_is_boundary(r));
        let mut r = row;
        r.suspends = true;
        assert!(!row_is_boundary(r));
        let mut r = row;
        r.may_exit = true;
        assert!(!row_is_boundary(r));
        let mut r = row;
        r.writes_heap = true;
        assert!(!row_is_boundary(r));
        let mut r = row;
        r.footprint = 1;
        assert!(!row_is_boundary(r));
        let mut r = row;
        r.kind = RtKind::Resolver;
        assert!(!row_is_boundary(r));
    }

    #[test]
    fn term_cmp_reads_the_current_memory() {
        use crate::opt_verify::seg::check_segment;
        use crate::ssa_sym::sym::cond_code;
        let mut ar = Arena::new();
        let r1 = ar.intern(in_reg(1));
        let r2n = ar.intern(in_reg(2));
        let sp = ar.intern(Node::SpEntry);
        let k = ar.imm((-8i64) as u64);
        let slot = ar.add(sp, k, false);
        let tc = ar.intern(term_cmp_seg(0, r1, r2n));
        let r0 = ar.intern(in_reg(0));
        let z = ar.imm(0);
        let cmp = ar.intern(Node::Sub(r0, z));
        let fl = ar.intern(in_flags());
        let lt = ar.intern(Node::SetCC(cond_code(crate::mach::Cond::Lt), fl, fl));
        let rd = ar.intern(in_mem(slot, 8));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: slot, width: 8 }, val: r1 }], 1),
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: tc }, Write { loc: Loc::Reg(3), val: NONE }], 2),
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }, Write { loc: Loc::Reg(5), val: rd }], 3),
                step(StepKind::Branch { cond: lt, then_step: 4, else_step: 5 }, alloc::vec![], NONE),
                step(StepKind::End, alloc::vec![], NONE),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(4, SegEnd::Unreachable), (5, SegEnd::Unreachable)],
        };
        assert!(check_segment(&ar, &s));
        let a = ar.val(10);
        let b = ar.val(11);
        let mut st = MState::new();
        // The stack bounds `check_mach` takes from the ABI (STORE-REGION: the slot is `RG_STACK`).
        st.stack_lo = 64;
        st.stack_hi = 64;
        reg_set(&mut st, 1, a);
        reg_set(&mut st, 2, b);
        let mut cur = Cursor { step: 0, choice: 0 };
        let ev = next_event(&mut ar, &s, &mut st, &[0], &mut cur);
        assert_eq!(st.epoch, 0);
        // One write (the slot) before the comparison: `n = 1`.
        let t = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2, a, b));
        assert_eq!(term_cmp_of(ar.get(t)), Some((0, a, b, 0, 1)));
        assert_eq!(reg_get(&mut ar, &mut st, 0), t);
        // The slot written before the comparison keeps its value.
        assert_eq!(reg_get(&mut ar, &mut st, 5), a);
        // A slot never written: the epoch's entry memory, the same node as before the call.
        let k16 = ar.imm((-16i64) as u64);
        let other = ar.add(sp, k16, false);
        let ld = ar.intern(Node::Load(other, 0));
        assert_eq!(mem_read(&mut ar, &st, other, 8), ld);
        // A later write to the slot: the read takes the new value (the list is appended to).
        let slot2 = ar.add(sp, k, false);
        let ws = alloc::vec![Write { loc: Loc::Mem { addr: slot2, width: 8 }, val: r2n }];
        assert!(apply_writes(&mut ar, &mut st, &ws));
        assert_eq!(mem_read(&mut ar, &st, slot2, 8), b);
        let want = ar.intern(Node::SetCC(cond_code(crate::mach::Cond::Lt), t, z));
        assert_eq!(ev, Ev::Branch { step: 3, cond: want, taken: true });
        // The segment form anywhere but a register write's value is not a machine tree.
        let one = ar.imm(1);
        let nested = ar.intern(Node::Add(tc, one));
        let bad = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: nested }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        assert!(!check_segment(&ar, &bad));
        let in_flags_w = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: tc }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        assert!(!check_segment(&ar, &in_flags_w));
        // The resolved form is the checker's own: never a machine tree.
        let resolved = Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: t }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        assert!(!check_segment(&ar, &resolved));
    }

    #[test]
    fn mem_write_address_none_refused() {
        use crate::opt_verify::seg::check_segment;
        let mut ar = Arena::new();
        let r1 = ar.intern(in_reg(1));
        let sp = ar.intern(Node::SpEntry);
        let k = ar.imm((-8i64) as u64);
        let slot = ar.add(sp, k, false);
        let seg = |addr: u32| Segment {
            steps: alloc::vec![
                step(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr, width: 8 }, val: r1 }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        // A machine-tree address: accepted.
        assert!(check_segment(&ar, &seg(slot)));
        // Address `NONE` (no node): refused (`loc_tree_ok`, MemAddrs).
        assert!(!check_segment(&ar, &seg(NONE)));
    }

    #[test]
    fn term_eq_fast_paths() {
        use crate::ssa_sym::ssa::OP_CMP;
        use crate::ssa_sym::sym::cond_code;
        let mut ar = Arena::new();
        let empty = crate::certcheck_word::Lits::new();
        let v = ar.val(2);
        let l = ar.intern(Node::Literal(7));
        let eq = cond_code(crate::mach::Cond::Eq);
        // Equal words: `=:=` and `==` hold; a literal that they differ decides nothing.
        let same = ar.intern(Node::SetCC(eq, v, l));
        assert!(path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP, v, l, same, true, true));
        assert!(path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP + 2, v, l, same, true, true));
        assert!(path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP + 1, v, l, same, true, false));
        assert!(!path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP, v, l, same, false, false));
        // Different primary tags: `=:=` false, but not `==` (a small and a float can be `==`).
        let three = ar.imm(3);
        let zero = ar.imm(0);
        let x = ar.alu(AluOp::Xor, l, v);
        let t = ar.alu(AluOp::And, three, x);
        let ne = cond_code(crate::mach::Cond::Ne);
        let tags_ne = ar.intern(Node::SetCC(ne, t, zero));
        assert!(path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP, v, l, tags_ne, true, false));
        assert!(path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP + 1, v, l, tags_ne, true, true));
        assert!(!path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP + 2, v, l, tags_ne, true, false));
        // An immediate is not a literal-pool term (for `=:=`); against another value, no.
        let ta = ar.alu(AluOp::And, v, three);
        let imm = ar.intern(Node::SetCC(eq, ta, three));
        assert!(path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP, v, l, imm, true, false));
        let w = ar.val(3);
        assert!(!path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP, v, w, imm, true, false));
        // Two distinct immediates (`((v & w) & 3) == 3` with `v != w`): `==` false, `/=` true.
        let mut pre_ne = crate::certcheck_word::Lits::new();
        pre_ne.push(same_ne(ne, &mut ar, v, w), true);
        let both_wv = ar.alu(AluOp::And, w, v);
        let tag_wv = ar.alu(AluOp::And, both_wv, three);
        let both_imm = ar.intern(Node::SetCC(eq, tag_wv, three));
        assert!(path_check::term_eq_fast_rule(&mut ar, &pre_ne, OP_CMP + 2, v, w, both_imm, true, false));
        assert!(path_check::term_eq_fast_rule(&mut ar, &pre_ne, OP_CMP + 3, v, w, both_imm, true, true));
        assert!(!path_check::term_eq_fast_rule(&mut ar, &empty, OP_CMP + 2, v, w, both_imm, true, false));
        assert!(!path_check::term_eq_fast_rule(&mut ar, &pre_ne, OP_CMP + 2, v, w, both_imm, true, true));
    }

    fn same_ne(ne: u8, ar: &mut Arena, a: u32, b: u32) -> u32 {
        ar.intern(Node::SetCC(ne, a, b))
    }

    #[test]
    fn term_cmp_rule_takes_the_sign_test() {
        use crate::ssa_sym::ssa::OP_CMP;
        use crate::ssa_sym::sym::cond_code;
        let mut ar = Arena::new();
        let a = ar.val(1);
        let b = ar.val(2);
        let z = ar.imm(0);
        let t0 = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * 3, a, b));
        let t1 = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * 3 + 1, a, b));
        let lt = cond_code(crate::mach::Cond::Lt);
        let eq = cond_code(crate::mach::Cond::Eq);
        let l_lt = ar.intern(Node::SetCC(lt, t0, z));
        let l_eq0 = ar.intern(Node::SetCC(eq, t0, z));
        let l_eq1 = ar.intern(Node::SetCC(eq, t1, z));
        // `<` holds when the literal holds; `>=` when it does not.
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, true, 0, 0));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 5, a, b, l_lt, true, false, 0, 0));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, false, 0, 0));
        // Operands in order only.
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, b, a, l_lt, true, true, 0, 0));
        // `==` needs the non-exact comparison, `=:=` the exact one.
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 2, a, b, l_eq0, true, true, 0, 0));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 2, a, b, l_eq1, true, true, 0, 0));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP, a, b, l_eq1, true, true, 0, 0));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 1, a, b, l_eq1, true, false, 0, 0));
        // The sign test against 0 only; another kind of node, no.
        let one = ar.imm(1);
        let l_one = ar.intern(Node::SetCC(lt, t0, one));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_one, true, true, 0, 0));
        let l_word = ar.intern(Node::SetCC(lt, a, b));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_word, true, true, 0, 0));
        // A comparison of an earlier epoch than the literal's: refused (NODE-ID 2).
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, true, 1, 1));
        let t_e1 = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * (TERM_CMP_WRITES + 3), a, b));
        let l_e1 = ar.intern(Node::SetCC(lt, t_e1, z));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_e1, true, true, 1, 1));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_e1, true, true, 0, 0));
        // BIFCMP-EPOCH-CARRY: a comparison of an earlier epoch with no collection since (the
        // floor at or below it: only non-collecting `B_BIFCMP` boundaries between) holds, one or
        // two epochs on; a collection after it (floor above it) refuses it.
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, true, 0, 1));
        assert!(path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, true, 0, 2));
        assert!(!path_check::term_cmp_rule(&mut ar, OP_CMP + 4, a, b, l_lt, true, true, 1, 2));
        assert_eq!(path_check::gc_floor(&[], 3), 0);
        assert_eq!(path_check::gc_floor(&[2, 5], 3), 2);
        assert_eq!(path_check::gc_floor(&[2, 5], 1), 0);
    }


    #[test]
    fn disjoint_is_modular() {
        // Offsets near the wrap-around: [b + 2^63 - 3, +8) and [b + 2^63 - 1, +8) overlap.
        let mut ar = Arena::new();
        let b = ar.val(1);
        let ka = ar.imm((i64::MAX - 2) as u64);
        let kb = ar.imm(i64::MAX as u64);
        let a1 = ar.intern(Node::Add(b, ka));
        let a2 = ar.intern(Node::Add(b, kb));
        assert!(!disjoint(&ar, a1, 8, a2, 8));
        assert!(!disjoint(&ar, a2, 8, a1, 8));
        // [b - 8, +8) and [b, +8) are disjoint; [b - 4, +8) and [b, +8) are not.
        let k8 = ar.imm(8);
        let k4 = ar.imm(4);
        let m8 = ar.intern(Node::Sub(b, k8));
        let m4 = ar.intern(Node::Sub(b, k4));
        let z = ar.imm(0);
        let b0 = ar.intern(Node::Add(b, z));
        assert!(disjoint(&ar, m8, 8, b0, 8));
        assert!(!disjoint(&ar, m4, 8, b0, 8));
        // Sub of i64::MIN wraps to the same address as Add of it.
        let kmin = ar.imm(i64::MIN as u64);
        let s = ar.intern(Node::Sub(b, kmin));
        let t = ar.intern(Node::Add(b, kmin));
        assert!(!disjoint(&ar, s, 8, t, 8));
    }

    #[test]
    fn gc_keeps_immediate_roots_only() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let atom = ar.imm(139);
        let boxed = ar.imm(0x1002);
        reg_set(&mut st, 1, atom);
        reg_set(&mut st, 2, boxed);
        reg_set(&mut st, 6, atom);
        reg_set(&mut st, 3, atom);
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(1), Loc::Reg(2)], &[], 0, true));
        // An immediate root keeps its word; a boxed-looking constant root and a caller-saved
        // non-root do not; a CSR (saved across the runtime's C call) keeps a stable word.
        assert_eq!(reg_get(&mut ar, &mut st, 1), atom);
        assert_ne!(reg_get(&mut ar, &mut st, 2), boxed);
        assert_ne!(reg_get(&mut ar, &mut st, 6), atom);
        assert_eq!(reg_get(&mut ar, &mut st, 3), atom);
    }

    #[test]
    fn memory_versioned_and_aliasing_rejects() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let ctx = ar.intern(Node::Ctx);
        let k8 = ar.imm(8);
        let k16 = ar.imm(16);
        let s8 = ar.intern(Node::Add(sp, k8));
        let s16 = ar.intern(Node::Add(sp, k16));
        let c8 = ar.intern(Node::Add(ctx, k8));
        let x = ar.val(1);
        let y = ar.val(2);
        let mut st = MState::new();
        st.mem.push((s8, 8, x));
        st.mem.push((s16, 8, y));
        assert_eq!(mem_read(&mut ar, &st, s8, 8), x);
        // ctx is a different base: no region clause, so the frame writes may alias it.
        assert_eq!(mem_read(&mut ar, &st, c8, 8), NONE);
        // with no write at another base, a ctx read is the entry memory's.
        let mut st3 = MState::new();
        st3.mem.push((c8, 8, x));
        let c16 = ar.intern(Node::Add(ctx, k16));
        let l = mem_read(&mut ar, &st3, c16, 8);
        assert_eq!(ar.get(l), Node::Load(c16, 0));
        // an unknown base may alias the frame: reject.
        let h = ar.val(3);
        let h8 = ar.intern(Node::Add(h, k8));
        st.mem.push((h8, 8, x));
        assert_eq!(mem_read(&mut ar, &st, s8, 8), NONE);
        // overlapping width at the same base: reject.
        let mut st2 = MState::new();
        st2.mem.push((s8, 8, x));
        let k12 = ar.imm(12);
        let s12 = ar.intern(Node::Add(sp, k12));
        assert_eq!(mem_read(&mut ar, &st2, s12, 8), NONE);
    }

    #[test]
    fn segments_carry_machine_trees_only() {
        use crate::opt_verify::seg::{check_segment, SymStep, Write};
        let seg = |val: u32| Segment {
            steps: alloc::vec![
                SymStep { kind: StepKind::Float, writes: alloc::vec![Write { loc: Loc::Reg(0), val }], fails: NONE, exit: NONE, next: 1 },
                SymStep { kind: StepKind::End, writes: Vec::new(), fails: NONE, exit: NONE, next: NONE },
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let k = ar.imm(8);
        let a = ar.intern(Node::Add(sp, k));
        let rd = ar.intern(in_mem(a, 8));
        let r1 = ar.intern(in_reg(1));
        let sum = ar.intern(Node::Add(rd, r1));
        assert!(check_segment(&ar, &seg(sum)));
        // A src value constant is not a machine word.
        let atom = ar.intern(Node::AtomC(3));
        assert!(!check_segment(&ar, &seg(atom)));
        let v = ar.val(0);
        assert!(!check_segment(&ar, &seg(v)));
        // A value-side operation, a raw `Load`, a checker-only `Opaque`, a bad shift code.
        let op = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_ADD_TERM, r1, r1));
        assert!(!check_segment(&ar, &seg(op)));
        let ld = ar.intern(Node::Load(a, 0));
        assert!(!check_segment(&ar, &seg(ld)));
        let fc = ar.intern(Node::Opaque(OPQ_FLAGS_COND, r1, r1));
        assert!(!check_segment(&ar, &seg(fc)));
        let sh = ar.intern(Node::Shift(7, r1, 3));
        assert!(!check_segment(&ar, &seg(sh)));
        // Memory reads of width 1, 2, 4, 8 only.
        let rd3 = ar.intern(in_mem(a, 3));
        assert!(!check_segment(&ar, &seg(rd3)));
        let rd4 = ar.intern(in_mem(a, 4));
        assert!(check_segment(&ar, &seg(rd4)));
        // The flags leaf: as both operands of a `SetCC` only.
        let fl = ar.intern(in_flags());
        let br = ar.intern(Node::SetCC(0, fl, fl));
        assert!(check_segment(&ar, &seg(br)));
        let half = ar.intern(Node::SetCC(0, fl, r1));
        assert!(!check_segment(&ar, &seg(half)));
        let addf = ar.intern(Node::Add(fl, r1));
        assert!(!check_segment(&ar, &seg(addf)));
        // Nested under an end too.
        let mut s2 = seg(sum);
        s2.ends = alloc::vec![(1, SegEnd::Return { vals: alloc::vec![op] })];
        assert!(!check_segment(&ar, &s2));
    }

    /// A flags write's value is `NONE` (a fresh unknown, made by `apply_writes`) or a flag shape
    /// (`Sub` / `Add` / the flags leaf), never an existing `Fresh` node: `subst` returns a
    /// `Fresh` as it is, whose meaning is fixed already, so the flags invariant would not hold.
    #[test]
    fn flags_writes_are_none_or_a_flag_shape() {
        use crate::opt_verify::seg::{check_segment, SymStep, Write};
        let seg = |val: u32| Segment {
            steps: alloc::vec![
                SymStep { kind: StepKind::Float, writes: alloc::vec![Write { loc: Loc::Flags, val }], fails: NONE, exit: NONE, next: 1 },
                SymStep { kind: StepKind::End, writes: Vec::new(), fails: NONE, exit: NONE, next: NONE },
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let r1 = ar.intern(in_reg(1));
        assert!(check_segment(&ar, &seg(NONE)));
        let d = ar.intern(Node::Sub(r0, r1));
        assert!(check_segment(&ar, &seg(d)));
        let s = ar.intern(Node::Add(r0, r1));
        assert!(check_segment(&ar, &seg(s)));
        let fresh = ar.fresh();
        assert!(!check_segment(&ar, &seg(fresh)));
        assert!(!check_segment(&ar, &seg(r0)));
        // A `Fresh` as a register value is an environment leaf and stays allowed.
        let fr = Segment {
            steps: alloc::vec![
                SymStep { kind: StepKind::Float, writes: alloc::vec![Write { loc: Loc::Reg(0), val: fresh }], fails: NONE, exit: NONE, next: 1 },
                SymStep { kind: StepKind::End, writes: Vec::new(), fails: NONE, exit: NONE, next: NONE },
            ],
            ends: alloc::vec![(1, SegEnd::Unreachable)],
        };
        assert!(check_segment(&ar, &fr));
    }

    /// SEG-NO-MAP-HDR: an immediate map header is not stored into this epoch's allocation; a
    /// tuple header there is.
    #[test]
    fn map_header_is_not_stored_in_alloc() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        st.heap_reg = 13;
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 32, true));
        let h = reg_get(&mut ar, &mut st, 13);
        let map_hdr = ar.imm(crate::abi::make_header(crate::abi::HDR_MAP, 2));
        let tup_hdr = ar.imm(crate::abi::make_header(crate::abi::HDR_TUPLE, 2));
        let store = |val: u32| Write { loc: Loc::Mem { addr: h, width: 8 }, val };
        let mut st1 = st.clone();
        assert!(apply_writes(&mut ar, &mut st1, &[store(tup_hdr)]));
        let mut st2 = st.clone();
        assert!(!apply_writes(&mut ar, &mut st2, &[store(map_hdr)]));
    }

    /// HEAP-BUMP-8: a write of the heap register moves it by a whole number of words.
    #[test]
    fn heap_register_moves_by_words() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        st.heap_reg = 13;
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 32, true));
        let h = reg_get(&mut ar, &mut st, 13);
        let bump = |ar: &mut Arena, k: u64| {
            let kk = ar.imm(k);
            ar.intern(Node::Add(h, kk))
        };
        let b16 = bump(&mut ar, 16);
        let b12 = bump(&mut ar, 12);
        let b20 = bump(&mut ar, 20);
        let mut st1 = st.clone();
        assert!(apply_writes(&mut ar, &mut st1, &[Write { loc: Loc::Reg(13), val: b16 }]));
        let mut st2 = st.clone();
        assert!(!apply_writes(&mut ar, &mut st2, &[Write { loc: Loc::Reg(13), val: b12 }]));
        // From 16, a 4-byte step to 20 is refused too (the step, not the offset, is checked).
        let mut st3 = st1.clone();
        assert!(!apply_writes(&mut ar, &mut st3, &[Write { loc: Loc::Reg(13), val: b20 }]));
    }

    /// SLOT-ADDR-NOVAL: a stack address (`SpEntry + Imm`) is an address tree; an address
    /// through a value node is not.
    #[test]
    fn root_slot_address_is_a_stack_address_tree() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let k = ar.imm(16);
        let a = ar.add(sp, k, false);
        assert!(addr_tree(&ar, sp));
        assert!(addr_tree(&ar, a));
        let v = ar.intern(Node::Val(0));
        let b = ar.add(v, k, false);
        assert!(!addr_tree(&ar, v));
        assert!(!addr_tree(&ar, b));
        assert!(!addr_tree(&ar, NONE));
    }

    /// CUT-HEAP-BUMP: a heap register below `heap0` (negative offset) is never bumped, even
    /// upwards by whole words within the room: the new word would be `heap0 + k` with `k < 0`,
    /// which wraps mod 2^64 below `heap0`.
    #[test]
    fn heap_register_below_heap0_is_not_bumped() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        st.heap_reg = 13;
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 32, true));
        let h = reg_get(&mut ar, &mut st, 13);
        let off = |ar: &mut Arena, k: i64| {
            let kk = ar.imm(k as u64);
            ar.intern(Node::Add(h, kk))
        };
        let m16 = off(&mut ar, -16);
        let m8 = off(&mut ar, -8);
        let p8 = off(&mut ar, 8);
        let mut below = st.clone();
        reg_set(&mut below, 13, m16);
        let mut st1 = below.clone();
        assert!(!apply_writes(&mut ar, &mut st1, &[Write { loc: Loc::Reg(13), val: m8 }]));
        let mut st2 = below.clone();
        assert!(!apply_writes(&mut ar, &mut st2, &[Write { loc: Loc::Reg(13), val: p8 }]));
        // From `heap0` itself the same bump to `heap0 + 8` is accepted.
        let mut st3 = st.clone();
        assert!(apply_writes(&mut ar, &mut st3, &[Write { loc: Loc::Reg(13), val: p8 }]));
        // An offset of `i64::MIN` (a `Sub` of 2^63) does not overflow `k - kc`.
        let big = ar.imm(1u64 << 63);
        let min = ar.intern(Node::Sub(h, big));
        let mut far = st.clone();
        reg_set(&mut far, 13, min);
        let mut st4 = far.clone();
        assert!(!apply_writes(&mut ar, &mut st4, &[Write { loc: Loc::Reg(13), val: p8 }]));
    }

    /// TermFactsRooted (#1733): a term fact survives a collection only about a root-held `Val`;
    /// an immediate or `SpEntry` (GC-stable, kept in a saved register) loses its term fact, its
    /// tag fact stays.
    #[test]
    fn gc_keeps_term_facts_only_of_rooted_values() {
        let mut ar = Arena::new();
        let live = ar.val(1);
        let imm = ar.imm(0x3b);
        let sp = ar.intern(Node::SpEntry);
        let mut st = MState::new();
        reg_set(&mut st, 3, live);
        reg_set(&mut st, 4, imm);
        st.terms.push(live);
        st.terms.push(imm);
        st.terms.push(sp);
        st.tags.push((imm, crate::abi::TAG_PRIMARY_IMMED));
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(3)], &[Loc::Reg(4)], 0, true));
        assert_eq!(st.terms, alloc::vec![live]);
        assert_eq!(st.tags, alloc::vec![(imm, crate::abi::TAG_PRIMARY_IMMED)]);
    }

    /// STORE-REGION: a store goes to the stack, a ctx x register, or this epoch's allocation at or
    /// above the heap register's current node; the heap register only rises, within the room.
    #[test]
    fn stores_stay_outside_the_heap_view() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        st.stack_lo = 32;
        st.heap_reg = 13;
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 32, true));
        let h = reg_get(&mut ar, &mut st, 13);
        let v = ar.val(1);
        let k8 = ar.imm(8);
        let k16 = ar.imm(16);
        let at = |ar: &mut Arena, base: u32, k: u32| ar.intern(Node::Add(base, k));
        let store = |addr: u32| Write { loc: Loc::Mem { addr, width: 8 }, val: v };
        // Initialise at the register, then bump by 16: accepted.
        let w0 = at(&mut ar, h, k8);
        let bump = at(&mut ar, h, k16);
        let mut st1 = st.clone();
        assert!(apply_writes(&mut ar, &mut st1, &[store(h), store(w0)]));
        assert!(apply_writes(&mut ar, &mut st1, &[Write { loc: Loc::Reg(13), val: bump }]));
        // After the bump, `[heap0, heap0 + 16)` is in the view: a store at the old register plus
        // an offset below the new register is refused; at or above the new one it is accepted.
        let mut st2 = st1.clone();
        assert!(!apply_writes(&mut ar, &mut st2, &[store(w0)]));
        let mut st3 = st1.clone();
        assert!(!apply_writes(&mut ar, &mut st3, &[store(h)]));
        let k24 = ar.imm(24);
        let above = at(&mut ar, h, k24);
        let mut st4 = st1.clone();
        assert!(apply_writes(&mut ar, &mut st4, &[store(above)]));
        // The heap register does not go back, nor take another base.
        let mut st5 = st1.clone();
        assert!(!apply_writes(&mut ar, &mut st5, &[Write { loc: Loc::Reg(13), val: w0 }]));
        let other = ar.val(9);
        let mut st6 = st1.clone();
        assert!(!apply_writes(&mut ar, &mut st6, &[Write { loc: Loc::Reg(13), val: other }]));
        // A store into an object of an earlier epoch (a term's field, `RG_HEAP`) is refused, and
        // so is an unknown address (`RG_NONE`).
        let t = ar.val(7);
        st.terms.push(t);
        st.tags.push((t, crate::abi::TAG_PRIMARY_LIST));
        let k7 = ar.imm(7);
        let tail = at(&mut ar, t, k7);
        assert_eq!(region_of(&ar, &st, tail, 8), RG_HEAP);
        let mut st7 = st.clone();
        assert!(!apply_writes(&mut ar, &mut st7, &[store(tail)]));
        let unknown = ar.val(3);
        let mut st8 = st.clone();
        assert!(!apply_writes(&mut ar, &mut st8, &[store(unknown)]));
        // The stack is writable.
        let sp = ar.intern(Node::SpEntry);
        let km8 = ar.imm((-8i64) as u64);
        let slot = ar.intern(Node::Add(sp, km8));
        let mut st9 = st.clone();
        assert!(apply_writes(&mut ar, &mut st9, &[store(slot)]));
        // The register does not rise past the room the heap check gave (32), nor rise in an
        // epoch without one (`heap0 == NONE`, after a barrier).
        let k32 = ar.imm(32);
        let k40 = ar.imm(40);
        let to_room = at(&mut ar, h, k32);
        let past_room = at(&mut ar, h, k40);
        let mut st10 = st1.clone();
        assert!(apply_writes(&mut ar, &mut st10, &[Write { loc: Loc::Reg(13), val: to_room }]));
        let mut st11 = st1.clone();
        assert!(!apply_writes(&mut ar, &mut st11, &[Write { loc: Loc::Reg(13), val: past_room }]));
        let mut st12 = st1.clone();
        st12.heap0 = NONE;
        st12.room = 0;
        assert!(!apply_writes(&mut ar, &mut st12, &[Write { loc: Loc::Reg(13), val: to_room }]));
        // Compiled code stores only into the ctx x registers: a ctx x register is writable, the
        // runtime's heap limit (and heap top, stack limit) is not.
        let ctx = ar.intern(Node::Ctx);
        let kx = ar.imm(crate::abi::CTX_OFF_X_REGS as u64);
        let x0 = ar.intern(Node::Add(ctx, kx));
        let kl = ar.imm(crate::abi::CTX_OFF_HEAP_LIMIT as u64);
        let limit = ar.intern(Node::Add(ctx, kl));
        let kt = ar.imm(crate::abi::CTX_OFF_HEAP_TOP as u64);
        let top = ar.intern(Node::Add(ctx, kt));
        let ks = ar.imm(crate::abi::CTX_OFF_STACK_LIMIT as u64);
        let slim = ar.intern(Node::Add(ctx, ks));
        assert_eq!(region_of(&ar, &st, limit, 8), RG_CTX);
        let mut st13 = st.clone();
        assert!(apply_writes(&mut ar, &mut st13, &[store(x0)]));
        for a in [limit, top, slim] {
            let mut st14 = st.clone();
            assert!(!apply_writes(&mut ar, &mut st14, &[store(a)]));
        }
    }

    #[test]
    fn fresh_heap_room_is_apart_from_the_stack() {
        // After a `Gc` step with room 16: `[heap0, heap0 + 16)` is fresh young heap, apart from
        // the stack; one byte past it is not known to be.
        let mut ar = Arena::new();
        let mut st = MState::new();
        st.stack_lo = 32;
        st.heap_reg = 13;
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 16, true));
        let h = reg_get(&mut ar, &mut st, 13);
        assert_eq!(st.heap0, h);
        let sp = ar.intern(Node::SpEntry);
        let km8 = ar.imm((-8i64) as u64);
        let slot = ar.intern(Node::Add(sp, km8));
        let k8 = ar.imm(8);
        let inside = ar.intern(Node::Add(h, k8));
        let k16 = ar.imm(16);
        let past = ar.intern(Node::Add(h, k16));
        assert_eq!(region_of(&ar, &st, inside, 8), RG_ALLOC);
        assert!(disjoint_in(&ar, &st, inside, 8, slot, 8));
        // ALLOC is apart from a word of an old term object (SEP clause 4).
        let t = ar.val(7);
        st.terms.push(t);
        st.tags.push((t, crate::abi::TAG_PRIMARY_LIST));
        let k7 = ar.imm(7);
        let tail = ar.intern(Node::Add(t, k7));
        assert_eq!(region_of(&ar, &st, tail, 8), RG_HEAP);
        assert!(disjoint_in(&ar, &st, inside, 8, tail, 8));
        // Base `heap0` but `k + width > room`: not in the region, the read is an alias.
        assert_eq!(region_of(&ar, &st, past, 8), RG_NONE);
        assert!(!disjoint_in(&ar, &st, past, 8, slot, 8));
        let x = ar.val(1);
        st.mem.push((past, 8, x));
        assert_eq!(mem_read(&mut ar, &st, slot, 8), NONE);
        // No room: the heap top is not a region.
        let mut st2 = MState::new();
        st2.heap_reg = 13;
        assert!(apply_gc(&mut ar, &mut st2, &[], &[], 0, true));
        let h2 = reg_get(&mut ar, &mut st2, 13);
        assert_eq!(region_of(&ar, &st2, h2, 8), RG_NONE);
    }

    #[test]
    fn tag_facts_take_and_operands_in_either_order() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let m3 = ar.imm(3);
        let t = ar.val(2);
        let two = ar.imm(crate::abi::TAG_PRIMARY_BOXED);
        for and in [Node::And(t, m3), Node::And(m3, t)] {
            let a = ar.intern(and);
            let eq = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Eq), a, two));
            st.tags = Vec::new();
            branch_facts(&mut ar, &mut st, eq, true);
            assert_eq!(st.tags, alloc::vec![(t, crate::abi::TAG_PRIMARY_BOXED)]);
        }
    }

    /// A field of a term's object is a term: a comparison may take it, and a branch on its tag makes
    /// it a base, so its own fields are heap words. An object's header, a word of an older epoch,
    /// and a word some fact is already about are not.
    #[test]
    fn fields_of_terms_are_terms() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let (t, m3) = (ar.val(1), ar.imm(3));
        let (hdr_at, one_at) = (ar.imm((-2i64) as u64), ar.imm(6));
        st.terms.push(t);
        st.tags.push((t, crate::abi::TAG_PRIMARY_BOXED));
        st.sizes.push((t, 2));
        let (h, a) = (ar.intern(Node::Add(t, hdr_at)), ar.intern(Node::Add(t, one_at)));
        let (header, field, old) = (ar.intern(Node::Load(h, 0)), ar.intern(Node::Load(a, 0)), ar.intern(Node::Load(a, 1)));
        assert!(cmp_operands_ok(&ar, &st, &[t, field]));
        assert!(!cmp_operands_ok(&ar, &st, &[t, header]));
        assert!(!cmp_operands_ok(&ar, &st, &[t, old]));
        let two = ar.imm(crate::abi::TAG_PRIMARY_BOXED);
        let boxed = |ar: &mut Arena, x: u32| {
            let m = ar.intern(Node::And(x, m3));
            ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Eq), m, two))
        };
        for (x, named) in [(field, true), (header, false), (old, false)] {
            let mut s = st.clone();
            let c = boxed(&mut ar, x);
            branch_facts(&mut ar, &mut s, c, false);
            assert_eq!(s.terms, alloc::vec![t]);
            branch_facts(&mut ar, &mut s, c, true);
            assert_eq!(s.terms, if named { alloc::vec![t, x] } else { alloc::vec![t] });
            // The object `x` points at: its header word is on the heap once `x` is a base.
            let at = ar.intern(Node::Add(x, hdr_at));
            assert_eq!(region_of(&ar, &s, at, 8) == RG_HEAP, named);
        }
        // The head and the tail of a cons cell.
        let (l, head_at, tail_at) = (ar.val(2), ar.imm((-1i64) as u64), ar.imm(7));
        let (h, a) = (ar.intern(Node::Add(l, head_at)), ar.intern(Node::Add(l, tail_at)));
        let (head, tail) = (ar.intern(Node::Load(h, 0)), ar.intern(Node::Load(a, 0)));
        let mut s = st.clone();
        s.terms.push(l);
        assert!(!cmp_operands_ok(&ar, &s, &[t, head]) && !cmp_operands_ok(&ar, &s, &[t, tail]));
        s.tags.push((l, crate::abi::TAG_PRIMARY_LIST));
        assert!(cmp_operands_ok(&ar, &s, &[head, tail]));
        let c = boxed(&mut ar, tail);
        branch_facts(&mut ar, &mut s, c, true);
        assert_eq!(s.terms, alloc::vec![t, l, tail]);
        let mut s = st.clone();
        s.sizes.push((field, 3));
        let c = boxed(&mut ar, field);
        branch_facts(&mut ar, &mut s, c, true);
        assert_eq!(s.terms, alloc::vec![t]);
    }

    #[test]
    fn regions_separate_stack_ctx_and_term_objects() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let km16 = ar.imm((-16i64) as u64);
        let s_16 = ar.intern(Node::Add(sp, km16));
        let x = ar.val(1);
        let t = ar.val(2);
        let k6 = ar.imm(6);
        let field0 = ar.intern(Node::Add(t, k6));
        let k8 = ar.imm(8);
        let off8 = ar.intern(Node::Add(t, k8));
        let mut st = MState::new();
        st.stack_lo = 64;
        st.stack_hi = 16;
        // `t` is a term this path showed boxed, with a 2-word object.
        st.terms.push(t);
        st.tags.push((t, crate::abi::TAG_PRIMARY_BOXED));
        st.sizes.push((t, 2));
        // A stack write does not alias a field of a term's object (`t - 2 + 8`): entry memory.
        st.mem.push((s_16, 8, x));
        let l = mem_read(&mut ar, &st, field0, 8);
        assert_eq!(ar.get(l), Node::Load(field0, 0));
        // Not an object word (`t + 8`), or no stack region declared: may alias.
        assert_eq!(mem_read(&mut ar, &st, off8, 8), NONE);
        let mut st0 = st.clone();
        st0.stack_lo = 0;
        st0.stack_hi = 0;
        assert_eq!(mem_read(&mut ar, &st0, field0, 8), NONE);
        // Outside the declared stack bounds: may alias.
        let km128 = ar.imm((-128i64) as u64);
        let s_128 = ar.intern(Node::Add(sp, km128));
        let mut st2 = st.clone();
        st2.mem = Vec::new();
        st2.mem.push((s_128, 8, x));
        assert_eq!(mem_read(&mut ar, &st2, field0, 8), NONE);
        // A process-context word: a `CtxReal` field is apart from a term's object; `pid` is not
        // one of them.
        let ctx = ar.intern(Node::Ctx);
        let kx = ar.imm(crate::abi::CTX_OFF_X_REGS as u64);
        let x0 = ar.intern(Node::Add(ctx, kx));
        let kp = ar.imm(crate::abi::CTX_OFF_PID as u64);
        let pid = ar.intern(Node::Add(ctx, kp));
        let mut st3 = st.clone();
        st3.mem = alloc::vec![(x0, 8, x)];
        let l3 = mem_read(&mut ar, &st3, field0, 8);
        assert_eq!(ar.get(l3), Node::Load(field0, 0));
        let mut st4 = st.clone();
        st4.mem = alloc::vec![(pid, 8, x)];
        assert_eq!(mem_read(&mut ar, &st4, field0, 8), NONE);
        // Past the established object size, or a term whose tag the path did not show: may
        // alias.
        let k14 = ar.imm(14);
        let field1 = ar.intern(Node::Add(t, k14));
        assert_eq!(mem_read(&mut ar, &st, field1, 8), NONE);
        let mut st5 = st.clone();
        st5.tags = Vec::new();
        assert_eq!(mem_read(&mut ar, &st5, field0, 8), NONE);
        // A fresh node: a term only as a barrier result, a cons cell only with its list tag.
        let r = ar.fresh();
        let km1 = ar.imm(u64::MAX);
        let head = ar.intern(Node::Add(r, km1));
        st.tags.push((r, crate::abi::TAG_PRIMARY_LIST));
        assert_eq!(mem_read(&mut ar, &st, head, 8), NONE);
        st.terms.push(r);
        let l2 = mem_read(&mut ar, &st, head, 8);
        assert_eq!(ar.get(l2), Node::Load(head, 0));
        // Branch facts: `t & 3 == 2` from a not-taken `jne`, a 3-word header from a taken `je`.
        let mut st6 = MState::new();
        let k3 = ar.imm(3);
        let tg = ar.alu(crate::mach::AluOp::And, t, k3);
        let two = ar.imm(2);
        let ne = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Ne), tg, two));
        branch_facts(&mut ar, &mut st6, ne, false);
        assert_eq!(st6.tags, alloc::vec![(t, crate::abi::TAG_PRIMARY_BOXED)]);
        let km2 = ar.imm((-2i64) as u64);
        let ha = ar.intern(Node::Add(t, km2));
        let hl = ar.intern(Node::Load(ha, 0));
        let hdr = ar.imm(crate::abi::make_header(crate::abi::HDR_TUPLE, 2));
        let eq = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Eq), hl, hdr));
        branch_facts(&mut ar, &mut st6, eq, true);
        assert_eq!(st6.sizes, alloc::vec![(t, 3)]);
        // No size without the base's boxed tag, for another epoch's header, or for a header that is
        // not a tuple's.
        let mut st7 = MState::new();
        branch_facts(&mut ar, &mut st7, eq, true);
        assert!(st7.sizes.is_empty());
        let mut st8 = MState::new();
        st8.tags.push((t, crate::abi::TAG_PRIMARY_BOXED));
        st8.epoch = 1;
        branch_facts(&mut ar, &mut st8, eq, true);
        assert!(st8.sizes.is_empty());
        let fl = ar.imm(crate::abi::make_header(crate::abi::HDR_FLOAT, 1));
        let eqf = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Eq), hl, fl));
        st8.epoch = 0;
        branch_facts(&mut ar, &mut st8, eqf, true);
        assert!(st8.sizes.is_empty());
        branch_facts(&mut ar, &mut st8, eq, true);
        assert_eq!(st8.sizes, alloc::vec![(t, 3)]);
        // Nor for a raw stack trace: its tag is one, its tuple is not its value.
        let mut st9 = MState::new();
        st9.raw = alloc::vec![false; 16];
        let Node::Val(u) = ar.get(t) else { panic!("{:?}", ar.get(t)) };
        st9.raw[u as usize] = true;
        branch_facts(&mut ar, &mut st9, ne, false);
        branch_facts(&mut ar, &mut st9, eq, true);
        assert_eq!((st9.tags, st9.sizes), (alloc::vec![(t, crate::abi::TAG_PRIMARY_BOXED)], Vec::new()));
    }

    /// A collection keeps the tag / term / size facts of root values and GC-stable words only: a fact
    /// about a value no register or carried word holds any more is dropped (`apply_gc`).
    #[test]
    fn gc_drops_facts_of_dead_nodes() {
        let mut ar = Arena::new();
        let live = ar.val(1);
        let dead = ar.val(2);
        let mut st = MState::new();
        reg_set(&mut st, 3, live);
        st.tags.push((live, crate::abi::TAG_PRIMARY_BOXED));
        st.tags.push((dead, crate::abi::TAG_PRIMARY_LIST));
        st.terms.push(live);
        st.terms.push(dead);
        st.sizes.push((live, 3));
        st.sizes.push((dead, 2));
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(3)], &[], 0, true));
        assert_eq!(st.tags, alloc::vec![(live, crate::abi::TAG_PRIMARY_BOXED)]);
        assert_eq!(st.terms, alloc::vec![live]);
        assert_eq!(st.sizes, alloc::vec![(live, 3)]);
    }

    /// The same at a collecting barrier (`gc_boundary`): the root value keeps its tag, a value
    /// only a clobbered register held loses it.
    #[test]
    fn barrier_gc_drops_facts_of_dead_nodes() {
        let mut ar = Arena::new();
        let live = ar.val(1);
        let dead = ar.val(2);
        let mut st = MState::new();
        st.terms.push(live);
        st.terms.push(dead);
        reg_set(&mut st, 3, live);
        reg_set(&mut st, 4, dead);
        st.tags.push((live, crate::abi::TAG_PRIMARY_BOXED));
        st.tags.push((dead, crate::abi::TAG_PRIMARY_BOXED));
        st.sizes.push((live, 3));
        st.sizes.push((dead, 3));
        let carry = gc_boundary(&mut ar, &mut st, &[Loc::Reg(3)], &[], true).expect("gc_boundary");
        assert!(carry.is_empty());
        assert_eq!(st.tags, alloc::vec![(live, crate::abi::TAG_PRIMARY_BOXED)]);
        assert_eq!(st.sizes, alloc::vec![(live, 3)]);
    }

    /// A collecting barrier carries a frame-slot root that holds a value node into its new epoch
    /// (BARRIER-ROOT-CARRY); a slot that is not a root, or a root holding a current-epoch load,
    /// is dropped with the epoch.
    #[test]
    fn barrier_carries_frame_slot_roots() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let k8 = ar.imm((-8i64) as u64);
        let k16 = ar.imm((-16i64) as u64);
        let k24 = ar.imm((-24i64) as u64);
        let root = ar.add(sp, k8, false);
        let other = ar.add(sp, k16, false);
        let loaded = ar.add(sp, k24, false);
        let v = ar.val(5);
        let w = ar.val(6);
        let r0 = ar.intern(in_reg(0));
        let s = Segment {
            steps: alloc::vec![
                step(
                    StepKind::Barrier {
                        op: 7,
                        imm: alloc::vec![1],
                        args: alloc::vec![r0],
                        roots: alloc::vec![
                            Loc::Mem { addr: root, width: 8 },
                            Loc::Mem { addr: loaded, width: 8 },
                        ],
                    },
                    alloc::vec![Write { loc: Loc::Reg(0), val: 0 }],
                    1,
                ),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let mut st = MState::new();
        st.terms.push(v);
        bind_csrs(&mut ar, &mut st);
        reg_set(&mut st, 0, v);
        st.mem.push((root, 8, v));
        st.mem.push((other, 8, w));
        // `loaded` holds nothing written this epoch: its node is the epoch's `Load`.
        let mut cur = Cursor { step: 0, choice: 0 };
        let _ = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &[res], &mut cur));
        assert_eq!(st.epoch, 1);
        assert_eq!(st.mem.len(), 2);
        assert_eq!(st.mem[0], (root, 8, v));
        assert_eq!(st.mem[1].0, loaded);
        assert_eq!(st.mem[1].1, 8);
        assert_ne!(st.mem[1].2, NONE);
        assert!(st.moved.iter().any(|&(ep, _, new)| ep == 1 && new == st.mem[1].2));
        assert_eq!(mem_read(&mut ar, &st, root, 8), v);
        let fresh_other = ar.intern(Node::Load(other, 1));
        assert_eq!(mem_read(&mut ar, &st, other, 8), fresh_other);
        // A root whose address cannot be resolved is refused.
        let bad = Segment {
            steps: alloc::vec![
                step(
                    StepKind::Barrier {
                        op: 7,
                        imm: alloc::vec![1],
                        args: alloc::vec![r0],
                        roots: alloc::vec![Loc::Mem { addr: NONE, width: 8 }],
                    },
                    alloc::vec![Write { loc: Loc::Reg(0), val: 0 }],
                    1,
                ),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let mut st2 = MState::new();
        bind_csrs(&mut ar, &mut st2);
        reg_set(&mut st2, 0, v);
        let mut cur2 = Cursor { step: 0, choice: 0 };
        let _ = next_event(&mut ar, &bad, &mut st2, &[], &mut cur2);
        assert!(!finish_barrier(&mut ar, &bad, &mut st2, 0, &[res], &[res], &mut cur2));
    }

    /// SEP clause 5, `nif_modules`: the anchor word `Ctx + NIF_MODULES_PTR` has no region
    /// (`RG_NONE`), so it is not proved apart from a stack slot, and reads as ordinary memory;
    /// an access with a bitmap base has no region and its read does not resolve (`NONE`)
    /// whatever the offset or width; compiled code may write neither.
    #[test]
    fn nif_bitmap_regions_are_apart_and_read_only() {
        let mut ar = Arena::new();
        let ctx = ar.intern(Node::Ctx);
        let kp = ar.imm(crate::abi_names::nif::NIF_MODULES_PTR as u64);
        let pa = ar.add(ctx, kp, false);
        let ptr = ar.intern(Node::Load(pa, 3));
        let k8 = ar.imm(8);
        let word = ar.add(ptr, k8, false);
        let sp = ar.intern(Node::SpEntry);
        let km = ar.imm((-88i64) as u64);
        let slot = ar.add(sp, km, false);
        let mut st = MState::new();
        st.stack_lo = 256;
        st.stack_hi = 256;
        assert_eq!(region_of(&ar, &st, pa, 8), RG_NONE);
        assert_eq!(region_of(&ar, &st, word, 8), RG_NONE);
        assert!(!disjoint_in(&ar, &st, pa, 8, slot, 8));
        let far = ar.imm(1 << 40);
        let beyond = ar.add(ptr, far, false);
        let v = ar.val(1);
        assert!(!apply_writes(&mut ar, &mut st, &[Write { loc: Loc::Mem { addr: pa, width: 8 }, val: v }]));
        assert!(!apply_writes(&mut ar, &mut st, &[Write { loc: Loc::Mem { addr: word, width: 8 }, val: v }]));
        // SEP-STATIC-FRESH: a read of a bitmap word does not resolve; the anchor word is
        // ordinary memory.
        assert_eq!(mem_read(&mut ar, &st, word, 8), NONE);
        // Any offset or width with a bitmap base: still unresolved, still not writable.
        assert_eq!(mem_read(&mut ar, &st, beyond, 4), NONE);
        assert!(!apply_writes(&mut ar, &mut st, &[Write { loc: Loc::Mem { addr: beyond, width: 8 }, val: v }]));
        assert_eq!(mem_read(&mut ar, &st, pa, 8), mem_read(&mut ar, &st, pa, 8));
    }

    /// BITMAP-RT-LEAK: a read through an address built on a `Fresh` that is not a term, on a
    /// frame word reread in a later epoch, on a context word that is not a term, or on the entry word
    /// of a callee-saved register, does not resolve; a term's field still does.
    #[test]
    fn runtime_left_words_are_not_memory() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let f = ar.fresh();
        let k8 = ar.imm(8);
        let via_fresh = ar.add(f, k8, false);
        assert_eq!(mem_read(&mut ar, &st, via_fresh, 8), NONE);
        let idx = ar.val(2);
        let via_fresh_idx = ar.intern(Node::Add(f, idx));
        assert_eq!(mem_read(&mut ar, &st, via_fresh_idx, 8), NONE);
        let sp = ar.intern(Node::SpEntry);
        let km = ar.imm((-16i64) as u64);
        let slot = ar.add(sp, km, false);
        let reread = ar.intern(Node::Load(slot, 1));
        let via_slot = ar.add(reread, k8, false);
        assert_eq!(mem_read(&mut ar, &st, via_slot, 8), NONE);
        // A context word that is not a term (a pointer field the runtime wrote) is no base; one
        // that is a term (an x register in the context) is.
        let ctx = ar.intern(Node::Ctx);
        let kc = ar.imm(64);
        let cw = ar.add(ctx, kc, false);
        let ctx_word = ar.intern(Node::Load(cw, 0));
        let via_ctx = ar.add(ctx_word, k8, false);
        assert!(runtime_left_addr(&ar, &st, via_ctx));
        assert_eq!(mem_read(&mut ar, &st, via_ctx, 8), NONE);
        st.terms.push(ctx_word);
        assert!(!runtime_left_addr(&ar, &st, via_ctx));
        // What a callee-saved register held at the entry is whoever entered's.
        let csr = ar.intern(Node::Csr(3));
        let via_csr = ar.add(csr, k8, false);
        let via_csr_idx = ar.intern(Node::Add(csr, idx));
        for at in [csr, via_csr, via_csr_idx] {
            assert!(runtime_left_addr(&ar, &st, at));
            assert_eq!(mem_read(&mut ar, &st, at, 8), NONE);
        }
        // A term result of a barrier is read as a term.
        st.terms.push(f);
        assert_ne!(mem_read(&mut ar, &st, via_fresh, 8), NONE);
    }

    /// CSR-LEAF-SAVED: an entry-word leaf `Csr(r)` survives a collection only in `Reg r` when the
    /// boundary preserves `Reg r` (a CSR, or a kept register); in a caller-saved register the
    /// runtime call clobbers it, so it becomes fresh.
    #[test]
    fn csr_leaf_survives_a_collection_only_in_a_saved_register() {
        let mut ar = Arena::new();
        let csr = crate::mach::X86_CSR[0] as u32;
        assert!(!crate::mach::X86_CSR.contains(&0));
        let c0 = ar.intern(Node::Csr(0));
        let cc = ar.intern(Node::Csr(csr as u8));
        let mut st = MState::new();
        reg_set(&mut st, 0, c0);
        reg_set(&mut st, csr, cc);
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 0, true));
        assert_ne!(reg_get(&mut ar, &mut st, 0), c0);
        assert_eq!(reg_get(&mut ar, &mut st, csr), cc);
    }

    /// BITMAP-PROVENANCE: a value holding a bitmap base is used only inside a load address. An
    /// address derived from it by any arithmetic reads `NONE`; storing it (to the frame), holding
    /// it in a register at a collection, or passing it to a barrier or out of the segment is
    /// refused. Holding it in a register inside the epoch is not.
    #[test]
    fn bitmap_pointer_stays_inside_load_addresses() {
        let mut ar = Arena::new();
        let ctx = ar.intern(Node::Ctx);
        let kp = ar.imm(crate::abi_names::nif::NIF_MODULES_PTR as u64);
        let pa = ar.add(ctx, kp, false);
        let ptr = ar.intern(Node::Load(pa, 0));
        let idx = ar.fresh();
        let scaled = ar.intern(Node::Shift(0, idx, 3));
        let word = ar.intern(Node::Add(ptr, scaled));
        let k8 = ar.imm(8);
        let masked = ar.intern(Node::And(ptr, k8));
        let sp = ar.intern(Node::SpEntry);
        let km = ar.imm((-16i64) as u64);
        let slot = ar.add(sp, km, false);
        let mut st = MState::new();
        st.stack_lo = 256;
        st.stack_hi = 256;
        assert!(holds_bitmap_base(&ar, word) && holds_bitmap_base(&ar, masked));
        assert!(!holds_bitmap_base(&ar, pa) && !holds_bitmap_base(&ar, slot));
        // A non-constant offset from the base: still the bitmap.
        assert_eq!(mem_read(&mut ar, &st, word, 8), NONE);
        // The frame takes an ordinary word but not the pointer, nor a word derived from it.
        let v = ar.val(1);
        assert!(apply_writes(&mut ar, &mut st, &[Write { loc: Loc::Mem { addr: slot, width: 8 }, val: v }]));
        assert!(!apply_writes(&mut ar, &mut st, &[Write { loc: Loc::Mem { addr: slot, width: 8 }, val: ptr }]));
        assert!(!apply_writes(&mut ar, &mut st, &[Write { loc: Loc::Mem { addr: slot, width: 8 }, val: masked }]));
        // A register may hold it inside the epoch, not across a collection.
        reg_set(&mut st, 3, ptr);
        let mut st2 = st.clone();
        assert!(!apply_gc(&mut ar, &mut st2, &[], &[Loc::Reg(3)], 0, true));
        reg_set(&mut st, 3, v);
        assert!(apply_gc(&mut ar, &mut st, &[], &[Loc::Reg(3)], 0, true));
        // Not out of the segment: neither as an end value nor in any register at the end (an
        // `Edge` names only the target contract's locations).
        let clean = MState::new();
        assert!(end_holds_bitmap_base(&ar, &clean, &SegEnd::Return { vals: alloc::vec![masked] }));
        assert!(!end_holds_bitmap_base(&ar, &clean, &SegEnd::Return { vals: alloc::vec![v] }));
        let mut held = MState::new();
        reg_set(&mut held, 7, word);
        assert!(end_holds_bitmap_base(&ar, &held, &SegEnd::Edge { block: 0, args: alloc::vec![v] }));
    }

    /// SEP clause 3 across a collection: a term survives only as a `Val` a root keeps. A barrier's
    /// `Fresh` result in a saved (non-root) register is GC-stable and keeps its node, but not its
    /// term status or size: after the Gc step its old word is no `RG_HEAP` base. A `Val` term in
    /// a root register stays a term.
    #[test]
    fn gc_step_keeps_terms_only_for_root_vals() {
        let mut ar = Arena::new();
        let f = ar.fresh();
        let v = ar.val(1);
        let mut st = MState::new();
        reg_set(&mut st, 3, f);
        reg_set(&mut st, 4, v);
        for t in [f, v] {
            st.terms.push(t);
            st.tags.push((t, crate::abi::TAG_PRIMARY_LIST));
            st.sizes.push((t, 3));
        }
        let k7 = ar.imm(7);
        let f_tail = ar.intern(Node::Add(f, k7));
        let v_tail = ar.intern(Node::Add(v, k7));
        assert_eq!(region_of(&ar, &st, f_tail, 8), RG_HEAP);
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(4)], &[Loc::Reg(3)], 0, true));
        // The saved register keeps its GC-stable `Fresh` node, which is no longer a term.
        assert_eq!(reg_get(&mut ar, &mut st, 3), f);
        assert!(!st.terms.contains(&f));
        assert!(!st.sizes.iter().any(|(x, _)| *x == f));
        assert_eq!(region_of(&ar, &st, f_tail, 8), RG_NONE);
        // The root's `Val` stays a term, with its object's facts.
        assert!(st.terms.contains(&v));
        assert_eq!(region_of(&ar, &st, v_tail, 8), RG_HEAP);
    }

    /// A kept location's node must not depend on the heap the GC moves: an interior pointer
    /// into a value or a current-epoch load is refused, frame / context arithmetic and an
    /// earlier-epoch load are not.
    #[test]
    fn gc_stable_refuses_heap_dependent_words() {
        let mut ar = Arena::new();
        let v = ar.val(5);
        let k8 = ar.imm(8);
        let interior = ar.intern(Node::Add(v, k8));
        let sp = ar.intern(Node::SpEntry);
        let slot = ar.intern(Node::Add(sp, k8));
        let old = ar.intern(Node::Load(slot, 0));
        let cur = ar.intern(Node::Load(slot, 1));
        let opq = ar.intern(Node::Opaque(1, sp, NONE));
        assert!(!gc_stable(&ar, v, 1, &[]));
        assert!(!gc_stable(&ar, interior, 1, &[]));
        assert!(gc_stable(&ar, slot, 1, &[]));
        assert!(gc_stable(&ar, old, 1, &[]));
        assert!(!gc_stable(&ar, cur, 1, &[]));
        assert!(!gc_stable(&ar, opq, 1, &[]));
        // An earlier-epoch load through an address that depends on a value is not stable.
        let field = ar.intern(Node::Load(interior, 0));
        assert!(!gc_stable(&ar, field, 1, &[]));
        let km2 = ar.imm((-2i64) as u64);
        let hdr_addr = ar.intern(Node::Add(v, km2));
        let hdr = ar.intern(Node::Load(hdr_addr, 0));
        assert!(!gc_stable(&ar, hdr, 1, &[]));
        let frame_word = ar.intern(Node::Load(slot, 0));
        assert!(gc_stable(&ar, frame_word, 1, &[]));
        // GC-STABLE-UNBOXED: an unboxed-lane value and words built from it are stable; a
        // term-lane value, an index past `unboxed` and a term constant are not.
        let unboxed = [false, false, false, false, false, true];
        assert!(gc_stable(&ar, v, 1, &unboxed));
        assert!(gc_stable(&ar, interior, 1, &unboxed));
        let t = ar.val(4);
        assert!(!gc_stable(&ar, t, 1, &unboxed));
        let past = ar.val(6);
        assert!(!gc_stable(&ar, past, 1, &unboxed));
        let mix = ar.intern(Node::Add(v, t));
        assert!(!gc_stable(&ar, mix, 1, &unboxed));
        let i64c = ar.intern(Node::I64C(7));
        let boolc = ar.intern(Node::BoolC(true));
        let f64c = ar.intern(Node::F64C(0));
        assert!(gc_stable(&ar, i64c, 1, &[]) && gc_stable(&ar, boolc, 1, &[]) && gc_stable(&ar, f64c, 1, &[]));
        let intc = ar.intern(Node::Int(7));
        assert!(!gc_stable(&ar, intc, 1, &[]));
        // A kept register holding an interior pointer is not kept: it becomes fresh.
        let mut st = MState::new();
        reg_set(&mut st, 3, interior);
        assert!(apply_gc(&mut ar, &mut st, &[], &[Loc::Reg(3)], 0, true));
        assert_ne!(reg_get(&mut ar, &mut st, 3), interior);
        let mut st2 = MState::new();
        reg_set(&mut st2, 3, slot);
        assert!(apply_gc(&mut ar, &mut st2, &[], &[Loc::Reg(3)], 0, true));
        // A carried memory slot whose address depends on a value is refused.
        let mut st3 = MState::new();
        assert!(!apply_gc(&mut ar, &mut st3, &[Loc::Mem { addr: interior, width: 8 }], &[], 0, true));
    }

    /// The collector rewrites a root's word as a term: a root register or slot holding a
    /// GC-stable word that is not a value node or an immediate (`Load(p, e_old)`, a pointer read
    /// in an earlier epoch) is not kept across a collecting barrier, while the same word in a
    /// saved register that is not a root is; an immediate root is kept.
    #[test]
    fn barrier_roots_keep_values_and_immediates_only() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let k8 = ar.imm(8);
        let k16 = ar.imm(16);
        let p = ar.intern(Node::Add(sp, k8));
        let old = ar.intern(Node::Load(p, 0));
        let slot = ar.intern(Node::Add(sp, k16));
        let small = ar.imm(0x2f);
        let s = Segment {
            steps: alloc::vec![
                step(
                    StepKind::Barrier {
                        op: 1,
                        imm: alloc::vec![0],
                        args: Vec::new(),
                        roots: alloc::vec![Loc::Reg(13), Loc::Reg(14), Loc::Mem { addr: slot, width: 8 }],
                    },
                    alloc::vec![Write { loc: Loc::Reg(0), val: 0 }],
                    1,
                ),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![],
        };
        let mut st = MState::new();
        st.epoch = 1;
        bind_csrs(&mut ar, &mut st);
        reg_set(&mut st, 13, old);
        reg_set(&mut st, 14, small);
        reg_set(&mut st, 15, old);
        st.mem.push((slot, 8, old));
        // A slot both a root and saved follows the root rule: its stable word is not carried
        // as-is, and B3 gives the 8-byte root slot a fresh name recorded in `st.moved`.
        let mut st0 = st.clone();
        let both = Loc::Mem { addr: slot, width: 8 };
        let carried0 = gc_boundary(&mut ar, &mut st0, core::slice::from_ref(&both), core::slice::from_ref(&both), true).unwrap();
        assert_eq!(carried0.len(), 1);
        assert_eq!(carried0[0].0, slot);
        assert_eq!(carried0[0].1, 8);
        assert_ne!(carried0[0].2, old);
        assert!(st0.moved.iter().any(|&(ep, o, n)| ep == 2 && o == old && n == carried0[0].2));
        let mut st1 = st.clone();
        assert_eq!(gc_boundary(&mut ar, &mut st1, &[], core::slice::from_ref(&both), true), Some(Vec::new()));
        let mut cur = Cursor { step: 0, choice: 0 };
        let res = ar.fresh();
        assert!(gc_stable(&ar, old, 1, &[]));
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &[res], &mut cur));
        assert_ne!(reg_get(&mut ar, &mut st, 13), old);
        assert_eq!(reg_get(&mut ar, &mut st, 14), small);
        assert_eq!(reg_get(&mut ar, &mut st, 15), old);
        assert_eq!(st.mem.len(), 1);
        assert_eq!(st.mem[0].0, slot);
        assert_ne!(st.mem[0].2, old);
    }

    /// A root keeps only a `Term`-lane value node: a raw-lane value (`I64C`, an `I64` `Val` not
    /// in `st.terms`, an `Op` with a raw result) is not relocated with a value and becomes fresh.
    /// GC-stable is not enough for a root (R3, GC-ROOT-LANE): `root_word_kept` does not use
    /// `gc_stable`.
    #[test]
    fn roots_keep_term_lane_values_only() {
        let mut ar = Arena::new();
        let t = ar.val(1);
        let raw = ar.val(2);
        let k = ar.intern(Node::I64C(5));
        let boxed = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_BOX_I64, raw, NONE));
        let sum = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_ADD_I64, raw, raw));
        let mut st = MState::new();
        st.terms.push(t);
        // GC-STABLE-UNBOXED: `raw` is an `I64`-lane value, so it and `k` are GC-stable words; a
        // root still does not keep them (the collector would rewrite a pointer-like raw word).
        st.unboxed = alloc::vec![false, false, true];
        assert!(gc_stable(&ar, raw, st.epoch, &st.unboxed));
        assert!(gc_stable(&ar, k, st.epoch, &st.unboxed));
        reg_set(&mut st, 0, t);
        reg_set(&mut st, 1, raw);
        reg_set(&mut st, 2, k);
        reg_set(&mut st, 3, boxed);
        reg_set(&mut st, 4, sum);
        let roots = [Loc::Reg(0), Loc::Reg(1), Loc::Reg(2), Loc::Reg(3), Loc::Reg(4)];
        assert!(gc_boundary(&mut ar, &mut st, &roots, &[], true).is_some());
        assert_eq!(reg_get(&mut ar, &mut st, 0), t);
        assert_ne!(reg_get(&mut ar, &mut st, 1), raw);
        assert_ne!(reg_get(&mut ar, &mut st, 2), k);
        assert_eq!(reg_get(&mut ar, &mut st, 3), boxed);
        assert_ne!(reg_get(&mut ar, &mut st, 4), sum);
    }

    /// C2: a stack write must stay below the entry stack pointer; the return address and above
    /// are the caller's.
    #[test]
    fn stack_writes_stay_in_the_frame() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let km8 = ar.imm((-8i64) as u64);
        let k8 = ar.imm(8);
        let km4 = ar.imm((-4i64) as u64);
        let own = ar.intern(Node::Add(sp, km8));
        let caller = ar.intern(Node::Add(sp, k8));
        let straddle = ar.intern(Node::Add(sp, km4));
        let v = ar.val(1);
        // The stack region spans both sides of the entry SP here (STORE-REGION accepts each
        // write), so the refusals below are C2's.
        let mut st = MState::new();
        st.stack_lo = 32;
        st.stack_hi = 16;
        assert!(apply_writes(&mut ar, &mut st, &[Write { loc: Loc::Mem { addr: own, width: 8 }, val: v }]));
        let mut st2 = MState::new();
        st2.stack_lo = 32;
        st2.stack_hi = 16;
        assert!(!apply_writes(&mut ar, &mut st2, &[Write { loc: Loc::Mem { addr: sp, width: 8 }, val: v }]));
        let mut st3 = MState::new();
        st3.stack_lo = 32;
        st3.stack_hi = 16;
        assert!(!apply_writes(&mut ar, &mut st3, &[Write { loc: Loc::Mem { addr: caller, width: 8 }, val: v }]));
        let mut st4 = MState::new();
        st4.stack_lo = 32;
        st4.stack_hi = 16;
        assert!(!apply_writes(&mut ar, &mut st4, &[Write { loc: Loc::Mem { addr: straddle, width: 8 }, val: v }]));
    }

    /// An entry-word leaf `Csr(r)` survives a collection where it moves with `Reg r`: at a root
    /// when `Reg r` is a root, in a saved register when neither is; a `Gc` step saves the CSRs.
    #[test]
    fn csr_leaves_follow_their_register() {
        let mut ar = Arena::new();
        let c3 = ar.intern(Node::Csr(3));
        let c5 = ar.intern(Node::Csr(5));
        let mut st = MState::new();
        reg_set(&mut st, 3, c3); // CSR 3, a root, holds its own entry word
        reg_set(&mut st, 5, c5); // CSR 5, not a root (saved by the Gc step's C call)
        reg_set(&mut st, 0, c3); // caller-saved copy of a root CSR's word: stale after the GC
        reg_set(&mut st, 12, c3); // a saved (non-root) copy of a root CSR's word: stale too
        assert!(!gc_stable(&ar, c3, 0, &[]));
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(3)], &[], 0, true));
        assert_eq!(reg_get(&mut ar, &mut st, 3), c3);
        assert_eq!(reg_get(&mut ar, &mut st, 5), c5);
        assert_ne!(reg_get(&mut ar, &mut st, 0), c3);
        assert_ne!(reg_get(&mut ar, &mut st, 12), c3);
    }

    /// P1 ruling 2, home by the collection's kind (P1 12-16 07:12; aims to match `MachEv.frameLoc`): inside
    /// the frame the save slot is r's home, carried with `Csr(r)` across a collection even when
    /// not a root, while `Reg r`'s copy becomes fresh.
    #[test]
    fn csr_home_is_the_save_slot_inside_the_frame() {
        let mut ar = Arena::new();
        let c3 = ar.intern(Node::Csr(3));
        let mut st = MState::new();
        st.csr_homes = csr_home_nodes(&mut ar, &[(3, -8)]);
        let slot = st.csr_homes[0].1;
        reg_set(&mut st, 3, c3);
        st.mem.push((slot, 8, c3));
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 0, true));
        assert_ne!(reg_get(&mut ar, &mut st, 3), c3);
        assert_eq!(mem_read(&mut ar, &st, slot, 8), c3);
    }

    #[test]
    fn stack_growth_keeps_ctx_x_slots_only() {
        let mut ar = Arena::new();
        let ctx = ar.intern(Node::Ctx);
        let x6_off = ar.imm(crate::abi::CTX_OFF_X_REGS as u64 + 6 * 8);
        let x6_slot = ar.intern(Node::Add(ctx, x6_off));
        let other_off = ar.imm(crate::abi::CTX_OFF_X_REGS as u64 - 8);
        let other_slot = ar.intern(Node::Add(ctx, other_off));
        let v = ar.intern(Node::Val(0));
        let w = ar.intern(Node::Val(1));
        let mut st = MState::new();
        st.terms.push(v);
        st.mem.push((x6_slot, 8, v));
        st.mem.push((other_slot, 8, w));
        // Non-collecting stack growth (`entered = false`) keeps `Term`-lane `ctx` x-register slots.
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 0, false));
        assert_eq!(mem_read(&mut ar, &st, x6_slot, 8), v);
        assert_ne!(mem_read(&mut ar, &st, other_slot, 8), w);
        // A value node not proven to be in the `Term` lane is not carried across stack growth.
        let mut st_untyped = MState::new();
        st_untyped.mem.push((x6_slot, 8, v));
        assert!(apply_gc(&mut ar, &mut st_untyped, &[], &[], 0, false));
        assert_ne!(mem_read(&mut ar, &st_untyped, x6_slot, 8), v);
        // A collecting boundary (`entered = true`) does not carry non-root `ctx` x slots.
        let mut st2 = MState::new();
        st2.terms.push(v);
        st2.mem.push((x6_slot, 8, v));
        assert!(apply_gc(&mut ar, &mut st2, &[], &[], 0, true));
        assert_ne!(mem_read(&mut ar, &st2, x6_slot, 8), v);
    }

    #[test]
    fn uncarried_root_stack_slot_gets_fresh_name_and_is_recorded() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let off = ar.imm(8);
        let slot = ar.intern(Node::Add(sp, off));
        let other_off = ar.imm(16);
        let other_slot = ar.intern(Node::Add(sp, other_off));
        let v = ar.fresh(); // not a term value, so slot_carries is false
        let c3 = ar.intern(Node::Csr(3));
        let mut st = MState::new();
        st.mem.push((slot, 8, v));
        st.mem.push((other_slot, 8, v));
        let roots = [Loc::Mem { addr: slot, width: 8 }];
        assert!(apply_gc(&mut ar, &mut st, &roots, &[], 0, true));
        let k = mem_read(&mut ar, &st, slot, 8);
        assert_ne!(k, v);
        assert_ne!(k, NONE);
        assert!(st.moved.iter().any(|&(ep, old, new)| ep == 1 && old == v && new == k));
        // Non-root slot is not carried.
        let ok = mem_read(&mut ar, &st, other_slot, 8);
        assert_ne!(ok, v);
        assert_ne!(ok, k);
        // A CSR entry word in a root slot is not given a fresh name.
        let mut st2 = MState::new();
        st2.mem.push((slot, 8, c3));
        assert!(apply_gc(&mut ar, &mut st2, &roots, &[], 0, true));
        assert!(st2.moved.is_empty());
    }

    /// Fable's counterexample (#1754 review, P1-1): the save slot overwritten after the save.
    /// Inside the frame the slot stays the home whatever it holds, so `Reg r` is not: the collection
    /// is refused (`csr_homes_ok`). Reading the home off the slot's content let `Reg 3` keep `Csr(3)`.
    #[test]
    fn an_overwritten_save_slot_refuses_the_collection() {
        let mut ar = Arena::new();
        let c3 = ar.intern(Node::Csr(3));
        let other = ar.imm(7);
        let mut st = MState::new();
        st.csr_homes = csr_home_nodes(&mut ar, &[(3, -8)]);
        let slot = st.csr_homes[0].1;
        reg_set(&mut st, 3, c3);
        st.mem.push((slot, 8, c3));
        assert!(apply_gc(&mut ar, &mut st.clone(), &[], &[], 0, true));
        st.mem.push((slot, 8, other));
        assert!(!apply_gc(&mut ar, &mut st, &[], &[], 0, true));
    }

    /// The stack-growth collection (outside the frame): `Reg r` is the home even when the save
    /// slot's address holds `Csr(r)` (a store that is no `FrameEnter`): `Reg 3` keeps `Csr(3)`, the
    /// slot carries nothing.
    #[test]
    fn at_stack_growth_the_save_slot_is_no_home() {
        let mut ar = Arena::new();
        let c3 = ar.intern(Node::Csr(3));
        let mut st = MState::new();
        st.csr_homes = csr_home_nodes(&mut ar, &[(3, -8)]);
        let slot = st.csr_homes[0].1;
        reg_set(&mut st, 3, c3);
        st.mem.push((slot, 8, c3));
        assert!(apply_gc(&mut ar, &mut st, &[], &[], 0, false));
        assert_eq!(reg_get(&mut ar, &mut st, 3), c3);
        assert_ne!(mem_read(&mut ar, &st, slot, 8), c3);
    }

    /// C2 at a non-constant stack offset (`SpEntry + r`): refused, as the word it writes may be
    /// the caller's; a constant offset below the entry SP is written.
    #[test]
    fn c2_refuses_a_stack_write_at_a_non_constant_offset() {
        let mut ar = Arena::new();
        let sp = ar.intern(Node::SpEntry);
        let r = ar.val(1);
        let at_r = ar.intern(Node::Add(sp, r));
        let w = Write { loc: Loc::Mem { addr: at_r, width: 8 }, val: NONE };
        assert!(writes_outside_frame(&ar, at_r, &w));
        let k = ar.imm((-16i64) as u64);
        let below = ar.add(sp, k, false);
        let w2 = Write { loc: Loc::Mem { addr: below, width: 8 }, val: NONE };
        assert!(!writes_outside_frame(&ar, below, &w2));
    }

    #[test]
    fn gc_keeps_value_roots_only() {
        let mut ar = Arena::new();
        let v = ar.val(5);
        let w = ar.intern(Node::Load(v, 0));
        let mut st = MState::new();
        st.terms.push(v);
        reg_set(&mut st, 0, v);
        reg_set(&mut st, 1, w);
        reg_set(&mut st, 2, v);
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(0), Loc::Reg(1)], &[], 0, true));
        assert_eq!(reg_get(&mut ar, &mut st, 0), v);
        assert_ne!(reg_get(&mut ar, &mut st, 1), w);
        assert_ne!(reg_get(&mut ar, &mut st, 2), v);
        assert_eq!(st.epoch, 1);
    }

    /// A collecting barrier (a direct call): a callee-saved register holding an interior pointer
    /// into a value is not kept (the collection may move the value); a root holding the value
    /// itself is kept, and so is a frame address (GC-stable).
    #[test]
    fn interior_pointer_in_csr_across_direct_call_is_refreshed() {
        let mut ar = Arena::new();
        let v = ar.val(1);
        let k8 = ar.imm(8);
        let interior = ar.intern(Node::Add(v, k8));
        let sp = ar.intern(Node::SpEntry);
        let slot = ar.intern(Node::Add(sp, k8));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Barrier { op: 1, imm: alloc::vec![0], args: Vec::new(), roots: alloc::vec![Loc::Reg(13)] }, alloc::vec![Write { loc: Loc::Reg(0), val: 0 }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![],
        };
        let mut st = MState::new();
        st.terms.push(v);
        bind_csrs(&mut ar, &mut st);
        // `r12` is saved by the frame, so its register may hold anything; its slot has its word.
        let km8 = ar.imm((-8i64) as u64);
        let home = ar.add(sp, km8, false);
        let c12 = ar.intern(Node::Csr(12));
        st.csr_homes.push((12, home));
        st.mem.push((home, 8, c12));
        reg_set(&mut st, 12, interior);
        reg_set(&mut st, 13, v);
        reg_set(&mut st, 14, slot);
        reg_set(&mut st, 15, v);
        let mut cur = Cursor { step: 0, choice: 0 };
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &[res], &mut cur));
        assert_ne!(reg_get(&mut ar, &mut st, 12), interior);
        assert_eq!(reg_get(&mut ar, &mut st, 13), v);
        assert_eq!(reg_get(&mut ar, &mut st, 14), slot);
        // A value in a register that is not a root is not kept either.
        assert_ne!(reg_get(&mut ar, &mut st, 15), v);
    }

    #[test]
    fn barrier_rebinds_results_and_opens_epoch() {
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Barrier { op: 7, imm: alloc::vec![1], args: alloc::vec![r0], roots: Vec::new() }, alloc::vec![Write { loc: Loc::Reg(0), val: 0 }, Write { loc: Loc::Reg(3), val: NONE }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let a = ar.val(1);
        let mut st = MState::new();
        bind_csrs(&mut ar, &mut st);
        reg_set(&mut st, 0, a);
        st.mem.push((a, 8, a));
        let mut cur = Cursor { step: 0, choice: 0 };
        let ev = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        assert_eq!(ev, Ev::Barrier { step: 0, op: 7, imm: alloc::vec![1], args: alloc::vec![a] });
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &[res], &mut cur));
        assert!(st.mem.is_empty());
        let ev2 = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        assert_eq!(ev2, Ev::End { step: 1, end: SegEnd::Return { vals: alloc::vec![res] } });
        assert!(!finish_barrier(&mut ar, &s, &mut st, 0, &[], &[], &mut Cursor { step: 0, choice: 0 }));
    }

    /// A collecting barrier that writes a register drops the facts of the node that register
    /// held before the call (not a root, so the collection may move it), and the new epoch starts
    /// from the registers as the call returns them.
    #[test]
    fn barrier_drops_facts_of_written_registers() {
        let mut ar = Arena::new();
        let r0 = ar.intern(in_reg(0));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Barrier { op: 7, imm: alloc::vec![1], args: alloc::vec![r0], roots: Vec::new() }, alloc::vec![Write { loc: Loc::Reg(0), val: 0 }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let a = ar.val(1);
        let mut st = MState::new();
        bind_csrs(&mut ar, &mut st);
        reg_set(&mut st, 0, a);
        st.tags.push((a, crate::abi::TAG_PRIMARY_BOXED));
        st.sizes.push((a, 3));
        st.terms.push(a);
        let mut cur = Cursor { step: 0, choice: 0 };
        let _ = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &[res], &mut cur));
        assert!(st.tags.is_empty());
        assert!(st.sizes.is_empty());
        assert_eq!(st.terms, alloc::vec![res]);
        assert_eq!(st.flags, NONE);
        assert_eq!(st.epoch_regs, st.regs);
        let csrs: Vec<(u32, u32)> = crate::mach::X86_CSR.iter().map(|r| (*r as u32, ar.intern(Node::Csr(*r)))).collect();
        assert_eq!(st.regs[0], (0, res));
        assert_eq!(st.regs[1..], csrs[..]);
    }
}

// =============================================================================================
// The path checker (SSA → Mach).
// =============================================================================================

pub use path_check::{
    barrier_key, bif_first, check_function_cut, check_mach, check_mach_listed, check_program_cut, collect_lit_tuples, csr_slots_of, cut_abi, cut_abi_lits, cut_arg_loc,
    cut_args_fit, cut_header, instr_sym as instr_sym_mach, Abi, B_ADD, B_CALL_BIF, B_MUL, B_SUB, CUT_ABI, CUT_CALL_PROP, CUT_EXPORT_ARITY, CUT_HEADER, CUT_LITERAL_LEA, CUT_LITERAL_UNLINKED, CUT_MAX_FUNCS, CUT_NO_CERT,
    CUT_NO_SEGMENTS,
};

mod path_check {
    use super::*;
    use crate::certcheck::{CC_DECIDE, CC_END, CC_ENTRY, CC_FORMAT, CC_RANK, CC_STRUCTURE, CC_SYNC, CC_UNDEF, CC_COVER, CC_UNLISTED, CC_WORK};
    use crate::certcheck_word::{collect_nodes, is_small, no_ovf, no_ovf_mul, says_eq, type_shape, value_leaves_kept, wexpand, wexpand_from, Lits, W_EXACT_EQ_IMM, W_HDR_ARITY, W_I64_CMP, W_TERM_CMP, W_TERM_ORDER, W_TYPE_SET};
    use crate::certfmt::{Cert, ContractExt, Decision, LocMeaning, MachLoc, WordPremise, MAX_WORK_FACTOR};
    use crate::mach::Cond;
    use crate::opt_verify::cut::{failure_row, find_cut, CutCert, PathEnd, ValExpr};
    use crate::opt_verify::seg::SymStep;
    use crate::opt_verify::seg::{check_segment, Callee};
    use crate::opt_verify::{REJECT_SIZE, VALID};
    use crate::ssa::verify::{instr_edge, instr_uses, term_uses};
    use crate::ssa::{SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId};
    use crate::ssa_sym::ssa::{instr_sym_ext, term_sym, InstrSym, Kind, TermSym, OP_ADD_I64, OP_ADD_TERM, OP_CMP, OP_EQ_I64, OP_IS_TAGGED_TUPLE, OP_LT_I64, OP_MUL_I64, OP_MUL_TERM, OP_SUB_I64, OP_SUB_TERM, OP_TEST_ARITY, OP_TYPE_TEST, OP_UNBOX_I64};
    use crate::ssa_sym::sym::{cond_code, shift_code};

    /// `instr_sym_ext` for this checker, plus two effects with one result, like `CallDirect`:
    /// `CallBif` with no exception edge (paired with the target's `B_CALL_BIF` barrier by
    /// `barrier_key`, its result the barrier's; `src_row` takes only `bif_first` names) and
    /// `Send` (the `B_SEND` barrier, its result the barrier's: the runtime returns the message). Kept here, not in the shared `instr_sym_ext`, so that the
    /// SSA validators (`certcheck`, `opt_verify`) keep their own handling of both. `CallBif`
    /// with an exception edge is related by `src_row` itself (U1: `exc_decide`), not here.
    pub fn instr_sym(ar: &mut Arena, f: &SsaFunction, ins: &SsaInstr, args: &[u32]) -> InstrSym {
        let dst = match ins {
            SsaInstr::CallBif { dst, exc: None, .. } => Some(*dst),
            SsaInstr::Send { dst, .. } => Some(*dst),
            // A dynamic apply (`B_CALL_APPLY`); one with an exception edge stays unmapped.
            SsaInstr::CallApply { dst, exc: None, .. } => Some(*dst),
            // A call of a fun (`B_CALL_FUN`), the same.
            SsaInstr::CallFun { dst, exc: None, .. } => Some(*dst),
            // Runtime-table producer rows (T14): `MakeFun`, paired by `barrier_key` (`B_MAKE_FUN`).
            SsaInstr::MakeFun { dst, .. } => Some(*dst),
            _ => None,
        };
        if let Some(d) = dst {
            let mut defs = Vec::new();
            defs.push((d, NONE));
            return InstrSym { kind: Kind::Effect, defs, fails: NONE, exit: None };
        }
        if let SsaInstr::Prim { dsts, op, args, fail } = ins {
            // An admitted primitive (`B_PRIM`): it defines its row's results (and may branch to
            // `fail` in `PRIM_BRANCH_ONLY` mode when `cret == 0` and `row.branch_only`).
            if prim_defs_ok(dsts, op, args, fail.is_some()) && map_prim_args_ok(f, dsts, op, args) {
                return InstrSym { kind: Kind::Effect, defs: unnamed_defs(dsts), fails: NONE, exit: *fail };
            }
        }
        if let SsaInstr::CallBif { dst, exc: Some(h), .. } = ins {
            // A BIF call with an exception edge (U1): the same effect, its exception edge `exit`,
            // into a try handler landing or a guard BIF's failure block alike (the call raised:
            // the target's `exc_check` branches to the same block, `src_row`).
            let mut defs = Vec::new();
            defs.push((*dst, NONE));
            return InstrSym { kind: Kind::Effect, defs, fails: NONE, exit: Some(*h) };
        }
        if let SsaInstr::CallDirect { dsts, exc: Some(h), .. } = ins {
            // A direct call with an exception edge (U1): the same effect as `CallBif` with `exc`,
            // its exception edge `exit` into a try handler landing (`exc_decide` requires one word).
            if dsts.len() == 1 {
                return InstrSym { kind: Kind::Effect, defs: unnamed_defs(dsts), fails: NONE, exit: Some(*h) };
            }
        }
        instr_sym_ext(ar, f, ins, args)
    }

    fn unnamed_defs(dsts: &[ValId]) -> Vec<(ValId, u32)> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < dsts.len() {
            out.push((dsts[i], NONE));
            i += 1;
        }
        out
    }

    /// Are all operands of a map primitive typed `ValType::Term` (and `HasMapFields`'s destination `Bool`)?
    fn map_prim_args_ok(
        f: &SsaFunction,
        dsts: &[ValId],
        op: &crate::ssa::PrimOp,
        args: &[ValId],
    ) -> bool {
        let is_map = matches!(
            op,
            crate::ssa::PrimOp::HasMapFields
                | crate::ssa::PrimOp::MapGetElements
                | crate::ssa::PrimOp::MapPutAssoc
                | crate::ssa::PrimOp::MapPutExact
        );
        let mut ok = true;
        if is_map {
            let mut i = 0;
            while ok && i < args.len() {
                let idx = args[i].0 as usize;
                ok = idx < f.val_types.len() && f.val_types[idx] == crate::ssa::ValType::Term;
                i += 1;
            }
            if ok && matches!(op, crate::ssa::PrimOp::HasMapFields) {
                if dsts.len() == 1 {
                    let didx = dsts[0].0 as usize;
                    ok = didx < f.val_types.len()
                        && f.val_types[didx] == crate::ssa::ValType::Bool;
                } else {
                    ok = false;
                }
            }
        }
        ok
    }

    /// Is `op` an admitted primitive that defines as many values as `dsts` names (checking map
    /// arity and allowing a failure edge when `has_fail` only for `branch_only` rows)?
    fn prim_defs_ok(dsts: &[ValId], op: &crate::ssa::PrimOp, args: &[ValId], has_fail: bool) -> bool {
        let (code, _) = crate::encode::prim_key(op);
        match crate::mach_verify::linear::table::prim_row(code) {
            Some(r) => {
                let fail_ok = if has_fail { r.branch_only } else { true };
                if !fail_ok {
                    return false;
                }
                match r.result {
                    crate::mach_verify::linear::table::PrimResult::Query => {
                        dsts.len() == 1
                            && (!matches!(op, crate::ssa::PrimOp::HasMapFields) || !args.is_empty())
                    }
                    crate::mach_verify::linear::table::PrimResult::XRegs(n) => {
                        dsts.len() == n as usize
                            && (!matches!(
                                op,
                                crate::ssa::PrimOp::MapPutAssoc | crate::ssa::PrimOp::MapPutExact
                            ) || args.len() % 2 == 1)
                    }
                    crate::mach_verify::linear::table::PrimResult::XRegsTail => {
                        args.len() >= 2 && dsts.len() == args.len() - 1
                    }
                }
            }
            None => false,
        }
    }

    /// Barrier op codes of `barrier_key` (the E2 producer must emit exactly these).
    pub const B_CALL_DIRECT: u32 = 1;
    pub const B_CALL_BIF: u32 = 2;
    pub const B_CALL_APPLY: u32 = 3;
    pub const B_SEND: u32 = 4;
    pub const B_CALL_FUN: u32 = 5;
    pub const B_MAKE_FUN: u32 = 6;
    /// Serialized `encode::prim_key` opcode of `PrimOp::BsStartMatch` (verified by unit test).
    const PRIM_BS_START_MATCH: u64 = crate::ssa::PRIM_BS_START_MATCH as u64;

    /// Does barrier `(op, imm)` represent `B_PRIM` for `PrimOp::BsStartMatch`?
    pub fn is_bs_start_match_barrier(op: u32, imm: &[u64]) -> bool {
        op == B_PRIM && imm.len() == 1 && imm[0] == PRIM_BS_START_MATCH
    }

    /// Record `MatchCtx` results from a `B_PRIM(BsStartMatch)` barrier into `st.ctx_slots`.
    /// Kept in a helper so Aeneas does not duplicate the `tgt_event` barrier tail.
    fn record_ctx_slots(st: &mut MState, op: u32, imm: &[u64], terms: &[u32]) {
        if is_bs_start_match_barrier(op, imm) {
            let mut c = 0;
            while c < terms.len() {
                if !contains(&st.ctx_slots, terms[c]) {
                    st.ctx_slots.push(terms[c]);
                }
                c += 1;
            }
        }
    }

    pub const B_PRIM: u32 = 7;
    /// A tail apply (`src_tail_apply`): no row has this key, so its barrier is a terminator's.
    pub const B_TAIL_APPLY: u32 = 8;
    pub const B_ADD: u32 = 9;
    pub const B_SUB: u32 = 10;
    /// A tail call of a fun (`src_tail_apply`), as `B_TAIL_APPLY`.
    pub const B_TAIL_FUN: u32 = 11;
    pub const B_MUL: u32 = 12;
    #[allow(dead_code)]
    pub const B_BS_START: u32 = 13;
    #[allow(dead_code)]
    pub const B_BS_MATCH: u32 = 14;

    /// The pairing key of `op` (`encode::prim_key`: its serialized opcode, then its payload)
    /// when it is an admitted primitive (`mach_verify::linear::table::ADMITTED_PRIMS`):
    /// a `CallRt Prim` the E2 producer pairs with a `B_PRIM` barrier of the same key (T14,
    /// `RtResult::PrimDispatch`).
    pub fn prim_query_key(op: &crate::ssa::PrimOp) -> Option<Vec<u64>> {
        let (code, key) = crate::encode::prim_key(op);
        match crate::mach_verify::linear::table::prim_row(code) {
            Some(_) => Some(key),
            None => None,
        }
    }

    /// The entry convention (trusted ABI data, `mach::reg_info`): parameter `i` arrives in
    /// `arg_locs[i]`.
    pub struct Abi {
        pub arg_locs: Vec<MachLoc>,
        /// The program's atom table (trusted, the image's): a `TailCallBif` is related only when
        /// its name resolves BIF first (`ssa::bifs::resolves_to_bif`, the lift's own test).
        pub names: Vec<String>,
        /// The heap-top register (trusted ABI data, `mach::reg_info`), for `W_ALLOC`
        /// (`alloc_word`); `NONE`: no allocation is related.
        pub heap_reg: u32,
        /// The function's stack region `[SpEntry - stack_lo, SpEntry + stack_hi)` (its frame
        /// and save area below the entry stack pointer, its return address and stack arguments
        /// above; trusted frame data), for `region_of`; both `0`: no stack region.
        pub stack_lo: i64,
        pub stack_hi: i64,
        /// `(r, off)`: callee-saved register `r`'s save slot at `SpEntry + off` (trusted ABI
        /// data, as the frame size: from `saved_csr_mask` by `csr_slots_of`, beamrt
        /// `csr_save_slot_offset`; RULES.md). Empty: no CSR is saved.
        pub csr_slots: Vec<(u32, i64)>,
        /// The registers a read leaf may name (trusted ABI data, `segprod::reg_roles`: the
        /// target's register roles, not `sp` / `ctx`), for `reg_leaves_ok` (BAR-NC-KEEP).
        pub reg_roles: Vec<u32>,
        /// Constant tuples of immediate words (`(lit_id, elem_words)`) from `low.literals`
        /// (`collect_lit_tuples`), used by `exact_eq_lit_tuple_rule` for inlined `=:=`/`=/=`/`==`/`/=`.
        pub lit_tuples: Vec<(u32, Vec<u64>)>,
    }

    /// The save slots of the CSRs in `mask` (bit k: `mach::X86_CSR[k]`), as the x86-64 prologue
    /// stores them (`encode::x86_64` FrameEnter, beamrt `csr_save_slot_offset`): the k-th saved
    /// CSR of n at `SpEntry - 8 * (n - k)`.
    pub fn csr_slots_of(mask: u8) -> Vec<(u32, i64)> {
        let csrs = crate::mach::X86_CSR;
        let mut n: i64 = 0;
        let mut i = 0;
        while i < csrs.len() {
            if (mask & (1u8 << i)) != 0 {
                n += 1;
            }
            i += 1;
        }
        let mut out = Vec::new();
        let mut k: i64 = 0;
        let mut j = 0;
        while j < csrs.len() {
            if (mask & (1u8 << j)) != 0 {
                out.push((csrs[j] as u32, -8 * (n - k)));
                k += 1;
            }
            j += 1;
        }
        out
    }

    /// `m:f/a` is a BIF-first name of the atom table `names` that this checker relates as a BIF
    /// barrier: both atoms in range, `ssa::bifs::resolves_to_bif` (the lift's own test), and not
    /// `erlang:apply/2,3` (the resolver expands apply itself; the headline's builtin table
    /// excludes it). Any other `CallBif` / `TailCallBif` is a call into a module, unrelated here.
    pub fn bif_first(names: &[String], m: u32, f: u32, a: usize) -> bool {
        let (mi, fi) = (m as usize, f as usize);
        if mi >= names.len() || fi >= names.len() || a > u32::MAX as usize {
            return false;
        }
        let apply = names[mi] == "erlang" && names[fi] == "apply" && (a == 2 || a == 3);
        !apply && crate::ssa::bifs::resolves_to_bif(&names[mi], &names[fi], a as u32)
    }

    /// The `(module, function, arity)` of every `CallBif` / `TailCallBif` of `f` whose name is
    /// `bif_first`, deduplicated (computed once per function).
    fn bif_keys(f: &SsaFunction, abi: &Abi) -> Vec<(u32, u32, usize)> {
        let mut out: Vec<(u32, u32, usize)> = Vec::new();
        let mut b = 0;
        while b < f.blocks.len() {
            out = block_bif_keys(&f.blocks[b], abi, out);
            b += 1;
        }
        out
    }

    /// `bif_keys` over one block: `out` with the block's new keys appended.
    fn block_bif_keys(blk: &SsaBlock, abi: &Abi, out: Vec<(u32, u32, usize)>) -> Vec<(u32, u32, usize)> {
        let mut out = out;
        let mut k = 0;
        while k <= blk.instrs.len() {
            let key = bif_key_at(blk, k);
            if new_bif_key(abi, &out, key) {
                out.push(key.unwrap_or((0, 0, 0)));
            }
            k += 1;
        }
        out
    }

    /// Is `key` a `bif_first` and admitted builtin (`f0_builtin`) key not in `out` yet? (Loop-free,
    /// apart from `has_key`.) `segprod` emits `B_CALL_BIF` only for `admitted_builtin` targets; a
    /// `TailCallBif` whose name is `bif_first` but not `f0_builtin` lowers to `B_TAIL_APPLY`.
    fn new_bif_key(abi: &Abi, out: &[(u32, u32, usize)], key: Option<(u32, u32, usize)>) -> bool {
        match key {
            Some((m, n, a)) => {
                bif_first(&abi.names, m, n, a)
                    && crate::mach_verify::linear::table::f0_builtin(&abi.names[m as usize], &abi.names[n as usize], a)
                    && !has_key(out, (m, n, a))
            }
            None => false,
        }
    }

    /// The BIF key of instruction `k` of `blk` (`k == instrs.len()`: its terminator), if it is a
    /// `CallBif` / `TailCallBif`. Loop-free, apart from `bif_keys`'s loop (for the extraction).
    fn bif_key_at(blk: &SsaBlock, k: usize) -> Option<(u32, u32, usize)> {
        if k < blk.instrs.len() {
            match &blk.instrs[k] {
                SsaInstr::CallBif { mod_atom, fun_atom, args, .. } => Some((*mod_atom, *fun_atom, args.len())),
                _ => None,
            }
        } else {
            match &blk.term {
                SsaTerm::TailCallBif { mod_atom, fun_atom, args } => Some((*mod_atom, *fun_atom, args.len())),
                _ => None,
            }
        }
    }

    fn has_key(keys: &[(u32, u32, usize)], x: (u32, u32, usize)) -> bool {
        let mut i = 0;
        let mut found = false;
        while i < keys.len() && !found {
            found = keys[i] == x;
            i += 1;
        }
        found
    }

    /// The operands of a dynamic apply: the module, the function, the arguments.
    fn apply_operands(m: ValId, fun: ValId, args: &[ValId]) -> Vec<ValId> {
        let mut a = Vec::new();
        a.push(m);
        a.push(fun);
        let mut i = 0;
        while i < args.len() {
            a.push(args[i]);
            i += 1;
        }
        a
    }

    /// The operands of a fun's call: the fun, the arguments.
    fn fun_operands(fun: ValId, args: &[ValId]) -> Vec<ValId> {
        let mut a = Vec::new();
        a.push(fun);
        let mut i = 0;
        while i < args.len() {
            a.push(args[i]);
            i += 1;
        }
        a
    }

    /// The pairing key of an SSA effect row: `(op, imm, operands)`; `None` for rows that are not
    /// barriers on this side (the checker then rejects them as uncovered).
    pub fn barrier_key(ins: &SsaInstr) -> Option<(u32, Vec<u64>, Vec<ValId>)> {
        match ins {
            SsaInstr::CallDirect { callee, args, exc, .. } => {
                // With an exception edge: only a target that checks for the exception itself.
                let own = exit_block(exc) != NONE;
                Some((B_CALL_DIRECT, crate::mach_verify::segprod::direct_imm(callee.0, own), args.clone()))
            }
            SsaInstr::CallBif { mod_atom, fun_atom, args, exc, .. } => {
                // With an exception edge: only a target that checks for the exception itself.
                let own = exit_block(exc) != NONE;
                Some((B_CALL_BIF, crate::mach_verify::segprod::bif_imm(*mod_atom, *fun_atom, own), args.clone()))
            }
            SsaInstr::CallApply { mod_val, fun_val, args, .. } => {
                let mut a = Vec::new();
                a.push(*mod_val);
                a.push(*fun_val);
                let mut i = 0;
                while i < args.len() {
                    a.push(args[i]);
                    i += 1;
                }
                Some((B_CALL_APPLY, Vec::new(), a))
            }
            SsaInstr::Send { .. } => {
                let mut a = Vec::new();
                instr_uses(ins, &mut a);
                Some((B_SEND, Vec::new(), a))
            }
            SsaInstr::CallFun { fun_val, args, .. } => {
                Some((B_CALL_FUN, Vec::new(), fun_operands(*fun_val, args)))
            }
            SsaInstr::MakeFun { callee, free, .. } => {
                let mut imm = Vec::new();
                imm.push(callee.0 as u64);
                Some((B_MAKE_FUN, imm, free.clone()))
            }
            SsaInstr::Prim { dsts, op, args, fail } => {
                if !prim_defs_ok(dsts, op, args, fail.is_some()) {
                    return None;
                }
                match prim_query_key(op) {
                    Some(imm) => Some((B_PRIM, imm, args.clone())),
                    None => None,
                }
            }
            SsaInstr::Add { lhs, rhs, .. } => Some((B_ADD, Vec::new(), two_vals(*lhs, *rhs))),
            SsaInstr::Sub { lhs, rhs, .. } => Some((B_SUB, Vec::new(), two_vals(*lhs, *rhs))),
            SsaInstr::Mul { lhs, rhs, .. } => Some((B_MUL, Vec::new(), two_vals(*lhs, *rhs))),
            _ => None,
        }
    }

    fn two_vals(a: ValId, b: ValId) -> Vec<ValId> {
        let mut out = Vec::new();
        out.push(a);
        out.push(b);
        out
    }

    /// The kind `s` of a term `+` / `-` row on this path. It raises when an operand is no number, and
    /// the target runs it either way: on small integers in line, where the path's branches decide that
    /// it does not fail (`Fallible`); else by the runtime's slow path, which the certificate pairs with
    /// the row (an effect like a BIF call: the call returned, so the row did not fail). Every other
    /// row keeps its kind.
    fn val_ty_is(f: &SsaFunction, v: crate::ssa::ValId, ty: crate::ssa::ValType) -> bool {
        let i = v.0 as usize;
        i < f.val_types.len() && f.val_types[i] == ty
    }

    fn fun_arity_types_ok(f: &SsaFunction, ins: &SsaInstr) -> bool {
        match ins {
            SsaInstr::Prim { dsts, op: crate::ssa::PrimOp::IsFunctionArity, args, fail: None } => {
                dsts.len() == 1
                    && args.len() == 2
                    && val_ty_is(f, dsts[0], crate::ssa::ValType::Bool)
                    && val_ty_is(f, args[0], crate::ssa::ValType::Term)
                    && val_ty_is(f, args[1], crate::ssa::ValType::Term)
            }
            _ => false,
        }
    }

    fn is_fun_arity_prim(ins: &SsaInstr) -> bool {
        matches!(
            ins,
            SsaInstr::Prim { dsts, op: crate::ssa::PrimOp::IsFunctionArity, args, fail: None }
                if dsts.len() == 1 && args.len() == 2
        )
    }

    fn nif_start_types_ok(f: &SsaFunction, ins: &SsaInstr) -> bool {
        match ins {
            SsaInstr::Prim { dsts, op: crate::ssa::PrimOp::NifStart, args, fail: None } => {
                dsts.len() == 1
                    && args.len() == 3
                    && val_ty_is(f, dsts[0], crate::ssa::ValType::Bool)
                    && val_ty_is(f, args[0], crate::ssa::ValType::Term)
                    && val_ty_is(f, args[1], crate::ssa::ValType::Term)
                    && val_ty_is(f, args[2], crate::ssa::ValType::Term)
            }
            _ => false,
        }
    }

    fn barrier_prim_types_ok(f: &SsaFunction, ins: &SsaInstr) -> bool {
        if matches!(ins, SsaInstr::Prim { op: crate::ssa::PrimOp::IsFunctionArity, fail: None, .. }) {
            fun_arity_types_ok(f, ins)
        } else if matches!(ins, SsaInstr::Prim { op: crate::ssa::PrimOp::NifStart, fail: None, .. }) {
            nif_start_types_ok(f, ins)
        } else {
            true
        }
    }

    fn arith_kind(ps: &P, px: &crate::certfmt::PathExt, ins: &SsaInstr, s: &InstrSym) -> Kind {
        let paired = ps.next_pair < px.pairs.len() && px.pairs[ps.next_pair].1 == ps.step;
        if s.kind == Kind::Effect && is_fun_arity_prim(ins) {
            return if paired { Kind::Effect } else { Kind::Pure };
        }
        if s.kind != Kind::Raising || !is_add_sub(ins) {
            return s.kind;
        }
        if paired {
            Kind::Effect
        } else {
            Kind::Fallible
        }
    }

    fn is_add_sub(ins: &SsaInstr) -> bool {
        matches!(ins, SsaInstr::Add { .. } | SsaInstr::Sub { .. } | SsaInstr::Mul { .. })
    }

    /// A tgt barrier recorded by the walk: (step, op, imm, args, shared results), and the epoch
    /// it ran in (its argument words are words of that epoch's memory).
    struct Bar {
        step: u32,
        op: u32,
        imm: Vec<u64>,
        args: Vec<u32>,
        results: Vec<u32>,
        epoch: u32,
    }

    /// The path's literals of epoch `ep`: the set its boundary found (`P.lits_ep`), or for the
    /// path's last epoch, which has no boundary, `ps.lits`. A word of epoch `ep` is expanded
    /// under these only: a literal of a later epoch is about words a collection has since moved.
    fn lits_at(ps: &P, ep: u32) -> Lits {
        let mut out = Lits::new();
        out.v = ps.lits.v.clone();
        let mut i = 0;
        while i < ps.lits_ep.len() {
            if ps.lits_ep[i].0 == ep {
                out.v = ps.lits_ep[i].1.clone();
            }
            i += 1;
        }
        out
    }

    /// Was a literal of epoch `ep` taken before the next unpaired barrier?
    fn before_next_bar(ps: &P, ep: u32) -> bool {
        ps.next_bar >= ps.bars.len() || ep <= ps.bars[ps.next_bar].epoch
    }

    /// Per path: the src environment (value → node), which values the start contract makes
    /// readable, the tgt literals by step, the tgt barriers.
    struct P {
        env: Vec<u32>,
        readable: Vec<bool>,
        lits: Lits,
        lit_at: Vec<(u32, u32, bool, u32)>,
        /// `(epoch, literals)`: `lits` as each epoch's boundary (a `Gc` step or a barrier) found
        /// it, before `filter_lits` (`lits_at`).
        lits_ep: Vec<(u32, Vec<(u32, bool)>)>,
        bars: Vec<Bar>,
        next_bar: usize,
        next_pair: usize,
        next_dec: usize,
        step: u32,
        epoch: u32,
        /// `bif_keys`: the BIF-first names of `f`'s BIF calls.
        bifs: Vec<(u32, u32, usize)>,
        /// The target's writes of the last epoch, in program order (`W_ALLOC`).
        mem: Vec<(u32, u8, u32)>,
        /// The heap-top register's word at the end of the target walk (`NONE`: unknown).
        heap: u32,
        /// The last epoch's fresh young-heap region `[heap0, heap0 + room)` (`MState.heap0` /
        /// `MState.room`, set by the epoch's `Gc` step; `heap0 == NONE` / `room == 0`: none).
        heap0: u32,
        room: i64,
        /// Result nodes of the paired tgt barriers, by tgt step (`paired_results`).
        bar_res: Vec<(u32, Vec<u32>)>,
        /// DERIVE source 3: `(cond, value)` of every src decision accepted on this path so far.
        decided: Vec<(u32, bool)>,
        /// The paired results that are `Term`-lane values (`f.val_types[dst] == Term`): only
        /// these enter `st.terms` (`finish_barrier`), so every `Val` there is a term.
        term_res: Vec<u32>,
        /// The epochs a `Gc` step or a barrier started on this path (not a `B_BIFCMP` boundary), in
        /// order (BIFCMP-EPOCH-CARRY): from one of them until the next no value moves and no call
        /// builds an object.
        gc_epochs: Vec<u32>,
        /// The function's stack region bounds (constant for the path, copied from `Abi`).
        stack_lo: i64,
        stack_hi: i64,
        /// WORD-ALIVE: `(epoch, leaves)`, the `Val` / `Fresh` leaves alive in each epoch of the
        /// path (`wexpand`'s `alive`). Epoch 0: the leaves of the start contract's values
        /// (`start_alive`); each boundary: `boundary_alive`.
        alive: Vec<(u32, Vec<u32>)>,
        /// The target walk's `MState.moved` and `MState.past`.
        moved: Vec<(u32, u32, u32)>,
        past: Vec<Past>,
        /// `(node, word)`, sorted: the value nodes whose word in `epoch` the record gives. Empty
        /// on the path's own `P`; filled in the view of one epoch (`epoch_view`).
        seed: Vec<(u32, u32)>,
        /// Constant immediate-element tuples from `Abi.lit_tuples` (`exact_eq_lit_tuple_rule`).
        lit_tuples: Vec<(u32, Vec<u64>)>,
        /// B1: source field reads (`TupleGet`/`ConsHead`/`ConsTail`) reached along a straight-line
        /// segment with no intervening branch, failure edge, or throwing arithmetic.
        src_projs: Vec<SrcProj>,
        /// B1: `(src_val, word)` of projected fields carried across paired barriers.
        src_proj_words: Vec<(u32, u32)>,
    }

    #[derive(Clone, Copy)]
    struct SrcProj {
        at: u32,
        obj: u32,
        tag: u64,
        size: i64,
        dst: u32,
        off: i64,
    }

    /// The leaves alive in epoch `ep` of this path (empty when the epoch is unknown: no leaf
    /// has a word, fail-closed).
    fn alive_at(ps: &P, ep: u32) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < ps.alive.len() {
            if ps.alive[i].0 == ep {
                out = ps.alive[i].1.clone();
            }
            i += 1;
        }
        out
    }

    /// Push the `Val` / `Fresh` leaves of value node `v` (through `Op` / `Fails` operands) to
    /// `out`, once each. Bounded like `unborn_leaf`: past 4096 nodes the rest is not visited,
    /// so fewer leaves are alive (fail-closed).
    fn push_leaves(ar: &Arena, v: u32, out: &mut Vec<u32>) {
        let mut todo: Vec<u32> = Vec::new();
        todo.push(v);
        let mut i = 0;
        while i < todo.len() && i < 4096 {
            let n = todo[i];
            match ar.get(n) {
                Node::Val(_) => {
                    if !contains(out, n) {
                        out.push(n);
                    }
                }
                Node::Fresh(_) => {
                    if !contains(out, n) {
                        out.push(n);
                    }
                }
                Node::Op(_, a, b) => {
                    if a != NONE && !contains(&todo, a) {
                        todo.push(a);
                    }
                    if b != NONE && !contains(&todo, b) {
                        todo.push(b);
                    }
                }
                Node::Fails(_, a, b) => {
                    if a != NONE && !contains(&todo, a) {
                        todo.push(a);
                    }
                    if b != NONE && !contains(&todo, b) {
                        todo.push(b);
                    }
                }
                _ => {}
            }
            i += 1;
        }
    }

    /// WORD-ALIVE, epoch 0: the leaves of the values the start contract binds (`LocMeaning::Val`).
    fn start_alive(ar: &mut Arena, f: &SsaFunction, k: &ContractExt) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < k.mach_locs.len() {
            let v = start_val(ar, f, &k.mach_locs[i].1);
            if v != NONE {
                push_leaves(ar, v, &mut out);
            }
            i += 1;
        }
        out
    }

    /// The value node a start-contract meaning binds (`NONE` for an `EntryWord`). A helper, so
    /// that `start_alive`'s loop is not split on the meaning's variant (Aeneas: "Could not match
    /// the contexts").
    fn start_val(ar: &mut Arena, f: &SsaFunction, mng: &LocMeaning) -> u32 {
        match mng {
            LocMeaning::Val { e, .. } => val_expr(ar, f, e),
            LocMeaning::EntryWord { .. } => NONE,
        }
    }

    /// WORD-ALIVE at a boundary (a `Gc` step or a collecting barrier; `st` the state after it,
    /// `prev` the leaves alive in the epoch before): a `Val(u)` leaf of `prev` stays alive when
    /// `unboxed[u]` (GC-STABLE-UNBOXED: its word is a raw number the collection leaves alone),
    /// or a register or a carried memory word holds exactly that node (`apply_gc` /
    /// `barrier_gc`: for a Term-lane value only a root the collector relocates with its value,
    /// since a non-root kept word must be `gc_stable`). A `Fresh` leaf of `prev` (an earlier
    /// barrier's result) never survives a collecting boundary: it is never a relocated root
    /// (`is_value_node` is false for it), and a non-root kept word keeps its bits while the heap
    /// object it may point to moves (review B, #1818). The barrier's results `res` are born in
    /// the new epoch. Every other leaf is dead from here on.
    fn boundary_alive(ar: &Arena, st: &MState, prev: &[u32], res: &[u32]) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < prev.len() {
            let n = prev[i];
            let is_val = matches!(ar.get(n), Node::Val(_));
            let mut held = unboxed_val(ar, n, &st.unboxed);
            let mut r = 0;
            while r < st.regs.len() {
                if st.regs[r].1 == n {
                    held = true;
                }
                r += 1;
            }
            let mut m = 0;
            while m < st.mem.len() {
                if st.mem[m].2 == n {
                    held = true;
                }
                m += 1;
            }
            if held && is_val && !contains(&out, n) {
                out.push(n);
            }
            i += 1;
        }
        let mut j = 0;
        while j < res.len() {
            if !contains(&out, res[j]) {
                out.push(res[j]);
            }
            j += 1;
        }
        out
    }

    /// WORD-ALIVE at a `Gc` step: the `B_BIFCMP` boundary does not collect
    /// (BIFCMP-FLOAT-NOT-BARRIER, no `gc_epochs` entry), so every leaf of the epoch before stays
    /// alive, as at a non-collecting barrier; any other `Gc` step is a collecting boundary
    /// (`boundary_alive`, no results).
    pub(super) fn gc_step_alive(ar: &Arena, seg: &Segment, st: &MState, step: u32, prev: Vec<u32>) -> Vec<u32> {
        if bifcmp_step(seg, step) {
            return prev;
        }
        boundary_alive(ar, st, &prev, &[])
    }

    /// Is `n` a `Val(u)` leaf with `unboxed[u]` (an index past the end: not unboxed)?
    fn unboxed_val(ar: &Arena, n: u32, unboxed: &[bool]) -> bool {
        match ar.get(n) {
            Node::Val(u) => (u as usize) < unboxed.len() && unboxed[u as usize],
            _ => false,
        }
    }

    fn loc_node(ar: &mut Arena, l: &MachLoc) -> Option<(u32, u8)> {
        match l {
            MachLoc::Reg(_) => None,
            MachLoc::Slot(off) => {
                let sp = ar.intern(Node::SpEntry);
                let k = ar.imm(*off as i64 as u64);
                Some((ar.add(sp, k, false), 8))
            }
            MachLoc::CtxWord(off) => {
                let c = ar.intern(Node::Ctx);
                let k = ar.imm(*off as u64);
                Some((ar.add(c, k, false), 8))
            }
        }
    }

    /// The value node of a contract expression over the src start values (`NONE`: kinds this
    /// side does not support yet, fail-closed).
    ///
    /// Kept in step with `mark_readable` (CUT-PAIR-STALE, Fable 12-18): every form that builds on
    /// a value `Val(u)` here (today `Val` and `Const`) must mark `u` readable there, so that `u`
    /// enters `paired_results`' seed (`start_named`); a new form (`UnboxI64`, `TupleField`, ...)
    /// that names `u` without marking it would let a paired result share the start's node again.
    fn val_expr(ar: &mut Arena, f: &SsaFunction, e: &ValExpr) -> u32 {
        match e {
            ValExpr::Val(u) => ar.val(*u),
            ValExpr::Const(u) => const_node(ar, f, *u),
            _ => NONE,
        }
    }

    /// The node of the constant instruction defining `u` (`NONE` if `u` is not one).
    /// `ins` is a constant instruction defining `u`. Its own function: a `match` yielding a
    /// `bool` inside `const_node`'s loop extracts as a `Prop` with no `Decidable` instance.
    fn defines_const(ins: &SsaInstr, u: u32) -> bool {
        match ins {
            SsaInstr::ConstSmall { dst, .. } => dst.0 == u,
            SsaInstr::ConstAtom { dst, .. } => dst.0 == u,
            SsaInstr::ConstNil { dst } => dst.0 == u,
            SsaInstr::ConstFloatBits { dst, .. } => dst.0 == u,
            SsaInstr::ConstLiteral { dst, .. } => dst.0 == u,
            _ => false,
        }
    }

    fn const_node(ar: &mut Arena, f: &SsaFunction, u: u32) -> u32 {
        let mut out = NONE;
        let mut b = 0;
        while b < f.blocks.len() && out == NONE {
            let mut k = 0;
            while k < f.blocks[b].instrs.len() && out == NONE {
                let ins = &f.blocks[b].instrs[k];
                if defines_const(ins, u) {
                    let s = instr_sym(ar, f, ins, &[]);
                    if s.defs.len() == 1 {
                        out = s.defs[0].1;
                    }
                }
                k += 1;
            }
            b += 1;
        }
        out
    }

    fn meaning_node(ar: &mut Arena, f: &SsaFunction, mng: &LocMeaning) -> u32 {
        match mng {
            LocMeaning::Val { e, .. } => val_expr(ar, f, e),
            LocMeaning::EntryWord { reg } => ar.intern(Node::Csr(*reg as u8)),
        }
    }

    /// The values the start contract names (every `Val(u)` / `Const(u)` meaning): readable by
    /// `src_val`, and the seed of `paired_results` (CUT-PAIR-STALE). Must cover every form
    /// `val_expr` builds on a value (see there).
    fn mark_readable(f: &SsaFunction, k: &ContractExt, readable: &mut Vec<bool>) {
        let mut i = 0;
        while i < k.mach_locs.len() {
            if let LocMeaning::Val { e, .. } = &k.mach_locs[i].1 {
                let u = match e {
                    ValExpr::Val(u) => *u,
                    ValExpr::Const(u) => *u,
                    _ => NONE,
                };
                if u != NONE && (u as usize) < f.val_types.len() {
                    readable[u as usize] = true;
                }
            }
            i += 1;
        }
    }

    fn locs_sorted(k: &ContractExt) -> bool {
        let mut ok = true;
        let mut i = 1;
        while i < k.mach_locs.len() {
            if k.mach_locs[i - 1].0 >= k.mach_locs[i].0 {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    /// CUT-CONTRACT-NAMES: every location of a cut's contract means a source value `Val(u)` of `f`
    /// or an entry word. A path that ends at the cut (`end_named`) and the entry (`entry_ok`) are
    /// held to it already; here it holds of every contract, so a path that starts at a cut may
    /// read it whichever way the run came there.
    fn locs_named(f: &SsaFunction, k: &ContractExt) -> bool {
        let n = f.val_types.len();
        let mut ok = true;
        let mut i = 0;
        while i < k.mach_locs.len() && ok {
            ok = mean_named(n, &k.mach_locs[i].1);
            i += 1;
        }
        ok
    }

    fn loc_in_stack(abi: &Abi, loc: &MachLoc) -> bool {
        match loc {
            MachLoc::Slot(off) => {
                let o = *off as i64;
                let guard = crate::mach_verify::cert::STACK_GUARD as i64 + 16;
                let lo = if abi.stack_lo < guard { abi.stack_lo } else { guard };
                if o >= -lo {
                    o.saturating_add(8) <= abi.stack_hi
                } else {
                    false
                }
            }
            MachLoc::CtxWord(off) => ctx_real_offset(*off as i64),
            MachLoc::Reg(_) => true,
        }
    }

    fn locs_in_stack(abi: &Abi, k: &ContractExt) -> bool {
        let mut ok = true;
        let mut i = 0;
        while i < k.mach_locs.len() && ok {
            ok = loc_in_stack(abi, &k.mach_locs[i].0);
            i += 1;
        }
        ok
    }

    /// The meaning is an entry word or a value below `n`, but for the id `NONE`: `mark_readable`
    /// skips it, so a preamble that read it would name a value that is not readable.
    fn mean_named(n: usize, mng: &LocMeaning) -> bool {
        match mng {
            LocMeaning::Val { e: ValExpr::Val(u), .. } => *u != NONE && (*u as usize) < n,
            LocMeaning::Val { .. } => false,
            LocMeaning::EntryWord { .. } => true,
        }
    }

    /// Entry cut: parameter `i` sits in `abi.arg_locs[i]` as `Val(param i)`; every other entry
    /// location is the `EntryWord` of its own register (only `Reg(r)` holds `r`'s entry word at
    /// entry; a slot or another register does not), `r < 256` (its node is `Csr(r as u8)`).
    /// `u` is a parameter of block 0.
    fn is_entry_param(f: &SsaFunction, u: u32) -> bool {
        let ps = &f.blocks[0].params;
        let mut found = false;
        let mut j = 0;
        while j < ps.len() {
            if ps[j].0 == u {
                found = true;
            }
            j += 1;
        }
        found
    }

    /// SELF-TAIL-ENTRY (B / Fable P2, 12-17): the contract of block 0's label cut (a cut other
    /// than the entry that starts block 0) names only block 0's parameters, constants and
    /// entry words. The self tail call's edge reaches it after a frame replacement, where no
    /// other value of the old activation exists; refusing other items keeps the cut relation
    /// at that cut a statement about the parameters alone (fail-closed).
    fn label0_ok(f: &SsaFunction, k: &ContractExt) -> bool {
        let mut ok = true;
        let mut i = 0;
        while i < k.mach_locs.len() && ok {
            let (_, mng) = &k.mach_locs[i];
            ok = match mng {
                LocMeaning::EntryWord { .. } => true,
                LocMeaning::Val { e, .. } => match e {
                    ValExpr::Const(_) => true,
                    ValExpr::Val(u) => is_entry_param(f, *u),
                    ValExpr::UnboxI64(u) => is_entry_param(f, *u),
                    ValExpr::BoxI64(u) => is_entry_param(f, *u),
                    ValExpr::UnboxF64(u) => is_entry_param(f, *u),
                    ValExpr::BoxF64(u) => is_entry_param(f, *u),
                    ValExpr::TupleField(u, _) => is_entry_param(f, *u),
                    ValExpr::MatchCtx(u) => is_entry_param(f, *u),
                    ValExpr::Pure(_) => false,
                },
            };
            i += 1;
        }
        ok
    }

    fn entry_ok(f: &SsaFunction, k: &ContractExt, abi: &Abi) -> bool {
        let ps = &f.blocks[0].params;
        let mut ok = ps.len() <= abi.arg_locs.len();
        let mut i = 0;
        while i < k.mach_locs.len() && ok {
            let (l, mng) = &k.mach_locs[i];
            ok = match mng {
                LocMeaning::EntryWord { reg } => {
                    // Both conjuncts evaluated (`&`, no short-circuit branch: Aeneas contexts).
                    let small = *reg < 256;
                    let at = *l == MachLoc::Reg(*reg);
                    small & at
                }
                LocMeaning::Val { e: ValExpr::Val(u), .. } => {
                    let mut found = false;
                    let mut j = 0;
                    while j < ps.len() {
                        if ps[j].0 == *u && abi.arg_locs[j] == *l {
                            found = true;
                        }
                        j += 1;
                    }
                    found
                }
                _ => false,
            };
            i += 1;
        }
        ok
    }

    fn seg_work(s: &Segment) -> u64 {
        s.steps.len() as u64
    }

    fn walk_work(f: &SsaFunction, blocks: &[u32]) -> u64 {
        let mut n: u64 = 0;
        let mut i = 0;
        while i < blocks.len() {
            if (blocks[i] as usize) < f.blocks.len() {
                n += f.blocks[blocks[i] as usize].instrs.len() as u64 + 1;
            }
            i += 1;
        }
        n
    }

    /// Check the SSA → Mach certificate `cert` for src `f` and tgt segments `segs` (parallel to
    /// `cert.cut.cuts`, whose first component is the segment's tgt label). `VALID` or a reject
    /// code; every reject is fail-closed (the function is not validated).
    /// **The verdict**: the certificate's format and entry, every target path of every segment
    /// listed (fail-closed coverage, `tgt_cover`: the path walks check only listed paths), and
    /// every listed path checked.
    ///
    /// **`segs` must be produced by E2 (`mach_verify::segprod::produce`) from the Mach function
    /// in this process**, never taken from the certificate or any other input: the checker reads
    /// no `MachOp`, so a segment's steps (roots, exits, barrier arguments, write values, a `Gc`
    /// step's `room`) are trusted as the code's denotation, which E2's translation lemmas prove.
    ///
    /// **`vals` must be `facts::check(prog, w).vals[fi]` with `f == &prog.functions[fi]`, computed
    /// in this process** (the same convention as `segs`), never taken from the certificate. Only
    /// their length is checked: DERIVE source 4 (start-value facts from `vals`) is not active
    /// (P1 12-16 10:57: no `rule_sound` behind AX_FACT yet, measured gain 0).
    pub fn check_mach(ar: &mut Arena, f: &SsaFunction, vals: &[crate::witness::ValFact], segs: &[Segment], cert: &Cert, abi: &Abi) -> u8 {
        let code = check_mach_listed(ar, f, vals, segs, cert, abi);
        if code != VALID {
            code
        } else if arena_facts_ok(ar) && reg_leaves_ok(ar, &abi.reg_roles) && seg_writes_ok(segs, &abi.reg_roles)
            && contract_regs_ok(cert, &abi.reg_roles)
            && typed_ops_ok(ar, f)
        {
            // The arena facts the verdict relies on (LV, StartOb `faEnd`): kids below their
            // node, distinct `Fresh` keys, `len <= MAX_NODES`, every register read leaf of a
            // register role (`reg_leaves_ok`), every operation on operands of its lanes
            // (`typed_ops_ok`), on the final arena, once (not in
            // `check_mach_listed`, which a producer calls per candidate on one growing arena).
            tgt_cover(segs, cert)
        } else {
            REJECT_SIZE
        }
    }

    /// Refusal code of `check_program_cut` when E2 refuses the function's Mach code
    /// (`segprod::produce` returns no segments).
    pub const CUT_NO_SEGMENTS: u8 = 70;
    /// Refusal code of `check_program_cut` when the witness has no certificate for the function,
    /// or its cut labels are not the producer's.
    pub const CUT_NO_CERT: u8 = 71;
    /// Refusal code of `check_program_cut` when the function's entry parameters do not all have
    /// a BEAM argument location the contract format can name (register or process-context x
    /// register).
    pub const CUT_ABI: u8 = 72;
    /// Refusal code of `check_program_cut` when the function takes a literal-pool address the
    /// certified build does not admit (`mach_verify::cert::literal_lea_ok`, the strict route's
    /// reason 69): off x86-64 every one, on x86-64 a literal whose kinds the value proof does not
    /// cover (`lit_admitted` is not 0, for example 82 for one that reaches an exported fun).
    pub const CUT_LITERAL_LEA: u8 = 73;
    /// Refusal code of `check_program_cut` when the function fails the structural checks the
    /// strict route makes (`mach_verify::cert::check_func_struct`: parameter count, labels, frame
    /// parity and size, CSR mask, roots in the frame, frame depth, pinned registers, jump
    /// distance, register classes; CUT-STRUCT-UNCHECKED): the native step reads them.
    pub const CUT_STRUCT: u8 = 74;
    /// Refusal code of `check_program_cut` when the program header is not the lowered program's:
    /// a selected function's id or arity is not its source function's (the strict route's reason
    /// 52), or the program has `CUT_MAX_FUNCS` functions or more.
    pub const CUT_HEADER: u8 = 75;
    /// Refusal code of `check_program_cut` when an export names a function out of range or calls
    /// it with an arity other than its entry block's parameter count (the strict route's reason 68,
    /// ENTRY-LINK).
    pub const CUT_EXPORT_ARITY: u8 = 76;
    /// Refusal code of `check_program_cut` when a call's exception may not leave the function that
    /// made it: no folded check after the call, a callee that may raise, and not a BIF's answer
    /// returned as it is (`mach_verify::segprod::calls_checked`, CALL-PROP-CHECK). Read over the whole
    /// program, after every function is accepted. 77 is taken (`CUT_LITERAL_UNLINKED`).
    pub const CUT_CALL_PROP: u8 = 78;
    /// `check_program_cut` refuses programs of this many functions or more (`CUT_HEADER`): the
    /// first function id reserved for the native runtime thunks
    /// (`abi_names::native_thunk::NativeThunk::FIRST_FUNC_ID`), so no program function id is a
    /// thunk's (the asserted equality below keeps the two together).
    pub const CUT_MAX_FUNCS: usize = 4294967271;
    const _: () = assert!(CUT_MAX_FUNCS == crate::abi_names::native_thunk::NativeThunk::FIRST_FUNC_ID as usize);
    /// Refusal code of `check_program_cut` when the checked arena has a literal address
    /// (`Node::Literal(n)`) the function's code never takes (`lit_leaves_ok`, LITS-IN).
    pub const CUT_LITERAL_UNLINKED: u8 = 77;

    /// Do all `nparams` BEAM arguments have an entry location the contract format names (one of
    /// `ri.args`, else an x-register word of the process context)?
    pub fn cut_args_fit(target: crate::Target, nparams: usize) -> bool {
        let ri = crate::mach::reg_info(target);
        nparams <= ri.args.len() + crate::abi::CTX_X_REG_COUNT
    }

    /// The entry location of BEAM argument `i` (`mach::arg_loc`) when `cut_args_fit`: one of
    /// `ri.args`, else an x-register word of the process context.
    pub fn cut_arg_loc(ri: &crate::mach::RegInfo, i: usize) -> MachLoc {
        let n = ri.args.len();
        if i < n {
            MachLoc::Reg(ri.args[i] as u32)
        } else {
            MachLoc::CtxWord((crate::abi::CTX_OFF_X_REGS + 8 * ((i - n) as i32)) as u32)
        }
    }

    /// The `Abi` `check_program_cut` checks `mf` (whose SSA entry block has `nparams` parameters,
    /// `cut_args_fit`) under: the BEAM argument locations, the program's atom table, the
    /// heap-top register and the function's stack region (its frame and the encoder's slack
    /// below the entry stack pointer, the return address above).
    /// Constant tuples (arity `1..=4`) of immediate literals (`Atom`, `Nil`, `Small`) in `lits`,
    /// encoded as target immediate words.
    fn lit_immed_word(node: &crate::ssa::LitNode) -> Option<u64> {
        use crate::abi::{encode_atom, encode_small, TERM_NIL};
        use crate::ssa::LitNode;
        match node {
            LitNode::Atom(id) => Some(encode_atom(*id)),
            LitNode::Nil => Some(TERM_NIL),
            LitNode::Small(n) => encode_small(*n),
            _ => None,
        }
    }

    fn collect_tuple_words(lits: &[crate::ssa::LitNode], ch: &[u32]) -> Option<Vec<u64>> {
        if ch.is_empty() || ch.len() > 4 {
            return None;
        }
        let mut ws = Vec::new();
        let mut ok = true;
        let mut j = 0usize;
        while j < ch.len() && ok {
            let ci = ch[j] as usize;
            if ci < lits.len() {
                match lit_immed_word(&lits[ci]) {
                    Some(w) => ws.push(w),
                    None => ok = false,
                }
            } else {
                ok = false;
            }
            j += 1;
        }
        if ok {
            Some(ws)
        } else {
            None
        }
    }

    fn lit_tuple_at(lits: &[crate::ssa::LitNode], idx: usize) -> Option<Vec<u64>> {
        match &lits[idx] {
            crate::ssa::LitNode::Tuple(ch) => collect_tuple_words(lits, ch),
            _ => None,
        }
    }

    pub fn collect_lit_tuples(lits: &[crate::ssa::LitNode]) -> Vec<(u32, Vec<u64>)> {
        let mut out = Vec::new();
        let mut idx = 0usize;
        while idx < lits.len() {
            if idx > u32::MAX as usize {
                break;
            }
            match lit_tuple_at(lits, idx) {
                Some(ws) => {
                    out.push((idx as u32, ws));
                }
                None => {}
            }
            idx += 1;
        }
        out
    }

    pub fn cut_abi(target: crate::Target, names: &[String], frame_size: u32, nparams: usize, saved_csr_mask: u8) -> Abi {
        cut_abi_lits(target, names, frame_size, nparams, saved_csr_mask, Vec::new())
    }

    pub fn cut_abi_lits(
        target: crate::Target,
        names: &[String],
        frame_size: u32,
        nparams: usize,
        saved_csr_mask: u8,
        lit_tuples: Vec<(u32, Vec<u64>)>,
    ) -> Abi {
        let ri = crate::mach::reg_info(target);
        let args: &[u8] = ri.args;
        let n = args.len();
        let mut arg_locs = Vec::new();
        let mut i = 0;
        while i < nparams {
            if i < n {
                arg_locs.push(MachLoc::Reg(args[i] as u32));
            } else {
                arg_locs.push(MachLoc::CtxWord((crate::abi::CTX_OFF_X_REGS + 8 * ((i - n) as i32)) as u32));
            }
            i += 1;
        }
        Abi {
            arg_locs,
            names: names.to_vec(),
            heap_reg: ri.heap as u32,
            stack_lo: frame_size as i64 + ri.stack_slack as i64,
            stack_hi: 8,
            csr_slots: csr_slots_of(saved_csr_mask),
            reg_roles: crate::mach_verify::segprod::reg_roles(target),
            lit_tuples,
        }
    }

    /// **CUT-SWITCH**: the certified build's Route B acceptance of the selected program `mach`
    /// (of the lowered program `low`). For every function `fi`, its segments are made **here**,
    /// by E2 (`mach_verify::segprod::produce`) from `mach.functions[fi]`, never taken from the
    /// witness (RULES.md, E2-ROOM wiring gate); the untrusted certificate `certs[fi]` chooses which
    /// block labels are cuts and must name exactly the ones the producer took, and `check_mach` must return `VALID`.
    ///
    /// `(fi, code)` of the first function refused (`code` a `check_mach` code or one of
    /// `CUT_LITERAL_LEA` / `CUT_LITERAL_UNLINKED` / `CUT_STRUCT` / `CUT_NO_SEGMENTS` / `CUT_NO_CERT` / `CUT_ABI` / `CUT_HEADER` /
    /// `CUT_EXPORT_ARITY` / `CUT_CALL_PROP`); `(n, VALID)` when all `n` are accepted.
    pub fn check_program_cut(
        low: &crate::lower_rt::LowProgram,
        target: crate::Target,
        mach: &crate::mach::PhysMachProgram,
        certs: &[Cert],
    ) -> (usize, u8) {
        let n = mach.functions.len();
        if low.functions.len() != n {
            return (0, CUT_NO_SEGMENTS);
        }
        // The producer's signatures (`segprod::produce`'s `sigs`: T7 / T8 call arity, T14
        // `MakeFun`'s closure arity): each function's parameter count is the source function's
        // own (`entry_params`), and the selected program must say the same, else `CUT_ABI`
        // (B 12-18 05:11: `nparams` alone is the machine's claim).
        let mut sigs = Vec::new();
        let mut k = 0;
        let mut bad = n;
        while k < n {
            let np = entry_params(&low.functions[k].ssa);
            if bad == n && mach.functions[k].nparams as usize != np {
                bad = k;
            }
            sigs.push((np as u32, mach.functions[k].nrets));
            k += 1;
        }
        if bad < n {
            return (bad, CUT_ABI);
        }
        let hdr = cut_header(low, mach);
        if hdr.1 != VALID {
            return hdr;
        }
        let mut fi = 0;
        let mut code = VALID;
        while fi < n && code == VALID {
            code = check_function_cut(low, target, mach, certs, &sigs, fi);
            if code == VALID {
                fi += 1;
            }
        }
        if code != VALID {
            return (fi, code);
        }
        cut_calls(low, target, mach)
    }

    /// `check_program_cut`'s last check, CALL-PROP-CHECK: `(n, VALID)`, or the first function with a
    /// call whose exception may not leave it (`CUT_CALL_PROP`).
    pub fn cut_calls(low: &crate::lower_rt::LowProgram, target: crate::Target, mach: &crate::mach::PhysMachProgram) -> (usize, u8) {
        let fi = crate::mach_verify::segprod::calls_checked(low, mach, target);
        if fi < mach.functions.len() {
            (fi, CUT_CALL_PROP)
        } else {
            (fi, VALID)
        }
    }

    /// `check_program_cut`'s program header checks, all fail-closed: fewer than `CUT_MAX_FUNCS`
    /// functions; each selected function has its source function's id, arity and number of results (`CUT_HEADER`);
    /// each export names a function of the program and has its entry block's parameter count as
    /// arity (`CUT_EXPORT_ARITY`). `(fi, code)` of the first refusal, `(0, VALID)` when all hold.
    pub fn cut_header(low: &crate::lower_rt::LowProgram, mach: &crate::mach::PhysMachProgram) -> (usize, u8) {
        let n = mach.functions.len();
        if n >= CUT_MAX_FUNCS {
            return (0, CUT_HEADER);
        }
        let mut fi = 0;
        let mut ok = true;
        while fi < n && fi < low.functions.len() && ok {
            ok = cut_header_fn_ok(&low.functions[fi].ssa, &mach.functions[fi]);
            if ok {
                fi += 1;
            }
        }
        if !ok {
            return (fi, CUT_HEADER);
        }
        let mut e = 0;
        let mut at = 0;
        let mut good = true;
        while e < low.exports.len() && good {
            let (_, _, a, fid) = low.exports[e];
            at = fid.0 as usize;
            good = export_arity_ok(low, n, at, a);
            e += 1;
        }
        if good {
            (0, VALID)
        } else {
            (at, CUT_EXPORT_ARITY)
        }
    }

    /// An export of arity `a` naming function `k` of the `n`: `k` is in range and `a` is the
    /// entry block's parameter count of its source function.
    pub fn export_arity_ok(low: &crate::lower_rt::LowProgram, n: usize, k: usize, a: u32) -> bool {
        if k < n && k < low.functions.len() {
            a as usize == entry_params(&low.functions[k].ssa)
        } else {
            false
        }
    }

    /// The selected function `mf` has its source function `f`'s id, arity and number of results (CUT-NRETS:
    /// `nrets` is what the producer's `sigs` gives a call of it as results, else only the machine's claim).
    pub fn cut_header_fn_ok(f: &SsaFunction, mf: &crate::mach::PhysMachFunction) -> bool {
        mf.id == f.id && mf.arity == f.arity && mf.nrets as usize == f.ret_types.len()
    }

    /// The number of parameters of `f`'s entry block (0 without blocks).
    pub fn entry_params(f: &SsaFunction) -> usize {
        if f.blocks.is_empty() {
            0
        } else {
            f.blocks[0].params.len()
        }
    }

    /// Are the certificate's cut labels (first components of `cuts`) exactly the producer's
    /// `labels`, in order?
    pub fn cut_labels_match(cuts: &[(u32, u32)], labels: &[u32]) -> bool {
        if cuts.len() != labels.len() {
            return false;
        }
        let mut same = true;
        let mut i = 0;
        while i < cuts.len() {
            same &= cuts[i].0 == labels[i];
            i += 1;
        }
        same
    }

    /// `check_program_cut` on function `fi`: `VALID` or its refusal code.
    pub fn check_function_cut(
        low: &crate::lower_rt::LowProgram,
        target: crate::Target,
        mach: &crate::mach::PhysMachProgram,
        certs: &[Cert],
        sigs: &[(u32, u32)],
        fi: usize,
    ) -> u8 {
        let f = &low.functions[fi].ssa;
        let mf = &mach.functions[fi];
        if fi >= certs.len() {
            return CUT_NO_CERT;
        }
        if !crate::mach_verify::cert::literal_lea_ok(low, target, mf) {
            return CUT_LITERAL_LEA;
        }
        match crate::mach_verify::cert::check_func_struct(low, fi, target, mf) {
            Ok(()) => {}
            Err(_) => return CUT_STRUCT,
        }
        let cert = &certs[fi];
        let mut ar = Arena::new();
        let out = match crate::mach_verify::segprod::produce(&mut ar, mf, target, f.blocks.len(), &cert.cut.cuts, sigs, &low.atom_table) {
            Ok(out) => out,
            Err(_) => return CUT_NO_SEGMENTS,
        };
        if !cut_labels_match(&cert.cut.cuts, &out.cut_labels) {
            return CUT_NO_CERT;
        }
        let nparams = entry_params(f);
        if !cut_args_fit(target, nparams) {
            return CUT_ABI;
        }
        let abi = cut_abi_lits(target, &low.atom_table, mf.frame_size, nparams, mf.saved_csr_mask, collect_lit_tuples(&low.literals));
        // No value facts from outside: every value starts as `Any` (the witness's type facts are
        // not taken on this route). CHECKMACH-VALS-FROM-FACTS: when source 4 (value facts) is
        // active again, this must become the verified `facts::check(..).vals[fi]` of `f`, never
        // facts from the witness.
        let mut vals: Vec<crate::witness::ValFact> = Vec::new();
        vals.resize(f.val_types.len(), crate::witness::ValFact::Any);
        let code = check_mach(&mut ar, f, &vals, &out.segs, cert, &abi);
        if code != VALID {
            return code;
        }
        // On the final arena, like `check_mach`'s own `arena_facts_ok`; here because only this
        // function has the Mach code.
        if !lit_leaves_ok(&ar, &crate::mach_verify::cert::literal_leas(mf)) {
            return CUT_LITERAL_UNLINKED;
        }
        VALID
    }

    /// The listed paths only (format, entry and each listed path's walk), **not a verdict**: a
    /// producer probing one candidate path at a time uses it; acceptance is `check_mach`.
    /// `vals`: as `check_mach`'s (verified `facts::check` values of `f`, in-process).
    pub fn check_mach_listed(ar: &mut Arena, f: &SsaFunction, vals: &[crate::witness::ValFact], segs: &[Segment], cert: &Cert, abi: &Abi) -> u8 {
        let c = &cert.cut;
        let n = c.cuts.len();
        // Cut indices are `u32` (`find_cut`, `path_of_cut`): more cuts than `u32::MAX` could alias
        // two cuts. Refused here, on the checked side (fail-closed; CUTS-U32), not left to the
        // decoder or to what produced the certificate.
        if (n as u64) > (u32::MAX as u64) {
            return CC_FORMAT;
        }
        if vals.len() != f.val_types.len() {
            return CC_FORMAT;
        }
        if segs.len() != n
            || cert.contracts.len() != n
            || cert.cut_rank.len() != n
            || cert.paths.len() != c.paths.len()
            || f.blocks.is_empty()
        {
            return CC_FORMAT;
        }
        if c.inv.len() != n {
            return CC_FORMAT;
        }
        let mut i = 0;
        let mut code = VALID;
        while i < n && code == VALID {
            if (c.cuts[i].1 as usize) >= f.blocks.len() || (i > 0 && c.cuts[i - 1].0 >= c.cuts[i].0) {
                code = CC_FORMAT;
            } else if !c.inv[i].facts.is_empty() {
                // A cut's value facts come from the (untrusted) certificate and nothing here
                // checks them against the verified `facts::check` result (Route A's `facts_ok`),
                // nor at the paths that end at the cut; `start_facts` would read them as path
                // literals. Refused until they are checked (fail-closed; no producer emits them).
                code = CC_FORMAT;
            } else if !check_segment(ar, &segs[i]) {
                code = CC_STRUCTURE;
            } else if !locs_sorted(&cert.contracts[i])
                || !locs_named(f, &cert.contracts[i])
                || !locs_in_stack(abi, &cert.contracts[i])
                || (c.cuts[i].1 == 0 && c.cuts[i].0 != 0 && !label0_ok(f, &cert.contracts[i]))
            {
                code = CC_FORMAT;
            }
            i += 1;
        }
        if code != VALID {
            return code;
        }
        let entry = find_cut(&c.cuts, 0);
        if entry == NONE || c.cuts[entry as usize].1 != 0 || !entry_ok(f, &cert.contracts[entry as usize], abi) {
            return CC_ENTRY;
        }

        let mut size: u64 = 0;
        let mut s = 0;
        while s < n {
            size += seg_work(&segs[s]);
            s += 1;
        }
        let mut b = 0;
        while b < f.blocks.len() {
            size += f.blocks[b].instrs.len() as u64 + 1;
            b += 1;
        }
        let budget = MAX_WORK_FACTOR.saturating_mul(size);
        let bifs = bif_keys(f, abi);
        let mut work: u64 = 0;
        let mut p = 0;
        while p < c.paths.len() && code == VALID {
            code = path_code(ar, f, segs, cert, p, budget, &bifs, abi, &mut work);
            p += 1;
        }
        // An overflowed arena interns every new node as node 0, so node equality (and every
        // walk above, accept or reject) means nothing: fail closed, as `certcheck::check` does.
        if ar.overflow {
            code = REJECT_SIZE;
        }
        code
    }

    /// Whether the arm sequence `arms` drives segment `s` from step 0 exactly to an end: an
    /// `End` step, or the failure exit of a fallible `Float` step (arm 1), consuming every arm
    /// (one per `Branch` and per fallible `Float`, as `next_event` does). `s` passed
    /// `check_segment` (step indices increase), so the walk terminates.
    fn arms_reach_end(s: &Segment, arms: &[u32]) -> bool {
        let mut step = 0usize;
        let mut k = 0usize;
        let mut ok = true;
        let mut done = false;
        while ok && !done {
            if step >= s.steps.len() {
                ok = false;
            } else {
                let stp = &s.steps[step];
                match &stp.kind {
                    StepKind::Branch { then_step, else_step, .. } => {
                        if k >= arms.len() || arms[k] > 1 {
                            ok = false;
                        } else {
                            step = if arms[k] == 0 { *then_step as usize } else { *else_step as usize };
                            k += 1;
                        }
                    }
                    StepKind::Float => {
                        if stp.fails != NONE {
                            if k >= arms.len() || arms[k] > 1 {
                                ok = false;
                            } else {
                                if arms[k] == 1 {
                                    done = true;
                                } else {
                                    step = stp.next as usize;
                                }
                                k += 1;
                            }
                        } else {
                            step = stp.next as usize;
                        }
                    }
                    StepKind::End => {
                        done = true;
                    }
                    _ => {
                        step = stp.next as usize;
                    }
                }
            }
        }
        ok && k == arms.len()
    }

    fn is_barrier(k: &StepKind) -> bool {
        match k {
            StepKind::Barrier { .. } => true,
            _ => false,
        }
    }

    /// Whether `pre` is a prefix of `xs`.
    fn is_prefix(pre: &[u32], xs: &[u32]) -> bool {
        let mut ok = pre.len() <= xs.len();
        let mut i = 0;
        while ok && i < pre.len() {
            ok = pre[i] == xs[i];
            i += 1;
        }
        ok
    }

    /// Does segment `s` have a call with an exception handler (`Barrier` with `exit`)?
    fn has_handler(s: &Segment) -> bool {
        let mut found = false;
        let mut k = 0;
        while k < s.steps.len() && !found {
            found = handler_step(&s.steps[k]);
            k += 1;
        }
        found
    }

    /// Is `stp` a call with an exception handler? (Loop-free so Aeneas can join the `&&`.)
    fn handler_step(stp: &SymStep) -> bool {
        is_barrier(&stp.kind) && stp.exit != NONE
    }

    /// Is path `p` of `c` a one-block path starting at cut `ci`? (Loop-free, as above.)
    fn path_of_cut(c: &CutCert, p: usize, ci: usize) -> bool {
        let pc = &c.paths[p];
        pc.g_blocks.len() == 1 && find_cut(&c.cuts, pc.g_blocks[0]) == ci as u32
    }

    /// **Target coverage, fail-closed**: for every segment (cut) the paths starting there take
    /// arm sequences that each drive the segment to an end, no two the same, and at every choice
    /// a path makes (a `Branch` or a fallible `Float`), the other arm is the prefix of some
    /// listed path of the same segment. So the listed paths are exactly the segment's arm tree:
    /// every target path is checked (an infeasible one too, refuted by its own decisions). A call
    /// step with an exception handler (`Barrier` whose `exit` is set) is refused: its handler
    /// edge is no arm the walk follows.
    fn tgt_cover(segs: &[Segment], cert: &Cert) -> u8 {
        let c = &cert.cut;
        let mut code = VALID;
        // A call with an exception handler (`Barrier` with `exit`): the walk does not follow the
        // handler edge, so that target path would be unchecked. Refused until exception
        // propagation is related (fail-closed).
        let mut si = 0;
        while si < segs.len() && code == VALID {
            if has_handler(&segs[si]) {
                code = CC_COVER;
            }
            si += 1;
        }
        let mut ci = 0;
        while ci < segs.len() && code == VALID {
            // The paths of cut `ci`.
            let mut mine: Vec<usize> = Vec::new();
            let mut p = 0;
            while p < c.paths.len() {
                if path_of_cut(c, p, ci) {
                    mine.push(p);
                }
                p += 1;
            }
            if mine.is_empty() {
                code = CC_COVER;
            }
            let mut i = 0;
            while i < mine.len() && code == VALID {
                let arms = &c.paths[mine[i]].g_arms;
                if !arms_reach_end(&segs[ci], arms) {
                    code = CC_COVER;
                }
                // No duplicate.
                let mut j = i + 1;
                while j < mine.len() && code == VALID {
                    if c.paths[mine[j]].g_arms == *arms {
                        code = CC_COVER;
                    }
                    j += 1;
                }
                // Every sibling arm is listed.
                let mut d = 0;
                while d < arms.len() && code == VALID {
                    let mut sib: Vec<u32> = Vec::new();
                    let mut t = 0;
                    while t < d {
                        sib.push(arms[t]);
                        t += 1;
                    }
                    sib.push(1 - arms[d]);
                    let mut found = false;
                    let mut q = 0;
                    while q < mine.len() && !found {
                        found = is_prefix(&sib, &c.paths[mine[q]].g_arms);
                        q += 1;
                    }
                    if !found {
                        code = CC_COVER;
                    }
                    d += 1;
                }
                i += 1;
            }
            ci += 1;
        }
        code
    }

    /// Path `p`: its start cut, its work charged before the walk, then the walk.
    fn path_code(ar: &mut Arena, f: &SsaFunction, segs: &[Segment], cert: &Cert, p: usize, budget: u64, bifs: &[(u32, u32, usize)], abi: &Abi, work: &mut u64) -> u8 {
        let pc = &cert.cut.paths[p];
        if pc.g_blocks.len() != 1 {
            return CC_FORMAT;
        }
        let ci = find_cut(&cert.cut.cuts, pc.g_blocks[0]);
        if ci == NONE {
            return CC_FORMAT;
        }
        *work += seg_work(&segs[ci as usize]) + walk_work(f, &pc.f_blocks);
        if *work > budget {
            return CC_WORK;
        }
        let code = path(ar, f, segs, cert, p, ci as usize, bifs, abi, work);
        if code == VALID && *work > budget {
            CC_WORK
        } else {
            code
        }
    }

    /// Look up the entry value id aliased to `v`, or `NONE` if overwritten by an intervening def.
    fn resolve_alias(aliases: &[(u32, u32)], v: u32) -> u32 {
        let mut i = aliases.len();
        while i > 0 {
            i -= 1;
            if aliases[i].0 == v {
                return aliases[i].1;
            }
        }
        v
    }

    /// Check whether `st.tags` already holds `(w, tag)`.
    fn has_tag_fact(tags: &[(u32, u64)], w: u32, tag: u64) -> bool {
        let mut i = 0;
        while i < tags.len() {
            if tags[i].0 == w && tags[i].1 == tag {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Find the term node in `st.terms` for entry `Node::Val(orig_v)` and record a primary tag
    /// (and optional minimum boxed tuple word size `min_sz`) proved by `SafeFrom`.
    fn record_must_tag_node(ar: &Arena, st: &mut MState, found: u32, tag: u64, min_sz: i64) {
        if found == NONE || !contains(&st.terms, found) || raw_word(ar, st, found) {
            return;
        }
        if !has_tag_fact(&st.tags, found, tag) {
            st.tags.push((found, tag));
        }
        if min_sz > 0 && size_of_obj(&st.sizes, found) < min_sz {
            st.sizes.push((found, min_sz));
        }
    }

    fn record_must_tag(ar: &Arena, st: &mut MState, orig_v: u32, tag: u64, min_sz: i64) {
        if orig_v == NONE {
            return;
        }
        if (orig_v as usize) < st.raw.len() && st.raw[orig_v as usize] {
            return;
        }
        let mut found: u32 = NONE;
        let mut i = 0;
        while i < st.terms.len() {
            let w = st.terms[i];
            if let Node::Val(u) = ar.get(w) {
                if u == orig_v {
                    found = w;
                    break;
                }
            }
            i += 1;
        }
        if found == NONE {
            return;
        }
        if !has_tag_fact(&st.tags, found, tag) {
            st.tags.push((found, tag));
        }
        if min_sz > 0 && size_of_obj(&st.sizes, found) < min_sz {
            st.sizes.push((found, min_sz));
        }
    }

    /// Derive primary-tag and lower-bound tuple-size facts from source instructions that must
    /// execute from `start_blk` before any branch, call, throw, or halt (`SafeFrom`).
    pub(super) fn src_must_facts(ar: &Arena, f: &SsaFunction, st: &mut MState, start_blk: usize) {
        src_must_facts_from(ar, f, st, start_blk, Vec::new());
    }

    fn src_must_facts_from(ar: &Arena, f: &SsaFunction, st: &mut MState, start_blk: usize, mut aliases: Vec<(u32, u32)>) {
        let mut blk = start_blk;
        let mut idx = 0usize;
        let mut steps = 0usize;
        let mut jumps = 0usize;
        let mut done = false;
        while !done && blk < f.blocks.len() && steps < 256 && jumps < 64 {
            let b = &f.blocks[blk];
            if idx < b.instrs.len() {
                steps += 1;
                match &b.instrs[idx] {
                    SsaInstr::TupleGet { dst, tuple, idx: tidx } => {
                        let ov = resolve_alias(&aliases, tuple.0);
                        let min_sz: i64 = (*tidx as i64) + 2;
                        record_must_tag(ar, st, ov, crate::abi::TAG_PRIMARY_BOXED, min_sz);
                        aliases.push((dst.0, NONE));
                    }
                    SsaInstr::ConsHead { dst, list } => {
                        let ov = resolve_alias(&aliases, list.0);
                        record_must_tag(ar, st, ov, crate::abi::TAG_PRIMARY_LIST, 0);
                        aliases.push((dst.0, NONE));
                    }
                    SsaInstr::ConsTail { dst, list } => {
                        let ov = resolve_alias(&aliases, list.0);
                        record_must_tag(ar, st, ov, crate::abi::TAG_PRIMARY_LIST, 0);
                        aliases.push((dst.0, NONE));
                    }
                    SsaInstr::RedsCheck { .. }
                    | SsaInstr::HeapCheck { .. }
                    | SsaInstr::Line { .. } => {}
                    SsaInstr::ConstSmall { dst, .. }
                    | SsaInstr::ConstAtom { dst, .. }
                    | SsaInstr::ConstNil { dst }
                    | SsaInstr::ConstFloatBits { dst, .. }
                    | SsaInstr::ConstLiteral { dst, .. }
                    | SsaInstr::BoxI64 { dst, .. }
                    | SsaInstr::MakeTuple { dst, .. }
                    | SsaInstr::MakeCons { dst, .. } => {
                        aliases.push((dst.0, NONE));
                    }
                    _ => done = true,
                }
                idx += 1;
            } else {
                match &b.term {
                    SsaTerm::Jump { target, args } => {
                        let tb = target.0 as usize;
                        if tb >= f.blocks.len() {
                            done = true;
                        } else {
                            let next_params = &f.blocks[tb].params;
                            if next_params.len() != args.len() {
                                done = true;
                            } else {
                                let mut resolved: Vec<u32> = Vec::new();
                                let mut i = 0;
                                while i < next_params.len() {
                                    resolved.push(resolve_alias(&aliases, args[i].0));
                                    i += 1;
                                }
                                let mut j = 0;
                                while j < next_params.len() {
                                    aliases.push((next_params[j].0, resolved[j]));
                                    j += 1;
                                }
                                blk = tb;
                                idx = 0;
                                jumps += 1;
                            }
                        }
                    }
                    _ => done = true,
                }
            }
        }
    }

    struct SmfCur {
        bi: usize,
        idx: usize,
        dec: usize,
        bar: usize,
        done: bool,
        env: Vec<u32>,
    }

    fn smf_cur_init(ar: &Arena, f: &SsaFunction, st: &MState, start_blk: usize, pc: &crate::certfmt::PathCert) -> SmfCur {
        let mut env = Vec::new();
        env.resize(f.val_types.len(), NONE);
        let mut i = 0;
        while i < st.terms.len() {
            let w = st.terms[i];
            if let Node::Val(u) = ar.get(w) {
                if (u as usize) < env.len() {
                    env[u as usize] = w;
                }
            }
            i += 1;
        }
        let done = pc.f_blocks.is_empty() || pc.f_blocks[0] as usize != start_blk || start_blk >= f.blocks.len() || f.val_types.len() >= NONE as usize;
        SmfCur { bi: 0, idx: 0, dec: 0, bar: 0, done, env }
    }

    fn is_branch_event(ev: &Ev) -> bool {
        match ev {
            Ev::Branch { .. } | Ev::Barrier { .. } => true,
            _ => false,
        }
    }

    /// Skip target-only boundary barriers and bind the next paired barrier's results into `smf.env`
    /// when its barrier opcode matches `want_op`.
    /// Returns `0` = bound and advance, `1` = pause (waiting for barrier event), `2` = mismatch/done.
    fn smf_bind_barrier_one(ps: &P, smf: &mut SmfCur, want_op: u32, dst: crate::ssa::ValId) -> u8 {
        while smf.bar < ps.bars.len() && barrier_is_boundary(ps.bars[smf.bar].op) {
            smf.bar += 1;
        }
        if smf.bar >= ps.bars.len() {
            return 1;
        }
        if ps.bars[smf.bar].op != want_op || ps.bars[smf.bar].results.len() != 1 {
            return 2;
        }
        let res = ps.bars[smf.bar].results[0];
        if (dst.0 as usize) < smf.env.len() {
            smf.env[dst.0 as usize] = res;
        }
        smf.bar += 1;
        0
    }

    fn smf_bind_barrier_many(ps: &P, smf: &mut SmfCur, want_op: u32, dsts: &[crate::ssa::ValId]) -> u8 {
        while smf.bar < ps.bars.len() && barrier_is_boundary(ps.bars[smf.bar].op) {
            smf.bar += 1;
        }
        if smf.bar >= ps.bars.len() {
            return 1;
        }
        if ps.bars[smf.bar].op != want_op || ps.bars[smf.bar].results.len() != dsts.len() {
            return 2;
        }
        let mut i = 0;
        while i < dsts.len() {
            let u = dsts[i].0 as usize;
            let res = ps.bars[smf.bar].results[i];
            if u < smf.env.len() {
                smf.env[u] = res;
            }
            i += 1;
        }
        smf.bar += 1;
        0
    }

    fn env_get(env: &[u32], u: usize) -> u32 {
        if u < env.len() {
            env[u]
        } else {
            NONE
        }
    }

    fn node_orig_val(ar: &Arena, w: u32) -> u32 {
        if w != NONE {
            match ar.get(w) {
                Node::Val(orig_u) => orig_u,
                _ => NONE,
            }
        } else {
            NONE
        }
    }

    fn smf_take_branch(
        ar: &mut Arena,
        f: &SsaFunction,
        pc: &crate::certfmt::PathCert,
        st: &mut MState,
        smf: &mut SmfCur,
        next_blk: usize,
        next_args: &[crate::ssa::ValId],
    ) -> bool {
        if smf.bi + 1 >= pc.f_blocks.len() || pc.f_blocks[smf.bi + 1] as usize != next_blk || next_blk >= f.blocks.len() {
            smf.done = true;
            false
        } else {
            let prm = &f.blocks[next_blk].params;
            if prm.len() != next_args.len() {
                smf.done = true;
                false
            } else {
                let mut vals: Vec<u32> = Vec::new();
                let mut ai = 0;
                while ai < next_args.len() {
                    let u = next_args[ai].0 as usize;
                    vals.push(env_get(&smf.env, u));
                    ai += 1;
                }
                let mut init_aliases: Vec<(u32, u32)> = Vec::new();
                let mut ei = 0usize;
                while ei < smf.env.len() {
                    let w = smf.env[ei];
                    let mapped = node_orig_val(ar, w);
                    if mapped != ei as u32 {
                        init_aliases.push((ei as u32, mapped));
                    }
                    ei += 1;
                }
                let mut pi = 0;
                while pi < prm.len() {
                    let w = vals[pi];
                    let mapped = node_orig_val(ar, w);
                    init_aliases.push((prm[pi].0, mapped));
                    if (prm[pi].0 as usize) < smf.env.len() {
                        smf.env[prm[pi].0 as usize] = w;
                    }
                    pi += 1;
                }
                smf.dec += 1;
                smf.bi += 1;
                smf.idx = 0;
                src_must_facts_from(ar, f, st, next_blk, init_aliases);
                true
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn maybe_advance_smf(
        code: u8,
        is_branch_ev: bool,
        ar: &Arena,
        f: &SsaFunction,
        pc: &crate::certfmt::PathCert,
        px: &crate::certfmt::PathExt,
        ps: &P,
        st: &mut MState,
        smf: &mut SmfCur,
        work: &mut u64,
    ) {
        if code == VALID {
            if is_branch_ev && !smf.done {
                let n = ar.nodes.len();
                let mut ar_smf = ar.snapshot();
                advance_smf_after_branch(&mut ar_smf, f, pc, px, ps, st, smf, work);
                let mut i = 0;
                while i < smf.env.len() {
                    let w = smf.env[i];
                    if w != NONE && (w as usize) >= n {
                        smf.env[i] = NONE;
                    }
                    i += 1;
                }
            }
        }
    }

    fn record_smf_must_tag(ar: &Arena, st: &mut MState, env: &[u32], ins: &SsaInstr) {
        match ins {
            SsaInstr::TupleGet { tuple, idx: tidx, .. } => {
                let w = env_get(env, tuple.0 as usize);
                record_must_tag_node(ar, st, w, crate::abi::TAG_PRIMARY_BOXED, (*tidx as i64) + 2);
            }
            SsaInstr::ConsHead { list, .. } | SsaInstr::ConsTail { list, .. } => {
                let w = env_get(env, list.0 as usize);
                record_must_tag_node(ar, st, w, crate::abi::TAG_PRIMARY_LIST, 0);
            }
            _ => {}
        }
    }

    /// Handle no-op checks and paired call barriers (`exc.is_none()`).
    /// Returns `0` = continue, `1` = pause (waiting for barrier event), `2` = done, `3` = fallback to `smf_step_pure`.
    fn smf_try_call(ps: &P, smf: &mut SmfCur, ins: &SsaInstr) -> u8 {
        match ins {
            SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. } | SsaInstr::Line { .. } => {
                smf.idx += 1;
                0
            }
            SsaInstr::CallDirect { dsts, exc, .. } => {
                if exc.is_some() {
                    3
                } else {
                    let r = smf_bind_barrier_many(ps, smf, B_CALL_DIRECT, dsts);
                    if r == 0 {
                        smf.idx += 1;
                    }
                    r
                }
            }
            SsaInstr::CallBif { dst, exc, .. } => {
                if exc.is_some() {
                    3
                } else {
                    let r = smf_bind_barrier_one(ps, smf, B_CALL_BIF, *dst);
                    if r == 0 {
                        smf.idx += 1;
                    }
                    r
                }
            }
            SsaInstr::CallApply { dst, exc, .. } => {
                if exc.is_some() {
                    3
                } else {
                    let r = smf_bind_barrier_one(ps, smf, B_CALL_APPLY, *dst);
                    if r == 0 {
                        smf.idx += 1;
                    }
                    r
                }
            }
            SsaInstr::CallFun { dst, exc, .. } => {
                if exc.is_some() {
                    3
                } else {
                    let r = smf_bind_barrier_one(ps, smf, B_CALL_FUN, *dst);
                    if r == 0 {
                        smf.idx += 1;
                    }
                    r
                }
            }
            _ => 3,
        }
    }

    fn smf_step_pure(ar: &mut Arena, f: &SsaFunction, smf: &mut SmfCur, ins: &SsaInstr) -> u8 {
        let mut uses: Vec<crate::ssa::ValId> = Vec::new();
        crate::ssa::verify::instr_uses(ins, &mut uses);
        let mut args: Vec<u32> = Vec::new();
        let mut missing = false;
        let mut ui = 0;
        while ui < uses.len() && !missing {
            let u = uses[ui].0 as usize;
            let v = env_get(&smf.env, u);
            if v == NONE {
                missing = true;
            } else {
                args.push(v);
                ui += 1;
            }
        }
        if missing {
            2
        } else {
            let isym = instr_sym(ar, f, ins, &args);
            if ar.overflow {
                2
            } else if isym.kind == Kind::Pure && isym.fails == NONE && isym.exit.is_none() {
                let mut di = 0;
                while di < isym.defs.len() {
                    let (d, node) = isym.defs[di];
                    if (d.0 as usize) < smf.env.len() {
                        smf.env[d.0 as usize] = node;
                    }
                    di += 1;
                }
                smf.idx += 1;
                0
            } else {
                2
            }
        }
    }

    /// Advance `smf` over one instruction `ins`, recording any must-tag fact proved by
    /// `TupleGet`/`ConsHead`/`ConsTail` and binding paired barrier results on calls.
    /// Returns `0` = continue, `1` = pause (waiting for barrier event), `2` = done.
    fn smf_step_instr(ar: &mut Arena, f: &SsaFunction, ps: &P, st: &mut MState, smf: &mut SmfCur, ins: &SsaInstr) -> u8 {
        record_smf_must_tag(ar, st, &smf.env, ins);
        let r = smf_try_call(ps, smf, ins);
        if r != 3 {
            r
        } else {
            smf_step_pure(ar, f, smf, ins)
        }
    }

    #[allow(clippy::too_many_arguments, clippy::if_same_then_else)]
    fn advance_smf_after_branch(
        ar: &mut Arena,
        f: &SsaFunction,
        pc: &crate::certfmt::PathCert,
        px: &crate::certfmt::PathExt,
        ps: &P,
        st: &mut MState,
        smf: &mut SmfCur,
        work: &mut u64,
    ) {
        let n0 = ar.nodes.len();
        let mut hops = 0usize;
        let mut steps = 0usize;
        let mut pause = false;
        while !smf.done && !pause && hops < 32 && steps < 1024 {
            if smf.bi >= pc.f_blocks.len() {
                smf.done = true;
            } else {
                let blk = pc.f_blocks[smf.bi] as usize;
                if blk >= f.blocks.len() {
                    smf.done = true;
                } else {
                    let b = &f.blocks[blk];
                    if smf.idx < b.instrs.len() {
                        steps += 1;
                        let ins = &b.instrs[smf.idx];
                        let r = smf_step_instr(ar, f, ps, st, smf, ins);
                        if r == 1 {
                            pause = true;
                        } else if r != 0 {
                            smf.done = true;
                        }
                    } else {
                        match &b.term {
                            SsaTerm::Jump { target, args } => {
                                let next_blk = target.0 as usize;
                                if smf.bi + 1 >= pc.f_blocks.len() || pc.f_blocks[smf.bi + 1] as usize != next_blk || next_blk >= f.blocks.len() {
                                    smf.done = true;
                                } else {
                                    let prm = &f.blocks[next_blk].params;
                                    if prm.len() != args.len() {
                                        smf.done = true;
                                    } else {
                                        let mut vals: Vec<u32> = Vec::new();
                                        let mut ai = 0;
                                        while ai < args.len() {
                                            let u = args[ai].0 as usize;
                                            vals.push(env_get(&smf.env, u));
                                            ai += 1;
                                        }
                                        let mut pi = 0;
                                        while pi < prm.len() {
                                            if (prm[pi].0 as usize) < smf.env.len() {
                                                smf.env[prm[pi].0 as usize] = vals[pi];
                                            }
                                            pi += 1;
                                        }
                                        smf.bi += 1;
                                        smf.idx = 0;
                                        hops += 1;
                                    }
                                }
                            }
                            SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } => {
                                if smf.bi >= pc.f_arms.len() || smf.dec >= px.decisions.len() {
                                    smf.done = true;
                                } else {
                                    let arm = pc.f_arms[smf.bi];
                                    if arm > 1 {
                                        smf.done = true;
                                    } else {
                                        let cond_node = env_get(&smf.env, cond.0 as usize);
                                        if cond_node == NONE {
                                            smf.done = true;
                                        } else if !justifies(ar, ps, px, px.decisions[smf.dec], cond_node, arm == 0, work) {
                                            pause = true;
                                        } else if ar.overflow {
                                            smf.done = true;
                                        } else if !smf_tail_ok(ar, f, n0) {
                                            smf.done = true;
                                        } else {
                                            let took = if arm == 0 {
                                                smf_take_branch(ar, f, pc, st, smf, then_bb.0 as usize, then_args)
                                            } else {
                                                smf_take_branch(ar, f, pc, st, smf, else_bb.0 as usize, else_args)
                                            };
                                            if took {
                                                hops += 1;
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {
                                smf.done = true;
                            }
                        }
                    }
                }
            }
        }
    }

    #[cfg(test)]
    pub(super) fn test_advance_smf_after_branch(
        ar: &mut Arena,
        f: &SsaFunction,
        pc: &crate::certfmt::PathCert,
        px: &crate::certfmt::PathExt,
        st: &mut MState,
        cond_node: u32,
        cond_val: usize,
    ) -> usize {
        let ps = P {
            env: Vec::new(),
            readable: Vec::new(),
            lits: Lits::new(),
            lit_at: Vec::new(),
            lits_ep: Vec::new(),
            bars: Vec::new(),
            next_bar: 0,
            next_pair: 0,
            next_dec: 0,
            step: 0,
            epoch: 0,
            bifs: Vec::new(),
            mem: Vec::new(),
            heap: NONE,
            heap0: NONE,
            room: 0,
            bar_res: Vec::new(),
            decided: Vec::new(),
            term_res: Vec::new(),
            gc_epochs: Vec::new(),
            stack_lo: 0,
            stack_hi: 0,
            alive: Vec::new(),
            moved: Vec::new(),
            past: Vec::new(),
            seed: Vec::new(),
            lit_tuples: Vec::new(),
            src_proj_words: Vec::new(),
            src_projs: Vec::new(),
        };
        let mut smf = smf_cur_init(ar, f, st, 0, pc);
        smf.env[cond_val] = cond_node;
        let mut work = 0u64;
        advance_smf_after_branch(ar, f, pc, px, &ps, st, &mut smf, &mut work);
        smf.bi
    }

    #[cfg(test)]
    pub(super) fn test_record_must_tag_node(ar: &Arena, st: &mut MState, found: u32, tag: u64, min_sz: i64) {
        record_must_tag_node(ar, st, found, tag, min_sz);
    }

    #[cfg(test)]
    pub(super) fn test_advance_smf_with_bars(
        ar: &mut Arena,
        f: &SsaFunction,
        pc: &crate::certfmt::PathCert,
        px: &crate::certfmt::PathExt,
        st: &mut MState,
        bars_in: Vec<(u32, Vec<u32>)>,
        check_val: usize,
    ) -> (u32, bool) {
        let mut bars = Vec::new();
        let mut i = 0;
        while i < bars_in.len() {
            bars.push(Bar {
                op: bars_in[i].0,
                imm: Vec::new(),
                args: Vec::new(),
                results: bars_in[i].1.clone(),
                epoch: 0,
                step: 0,
            });
            i += 1;
        }
        let ps = P {
            env: Vec::new(),
            readable: Vec::new(),
            lits: Lits::new(),
            lit_at: Vec::new(),
            lits_ep: Vec::new(),
            bars,
            next_bar: 0,
            next_pair: 0,
            next_dec: 0,
            step: 0,
            epoch: 0,
            bifs: Vec::new(),
            mem: Vec::new(),
            heap: NONE,
            heap0: NONE,
            room: 0,
            bar_res: Vec::new(),
            decided: Vec::new(),
            term_res: Vec::new(),
            gc_epochs: Vec::new(),
            stack_lo: 0,
            stack_hi: 0,
            alive: Vec::new(),
            moved: Vec::new(),
            past: Vec::new(),
            seed: Vec::new(),
            lit_tuples: Vec::new(),
            src_proj_words: Vec::new(),
            src_projs: Vec::new(),
        };
        let mut smf = smf_cur_init(ar, f, st, 0, pc);
        let mut work = 0u64;
        advance_smf_after_branch(ar, f, pc, px, &ps, st, &mut smf, &mut work);
        (env_get(&smf.env, check_val), smf.done)
    }

    fn path(ar: &mut Arena, f: &SsaFunction, segs: &[Segment], cert: &Cert, pi: usize, ci: usize, bifs: &[(u32, u32, usize)], abi: &Abi, work: &mut u64) -> u8 {
        let heap_reg = abi.heap_reg;
        let c = &cert.cut;
        let pc = &c.paths[pi];
        let px = &cert.paths[pi];
        let k = &cert.contracts[ci];
        let seg = &segs[ci];
        // Target start state from the contract.
        let mut st = MState::new();
        st.unboxed = unboxed_lanes(f);
        st.raw = raw_vals(f);
        st.stack_lo = abi.stack_lo;
        st.heap_reg = abi.heap_reg;
        st.stack_hi = abi.stack_hi;
        st.csr_homes = csr_home_nodes(ar, &abi.csr_slots);
        // `st.terms` starts with the term values `start_loc` binds (LV): a term value no
        // location carries has no word here, so no fact about one is made up.
        let alive0 = start_alive(ar, f, k);
        let mut code = VALID;
        let mut i = 0;
        while i < k.mach_locs.len() && code == VALID {
            code = start_loc(ar, f, &k.mach_locs[i], &mut st, &alive0, work);
            i += 1;
        }
        if code != VALID {
            return code;
        }
        // The contract's memory locations are facts about the entry memory (`mem_read`).
        st.mem_facts = st.mem.len();
        // Bind the heap-top register before the walk, so every epoch's start snapshot holds it.
        if heap_reg != NONE {
            let _ = reg_get(ar, &mut st, heap_reg);
        }
        st.epoch_regs = st.regs.clone();
        let mut ps = P {
            env: Vec::new(),
            readable: Vec::new(),
            lits: Lits::new(),
            lit_at: Vec::new(),
            lits_ep: Vec::new(),
            bars: Vec::new(),
            next_bar: 0,
            next_pair: 0,
            next_dec: 0,
            step: 0,
            epoch: 0,
            bifs: bifs.to_vec(),
            mem: Vec::new(),
            heap: NONE,
            heap0: NONE,
            room: 0,
            bar_res: Vec::new(),
            decided: Vec::new(),
            term_res: Vec::new(),
            gc_epochs: Vec::new(),
            stack_lo: abi.stack_lo,
            stack_hi: abi.stack_hi,
            alive: Vec::new(),
            moved: Vec::new(),
            past: Vec::new(),
            seed: Vec::new(),
            lit_tuples: abi.lit_tuples.clone(),
            src_projs: Vec::new(),
            src_proj_words: Vec::new(),
        };
        ps.alive.push((0, alive0));
        ps.env.resize(f.val_types.len(), NONE);
        ps.readable.resize(f.val_types.len(), false);
        mark_readable(f, k, &mut ps.readable);
        // Start facts: a fixnum fact on a value is the tag-test literal on its word.
        start_facts(ar, &c.inv[ci].facts, &mut ps.lits);
        // Barrier results: `Val(dst)` of the src row each tgt barrier is paired with.
        match paired_results(ar, f, pc, px, &ps.readable) {
            Some(r) => ps.bar_res = r,
            None => return CC_SYNC,
        }
        ps.term_res = term_results(ar, f, &ps.bar_res);
        // Must-run source facts at the cut entry (from `SafeFrom` on the source state).
        if ci < c.cuts.len() {
            src_must_facts(ar, f, &mut st, c.cuts[ci].1 as usize);
        }
        ps.src_projs = src_projs(f, pc, px);
        apply_src_projs(ar, &mut st, &mut ps, NONE);
        let mut smf = smf_cur_init(ar, f, &st, if ci < c.cuts.len() { c.cuts[ci].1 as usize } else { usize::MAX }, pc);
        // 1. The whole tgt walk: barriers get shared results, literals are recorded.
        let mut cur = Cursor { step: 0, choice: 0 };
        let mut end: Option<SegEnd> = None;
        let mut running = true;
        while running && code == VALID {
            let n0 = ar.nodes.len();
            let ev = next_event(ar, seg, &mut st, &pc.g_arms, &mut cur);
            *work += 1;
            let is_branch_ev = is_branch_event(&ev);
            let (c2, e2) = tgt_event(ar, seg, &mut st, &mut ps, &mut cur, ev);
            // A target step makes no source-value node (LV): fail-closed.
            code = step_code(ar, n0, c2);
            maybe_advance_smf(code, is_branch_ev, ar, f, pc, px, &ps, &mut st, &mut smf, work);
            match e2 {
                Some(e) => {
                    end = Some(e);
                    running = false;
                }
                None => {}
            }
        }
        if code != VALID {
            return code;
        }
        if (cur.choice as usize) != pc.g_arms.len() {
            return CC_SYNC;
        }
        ps.epoch = st.epoch;
        ps.mem = st.mem.clone();
        ps.heap = if heap_reg == NONE { NONE } else { reg_get(ar, &mut st, heap_reg) };
        ps.heap0 = if heap_reg == NONE || st.room <= 0 { NONE } else { st.heap0 };
        ps.room = if ps.heap0 == NONE { 0 } else { st.room };
        ps.moved = st.moved.clone();
        ps.past = st.past.clone();
        // 2. The src walk.
        let fo = src_walk(ar, f, cert, ci, px, pc, &mut ps, work);
        let (tb, targs) = match fo {
            SrcOut::Bad(x) => return x,
            SrcOut::Edge(t, a) => (t, a),
            SrcOut::Exit(t) => {
                if ps.next_bar != ps.bars.len() || ps.next_dec != px.decisions.len() || ps.next_pair != px.pairs.len() {
                    return CC_SYNC;
                }
                return match end {
                    Some(e) => {
                        let c = exit_ok(ar, &ps, &t, &e, work);
                        if c == VALID {
                            csr_exit_ok(ar, &mut st, &t)
                        } else {
                            c
                        }
                    }
                    None => CC_END,
                };
            }
            SrcOut::Raise(class, reason) => {
                if ps.next_bar != ps.bars.len() || ps.next_dec != px.decisions.len() || ps.next_pair != px.pairs.len() {
                    return CC_SYNC;
                }
                return match end {
                    Some(e) => {
                        let c = raise_ok(ar, &ps, class, reason, &e, work);
                        if c == VALID {
                            csr_raise_ok(ar, &st)
                        } else {
                            c
                        }
                    }
                    None => CC_END,
                };
            }
        };
        if ps.next_bar != ps.bars.len() || ps.next_dec != px.decisions.len() || ps.next_pair != px.pairs.len() {
            return CC_SYNC;
        }
        // 3. End at a cut.
        let tl = match &end {
            Some(SegEnd::Edge { block, .. }) => *block,
            _ => return CC_END,
        };
        let ec = find_cut(&c.cuts, tl);
        if ec == NONE {
            return CC_END;
        }
        let fb = match pc.end {
            PathEnd::Block(b) => b,
            _ => return CC_END,
        };
        if c.cuts[ec as usize].1 != fb || tb != fb {
            return CC_END;
        }
        if pc.f_blocks.is_empty() && cert.cut_rank[ec as usize] >= cert.cut_rank[ci] {
            return CC_RANK;
        }
        // Bind the end block's parameters.
        let prm = &f.blocks[fb as usize].params;
        if prm.len() != targs.len() {
            return CC_END;
        }
        let mut q = 0;
        while q < prm.len() {
            ps.env[prm[q].0 as usize] = targs[q];
            q += 1;
        }
        let ek = &cert.contracts[ec as usize];
        let mut held: Vec<(u32, u32)> = Vec::new();
        let mut code = VALID;
        let mut i = 0;
        while i < ek.mach_locs.len() && code == VALID {
            code = end_loc(ar, f, &ps, &st, &ek.mach_locs[i], &mut held, work);
            i += 1;
        }
        code
    }

    /// The start state's word at contract location `e.0` (meaning `e.1`).
    fn start_loc(ar: &mut Arena, f: &SsaFunction, e: &(MachLoc, LocMeaning), st: &mut MState, alive: &[u32], work: &mut u64) -> u8 {
        let (l, mng) = e;
        let v = meaning_node(ar, f, mng);
        if v == NONE {
            return CC_UNDEF;
        }
        let lits0 = Lits::new();
        let w = match mng {
            LocMeaning::Val { .. } => wexpand(ar, &lits0, alive, v, 0, work),
            LocMeaning::EntryWord { .. } => v,
        };
        if w == NONE {
            return CC_UNDEF;
        }
        start_term(ar, f, mng, st);
        match l {
            MachLoc::Reg(r) => {
                reg_set(st, *r, w);
                VALID
            }
            _ => match loc_node(ar, l) {
                Some((a, wd)) => {
                    st.mem.push((a, wd, w));
                    VALID
                }
                None => CC_FORMAT,
            },
        }
    }

    /// `unboxed[u]` for each src value: its lane is `I64`, `F64` or `Bool` (`MState.unboxed`).
    fn unboxed_lanes(f: &SsaFunction) -> Vec<bool> {
        let mut v: Vec<bool> = Vec::new();
        let mut i = 0;
        while i < f.val_types.len() {
            let b = match f.val_types[i] {
                crate::ssa::ValType::I64 => true,
                crate::ssa::ValType::F64 => true,
                crate::ssa::ValType::Bool => true,
                crate::ssa::ValType::Term => false,
                crate::ssa::ValType::RawHeapPtr => false,
            };
            v.push(b);
            i += 1;
        }
        v
    }

    /// A location bound to a term value `Val(u)` makes `Val(u)` a term of the start state (once).
    fn start_term(ar: &mut Arena, f: &SsaFunction, mng: &LocMeaning, st: &mut MState) {
        if let LocMeaning::Val { e: ValExpr::Val(u), .. } = mng {
            let ui = *u as usize;
            if ui < f.val_types.len() && f.val_types[ui] == crate::ssa::ValType::Term {
                let x = ar.val(*u);
                if !contains(&st.terms, x) {
                    st.terms.push(x);
                }
            }
        }
    }

    /// Start facts: a fixnum fact on a value is the tag-test literal on its word.
    fn start_facts(ar: &mut Arena, facts: &[(u32, crate::witness::ValFact)], lits: &mut Lits) {
        let mut j = 0;
        while j < facts.len() {
            if fixnum_fact(facts[j].1) {
                fix_lit(ar, facts[j].0, lits);
            }
            j += 1;
        }
    }

    fn fixnum_fact(x: crate::witness::ValFact) -> bool {
        match x {
            crate::witness::ValFact::SmallInt { lo, hi } => lo >= -(1i64 << 59) && hi < (1i64 << 59),
            _ => false,
        }
    }

    fn fix_lit(ar: &mut Arena, u: u32, lits: &mut Lits) {
        let x = ar.val(u);
        let fif = ar.imm(15);
        let t = ar.alu(crate::mach::AluOp::And, x, fif);
        let l = ar.intern(Node::SetCC(cond_code(Cond::Eq), t, fif));
        lits.push(l, true);
    }

    /// The result nodes of each paired tgt barrier: for pair `(ts, ss)` whose src row (step `ss`
    /// of the certificate's src path) is a barrier row with results, the row's defs as `Val(dst)`: a barrier result denotes the returned value's
    /// representation in the current heap, like any `Val`, so it survives a GC as a root (the
    /// `Val` rule) instead of a fresh word that the GC would refresh. Others (a tail call's
    /// result, an unpaired barrier) keep fresh results. A row the path leaves by its failure edge
    /// (U1, a BIF call that raised) returned no value: its entry is empty, so the barrier's result
    /// is a fresh word, and no term (`barrier_terms`). Relies on each `dst` being defined once
    /// on the path (SSA, a cut path never re-enters a block): a `dst` named twice is refused
    /// (`None`, fail closed).
    ///
    /// CUT-PAIR-STALE: `seen` starts with the values the start contract names (`readable`). A
    /// `dst` the start contract already binds is last round's value of a loop around the cut;
    /// `Val(dst)` would be the same node for both and an unstored new result would pass as the
    /// old one. Such a pairing is refused (fail closed).
    fn paired_results(ar: &mut Arena, f: &SsaFunction, pc: &crate::certfmt::PathCert, px: &crate::certfmt::PathExt, readable: &[bool]) -> Option<Vec<(u32, Vec<u32>)>> {
        let mut out: Vec<(u32, Vec<u32>)> = Vec::new();
        let mut seen: Vec<u32> = start_named(readable);
        let mut ok = true;
        let mut i = 0;
        while i < px.pairs.len() && ok {
            let (ts, ss) = px.pairs[i];
            match pair_results(ar, f, pc, ss, &mut seen) {
                Ok(Some(vs)) => out.push((ts, vs)),
                Ok(None) => {}
                Err(()) => ok = false,
            }
            i += 1;
        }
        if ok {
            Some(out)
        } else {
            None
        }
    }

    /// The value ids the start contract names (`readable` set by `mark_readable`).
    fn start_named(readable: &[bool]) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut u = 0;
        while u < readable.len() {
            if readable[u] {
                out.push(u as u32);
            }
            u += 1;
        }
        out
    }

    /// The `Val(dst)` results of the barrier row at src step `ss` (`None`: not a barrier row); no result at the row the path leaves by its failure
    /// edge (the call raised); `Err` when a `dst` is already in `seen`.
    fn pair_results(ar: &mut Arena, f: &SsaFunction, pc: &crate::certfmt::PathCert, ss: u32, seen: &mut Vec<u32>) -> Result<Option<Vec<u32>>, ()> {
        let (b, k, left) = match src_row_at(f, pc, ss) {
            Some(x) => x,
            None => return Ok(None),
        };
        let row = &f.blocks[b].instrs[k];
        if barrier_key(row).is_none() {
            return Ok(None);
        }
        if left {
            return Ok(Some(Vec::new()));
        }
        let mut defs: Vec<ValId> = Vec::new();
        crate::ssa::verify::instr_defs(row, &mut defs);
        let mut vs: Vec<u32> = Vec::new();
        if matches!(row, SsaInstr::Prim { fail: Some(_), .. }) {
            // Branch-only `Prim`: `res[0]` is `cret` (0 on miss, non-zero on hit), not a `Val`.
            vs.push(ar.fresh());
        }
        let mut dup = false;
        let mut d = 0;
        while d < defs.len() && !dup {
            if contains_u32(seen, defs[d].0) {
                dup = true;
            } else {
                seen.push(defs[d].0);
                vs.push(ar.val(defs[d].0));
            }
            d += 1;
        }
        if dup {
            Err(())
        } else {
            Ok(Some(vs))
        }
    }

    /// The `Term`-lane `Val` nodes among the paired results `bar_res`.
    fn term_results(ar: &Arena, f: &SsaFunction, bar_res: &[(u32, Vec<u32>)]) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < bar_res.len() {
            let tv = term_vals_of(ar, f, &bar_res[i].1);
            out = concat_u32(&out, &tv);
            i += 1;
        }
        out
    }

    /// The `Term`-lane `Val` nodes among `vs` (one loop, for Aeneas).
    fn term_vals_of(ar: &Arena, f: &SsaFunction, vs: &[u32]) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut k = 0;
        while k < vs.len() {
            if term_lane_val(ar, f, vs[k]) {
                out.push(vs[k]);
            }
            k += 1;
        }
        out
    }

    /// `xs` followed by `ys`.
    fn concat_u32(xs: &[u32], ys: &[u32]) -> Vec<u32> {
        let mut out: Vec<u32> = xs.to_vec();
        let mut k = 0;
        while k < ys.len() {
            out.push(ys[k]);
            k += 1;
        }
        out
    }

    /// Is `v` a `Val` of a `Term`-lane value of `f`? (A helper outside the loop of
    /// `term_results`, for Aeneas.)
    fn term_lane_val(ar: &Arena, f: &SsaFunction, v: u32) -> bool {
        match ar.get(v) {
            Node::Val(u) => (u as usize) < f.val_types.len() && f.val_types[u as usize] == crate::ssa::ValType::Term,
            _ => false,
        }
    }

    /// The results of a barrier that enter `st.terms`: a paired `Val` only when it is a
    /// `Term`-lane value (`term_res`); an unpaired fresh result as before.
    #[allow(clippy::if_same_then_else)] // Separate arms: the shape Aeneas translates.
    fn term_subset(ar: &Arena, res: &[u32], term_res: &[u32]) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < res.len() {
            let is_val = matches!(ar.get(res[i]), Node::Val(_));
            if !is_val {
                out.push(res[i]);
            } else if contains_u32(term_res, res[i]) {
                out.push(res[i]);
            }
            i += 1;
        }
        out
    }

    /// The results `res` of the barrier at tgt step `step` that enter `st.terms`: none when its src
    /// row gave it no value (`paired_results`' entry has another length: the call raised, and the
    /// word is `THE_NON_VALUE`), else `term_subset` (skipping a paired branch-only `Prim`'s
    /// leading `Fresh` flag word `res[0]`).
    fn barrier_terms(ar: &Arena, bar_res: &[(u32, Vec<u32>)], step: u32, res: &[u32], term_res: &[u32]) -> Vec<u32> {
        if paired_without_value(bar_res, step, res.len()) {
            Vec::new()
        } else if paired_with_flag(ar, bar_res, step) && !res.is_empty() {
            term_subset(ar, &res[1..], term_res)
        } else {
            term_subset(ar, res, term_res)
        }
    }

    /// Is `n` a `Node::Fresh(_)`?
    fn is_fresh_node(n: Node) -> bool {
        match n {
            Node::Fresh(_) => true,
            _ => false,
        }
    }

    /// Does `xs` start with a `Node::Fresh(_)`?
    fn starts_with_fresh(ar: &Arena, xs: &[u32]) -> bool {
        if xs.is_empty() {
            false
        } else {
            is_fresh_node(ar.get(xs[0]))
        }
    }

    /// Is the barrier at tgt step `step` paired with a branch-only `Prim` whose entry starts with
    /// a `Fresh` flag placeholder (`cret`)?
    fn paired_with_flag(ar: &Arena, bar_res: &[(u32, Vec<u32>)], step: u32) -> bool {
        let mut out = false;
        let mut j = 0;
        while j < bar_res.len() {
            if bar_res[j].0 == step {
                out = starts_with_fresh(ar, &bar_res[j].1);
            }
            j += 1;
        }
        out
    }

    /// Has the barrier at tgt step `step` an entry in `bar_res` that names not its `n` results?
    fn paired_without_value(bar_res: &[(u32, Vec<u32>)], step: u32, n: usize) -> bool {
        let mut out = false;
        let mut j = 0;
        while j < bar_res.len() {
            if bar_res[j].0 == step {
                out = bar_res[j].1.len() != n;
            }
            j += 1;
        }
        out
    }

    fn contains_u32(xs: &[u32], x: u32) -> bool {
        let mut found = false;
        let mut i = 0;
        while i < xs.len() && !found {
            found = xs[i] == x;
            i += 1;
        }
        found
    }

    /// The instruction at src step `ss` of the certificate's src path (`src_walk`'s numbering:
    /// one step per row, then one for the terminator; a block left at its failure row stops there);
    /// `None` for a terminator or past the path. The flag: the path leaves the block there, by the
    /// row's failure edge.
    fn src_row_at(f: &SsaFunction, pc: &crate::certfmt::PathCert, ss: u32) -> Option<(usize, usize, bool)> {
        let mut step: u32 = 0;
        let mut out = None;
        let mut bad = false;
        let mut bi = 0;
        while bi < pc.f_blocks.len() && out.is_none() && !bad {
            let b = pc.f_blocks[bi] as usize;
            if b >= f.blocks.len() || bi >= pc.f_arms.len() {
                bad = true;
            } else {
                // A block left at its failure row takes a step per row up to that one, and none
                // for its terminator (`src_block`).
                let fr = failure_row(&f.blocks[b], pc.f_arms[bi]);
                let left = fr != NONE;
                let n = if left { fr as usize + 1 } else { f.blocks[b].instrs.len() };
                if ss >= step && ((ss - step) as usize) < n {
                    let k = (ss - step) as usize;
                    out = Some((b, k, k as u32 == fr));
                }
                step = step.saturating_add(n as u32);
                if !left {
                    step = step.saturating_add(1);
                }
            }
            bi += 1;
        }
        if bad {
            None
        } else {
            out
        }
    }

    fn alias_lookup(al: &[(u32, u32)], v: u32) -> u32 {
        let mut i = 0;
        while i < al.len() {
            if al[i].0 == v {
                return al[i].1;
            }
            i += 1;
        }
        v
    }

    fn tag_list_has(tags: &[(u32, u64)], w: u32) -> bool {
        let mut i = 0;
        while i < tags.len() {
            if tags[i].0 == w {
                return true;
            }
            i += 1;
        }
        false
    }

    fn proj_word_lookup(ws: &[(u32, u32)], v: u32) -> u32 {
        let mut i = ws.len();
        while i > 0 {
            i -= 1;
            if ws[i].0 == v {
                return ws[i].1;
            }
        }
        NONE
    }

    fn term_val_lookup(ar: &Arena, terms: &[u32], v: u32) -> u32 {
        let mut i = 0;
        while i < terms.len() {
            let x = terms[i];
            if matches!(ar.get(x), Node::Val(u) if u == v) {
                return x;
            }
            i += 1;
        }
        NONE
    }

    fn row_closes_proj(ins: &SsaInstr) -> bool {
        if crate::ssa::verify::instr_edge(ins).is_some() {
            return true;
        }
        // Only field reads (whose outputs are tracked in `src_proj_words`, shadowing `st.terms`)
        // and debug `Line` rows keep the segment open. Any other value definition (e.g.
        // `MakeTuple`) could redefine a value that is already in `st.terms` on a loop cut, causing
        // `apply_src_projs` to project the stale pre-segment value instead of the fresh one.
        !matches!(
            ins,
            SsaInstr::TupleGet { .. }
                | SsaInstr::ConsHead { .. }
                | SsaInstr::ConsTail { .. }
                | SsaInstr::Line { .. }
        )
    }

    /// B1 (strict): source field reads (`TupleGet`/`ConsHead`/`ConsTail`) keyed by the target
    /// barrier step where they are known to hold. Rows after a branch, failure edge, or throwing
    /// arithmetic are deferred until the next paired barrier (`NONE - 1`, patched when seen).
    #[allow(unused_variables, unused_assignments)]
    fn src_projs(
        f: &SsaFunction,
        pc: &crate::certfmt::PathCert,
        px: &crate::certfmt::PathExt,
    ) -> Vec<SrcProj> {
        let mut out: Vec<SrcProj> = Vec::new();
        let mut n: u32 = 0;
        let mut bi = 0;
        while bi < pc.f_blocks.len() {
            let b = pc.f_blocks[bi] as usize;
            if b < f.blocks.len() {
                n = n.saturating_add(f.blocks[b].instrs.len() as u32 + 1);
            }
            bi += 1;
        }
        // Follow block-parameter aliases strictly forward within the current open straight-line
        // segment: an alias from edge (b -> t) only applies to rows after that edge, and never
        // retroactively to earlier rows (e.g. a loop back-edge to a block dominating f_blocks[0]).
        let mut al: Vec<(u32, u32)> = Vec::new();
        let mut at = NONE;
        let mut open = true;
        let mut cur_bi: usize = 0;
        let mut ss: u32 = 0;
        while ss < n {
            let mut pi = 0;
            while pi < px.pairs.len() {
                if px.pairs[pi].1 == ss {
                    at = px.pairs[pi].0;
                    open = true;
                    al = Vec::new();
                }
                pi += 1;
            }
            match src_row_at(f, pc, ss) {
                None => {
                    // Block terminator: close open facts so projections stay within a single
                    // basic block segment (never crossing loop back-edges where a later block
                    // can redefine a value that was live-in at the segment start).
                    open = false;
                    al = Vec::new();
                    cur_bi += 1;
                }
                Some((b, k, left)) => {
                    if left {
                        open = false;
                        al = Vec::new();
                    } else {
                        let ins = &f.blocks[b].instrs[k];
                        if open {
                            match ins {
                                SsaInstr::TupleGet { dst, tuple, idx } => {
                                    out.push(SrcProj {
                                        at,
                                        obj: alias_lookup(&al, tuple.0),
                                        tag: crate::abi::TAG_PRIMARY_BOXED,
                                        size: 2 + *idx as i64,
                                        dst: dst.0,
                                        off: 8 * *idx as i64 + 6,
                                    });
                                }
                                SsaInstr::ConsHead { dst, list } => {
                                    out.push(SrcProj {
                                        at,
                                        obj: alias_lookup(&al, list.0),
                                        tag: crate::abi::TAG_PRIMARY_LIST,
                                        size: 0,
                                        dst: dst.0,
                                        off: -1,
                                    });
                                }
                                SsaInstr::ConsTail { dst, list } => {
                                    out.push(SrcProj {
                                        at,
                                        obj: alias_lookup(&al, list.0),
                                        tag: crate::abi::TAG_PRIMARY_LIST,
                                        size: 0,
                                        dst: dst.0,
                                        off: 7,
                                    });
                                }
                                _ => {}
                            }
                        }
                        if row_closes_proj(ins) {
                            open = false;
                            al = Vec::new();
                        }
                    }
                }
            }
            ss += 1;
        }
        out
    }

    fn apply_src_projs(ar: &mut Arena, st: &mut MState, ps: &mut P, at: u32) {
        let count = ps.src_projs.len();
        let mut killed: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < count {
            let p = ps.src_projs[i];
            if p.at == at {
                let mut w = NONE;
                if !contains(&killed, p.obj) {
                    w = proj_word_lookup(&ps.src_proj_words, p.obj);
                    if w == NONE {
                        w = term_val_lookup(ar, &st.terms, p.obj);
                    }
                }
                if w != NONE {
                    if !contains(&st.terms, w) {
                        st.terms.push(w);
                    }
                    if !tag_list_has(&st.tags, w) {
                        st.tags.push((w, p.tag));
                    }
                    if p.size > 0 {
                        st.sizes.push((w, p.size));
                    }
                    let k = ar.imm(p.off as u64);
                    let a = ar.add(w, k, false);
                    let l = ar.intern(Node::Load(a, st.epoch));
                    ps.src_proj_words.push((p.dst, l));
                } else {
                    killed.push(p.dst);
                }
            }
            i += 1;
        }
    }

    /// One tgt event: literals recorded, barriers given shared fresh results. Returns the code
    /// and the segment end when the walk ended.
    fn tgt_event(ar: &mut Arena, seg: &Segment, st: &mut MState, ps: &mut P, cur: &mut Cursor, ev: Ev) -> (u8, Option<SegEnd>) {
        match ev {
            Ev::Bad(x) => (x, None),
            Ev::Branch { step, cond, taken } => {
                ps.lits.push(cond, taken);
                ps.lit_at.push((step, cond, taken, st.epoch));
                (VALID, None)
            }
            Ev::Fails { step, fails, failed } => {
                ps.lits.push(fails, failed);
                ps.lit_at.push((step, fails, failed, st.epoch));
                // A failure exit of a tgt float step leaves the segment: v0 does not relate it
                // (uncovered).
                if failed {
                    (CC_END, None)
                } else {
                    (VALID, None)
                }
            }
            Ev::Barrier { step, op, imm, args } => {
                let nres = result_count(&seg.steps[step as usize].writes);
                let mut res: Vec<u32> = Vec::new();
                let mut vals: Vec<u32> = Vec::new();
                let mut j = 0;
                while j < ps.bar_res.len() {
                    if ps.bar_res[j].0 == step {
                        vals = ps.bar_res[j].1.clone();
                    }
                    j += 1;
                }
                let mut r = 0;
                while r < nres {
                    if vals.len() == nres {
                        res.push(vals[r]);
                    } else {
                        res.push(ar.fresh());
                    }
                    r += 1;
                }
                let epoch = st.epoch;
                let prev = alive_at(ps, epoch);
                let terms = barrier_terms(ar, &ps.bar_res, step, &res, &ps.term_res);
                if finish_barrier(ar, seg, st, step, &res, &terms, cur) {
                    record_ctx_slots(st, op, &imm, &terms);
                    ps.lits_ep.push((epoch, ps.lits.v.clone()));
                    // No word is carried over a barrier: one that does not collect may still build objects
                    // (`B_ADD`, `B_SUB`), which the closed epoch's memory does not have.
                    ps.gc_epochs.push(st.epoch);
                    if barrier_collects(op) {
                        filter_lits(ar, &mut ps.lits, st.epoch, &st.unboxed);
                        let now = boundary_alive(ar, st, &prev, &res);
                        ps.alive.push((st.epoch, now));
                    } else {
                        let mut now = prev.clone();
                        let mut q = 0;
                        while q < res.len() {
                            now.push(res[q]);
                            q += 1;
                        }
                        ps.alive.push((st.epoch, now));
                    }
                    ps.bars.push(Bar { step, op, imm, args, results: res, epoch });
                    (VALID, None)
                } else {
                    (CC_SYNC, None)
                }
            }
            Ev::Gc { step } => {
                ps.lits_ep.push((st.epoch - 1, ps.lits.v.clone()));
                filter_lits(ar, &mut ps.lits, st.epoch, &st.unboxed);
                if !bifcmp_step(seg, step) {
                    ps.gc_epochs.push(st.epoch);
                }
                let prev = alive_at(ps, st.epoch - 1);
                let now = gc_step_alive(ar, seg, st, step, prev);
                ps.alive.push((st.epoch, now));
                (VALID, None)
            }
            Ev::End { end: e, .. } => (VALID, Some(e)),
        }
    }

    /// At an epoch boundary (a `Gc` step, a barrier that may collect; `epoch` the new one): the
    /// literals recorded so far are kept only if the collection cannot change what they say
    /// (NODE-ID 4): the literal's node is GC-stable (`gc_stable`: words built from stable
    /// leaves, a load of an earlier epoch included), or it compares a masked word with an
    /// immediate where both the mask and the constant keep the primary tag's two low bits set
    /// (`relocation_invariant_tag_test`). Every other literal is dropped (fail-closed).
    fn filter_lits(ar: &Arena, lits: &mut Lits, epoch: u32, unboxed: &[bool]) {
        let mut kept: Vec<(u32, bool)> = Vec::new();
        let mut i = 0;
        while i < lits.v.len() {
            let n = lits.v[i].0;
            if gc_stable(ar, n, epoch, unboxed) || relocation_invariant_tag_test(ar, n, lits.v[i].1) {
                kept.push(lits.v[i]);
            }
            i += 1;
        }
        lits.v = kept;
    }

    /// `SetCC(c, And(w, Imm mask), Imm k)` asserting equality (`Eq` true or `Ne` false, `asserts_equal`) (either operand order of the
    /// comparison and of the `And`) with `mask & 3 == 3` and `k & 3 == 3`: a test of an immediate primary tag (and
    /// bits above it), which a collection never changes (it moves boxed objects, not immediates).
    fn relocation_invariant_tag_test(ar: &Arena, n: u32, polarity: bool) -> bool {
        if n == NONE || (n as usize) >= ar.nodes.len() {
            return false;
        }
        match ar.get(n) {
            Node::SetCC(c, a, b) => asserts_equal(c, polarity) && (masked_vs_imm(ar, a, b) || masked_vs_imm(ar, b, a)),
            _ => false,
        }
    }

    /// Does the literal `SetCC(c, ..)` with `polarity` assert that the masked word *equals* the
    /// constant (`Eq` true, `Ne` false)? Only that direction survives a collection: "not equal"
    /// may hold of a non-root pointer that the collection kills (V2), so it is dropped unless
    /// the whole literal is GC-stable.
    fn asserts_equal(c: u8, polarity: bool) -> bool {
        (c == cond_code(Cond::Eq) && polarity) || (c == cond_code(Cond::Ne) && !polarity)
    }

    /// `m` is `And(w, Imm mask)` (or `And(Imm mask, w)`) and `k` is `Imm c`, with both low tag
    /// bits set in `mask` and `c`, and `w` the word of values only (`value_and_tree`): then the
    /// test holds only if every value operand of `w` is an immediate term, which no collection
    /// moves. Pointer arithmetic (`Add(Val x, 1)`) is not such a word.
    fn masked_vs_imm(ar: &Arena, m: u32, k: u32) -> bool {
        if m == NONE || k == NONE || (m as usize) >= ar.nodes.len() || (k as usize) >= ar.nodes.len() {
            return false;
        }
        let c = match ar.get(k) {
            Node::Imm(c) => c,
            _ => return false,
        };
        match ar.get(m) {
            Node::And(x, y) => masked_operand_ok(ar, x, y, c) || masked_operand_ok(ar, y, x, c),
            _ => false,
        }
    }

    /// `mask_node` is `Imm mask` with `mask & 3 == 3`, `c & 3 == 3`, and `w` a value-word tree.
    fn masked_operand_ok(ar: &Arena, mask_node: u32, w: u32, c: u64) -> bool {
        if mask_node == NONE || (mask_node as usize) >= ar.nodes.len() {
            return false;
        }
        match ar.get(mask_node) {
            Node::Imm(mask) => (mask & 3 == 3) && (c & 3 == 3) && value_and_tree(ar, w),
            _ => false,
        }
    }

    /// Is `w` a value node, or an `And` tree whose leaves are value nodes (iterative, at most
    /// `GC_STABLE_MAX` nodes)? Its low two bits are `11` only if every value leaf's are, i.e.
    /// every leaf is an immediate term (or an unboxed raw word, which is never relocated).
    fn value_and_tree(ar: &Arena, w: u32) -> bool {
        let mut work: Vec<u32> = Vec::new();
        work.push(w);
        let mut ok = true;
        let mut i = 0;
        while i < work.len() && ok {
            if work.len() > GC_STABLE_MAX {
                ok = false;
            } else {
                ok = value_and_node(ar, work[i], &mut work);
            }
            i += 1;
        }
        ok
    }

    /// One node of `value_and_tree`: a value node, or an `And` whose operands are appended.
    fn value_and_node(ar: &Arena, n: u32, work: &mut Vec<u32>) -> bool {
        if n == NONE || (n as usize) >= ar.nodes.len() {
            return false;
        }
        if is_value_node(ar, n) {
            return true;
        }
        match ar.get(n) {
            Node::And(a, b) => {
                work.push(a);
                work.push(b);
                true
            }
            _ => false,
        }
    }

    fn result_count(ws: &[Write]) -> usize {
        let mut n = 0;
        let mut w = 0;
        while w < ws.len() {
            if ws[w].val != NONE {
                n += 1;
            }
            w += 1;
        }
        n
    }

    /// The end contract's location `e.0` holds the word of meaning `e.1` in the end state, the
    /// same word as every earlier location of that value (`held`, `one_word`). A register the path
    /// never bound holds no known word and is refused.
    fn end_loc(ar: &mut Arena, f: &SsaFunction, ps: &P, st: &MState, e: &(MachLoc, LocMeaning), held: &mut Vec<(u32, u32)>, work: &mut u64) -> u8 {
        let (l, mng) = e;
        if !end_named(ps, mng) {
            return CC_UNDEF;
        }
        let got = match l {
            MachLoc::Reg(r) => reg_held(st, *r),
            _ => match loc_node(ar, l) {
                Some((a, wd)) => mem_read(ar, st, a, wd),
                None => NONE,
            },
        };
        let want = end_want(ar, f, ps, mng, st.epoch, got, work);
        if want == NONE {
            return CC_UNDEF;
        }
        let code = end_word_code(ar, got, want);
        if code == VALID {
            one_word(held, mng, got)
        } else {
            code
        }
    }

    /// CUT-NAMED-DEFINED: what an end contract may name: a value the source has defined here (bound
    /// on this path, or named by the start contract, where it was defined), or an entry word. Any
    /// other value is refused (fail closed): the constant row `src_val` would fall back to may lie
    /// on no executed path, and the next path would start from a value the source does not hold.
    /// A constant has its row and needs no location (`Const`).
    fn end_named(ps: &P, mng: &LocMeaning) -> bool {
        match mng {
            LocMeaning::Val { e: ValExpr::Val(u), .. } => bound_or_readable(ps, *u as usize),
            LocMeaning::Val { .. } => false,
            LocMeaning::EntryWord { .. } => true,
        }
    }

    /// `u` is bound on the path or readable from the start contract.
    fn bound_or_readable(ps: &P, u: usize) -> bool {
        if u >= ps.env.len() || u >= ps.readable.len() {
            false
        } else if ps.env[u] != NONE {
            true
        } else {
            ps.readable[u]
        }
    }

    /// CUT-ONE-WORD: the end contract may name one source value `Val(u)` at several locations
    /// (a spill copy, a move), and the next path starts with the one node `Val(u)` at all of
    /// them, so all of them must hold one word. `held` has the node of every value already
    /// checked; another node for the same value is refused (fail closed). An `EntryWord` needs no
    /// entry: what its node says fixes its word.
    fn one_word(held: &mut Vec<(u32, u32)>, mng: &LocMeaning, got: u32) -> u8 {
        match mng {
            LocMeaning::Val { e: ValExpr::Val(u), .. } => {
                let w = held_word(held, *u);
                if w == NONE {
                    held.push((*u, got));
                    VALID
                } else if w == got {
                    VALID
                } else {
                    CC_END
                }
            }
            _ => VALID,
        }
    }

    /// The node `held` has for the value `u`, `NONE` without one.
    fn held_word(held: &[(u32, u32)], u: u32) -> u32 {
        let mut out = NONE;
        let mut i = 0;
        while i < held.len() && out == NONE {
            if held[i].0 == u {
                out = held[i].1;
            }
            i += 1;
        }
        out
    }

    /// A cut's contract location holding `got` where its meaning is `want`: equal, and (BIFCMP-
    /// NOT-LIVE-AT-CUT) not a term comparison result or a word derived from one: a comparison is
    /// decided in the segment that makes it, never carried into a cut's contract (fail closed).
    fn end_word_code(ar: &Arena, got: u32, want: u32) -> u8 {
        if got != want || holds_term_cmp(ar, got) {
            CC_END
        } else {
            VALID
        }
    }

    /// The word an end contract's meaning wants at a location holding `got`: `want_word`, or
    /// `got` where the record says it is a word of the value (`moved_is`).
    fn end_want(ar: &mut Arena, f: &SsaFunction, ps: &P, mng: &LocMeaning, epoch: u32, got: u32, work: &mut u64) -> u32 {
        let want = want_word(ar, f, ps, mng, epoch, work);
        if want == got {
            return want;
        }
        match mng {
            LocMeaning::Val { e: ValExpr::Val(u), .. } => {
                let v = src_val(ar, f, ps, *u);
                if moved_is(ar, ps, v, epoch, got, work) {
                    got
                } else {
                    want
                }
            }
            _ => want,
        }
    }

    fn want_word(ar: &mut Arena, f: &SsaFunction, ps: &P, mng: &LocMeaning, epoch: u32, work: &mut u64) -> u32 {
        match mng {
            LocMeaning::Val { e, .. } => {
                let v = match e {
                    ValExpr::Val(u) => src_val(ar, f, ps, *u),
                    ValExpr::Const(u) => const_node(ar, f, *u),
                    _ => NONE,
                };
                if v == NONE {
                    NONE
                } else if epoch == ps.epoch {
                    vword(ar, ps, v, work)
                } else {
                    let alive = alive_at(ps, epoch);
                    wexpand(ar, &ps.lits, &alive, v, epoch, work)
                }
            }
            LocMeaning::EntryWord { reg } => ar.intern(Node::Csr(*reg as u8)),
        }
    }

    /// A src value's node on this path: defined on the path, or readable from the start
    /// contract (`Val(u)`), or a constant.
    fn src_val(ar: &mut Arena, f: &SsaFunction, ps: &P, u: u32) -> u32 {
        if (u as usize) >= ps.env.len() {
            NONE
        } else if ps.env[u as usize] != NONE {
            ps.env[u as usize]
        } else if ps.readable[u as usize] {
            ar.val(u)
        } else {
            const_node(ar, f, u)
        }
    }

    enum SrcOut {
        Edge(u32, Vec<u32>),
        Exit(TermSym),
        /// `Raise { class, reason }`: the constant class and the reason's symbol.
        Raise(u64, u32),
        Bad(u8),
    }

    fn syms(ar: &mut Arena, f: &SsaFunction, ps: &P, vs: &[ValId]) -> Vec<u32> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < vs.len() {
            out.push(src_val(ar, f, ps, vs[i].0));
            i += 1;
        }
        out
    }

    fn has_none(xs: &[u32]) -> bool {
        let mut i = 0;
        let mut b = false;
        while i < xs.len() {
            if xs[i] == NONE {
                b = true;
            }
            i += 1;
        }
        b
    }

    fn next_dec(ps: &mut P, px: &crate::certfmt::PathExt) -> Option<Decision> {
        if ps.next_dec < px.decisions.len() {
            let d = px.decisions[ps.next_dec];
            ps.next_dec += 1;
            Some(d)
        } else {
            None
        }
    }

    /// The tgt literal recorded at segment step `step`, with the epoch it was taken in.
    fn lit_ep_of(ps: &P, step: u32) -> Option<(u32, bool, u32)> {
        let mut out = None;
        let mut i = 0;
        while i < ps.lit_at.len() {
            if ps.lit_at[i].0 == step {
                out = Some((ps.lit_at[i].1, ps.lit_at[i].2, ps.lit_at[i].3));
            }
            i += 1;
        }
        out
    }

    /// The premises a `FromTgtWord` names, as a literal set (each must exist on the path, taken
    /// in the decision's epoch `ep`: a literal of an earlier epoch may be about words a
    /// collection has since moved, NODE-ID 4).
    fn premises(ps: &P, px: &crate::certfmt::PathExt, first: u32, count: u32, ep: u32) -> Option<Lits> {
        let mut l = Lits::new();
        let mut ok = (first as usize).saturating_add(count as usize) <= px.word_premises.len();
        let mut i = 0;
        while ok && i < count {
            match px.word_premises[(first + i) as usize] {
                WordPremise::TgtLit { step, polarity } => match lit_ep_of(ps, step) {
                    Some((n, pol, lep)) => {
                        if pol == polarity && lep == ep {
                            l.push(n, pol);
                        } else {
                            ok = false;
                        }
                    }
                    None => ok = false,
                },
                // Start facts are already tag-test literals of `ps.lits`; `Decided` is reserved.
                _ => ok = false,
            }
            i += 1;
        }
        if ok {
            Some(l)
        } else {
            None
        }
    }

    /// Does decision `d` justify that src condition `cond` (a value node: a `Bool`-lane
    /// compare, or a `Fails` predicate) `holds`?
    fn justifies(ar: &mut Arena, ps: &P, px: &crate::certfmt::PathExt, d: Decision, cond: u32, holds: bool, work: &mut u64) -> bool {
        match d {
            Decision::Const => match ar.get(cond) {
                Node::BoolC(b) => b == holds,
                _ => false,
            },
            Decision::FromTgtWord { step, rule, first, count } => {
                let (lit, pol, ep) = match lit_ep_of(ps, step) {
                    Some(x) => x,
                    None => return false,
                };
                if !before_next_bar(ps, ep) {
                    return false;
                }
                let pre = match premises(ps, px, first, count, ep) {
                    Some(l) => l,
                    None => return false,
                };
                word_rule(ar, ps, &pre, rule, cond, holds, lit, pol, ep, work)
            }
            Decision::Derive { step, first, count } => derive_decision(ar, ps, px, step, first, count, cond, holds, work),
            _ => false,
        }
    }

    /// `Decision::Derive` (RULES.md "DERIVE"): the derivation `px.derive_steps[first ..
    /// first + count]` replayed over Γ of the epoch `ep` of the target literal at `step`
    /// (`lit_ep_of`, as rule 9's premises): word layer = the path's literals of `ep`; value
    /// layer = source 3 (`ps.decided`; source 4 not active); `unborn` = the result nodes of the
    /// paired barriers that ran in `ep` or later (born after `ep`).
    #[allow(clippy::too_many_arguments)]
    fn derive_decision(ar: &mut Arena, ps: &P, px: &crate::certfmt::PathExt, step: u32, first: u32, count: u32, cond: u32, holds: bool, work: &mut u64) -> bool {
        match derive_run(ar, ps, px, step, first, count, cond, work) {
            Some(st) => crate::certcheck_derive::concludes(&st, cond, holds),
            None => false,
        }
    }

    /// Is step `i` of `seg` a target-only, non-collecting boundary (`barrier_is_boundary`: `B_BIFCMP`, BIFCMP-FLOAT-NOT-BARRIER)?
    fn bifcmp_step(seg: &Segment, i: u32) -> bool {
        if (i as usize) >= seg.steps.len() {
            return false;
        }
        match &seg.steps[i as usize].kind {
            StepKind::Barrier { op, .. } => barrier_is_boundary(*op),
            _ => false,
        }
    }

    /// The last epoch of `gc_epochs` at or before epoch `ep` (0 when none): no value moved between it
    /// and `ep` (BIFCMP-EPOCH-CARRY).
    pub(super) fn gc_floor(gc_epochs: &[u32], ep: u32) -> u32 {
        let mut f = 0;
        let mut i = 0;
        while i < gc_epochs.len() {
            if gc_epochs[i] <= ep && gc_epochs[i] > f {
                f = gc_epochs[i];
            }
            i += 1;
        }
        f
    }

    /// The replayed state of a DERIVE derivation for `cond` (`None`: no epoch at `step`, steps
    /// out of range, or an overflowed arena). Γ: the path's literals of the epoch (source 1),
    /// the decided src conditions of the path (source 3, `ps.decided`).
    #[allow(clippy::too_many_arguments, clippy::question_mark)] // the early return stays a `match` (no `?` in this file)
    fn derive_run(ar: &mut Arena, ps: &P, px: &crate::certfmt::PathExt, step: u32, first: u32, count: u32, cond: u32, work: &mut u64) -> Option<crate::certcheck_derive::St> {
        use crate::certcheck_derive::{derive_replay_range, Gamma};
        let ep = match lit_ep_of(ps, step) {
            Some(x) => x.2,
            None => return None,
        };
        if !before_next_bar(ps, ep) {
            return None;
        }
        let end = (first as usize).saturating_add(count as usize);
        if end > px.derive_steps.len() {
            return None;
        }
        let floor = gc_floor(&ps.gc_epochs, ep);
        let mut g = Gamma { epoch: ep, floor, lits: Lits::new(), vals: Vec::new(), unborn: Vec::new(), alive: alive_at(ps, ep), goal: cond };
        let mut i = 0;
        while i < ps.lit_at.len() {
            if ps.lit_at[i].3 == ep {
                g.lits.push(ps.lit_at[i].1, ps.lit_at[i].2);
            }
            i += 1;
        }
        let mut j = 0;
        while j < ps.decided.len() {
            g.vals.push(ps.decided[j]);
            j += 1;
        }
        let mut b = 0;
        while b < ps.bars.len() {
            if ps.bars[b].epoch >= ep {
                unborn_results(ps, ps.bars[b].step, &mut g.unborn);
            }
            b += 1;
        }
        let st = derive_replay_range(ar, &g, &px.derive_steps, first as usize, end, work);
        if ar.overflow {
            None
        } else {
            Some(st)
        }
    }

    /// The result nodes of the paired barrier at target step `step` (`ps.bar_res`).
    fn unborn_results(ps: &P, step: u32, out: &mut Vec<u32>) {
        let mut i = 0;
        while i < ps.bar_res.len() {
            if ps.bar_res[i].0 == step {
                let mut k = 0;
                while k < ps.bar_res[i].1.len() {
                    out.push(ps.bar_res[i].1[k]);
                    k += 1;
                }
            }
            i += 1;
        }
    }

    fn negate(c: u8) -> u8 {
        let pairs = [
            (Cond::Eq, Cond::Ne),
            (Cond::Lt, Cond::Ge),
            (Cond::Le, Cond::Gt),
            (Cond::Ult, Cond::Uge),
            (Cond::Ule, Cond::Ugt),
            (Cond::Ovf, Cond::NoOvf),
        ];
        let mut out = 255u8;
        let mut i = 0;
        while i < pairs.len() {
            if cond_code(pairs[i].0) == c {
                out = cond_code(pairs[i].1);
            } else if cond_code(pairs[i].1) == c {
                out = cond_code(pairs[i].0);
            }
            i += 1;
        }
        out
    }

    /// `W_TERM_ORDER`: term `<` of two smalls is the signed word order (`<` code 4, `>=` code 5).
    fn term_order_rule(ar: &mut Arena, pre: &Lits, op: u16, wa: u32, wb: u32, lit: u32, pol: bool, holds: bool) -> bool {
        let lt = op == OP_CMP + 4;
        let ge = op == OP_CMP + 5;
        (lt || ge)
            && wb != NONE
            && is_small(ar, pre, wa)
            && is_small(ar, pre, wb)
            && lit_says(ar, lit, pol, cond_code(Cond::Lt), wa, wb, if lt { holds } else { !holds })
    }

    fn is_immed_word(w: u64) -> bool {
        (w & crate::abi::TAG_PRIMARY_MASK) == crate::abi::TAG_PRIMARY_IMMED
    }

    fn is_small_word(w: u64) -> bool {
        (w & crate::abi::TAG_SMALL_MASK) == crate::abi::TAG_SMALL
    }

    /// Does any literal in `all` state `[w + off] == imm` (when `want_eq`) or `!= imm`?
    fn lit_cmp_word_imm(ar: &Arena, all: &Lits, w: u32, off: i64, ep: u32, imm: u32, want_eq: bool) -> bool {
        let mut found = false;
        let mut t = 0usize;
        while t < all.v.len() && !found {
            let (n, polt) = all.v[t];
            if let Node::SetCC(c, p, q) = ar.get(n) {
                let neg_polt = if polt { false } else { true };
                let matched = if want_eq {
                    (c == cond_code(Cond::Eq) && polt) || (c == cond_code(Cond::Ne) && neg_polt)
                } else {
                    (c == cond_code(Cond::Ne) && polt) || (c == cond_code(Cond::Eq) && neg_polt)
                };
                if matched && ((p == imm && word_at(ar, q, w, off, ep)) || (q == imm && word_at(ar, p, w, off, ep))) {
                    found = true;
                }
            }
            t += 1;
        }
        found
    }

    fn elems_match_imm(ar: &mut Arena, all: &Lits, elems: &[u64], w: u32, ep: u32, want_eq: bool) -> bool {
        use crate::abi::TAG_PRIMARY_BOXED;
        let mut ok = want_eq;
        let mut i = 0usize;
        while i < elems.len() {
            let off = ((i + 1) as i64) * 8 - (TAG_PRIMARY_BOXED as i64);
            let ev = ar.imm(elems[i]);
            let m = lit_cmp_word_imm(ar, all, w, off, ep, ev, want_eq);
            if want_eq {
                if !m {
                    ok = false;
                }
            } else if m {
                ok = true;
            }
            i += 1;
        }
        ok
    }

    fn elems_ok_for_cmp(elems: &[u64], exact: bool) -> bool {
        let mut ok = !elems.is_empty();
        let mut k = 0usize;
        while k < elems.len() {
            let ew = elems[k];
            if !is_immed_word(ew) || (!exact && is_small_word(ew)) {
                ok = false;
            }
            k += 1;
        }
        ok
    }

    fn lit_operand(ar: &Arena, a: u32, b: u32) -> Option<(u32, u32)> {
        match (ar.get(a), ar.get(b)) {
            (Node::LitC(id), _) => Some((id, b)),
            (_, Node::LitC(id)) => Some((id, a)),
            _ => None,
        }
    }

    fn find_lit_tuple(lit_tuples: &[(u32, Vec<u64>)], lit_id: u32) -> usize {
        let mut found = lit_tuples.len();
        let mut li = 0usize;
        while li < lit_tuples.len() {
            if lit_tuples[li].0 == lit_id {
                found = li;
            }
            li += 1;
        }
        found
    }

    fn lits_with(pre: &Lits, lit: u32, pol: bool) -> Lits {
        let mut all = Lits::new();
        let mut ii = 0usize;
        while ii < pre.v.len() {
            all.push(pre.v[ii].0, pre.v[ii].1);
            ii += 1;
        }
        all.push(lit, pol);
        all
    }

    /// Inlined constant immediate-element tuple comparison (`=:=`, `=/=`, `==`, `/=`):
    /// matches `mach::emit_const_immed_tuple_eq` without expanding `Node::LitC(lit_id)` into
    /// `Node::Literal(lit_id)` (the code never takes the literal's address).
    #[allow(clippy::if_same_then_else)] // Separate arms: the shape Aeneas translates (no `||` of calls).
    fn exact_eq_lit_tuple_rule(
        ar: &mut Arena,
        ps: &P,
        pre: &Lits,
        op: u16,
        a: u32,
        b: u32,
        lit: u32,
        pol: bool,
        holds: bool,
        ep: u32,
        work: &mut u64,
    ) -> bool {
        use crate::abi::{make_header, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK};
        if !(op >= OP_CMP && op <= OP_CMP + 3) {
            return false;
        }
        let exact = if op == OP_CMP {
            true
        } else if op == OP_CMP + 1 {
            true
        } else {
            false
        };
        let eq_op = if op == OP_CMP {
            true
        } else if op == OP_CMP + 2 {
            true
        } else {
            false
        };
        let want_eq = if eq_op {
            holds
        } else if holds {
            false
        } else {
            true
        };
        let (lit_id, other) = match lit_operand(ar, a, b) {
            Some(pair) => pair,
            None => return false,
        };
        let found = find_lit_tuple(&ps.lit_tuples, lit_id);
        if found == ps.lit_tuples.len() {
            return false;
        }
        let elems = &ps.lit_tuples[found].1;
        if !elems_ok_for_cmp(elems, exact) {
            return false;
        }
        let alive = alive_at(ps, ep);
        let now = lits_at(ps, ep);
        let w = wexpand(ar, &now, &alive, other, ep, work);
        if w == NONE || !value_leaves_kept(ar, other, NONE, w, NONE) {
            return false;
        }
        let all = lits_with(pre, lit, pol);
        let k3 = ar.imm(TAG_PRIMARY_MASK);
        let tag = ar.alu(crate::mach::AluOp::And, w, k3);
        let boxed = ar.imm(TAG_PRIMARY_BOXED);
        let is_boxed = says_eq(ar, &all, tag, boxed);
        let not_boxed = says_ne(ar, &all, tag, boxed);
        let hdr = make_header(HDR_TUPLE, elems.len() as u64);
        let hdr_ok = pre_header_is(ar, &all, w, hdr, ep);
        let hdr_imm = ar.imm(hdr);
        let hdr_ne = lit_cmp_word_imm(ar, &all, w, -2, ep, hdr_imm, false);
        if want_eq {
            is_boxed && hdr_ok && elems_match_imm(ar, &all, elems, w, ep, true)
        } else if not_boxed {
            true
        } else if is_boxed && hdr_ne {
            true
        } else if is_boxed && hdr_ok {
            elems_match_imm(ar, &all, elems, w, ep, false)
        } else {
            false
        }
    }

    /// Extract `(lo, hi)` if `lit` (with polarity `pol`) says
    /// `(w - lo <=_u span) == want` with `lo & 0xF == 0xF`, `span & 0xF == 0`,
    /// and no unsigned wrap (`span <= u64::MAX - lo`).
    #[allow(clippy::question_mark)]
    fn small_range_lit(ar: &Arena, w: u32, lit: u32, pol: bool, want: bool) -> Option<(u64, u64)> {
        let (x, span) = match lit_vs_imm(ar, lit) {
            Some(p) => p,
            None => return None,
        };
        let lo = match ar.get(x) {
            Node::Sub(a, b) if a == w => match ar.imm_of(b) {
                Some(v) => v,
                None => return None,
            },
            Node::Add(a, b) if a == w => match ar.imm_of(b) {
                Some(v) => 0u64.wrapping_sub(v),
                None => return None,
            },
            Node::Add(a, b) if b == w => match ar.imm_of(a) {
                Some(v) => 0u64.wrapping_sub(v),
                None => return None,
            },
            _ => return None,
        };
        if (lo & 0xF) != 0xF || (span & 0xF) != 0 {
            return None;
        }
        if span > u64::MAX - lo {
            return None;
        }
        let hi = lo + span;
        let c = match ar.get(lit) {
            Node::SetCC(c, _, _) => c,
            _ => return None,
        };
        let ule_cc = cond_code(Cond::Ule);
        let ugt_cc = cond_code(Cond::Ugt);
        let is_ule = if c == ule_cc {
            pol
        } else if c == ugt_cc {
            if pol { false } else { true }
        } else {
            false
        };
        let is_ugt = if c == ugt_cc {
            pol
        } else if c == ule_cc {
            if pol { false } else { true }
        } else {
            false
        };
        if (want && is_ule) || (!want && is_ugt) {
            Some((lo, hi))
        } else {
            None
        }
    }

    /// Tag-guard exclusion: if `lit` (with polarity `pol`) says `(w & m) != k`
    /// and `(c & m) == k`, then `w != c`.
    fn exact_eq_tag_excl(ar: &Arena, w: u32, c: u64, lit: u32, pol: bool) -> bool {
        let (x, k) = match lit_vs_imm(ar, lit) {
            Some(p) => p,
            None => return false,
        };
        let m = match ar.get(x) {
            Node::And(a, b) if a == w => match ar.imm_of(b) {
                Some(m) => m,
                None => return false,
            },
            Node::And(a, b) if b == w => match ar.imm_of(a) {
                Some(m) => m,
                None => return false,
            },
            _ => return false,
        };
        let cc = match ar.get(lit) {
            Node::SetCC(cc, _, _) => cc,
            _ => return false,
        };
        let ne_cc = cond_code(Cond::Ne);
        let eq_cc = cond_code(Cond::Eq);
        let ne = if cc == ne_cc {
            pol
        } else if cc == eq_cc {
            if pol { false } else { true }
        } else {
            false
        };
        ne && (c & m) == k
    }

    /// Range exclusion: if `lit` says `w` is outside `[lo..hi]` (`want = false`) and
    /// `c` is in `[lo..hi]`, or `lit` says `w` is inside `[lo..hi]` (`want = true`) and
    /// `c` is outside `[lo..hi]`, then `w != c`.
    fn exact_eq_range_excl(ar: &Arena, w: u32, c: u64, lit: u32, pol: bool) -> bool {
        if let Some((lo, hi)) = small_range_lit(ar, w, lit, pol, false) {
            if c >= lo && c <= hi {
                return true;
            }
        }
        if let Some((lo, hi)) = small_range_lit(ar, w, lit, pol, true) {
            if c < lo || c > hi {
                return true;
            }
        }
        false
    }

    /// `W_EXACT_EQ_IMM`: `=:=` / `=/=` against an immediate constant word is word equality. The
    /// constant must carry an immediate primary tag (`c & 3 == 3`): "different words ⇒ not `=:=`"
    /// fails for a pointer-tagged constant (two boxed terms can be equal at different addresses).
    /// Also accepts tag-guard exclusion (`(w & m) != k ∧ (c & m) == k ⇒ w != c`) and contiguous
    /// `Small` range exclusion (`(w - lo) >_u span ⇒ w != c` for `c ∈ [lo..hi]`, and dual).
    fn exact_eq_imm_rule(ar: &mut Arena, op: u16, wa: u32, wb: u32, lit: u32, pol: bool, holds: bool) -> bool {
        let eq = op == OP_CMP;
        let ne = op == OP_CMP + 1;
        if !(eq || ne) {
            return false;
        }
        let imm_a = immediate_imm(ar, wa);
        let imm_b = wb != NONE && immediate_imm(ar, wb);
        if !(imm_a || imm_b) {
            return false;
        }
        let want_eq = if eq {
            holds
        } else if holds {
            false
        } else {
            true
        };
        if lit_says(ar, lit, pol, cond_code(Cond::Eq), wa, wb, want_eq) {
            return true;
        }
        if !want_eq && wb != NONE {
            let (w, c) = if imm_b {
                match ar.imm_of(wb) {
                    Some(v) => (wa, v),
                    None => return false,
                }
            } else {
                match ar.imm_of(wa) {
                    Some(v) => (wb, v),
                    None => return false,
                }
            };
            if exact_eq_tag_excl(ar, w, c, lit, pol) || exact_eq_range_excl(ar, w, c, lit, pol) {
                return true;
            }
        }
        false
    }

    /// Value of a `SwitchKey::Small` taken by value (Aeneas refuses matching an enum place
    /// `cases[i].key` directly inside loops or helper bodies).
    fn small_key_of(key: crate::ssa::SwitchKey) -> Option<i64> {
        match key {
            crate::ssa::SwitchKey::Small(k) => Some(k),
            crate::ssa::SwitchKey::Atom(_) => None,
        }
    }

    /// True iff `key` is `SwitchKey::Small(sv)` (taken by value, no `Option`/`PartialEq`).
    fn small_key_eq(key: crate::ssa::SwitchKey, sv: i64) -> bool {
        match key {
            crate::ssa::SwitchKey::Small(k) => k == sv,
            crate::ssa::SwitchKey::Atom(_) => false,
        }
    }

    /// Compare two `ValId` slices without relying on `PartialEq` trait borrows in Aeneas loops.
    fn val_ids_eq(a: &[ValId], b: &[ValId]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut same = true;
        let mut i = 0;
        while i < a.len() && same {
            if a[i].0 != b[i].0 {
                same = false;
            }
            i += 1;
        }
        same
    }

    /// True iff `c` has key `Small(sv)` and the exact same `(target, args)`.
    fn switch_case_matches(
        c: &crate::ssa::SwitchCase,
        sv: i64,
        tgt: crate::ssa::BlockId,
        args: &[ValId],
    ) -> bool {
        if !small_key_eq(c.key, sv) {
            return false;
        }
        if c.target.0 != tgt.0 {
            return false;
        }
        val_ids_eq(&c.args, args)
    }

    /// True iff the first case in `cases` with key `Small(sv)` has the exact same `(target, args)`.
    fn small_case_same_edge(
        cases: &[crate::ssa::SwitchCase],
        sv: i64,
        tgt: crate::ssa::BlockId,
        args: &[ValId],
    ) -> bool {
        let mut found = false;
        let mut same = false;
        let mut i = 0;
        while i < cases.len() && !found {
            same = switch_case_matches(&cases[i], sv, tgt, args);
            found = small_key_eq(cases[i].key, sv);
            i += 1;
        }
        same
    }

    /// When a contiguous `Small` run in `Switch Exact` lowers to `(w - lo) <=_u span`,
    /// soundness requires:
    /// 1. `pre` establishes `is_small(w)` (`(w & 0xF) == 0xF`),
    /// 2. `lit` says `lo <= w <= hi` with `lo & 0xF == 0xF`, `hi & 0xF == 0xF`, no wrap,
    /// 3. `cases[a]` is `Small(k)` with `encode_small(k) ∈ [lo..hi]`,
    /// 4. every `Small` value `lo + 16*t <= hi` matches a case with the same `(target, args)`.
    #[allow(clippy::too_many_arguments, clippy::if_same_then_else)]
    fn switch_small_range_taken(
        ar: &mut Arena,
        ps: &P,
        px: &crate::certfmt::PathExt,
        d: Decision,
        v: u32,
        cases: &[crate::ssa::SwitchCase],
        a: usize,
        work: &mut u64,
    ) -> bool {
        let k = match small_key_of(cases[a].key) {
            Some(k) => k,
            None => return false,
        };
        let (step, rule, first, count) = match d {
            Decision::FromTgtWord { step, rule, first, count } => (step, rule, first, count),
            _ => return false,
        };
        if rule != W_EXACT_EQ_IMM {
            return false;
        }
        let (lit, pol, ep) = match lit_ep_of(ps, step) {
            Some(x) => x,
            None => return false,
        };
        if !before_next_bar(ps, ep) {
            return false;
        }
        let pre = match premises(ps, px, first, count, ep) {
            Some(p) => p,
            None => return false,
        };
        let now = lits_at(ps, ep);
        let alive = alive_at(ps, ep);
        let w = wexpand(ar, &now, &alive, v, ep, work);
        if w == NONE || !is_small(ar, &pre, w) {
            return false;
        }
        let (lo, hi) = match small_range_lit(ar, w, lit, pol, true) {
            Some(p) => p,
            None => return false,
        };
        let enc_k = match crate::abi::encode_small(k) {
            Some(x) => x,
            None => return false,
        };
        if enc_k < lo || enc_k > hi {
            return false;
        }
        let tgt = cases[a].target;
        let args = &cases[a].args;
        let mut cur = lo;
        let mut ok = true;
        let mut done = false;
        while ok && !done && cur <= hi {
            let sv = (cur as i64) >> 4;
            if crate::abi::encode_small(sv) != Some(cur) {
                ok = false;
            } else if !small_case_same_edge(cases, sv, tgt, args) {
                ok = false;
            } else if hi - cur < 16 {
                done = true;
            } else {
                cur += 16;
            }
        }
        ok
    }

    /// Is `w` a constant word with an immediate primary tag (`Imm(c)`, `c & 3 == 3`)?
    fn immediate_imm(ar: &Arena, w: u32) -> bool {
        match ar.imm_of(w) {
            Some(c) => c & 3 == 3,
            None => false,
        }
    }

    /// The inline equality fast paths of a term comparison (`mach::equality_tests`):
    /// * equal words are equal terms (`==` / `=:=` hold), from a literal that the words are equal;
    /// * for `=:=`, different primary tags (`(wa ^ wb) & 3 != 0`) are different terms;
    /// * for `=:=`, an immediate word (`w & 3 == 3`) is not a literal-pool term (`Literal(n)`, a
    ///   tagged pointer, never an immediate);
    /// * for `==` / `/=`, two distinct immediate words (`wa != wb` in `pre` and
    ///   `((wa & wb) & 3) == 3`) are never numerically equal (floats and bignums are boxed, tag 2).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn term_eq_fast_rule(ar: &mut Arena, pre: &Lits, op: u16, wa: u32, wb: u32, lit: u32, pol: bool, holds: bool) -> bool {
        if op < OP_CMP || op > OP_CMP + 3 || wb == NONE {
            return false;
        }
        let c = op - OP_CMP;
        // Literal `true` / `false` (not `c == 0 || c == 2`): the extraction keeps them `Bool`.
        let eq_op = if c == 0 || c == 2 { true } else { false };
        let exact = if c <= 1 { true } else { false };
        // The decision says the terms are equal iff `equal`.
        let equal = if eq_op == holds { true } else { false };
        let eq = cond_code(Cond::Eq);
        if equal {
            lit_says(ar, lit, pol, eq, wa, wb, true) || lit_says(ar, lit, pol, eq, wb, wa, true)
        } else if exact {
            let three = ar.imm(3);
            let zero = ar.imm(0);
            let x = ar.alu(AluOp::Xor, wa, wb);
            let tags = ar.alu(AluOp::And, x, three);
            let ta = ar.alu(AluOp::And, wa, three);
            let tb = ar.alu(AluOp::And, wb, three);
            let lit_a = matches!(ar.get(wa), Node::Literal(_));
            let lit_b = matches!(ar.get(wb), Node::Literal(_));
            lit_says(ar, lit, pol, eq, tags, zero, false)
                || (lit_b && lit_says(ar, lit, pol, eq, ta, three, true))
                || (lit_a && lit_says(ar, lit, pol, eq, tb, three, true))
        } else {
            let three = ar.imm(3);
            let both_ab = ar.alu(AluOp::And, wa, wb);
            let tag_ab = ar.alu(AluOp::And, both_ab, three);
            let both_ba = ar.alu(AluOp::And, wb, wa);
            let tag_ba = ar.alu(AluOp::And, both_ba, three);
            says_ne(ar, pre, wa, wb)
                && (lit_says(ar, lit, pol, eq, tag_ab, three, true)
                    || lit_says(ar, lit, pol, eq, tag_ba, three, true))
        }
    }

    /// `W_TERM_CMP`: src decision `Cmp(OP_CMP + c)(a, b)` (words `wa`, `wb`) by literal `lit`,
    /// the sign test of a resolved term comparison `TermCmp(exact, wa, wb, e)` against 0.
    /// The comparison node must be of the literal's epoch `ep` (`TermCmp(.., y, n)` with
    /// `y == ep`): after a collection the operands' words are new addresses while `memAt y` is the
    /// old memory (NODE-ID 2).
    pub(super) fn term_cmp_rule(ar: &mut Arena, op: u16, wa: u32, wb: u32, lit: u32, pol: bool, holds: bool, floor: u32, ep: u32) -> bool {
        if op < OP_CMP || op > OP_CMP + 5 || wb == NONE {
            return false;
        }
        let c = op - OP_CMP;
        let exact: u32 = if c <= 1 { 1 } else { 0 };
        let (t, z) = match ar.get(lit) {
            Node::SetCC(_, p, q) => (p, q),
            _ => return false,
        };
        let shape = match term_cmp_of(ar.get(t)) {
            Some((x, a, b, y, _)) => x == exact && a == wa && b == wb && floor <= y && y <= ep,
            None => false,
        };
        if !shape || ar.imm_of(z) != Some(0) {
            return false;
        }
        if c == 4 {
            lit_says(ar, lit, pol, cond_code(Cond::Lt), t, z, holds)
        } else if c == 5 {
            lit_says(ar, lit, pol, cond_code(Cond::Lt), t, z, !holds)
        } else if c == 0 || c == 2 {
            lit_says(ar, lit, pol, cond_code(Cond::Eq), t, z, holds)
        } else {
            lit_says(ar, lit, pol, cond_code(Cond::Eq), t, z, !holds)
        }
    }

    /// `lit` with polarity `pol` says `SetCC(c, a, b)` is `holds`: equal node and polarity, or
    /// the negated condition with the opposite polarity.
    fn lit_says(ar: &mut Arena, lit: u32, pol: bool, c: u8, a: u32, b: u32, holds: bool) -> bool {
        // A compare with a missing operand is no literal's (and `SetCC` with a `NONE` operand
        // is not interned: ARENA-CHILDREN-BELOW).
        if a == NONE || b == NONE {
            return false;
        }
        let x = ar.intern(Node::SetCC(c, a, b));
        let nc = negate(c);
        if lit == x && pol == holds {
            true
        } else if nc != 255 {
            let y = ar.intern(Node::SetCC(nc, a, b));
            lit == y && pol != holds
        } else {
            false
        }
    }

    /// The header-subtag operand of literal `lit` about word `w`: `lit` is `SetCC(c, p, q)` with
    /// `p = And(Load(w - 2, e), HDR_SUBTAG_MASK)` (the header word of `w`'s object, read in
    /// some epoch `e`: a header never changes); `p`, or `None`.
    ///
    /// Reading the header in any epoch relies on: a header word is immutable, and a pointer
    /// word that survives an epoch boundary still points at the same object (a GC that moves
    /// an object replaces every root holding it with a fresh node at the barrier, so the old
    /// pointer node never again matches a src value's current word).
    fn header_subtag_of(ar: &mut Arena, lit: u32, w: u32, ep: u32) -> Option<u32> {
        let p = match ar.get(lit) {
            Node::SetCC(_, p, _) => p,
            _ => return None,
        };
        // `And` operands in either order (the arena orders commutative operands).
        let (x, m) = match ar.get(p) {
            Node::And(a, b) => {
                if ar.imm_of(b) == Some(crate::abi::HDR_SUBTAG_MASK) {
                    (a, b)
                } else {
                    (b, a)
                }
            }
            _ => return None,
        };
        if ar.imm_of(m) != Some(crate::abi::HDR_SUBTAG_MASK) {
            return None;
        }
        match ar.get(x) {
            // The header read of the literal's own epoch only (like `word_at`): a header read
            // before a collection is about the old copy.
            Node::Load(a, e) => {
                if e == ep && base_off(ar, a) == (w, -2) {
                    Some(p)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Is `x` the word `[w + off]` read in some epoch (`Load(w + off, e)`)? Headers and tuple
    /// fields never change, and a pointer word that survives an epoch boundary still points at
    /// the same object (see `header_subtag_of`).
    fn word_at(ar: &Arena, x: u32, w: u32, off: i64, ep: u32) -> bool {
        match ar.get(x) {
            // Read in the current epoch only: a word read before a collection is not the
            // current object's.
            Node::Load(a, e) => e == ep && base_off(ar, a) == (w, off),
            _ => false,
        }
    }

    /// The operands `(x, k)` of literal `lit` (`SetCC(c, x, k)`) when `k` is an immediate.
    fn lit_vs_imm(ar: &Arena, lit: u32) -> Option<(u32, u64)> {
        match ar.get(lit) {
            Node::SetCC(_, x, k) => ar.imm_of(k).map(|c| (x, c)),
            _ => None,
        }
    }

    /// Some literal of `pre` says the header word of `w` (read in any epoch) equals `hdr`.
    fn pre_header_is(ar: &mut Arena, pre: &Lits, w: u32, hdr: u64, ep: u32) -> bool {
        let k = ar.imm(hdr);
        let mut found = false;
        let mut i = 0;
        while i < pre.v.len() && !found {
            if let Node::SetCC(_, x, q) = ar.get(pre.v[i].0) {
                found = q == k && word_at(ar, x, w, -2, ep) && says_eq(ar, pre, x, k);
            }
            i += 1;
        }
        found
    }

    /// `W_HDR_ARITY`: tuple arity tests from the exact header word (`make_header(HDR_TUPLE, n)`
    /// is the header of exactly the tuples of arity `n`).
    /// - `TestArity(w, n)`: the literal compares the header with `make_header(HDR_TUPLE, n)`
    ///   (or the header `>> 6` with `n`). No tag premise: on a non-tuple `TestArity` is
    ///   malformed in the src semantics (`FullSsaSpec` `.tupleArity`, `beam_validator`), so
    ///   only tuples reach it, whose header is `n << 6` exactly. This relies on the src being
    ///   safe on the path (`CheckMachSound` is used under `SafeFrom`): a path where `w` is not a
    ///   tuple (and the target reads an arbitrary `[w - 2]`) is one where the src already went
    ///   wrong.
    /// - `is_tuple(w)` true: a premise says boxed, the literal says the header is some
    ///   `make_header(HDR_TUPLE, m)`.
    /// - `IsTaggedTuple(w, arity, tag)` (`arity >= 1`): true when premises say boxed and the
    ///   header is `make_header(HDR_TUPLE, arity)` and the literal says field 0 (`[w + 6]`)
    ///   is `encode_atom(tag)`; false when the literal says not boxed, or (boxed) the header
    ///   differs, or (boxed, that header) field 0 differs. Non-tuples are `false` in the src.
    #[allow(clippy::too_many_arguments)]
    fn hdr_arity_rule(ar: &mut Arena, pre: &Lits, op: u16, w: u32, b: u32, holds: bool, lit: u32, pol: bool, ep: u32) -> bool {
        use crate::abi::{encode_atom, make_header, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK};
        let (x, k) = match lit_vs_imm(ar, lit) {
            Some(p) => p,
            None => return false,
        };
        let kn = ar.imm(k);
        let eq = cond_code(Cond::Eq);
        let k3 = ar.imm(TAG_PRIMARY_MASK);
        let tag = ar.alu(crate::mach::AluOp::And, w, k3);
        let boxed = ar.imm(TAG_PRIMARY_BOXED);
        let boxed_pre = says_eq(ar, pre, tag, boxed);
        if op == OP_TEST_ARITY {
            let n = match ar.get(b) {
                Node::Int(n) => n,
                _ => return false,
            };
            // `n` in `0..2^30` (literal bounds: a constant shift extracts as a panicking shift).
            if n < 0 || n >= 0x4000_0000 {
                return false;
            }
            let whole = word_at(ar, x, w, -2, ep) && k == make_header(HDR_TUPLE, n as u64);
            let shifted = match ar.get(x) {
                Node::Shift(c, h, 6) => c == shift_code(crate::mach::ShiftOp::Shr) && word_at(ar, h, w, -2, ep) && k == n as u64,
                _ => false,
            };
            (whole || shifted) && lit_says(ar, lit, pol, eq, x, kn, holds)
        } else if op == OP_TYPE_TEST + 12 {
            holds && boxed_pre && word_at(ar, x, w, -2, ep) && k & 0x3F == 0 && lit_says(ar, lit, pol, eq, x, kn, true)
        } else if op == OP_IS_TAGGED_TUPLE {
            let p = match ar.get(b) {
                Node::Int(p) => p as u64,
                _ => return false,
            };
            let (arity, atom) = (p >> 32, p & 0xFFFF_FFFF);
            if arity == 0 || arity >= 0x100_0000 || atom >= 0x100_0000 {
                return false;
            }
            let hdr = make_header(HDR_TUPLE, arity);
            let field = word_at(ar, x, w, 6, ep) && k == encode_atom(atom as u32);
            let header = word_at(ar, x, w, -2, ep) && k == hdr;
            if holds {
                boxed_pre && pre_header_is(ar, pre, w, hdr, ep) && field && lit_says(ar, lit, pol, eq, x, kn, true)
            } else {
                lit_says(ar, lit, pol, eq, tag, boxed, false)
                    || (boxed_pre && header && lit_says(ar, lit, pol, eq, x, kn, false))
                    || (boxed_pre && pre_header_is(ar, pre, w, hdr, ep) && field && lit_says(ar, lit, pol, eq, x, kn, false))
            }
        } else {
            false
        }
    }

    /// Some literal of `l` says `p != q` (`SetCC(Ne, p, q)` true or `SetCC(Eq, p, q)` false,
    /// either operand order).
    fn says_ne(ar: &Arena, l: &Lits, p: u32, q: u32) -> bool {
        let mut found = false;
        let mut i = 0;
        while i < l.v.len() && !found {
            let (n, pol) = l.v[i];
            if let Node::SetCC(c, a, b) = ar.get(n) {
                let ne = (c == cond_code(Cond::Ne) && pol) || (c == cond_code(Cond::Eq) && !pol);
                found = ne && ((a == p && b == q) || (a == q && b == p));
            }
            i += 1;
        }
        found
    }

    /// `W_TYPE_SET`: type test `code` on word `w` from the literals `l` (the path's premises and
    /// the decision's own literal) and the type's row of `type_shape`. True: one immediate test
    /// holds, or `w` is boxed and its header subtag is one of `S`. False: every immediate test
    /// fails, and (`S` empty, or `w` is not boxed, or its header subtag is none of `S`).
    fn type_set_rule(ar: &mut Arena, l: &Lits, code: u16, w: u32, holds: bool, ep: u32) -> bool {
        use crate::abi::{TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK};
        if code == 8 || code == 9 {
            return binary_rule(ar, l, code == 8, w, holds, ep);
        }
        let (imms, subs) = match type_shape(code) {
            Some(x) => x,
            None => return false,
        };
        let hdrs = header_operands(ar, l, w, ep);
        let k3 = ar.imm(TAG_PRIMARY_MASK);
        let tag = ar.alu(crate::mach::AluOp::And, w, k3);
        let boxed = ar.imm(TAG_PRIMARY_BOXED);
        let mut imm_true = false;
        let mut imm_all_false = true;
        let mut j = 0;
        while j < imms.len() {
            let (mask, imm) = imms[j];
            let lhs = if mask == u64::MAX {
                w
            } else {
                let k = ar.imm(mask);
                ar.alu(crate::mach::AluOp::And, w, k)
            };
            let iv = ar.imm(imm);
            if says_eq(ar, l, lhs, iv) {
                imm_true = true;
            }
            if !says_ne(ar, l, lhs, iv) {
                imm_all_false = false;
            }
            j += 1;
        }
        // Some header operand equal to one of `S` / different from all of `S`.
        let mut sub_true = false;
        let mut sub_all_false = false;
        let mut h = 0;
        while h < hdrs.len() {
            let mut all_ne = true;
            let mut t = 0;
            while t < subs.len() {
                let sv = ar.imm(subs[t]);
                if says_eq(ar, l, hdrs[h], sv) {
                    sub_true = true;
                }
                if !says_ne(ar, l, hdrs[h], sv) {
                    all_ne = false;
                }
                t += 1;
            }
            if all_ne {
                sub_all_false = true;
            }
            h += 1;
        }
        let is_boxed = says_eq(ar, l, tag, boxed);
        let not_boxed = says_ne(ar, l, tag, boxed);
        if holds {
            imm_true || (is_boxed && sub_true)
        } else {
            imm_all_false && (subs.is_empty() || not_boxed || (is_boxed && sub_all_false))
        }
    }

    /// The header subtag operands `And([w - 2], HDR_SUBTAG_MASK)` (epoch `ep`) the literals of
    /// `l` compare.
    fn header_operands(ar: &mut Arena, l: &Lits, w: u32, ep: u32) -> Vec<u32> {
        let mut hdrs: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < l.v.len() {
            if let Some(p) = header_subtag_of(ar, l.v[i].0, w, ep) {
                if !hdrs.contains(&p) {
                    hdrs.push(p);
                }
            }
            i += 1;
        }
        hdrs
    }

    /// Some literal of `l` says one of the header operands `hdrs` equals (`eq`) / differs from
    /// (`!eq`) the subtag `sub`.
    fn hdr_says(ar: &mut Arena, l: &Lits, hdrs: &[u32], sub: u64, eq: bool) -> bool {
        let sv = ar.imm(sub);
        let mut found = false;
        let mut h = 0;
        while h < hdrs.len() && !found {
            found = if eq { says_eq(ar, l, hdrs[h], sv) } else { says_ne(ar, l, hdrs[h], sv) };
            h += 1;
        }
        found
    }

    /// Some header operand of `hdrs` is said different from every subtag of `subs`.
    fn hdr_none_of(ar: &mut Arena, l: &Lits, hdrs: &[u32], subs: &[u64]) -> bool {
        let mut found = false;
        let mut h = 0;
        while h < hdrs.len() && !found {
            let mut all_ne = true;
            let mut t = 0;
            while t < subs.len() {
                let sv = ar.imm(subs[t]);
                if !says_ne(ar, l, hdrs[h], sv) {
                    all_ne = false;
                }
                t += 1;
            }
            found = all_ne;
            h += 1;
        }
        found
    }

    /// Is `p` the masked payload word `And(x, mask)` (operands in either order) with `x` the
    /// word `[w + off]` of epoch `ep`, shifted right by `shr` first when `shr != 0`
    /// (`Shift(Shr, [w + off], shr)`)?
    fn masked_word(ar: &Arena, p: u32, w: u32, off: i64, shr: u8, mask: u64, ep: u32) -> bool {
        let (a, b) = match ar.get(p) {
            Node::And(a, b) => (a, b),
            _ => return false,
        };
        let x = if ar.imm_of(b) == Some(mask) {
            a
        } else if ar.imm_of(a) == Some(mask) {
            b
        } else {
            return false;
        };
        if shr == 0 {
            word_at(ar, x, w, off, ep)
        } else {
            match ar.get(x) {
                Node::Shift(c, y, k) => c == shift_code(crate::mach::ShiftOp::Shr) && k == shr && word_at(ar, y, w, off, ep),
                _ => false,
            }
        }
    }

    /// Some literal of `l` compares a masked payload word of `w` (`masked_word`) with 0 and says
    /// it is 0 (`zero`) / not 0 (`!zero`).
    #[allow(clippy::too_many_arguments)]
    fn masked_word_says(ar: &mut Arena, l: &Lits, w: u32, off: i64, shr: u8, mask: u64, ep: u32, zero: bool) -> bool {
        let z = ar.imm(0);
        let mut found = false;
        let mut i = 0;
        while i < l.v.len() && !found {
            if let Node::SetCC(_, p, q) = ar.get(l.v[i].0) {
                let x = if q == z { p } else { q };
                if (p == z || q == z) && masked_word(ar, x, w, off, shr, mask, ep) {
                    found = if zero { says_eq(ar, l, x, z) } else { says_ne(ar, l, x, z) };
                }
            }
            i += 1;
        }
        found
    }

    /// `W_TYPE_SET` for `is_binary` (`bytes`, code 8) / `is_bitstring` (code 9), the target's
    /// `mach::type_guard::binary`: boxed, then the header subtag `h`: `REFC_BIN` is a binary;
    /// `HEAP_BIN` is a bitstring whose bit size is the word `[w + 6]`; `SUB_BIN` is a match
    /// context when bit `MATCH_CTX_FLAG_BIT` of `[w + 14]` is set (no bitstring), else a
    /// bitstring of bit size `[w + 6]`; any other subtag is no bitstring. A binary is a
    /// bitstring whose bit size is a multiple of 8 (`[w + 6] & 7 == 0`). RULES.md, R3 D5.
    fn binary_rule(ar: &mut Arena, l: &Lits, bytes: bool, w: u32, holds: bool, ep: u32) -> bool {
        use crate::abi::{HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUB_BIN, TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK};
        use crate::abi_names::term_layout::{MATCH_CTX_FLAG_BIT, SUB_BIN_OFFSET, SUB_BIN_SIZE};
        // `[w + 8k - 2]` is payload word `k` (literal offsets: pinned by the asserts).
        const SIZE_OFF: i64 = 6;
        const FLAG_OFF: i64 = 14;
        const _: () = assert!(SUB_BIN_SIZE as i64 * 8 - TAG_PRIMARY_BOXED as i64 == SIZE_OFF);
        const _: () = assert!(SUB_BIN_OFFSET as i64 * 8 - TAG_PRIMARY_BOXED as i64 == FLAG_OFF);
        const _: () = assert!(MATCH_CTX_FLAG_BIT == 62);
        const _: () = assert!(crate::abi_names::term_layout::HEAP_BIN_DATA - 1 == SUB_BIN_SIZE);
        let hdrs = header_operands(ar, l, w, ep);
        let k3 = ar.imm(TAG_PRIMARY_MASK);
        let tag = ar.alu(crate::mach::AluOp::And, w, k3);
        let bx = ar.imm(TAG_PRIMARY_BOXED);
        let is_boxed = says_eq(ar, l, tag, bx);
        let not_boxed = says_ne(ar, l, tag, bx);
        let refc = hdr_says(ar, l, &hdrs, HDR_REFC_BIN, true);
        let heap = hdr_says(ar, l, &hdrs, HDR_HEAP_BIN, true);
        let sub = hdr_says(ar, l, &hdrs, HDR_SUB_BIN, true);
        let other = hdr_none_of(ar, l, &hdrs, &[HDR_REFC_BIN, HDR_HEAP_BIN, HDR_SUB_BIN]);
        let flag_clear = masked_word_says(ar, l, w, FLAG_OFF, 62, 1, ep, true);
        let flag_set = masked_word_says(ar, l, w, FLAG_OFF, 62, 1, ep, false);
        let whole = masked_word_says(ar, l, w, SIZE_OFF, 0, 7, ep, true);
        let odd = masked_word_says(ar, l, w, SIZE_OFF, 0, 7, ep, false);
        let not_bits = not_boxed || (is_boxed && (other || (sub && flag_set)));
        if holds {
            if bytes {
                is_boxed && (refc || (heap && whole) || (sub && flag_clear && whole))
            } else {
                is_boxed && (refc || heap || (sub && flag_clear))
            }
        } else if bytes {
            not_bits || (is_boxed && (heap || sub) && odd)
        } else {
            not_bits
        }
    }

    /// `W_LIT_SAME`: the condition is the target literal itself, so it holds exactly as the
    /// literal's polarity says. Only a word-layer condition (U1's exception check
    /// `SetCC(Eq, r, THE_NON_VALUE)`): a src value node (`Op` / `Fails`, a leaf, a barrier result)
    /// has a source value, which a target word equal to `0` / `1` does not fix (an `I64` `1` is
    /// not `true`), so it is refused (RULES `W_LIT_SAME`, U1-EXC-TGT-WORD).
    fn lit_same(ar: &Arena, cond: u32, holds: bool, lit: u32, pol: bool) -> bool {
        match ar.get(cond) {
            Node::Val(_) => false,
            Node::Int(_) => false,
            Node::AtomC(_) => false,
            Node::NilC => false,
            Node::FloatC(_) => false,
            Node::LitC(_) => false,
            Node::I64C(_) => false,
            Node::BoolC(_) => false,
            Node::F64C(_) => false,
            Node::Op(_, _, _) => false,
            Node::Fails(_, _, _) => false,
            Node::Fresh(_) => false,
            _ => lit == cond && pol == holds,
        }
    }

    /// The epoch of the resolved comparison whose word the literal `lit` tests (`NONE`: another literal).
    fn lit_cmp_epoch(ar: &Arena, lit: u32) -> u32 {
        let t = match ar.get(lit) {
            Node::SetCC(_, p, _) => p,
            _ => return NONE,
        };
        match term_cmp_of(ar.get(t)) {
            Some((_, _, _, y, _)) => y,
            None => NONE,
        }
    }

    /// `W_TERM_CMP` for a comparison made in an epoch `y` before the literal's, with no collection since
    /// (BIFCMP-EPOCH-CARRY): the operands' words are those of `y`, where a field of an operand is a load of
    /// `y`'s memory. No object of the epoch's view moved or changed since, so `y`'s memory has its words too.
    #[allow(clippy::too_many_arguments)]
    fn term_cmp_carried(ar: &mut Arena, ps: &P, op: u16, a: u32, b: u32, lit: u32, pol: bool, holds: bool, ep: u32, work: &mut u64) -> bool {
        let floor = gc_floor(&ps.gc_epochs, ep);
        let y = lit_cmp_epoch(ar, lit);
        if b == NONE || y < floor || y >= ep {
            return false;
        }
        let alive = alive_at(ps, ep);
        let now = lits_at(ps, ep);
        let wa = wexpand(ar, &now, &alive, a, y, work);
        let wb = wexpand(ar, &now, &alive, b, y, work);
        if wa == NONE || wb == NONE {
            return false;
        }
        if !value_leaves_kept(ar, a, b, wa, wb) {
            return false;
        }
        term_cmp_rule(ar, op, wa, wb, lit, pol, holds, floor, ep)
    }

    fn is_query_prim_code(code: u32) -> bool {
        use crate::mach_verify::linear::table::{prim_row, PrimResult};
        match prim_row(code) {
            Some(r) => match r.result {
                PrimResult::Query => true,
                PrimResult::XRegs(_) => false,
                PrimResult::XRegsTail => false,
            },
            None => false,
        }
    }

    fn bar_is_prim_query(b: &Bar, cond: u32, ep: u32) -> bool {
        if b.op == B_PRIM && b.epoch <= ep && b.results.len() == 1 && b.results[0] == cond && !b.imm.is_empty() {
            is_query_prim_code(b.imm[0] as u32)
        } else {
            false
        }
    }

    /// Is `cond` the single result of an earlier `B_PRIM` barrier on this path whose opcode
    /// (`imm[0]`) is an admitted `PrimResult::Query` primitive (and `bar.epoch <= ep`)?
    fn is_prim_query_bar(ps: &P, cond: u32, ep: u32) -> bool {
        let mut i = 0;
        while i < ps.bars.len() {
            if bar_is_prim_query(&ps.bars[i], cond, ep) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// `W_PRIM_BOOL`: `cond` is a `Val(dst)` produced by an admitted `PrimResult::Query` `B_PRIM`
    /// barrier (`0` for `false`, `1` for `true`) and still alive in epoch `ep`. The literal tests
    /// `cond == 0` / `!= 0` (or `cond == 1` / `!= 1`).
    fn prim_bool_rule(ar: &mut Arena, ps: &P, cond: u32, holds: bool, lit: u32, pol: bool, ep: u32) -> bool {
        let is_val = match ar.get(cond) {
            Node::Val(_) => true,
            _ => false,
        };
        if !is_val {
            return false;
        }
        let alive = alive_at(ps, ep);
        if crate::certcheck_word::alive_leaf(&alive, cond) == NONE {
            return false;
        }
        if !is_prim_query_bar(ps, cond, ep) {
            return false;
        }
        let zero = ar.imm(0);
        let one = ar.imm(1);
        let eq = cond_code(Cond::Eq);
        lit_says(ar, lit, pol, eq, cond, zero, !holds)
            || lit_says(ar, lit, pol, eq, zero, cond, !holds)
            || lit_says(ar, lit, pol, eq, cond, one, holds)
            || lit_says(ar, lit, pol, eq, one, cond, holds)
    }

    /// `W_FUN_ARITY`: inline fast path of `is_function(fun, arity)` on a local closure (`HDR_FUN`).
    /// Premises say `w_fun` is boxed with header subtag `HDR_FUN` in epoch `ep`, and the literal
    /// tests the 4-byte entry arity at `Load(w_fun + 6, ep) + 24` equal to `expected` (`Eq`,
    /// matching `holds` and `pol`, either operand order).
    #[allow(clippy::too_many_arguments)]
    fn fun_arity_rule(ar: &mut Arena, pre: &Lits, w_fun: u32, w_arity: u32, holds: bool, lit: u32, pol: bool, ep: u32) -> bool {
        use crate::abi::{HDR_FUN, SMALL_SHIFT, TAG_PRIMARY_BOXED, TAG_PRIMARY_MASK, TAG_SMALL, TAG_SMALL_MASK};
        use crate::abi_names::term_layout::{FUN_ENTRY_ARITY_OFFSET, LOCAL_FUN_ENTRY};
        let k3 = ar.imm(TAG_PRIMARY_MASK);
        let tag = ar.alu(crate::mach::AluOp::And, w_fun, k3);
        let boxed = ar.imm(TAG_PRIMARY_BOXED);
        if !says_eq(ar, pre, tag, boxed) {
            return false;
        }
        let hdr_fun = ar.imm(HDR_FUN);
        let mut fun_pre = false;
        let mut i = 0;
        while i < pre.v.len() && !fun_pre {
            let (n, np) = pre.v[i];
            if let Some(sub) = header_subtag_of(ar, n, w_fun, ep) {
                if lit_says(ar, n, np, cond_code(Cond::Eq), sub, hdr_fun, true) {
                    fun_pre = true;
                }
            }
            i += 1;
        }
        if !fun_pre {
            return false;
        }
        let (a, b) = match ar.get(lit) {
            Node::SetCC(_, a, b) => (a, b),
            _ => return false,
        };
        let entry_off = (LOCAL_FUN_ENTRY as i64) * 8 - (TAG_PRIMARY_BOXED as i64);
        let arity_off = FUN_ENTRY_ARITY_OFFSET as i64;
        let is_actual = |ar: &Arena, x: u32| -> bool {
            match ar.get(x) {
                Node::Opaque(k, addr, e) if k == OPQ_LOAD_NARROW + 4 && ar.imm_of(e) == Some(ep as u64) => {
                    let (base, off) = base_off(ar, addr);
                    off == arity_off && word_at(ar, base, w_fun, entry_off, ep)
                }
                _ => false,
            }
        };
        let is_expected = |ar: &mut Arena, x: u32| -> bool {
            if let Some(k) = ar.imm_of(x) {
                if let Some(bits) = ar.imm_of(w_arity) {
                    return bits & TAG_SMALL_MASK == TAG_SMALL && (bits >> SMALL_SHIFT) == k;
                }
                return false;
            }
            match ar.get(x) {
                Node::Shift(sc, src, amt) if sc == shift_code(crate::mach::ShiftOp::Shr) && amt as u32 == SMALL_SHIFT && src == w_arity => {
                    let sm_mask = ar.imm(TAG_SMALL_MASK);
                    let atag = ar.alu(crate::mach::AluOp::And, w_arity, sm_mask);
                    let sm = ar.imm(TAG_SMALL);
                    says_eq(ar, pre, atag, sm)
                }
                _ => false,
            }
        };
        let (actual, expected) = if is_actual(ar, a) && is_expected(ar, b) {
            (a, b)
        } else if is_actual(ar, b) && is_expected(ar, a) {
            (b, a)
        } else {
            return false;
        };
        let eq = cond_code(Cond::Eq);
        lit_says(ar, lit, pol, eq, actual, expected, holds)
    }

    /// Word rules for decisions (`W_*`): build the rule's tgt shape from `cond`'s operands.
    /// The operands' words are expanded in the literal's epoch `ep` (the target memory the literal
    /// was taken in: the decision is about the words of that moment).
    fn word_rule(ar: &mut Arena, ps: &P, pre: &Lits, rule: u16, cond: u32, holds: bool, lit: u32, pol: bool, ep: u32, work: &mut u64) -> bool {
        if rule == crate::certcheck_word::W_LIT_SAME {
            return lit_same(ar, cond, holds, lit, pol);
        }
        if rule == crate::certcheck_word::W_PRIM_BOOL {
            return prim_bool_rule(ar, ps, cond, holds, lit, pol, ep);
        }
        let (op, a, b) = match ar.get(cond) {
            Node::Op(op, a, b) => (op, a, b),
            Node::Fails(op, a, b) => (op | 0x8000, a, b),
            _ => return false,
        };
        if rule == W_TERM_CMP && exact_eq_lit_tuple_rule(ar, ps, pre, op, a, b, lit, pol, holds, ep, work) {
            return true;
        }
        let alive = alive_at(ps, ep);
        let now = lits_at(ps, ep);
        let wa = wexpand(ar, &now, &alive, a, ep, work);
        let wb = if b == NONE { NONE } else { wexpand(ar, &now, &alive, b, ep, work) };
        if wa == NONE || (b != NONE && wb == NONE) {
            return false;
        }
        // Every SSA value the operands read must still be read by their words: `wexpand`
        // flattens and cancels (`x - x`), and a cancelled value may be dead after a collection.
        if !value_leaves_kept(ar, a, b, wa, wb) {
            return false;
        }
        if rule == W_I64_CMP {
            // EQ_I64 / LT_I64: the compare of the two words.
            if op == OP_EQ_I64 {
                lit_says(ar, lit, pol, cond_code(Cond::Eq), wa, wb, holds)
            } else if op == OP_LT_I64 {
                lit_says(ar, lit, pol, cond_code(Cond::Lt), wa, wb, holds)
            } else {
                false
            }
        } else if rule == W_TERM_ORDER {
            term_order_rule(ar, pre, op, wa, wb, lit, pol, holds)
        } else if rule == W_TERM_CMP {
            // The comparison's runtime path, or one of its inline fast paths (two smalls: the
            // word order; an immediate operand of `=:=`: word equality): one decision, whichever
            // path the target took.
            term_cmp_rule(ar, op, wa, wb, lit, pol, holds, gc_floor(&ps.gc_epochs, ep), ep)
                || term_order_rule(ar, pre, op, wa, wb, lit, pol, holds)
                || exact_eq_imm_rule(ar, op, wa, wb, lit, pol, holds)
                || term_eq_fast_rule(ar, pre, op, wa, wb, lit, pol, holds)
                || term_cmp_carried(ar, ps, op, a, b, lit, pol, holds, ep, work)
        } else if rule == W_EXACT_EQ_IMM {
            exact_eq_imm_rule(ar, op, wa, wb, lit, pol, holds)
        } else if rule == crate::certcheck_word::W_TERM_ADD && !holds {
            // `Fails(ADD_TERM / SUB_TERM / MUL_TERM, a, b)` is false: both small, no overflow.
            let is_add = op == (OP_ADD_TERM | 0x8000);
            let is_sub = op == (OP_SUB_TERM | 0x8000);
            let is_mul = op == (OP_MUL_TERM | 0x8000);
            if !(is_add || is_sub || is_mul) || !is_small(ar, pre, wa) || !is_small(ar, pre, wb) {
                return false;
            }
            let fif = ar.imm(15);
            let b15 = ar.add(wb, fif, true);
            let _ = lit;
            if is_mul {
                let a4 = ar.shift(crate::mach::ShiftOp::Sar, wa, 4);
                no_ovf_mul(ar, pre, a4, b15)
            } else {
                no_ovf(ar, pre, wa, b15, is_sub)
            }
        } else if rule == W_HDR_ARITY {
            hdr_arity_rule(ar, pre, op, wa, b, holds, lit, pol, ep)
        } else if rule == W_TYPE_SET && op >= OP_TYPE_TEST && op < OP_TYPE_TEST + 100 {
            // The premises and the decision's own literal.
            let mut all = Lits::new();
            let mut i = 0;
            while i < pre.v.len() {
                all.push(pre.v[i].0, pre.v[i].1);
                i += 1;
            }
            all.push(lit, pol);
            type_set_rule(ar, &all, op - OP_TYPE_TEST, wa, holds, ep)
        } else if rule == crate::certcheck_word::W_UNBOX && !holds {
            op == (OP_UNBOX_I64 | 0x8000) && is_small(ar, pre, wa)
        } else if rule == crate::certcheck_word::W_FUN_ARITY && op == OP_IS_FUN_ARITY {
            fun_arity_rule(ar, pre, wa, wb, holds, lit, pol, ep)
        } else if rule == crate::certcheck_word::W_I64_ARITH && !holds {
            let is_add = op == (OP_ADD_I64 | 0x8000);
            let is_sub = op == (OP_SUB_I64 | 0x8000);
            let is_mul = op == (OP_MUL_I64 | 0x8000);
            ((is_add || is_sub) && no_ovf(ar, pre, wa, wb, is_sub))
                || (is_mul && no_ovf_mul(ar, pre, wa, wb))
        } else {
            false
        }
    }

    /// Walk the src blocks of the path; returns the edge out of the last block, or its exit.
    fn src_walk(ar: &mut Arena, f: &SsaFunction, cert: &Cert, ci: usize, px: &crate::certfmt::PathExt, pc: &crate::certfmt::PathCert, ps: &mut P, work: &mut u64) -> SrcOut {
        if pc.f_blocks.len() != pc.f_arms.len() || ci >= cert.cut.cuts.len() {
            return SrcOut::Bad(CC_FORMAT);
        }
        // The src walk starts at the start cut's src block (Route A's `path_ok` checks the same;
        // the target side starts at `cuts[ci].0` by construction: `path_code` finds `ci` from
        // `g_blocks[0]`).
        let start = cert.cut.cuts[ci].1;
        if !pc.f_blocks.is_empty() && pc.f_blocks[0] != start {
            return SrcOut::Bad(CC_FORMAT);
        }
        if pc.f_blocks.is_empty() {
            // Stutter: the src stays at the start of its block, the start cut's src block.
            return match pc.end {
                PathEnd::Block(b) if b != start => SrcOut::Bad(CC_FORMAT),
                PathEnd::Block(b) => {
                    let params = block_params(ar, f, ps, b);
                    if ar.overflow {
                        SrcOut::Bad(REJECT_SIZE)
                    } else {
                        SrcOut::Edge(b, params)
                    }
                }
                _ => SrcOut::Bad(CC_END),
            };
        }
        let mut out = SrcOut::Bad(CC_END);
        let mut bi = 0;
        let mut going = true;
        while going && bi < pc.f_blocks.len() {
            let (o, more) = src_block(ar, f, px, pc, ps, bi, work);
            out = o;
            going = more;
            bi += 1;
        }
        out
    }

    /// Block `bi` of the src walk: its rows and its terminator. `true` when the walk goes on
    /// into the next block (the edge's arguments are bound to that block's parameters).
    fn src_block(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, pc: &crate::certfmt::PathCert, ps: &mut P, bi: usize, work: &mut u64) -> (SrcOut, bool) {
        let b = pc.f_blocks[bi] as usize;
        if b >= f.blocks.len() {
            return (SrcOut::Bad(CC_FORMAT), false);
        }
        let arm = pc.f_arms[bi];
        let fr = failure_row(&f.blocks[b], arm);
        let nfail = fail_rows(&f.blocks[b].instrs);
        let n = f.blocks[b].instrs.len();
        let mut k = 0;
        let mut left: Option<SrcOut> = None;
        while k < n && left.is_none() {
            let takes = fr != NONE && fr as usize == k;
            let r = src_row(ar, f, px, ps, b, k, takes, work);
            left = row_left(r);
            ps.step += 1;
            k += 1;
        }
        let by_term = left.is_none() && arm >= nfail;
        let res = match left {
            Some(x) => x,
            None => {
                if arm < nfail {
                    SrcOut::Bad(CC_FORMAT)
                } else {
                    let r = src_term(ar, f, px, ps, b, arm - nfail, work);
                    ps.step += 1;
                    r
                }
            }
        };
        // SELF-TAIL-ENTRY: the self tail call's edge replaces the frame, so it is the src
        // path's last step (the walk never carries this activation's bindings into the next).
        let last_only = by_term && ends_in_self_tail(f, b);
        match res {
            SrcOut::Edge(t, a) => {
                if bi + 1 < pc.f_blocks.len() {
                    if last_only || pc.f_blocks[bi + 1] != t || !bind_params(f, ps, t, &a) {
                        (SrcOut::Bad(CC_FORMAT), false)
                    } else {
                        (SrcOut::Edge(t, a), true)
                    }
                } else {
                    (SrcOut::Edge(t, a), false)
                }
            }
            other => (other, false),
        }
    }

    fn row_left(r: RowOut) -> Option<SrcOut> {
        match r {
            RowOut::Next => None,
            RowOut::Left(t, a) => Some(SrcOut::Edge(t, a)),
            RowOut::Bad(x) => Some(SrcOut::Bad(x)),
        }
    }

    fn fail_rows(instrs: &[SsaInstr]) -> u32 {
        let mut n: u32 = 0;
        let mut k = 0;
        while k < instrs.len() {
            if instr_edge(&instrs[k]).is_some() {
                n += 1;
            }
            k += 1;
        }
        n
    }

    /// Bind block `t`'s parameters to `a`; `false` on an arity mismatch.
    fn bind_params(f: &SsaFunction, ps: &mut P, t: u32, a: &[u32]) -> bool {
        let prm = &f.blocks[t as usize].params;
        if prm.len() != a.len() {
            return false;
        }
        let mut q = 0;
        while q < prm.len() {
            ps.env[prm[q].0 as usize] = a[q];
            q += 1;
        }
        true
    }

    fn block_params(ar: &mut Arena, f: &SsaFunction, ps: &P, b: u32) -> Vec<u32> {
        let prm = &f.blocks[b as usize].params;
        let mut out = Vec::new();
        let mut i = 0;
        while i < prm.len() {
            out.push(src_val(ar, f, ps, prm[i].0));
            i += 1;
        }
        out
    }

    enum RowOut {
        Next,
        Left(u32, Vec<u32>),
        Bad(u8),
    }

    /// The first row of `body` after its leading runtime checks (`RedsCheck` / `HeapCheck`):
    /// `Some(index)`, `None` when there is none (Lean `afterReductionHeader`).
    fn after_reduction_header(body: &[SsaInstr]) -> Option<usize> {
        let mut i = 0;
        let mut found = None;
        while i < body.len() && found.is_none() {
            match &body[i] {
                SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. } => i += 1,
                _ => found = Some(i),
            }
        }
        found
    }

    /// Does `body`, after its leading runtime checks, start with a `GetException` (or, when
    /// `catch`, also a `CatchValue`) primitive with no failure edge?
    fn lands_on(body: &[SsaInstr], catch: bool) -> bool {
        match after_reduction_header(body) {
            Some(i) => match &body[i] {
                SsaInstr::Prim { op: crate::ssa::PrimOp::GetException, fail: None, .. } => true,
                SsaInstr::Prim { op: crate::ssa::PrimOp::CatchValue, fail: None, .. } => catch,
                _ => false,
            },
            None => false,
        }
    }

    /// The block of an exit edge, `NONE` when there is none. (A helper, so that `src_row`'s
    /// continuation is not split on the `Option`.)
    fn exit_block(e: &Option<crate::ssa::BlockId>) -> u32 {
        match e {
            Some(h) => h.0,
            None => NONE,
        }
    }

    /// A row whose failure edge enters a handler landing and is neither a BIF call nor a direct
    /// call (U1 relates those). A helper, so that `src_row`'s continuation is not split on the `&&`.
    fn handler_edge_unrelated(f: &SsaFunction, ins: &SsaInstr) -> bool {
        edge_into_handler(f, ins) && !is_call_bif(ins)
    }

    /// An effect row taken with no exception edge to leave by. A helper, so that `src_row`'s
    /// continuation is not split on the `&&`.
    fn takes_without_edge(takes: bool, handler: u32) -> bool {
        takes && handler == NONE
    }

    /// Branch-only `Prim` (`B_PRIM` with a failure handler): `res[0]` is `cret` (`0` = miss),
    /// `res[1..]` are the row's defined values on the hit path. Kept as a helper so `src_row`'s
    /// continuation is not duplicated in Aeneas symbolic execution.
    fn prim_bo_row(
        ar: &mut Arena,
        ps: &mut P,
        px: &crate::certfmt::PathExt,
        defs: &[(ValId, u32)],
        res: &[u32],
        handler: u32,
        takes: bool,
        work: &mut u64,
    ) -> RowOut {
        if res.len() != defs.len() + 1 {
            return RowOut::Bad(CC_SYNC);
        }
        let zero = ar.imm(0);
        let raised = ar.intern(Node::SetCC(cond_code(crate::mach::Cond::Eq), res[0], zero));
        if ar.overflow {
            return RowOut::Bad(REJECT_SIZE);
        }
        let dc = match next_dec(ps, px) {
            Some(x) => x,
            None => return RowOut::Bad(CC_DECIDE),
        };
        if !checks_last_call(ps, dc) {
            return RowOut::Bad(CC_DECIDE);
        }
        let justified = justifies(ar, ps, px, dc, raised, takes, work);
        if ar.overflow {
            return RowOut::Bad(REJECT_SIZE);
        }
        if !justified {
            return RowOut::Bad(CC_DECIDE);
        }
        if takes {
            if !all_fresh(ar, &res[1..]) {
                return RowOut::Bad(CC_SYNC);
            }
            clear_defs(ps, defs);
            return RowOut::Left(handler, Vec::new());
        }
        let mut d = 0;
        while d < defs.len() {
            ps.env[defs[d].0 .0 as usize] = res[d + 1];
            d += 1;
        }
        RowOut::Next
    }

    /// Is a barrier row a branch-only `Prim` (`B_PRIM` with a failure handler)?
    fn is_prim_branch_only(op: u32, handler: u32) -> bool {
        if op == B_PRIM {
            handler != NONE
        } else {
            false
        }
    }

    /// `exc_decide`'s outcome: the call raised and the row leaves for its handler landing.
    const EXC_RAISED: u8 = 255;

    /// U1, a BIF call with an exception edge into `handler` (`NONE`: no edge, nothing to decide).
    /// The target's exception check (`exc_check`: `CmpRI r, THE_NON_VALUE; Jcc Eq h`) is a branch
    /// on exactly `SetCC(Eq, r, THE_NON_VALUE)` of the barrier's result word `r`. The call raised
    /// iff that holds: one decision, justified like a fallible row's. `VALID`: not raised (the
    /// row goes on), `EXC_RAISED`: taken, else the reject code.
    fn exc_decide(ar: &mut Arena, ps: &mut P, px: &crate::certfmt::PathExt, res: &[u32], handler: u32, takes: bool, work: &mut u64) -> u8 {
        if handler == NONE {
            return VALID;
        }
        if res.len() != 1 {
            return CC_SYNC;
        }
        let nv = ar.imm(crate::abi::TERM_THE_NON_VALUE);
        let raised = ar.intern(Node::SetCC(cond_code(crate::mach::Cond::Eq), res[0], nv));
        if ar.overflow {
            return REJECT_SIZE;
        }
        let dc = match next_dec(ps, px) {
            Some(x) => x,
            None => return CC_DECIDE,
        };
        // Only a target-word decision (`W_LIT_SAME` on the check's literal): no DERIVE row
        // concludes a word-layer `SetCC`, so a `Derive` here could pass only through `⊥`
        // (RULES.md U1-EXC-TGT-WORD).
        // The check is the target's first branch after the call, in the epoch the call's barrier
        // opened: no other literal, no boundary comes while the path is not yet decided
        // (U1-EXC-FIRST).
        if !checks_last_call(ps, dc) {
            return CC_DECIDE;
        }
        let justified = justifies(ar, ps, px, dc, raised, takes, work);
        if ar.overflow {
            return REJECT_SIZE;
        }
        if !justified {
            return CC_DECIDE;
        }
        if takes {
            return EXC_RAISED;
        }
        VALID
    }

    /// Is `d` a `FromTgtWord` decision (the only kind `exc_decide` accepts) whose literal is of the
    /// epoch opened by the last consumed barrier, the call's own, and is the first one taken there?
    fn checks_last_call(ps: &P, d: Decision) -> bool {
        match d {
            Decision::FromTgtWord { step, .. } => match lit_ep_of(ps, step) {
                Some((lit, pol, ep)) => ep != NONE && ep == call_epoch(ps) && first_lit_is(ps, ep, lit, pol),
                None => false,
            },
            _ => false,
        }
    }

    /// Is `(lit, pol)` the first literal taken in epoch `ep`?
    fn first_lit_is(ps: &P, ep: u32, lit: u32, pol: bool) -> bool {
        let i = first_lit(ps, ep);
        if i < ps.lit_at.len() {
            ps.lit_at[i].1 == lit && ps.lit_at[i].2 == pol
        } else {
            false
        }
    }

    /// The index in `ps.lit_at` of the first literal taken in epoch `ep` (its length: none).
    fn first_lit(ps: &P, ep: u32) -> usize {
        let mut i = 0;
        while i < ps.lit_at.len() && ps.lit_at[i].3 != ep {
            i += 1;
        }
        i
    }

    /// The epoch the last consumed barrier opened (`NONE`: no barrier consumed).
    fn call_epoch(ps: &P) -> u32 {
        if ps.next_bar == 0 || ps.next_bar > ps.bars.len() {
            NONE
        } else {
            ps.bars[ps.next_bar - 1].epoch.saturating_add(1)
        }
    }

    /// Is `ins` a `CallBif` or `CallDirect` row? (A helper, so that `src_row`'s continuation is
    /// not split.)
    fn is_call_bif(ins: &SsaInstr) -> bool {
        matches!(ins, SsaInstr::CallBif { .. } | SsaInstr::CallDirect { .. })
    }

    /// Does row `ins` have a failure edge into an exception handler landing (`handler_at`)? A
    /// helper of its own, so that `src_row`'s continuation is not split on the edge's `Option`.
    fn edge_into_handler(f: &SsaFunction, ins: &SsaInstr) -> bool {
        match instr_edge(ins) {
            Some(e) => handler_at(f, e.0 as usize),
            None => false,
        }
    }

    /// Is block `edge` of `f` an exception handler landing (Lean `handlerAt f edge` is `some _`,
    /// `Opt/Extracted/CoreToFullSsaExt.lean`): after its leading runtime checks it starts with
    /// `CatchValue` / `GetException`, or it has no other row and jumps to a block that starts
    /// (after its runtime checks) with `GetException`. Out of range: no.
    pub fn handler_at(f: &SsaFunction, edge: usize) -> bool {
        if edge >= f.blocks.len() {
            return false;
        }
        let row = &f.blocks[edge];
        match after_reduction_header(&row.instrs) {
            Some(_) => lands_on(&row.instrs, true),
            None => match &row.term {
                SsaTerm::Jump { target, .. } => {
                    let d = target.0 as usize;
                    d < f.blocks.len() && lands_on(&f.blocks[d].instrs, false)
                }
                _ => false,
            },
        }
    }

    /// On the raised outcome a call defines nothing: its defs are cleared and no longer readable
    /// from the start contract, so a later read of one (a loop back to a cut after the call) is
    /// refused instead of taking the start node `Val(dst)` or an earlier round's, and no end
    /// mapping can match a def through it (fail-closed). A helper, so that `src_row`'s extraction
    /// does not copy this loop per instruction kind.
    fn clear_defs(ps: &mut P, defs: &[(ValId, u32)]) {
        let mut d = 0;
        while d < defs.len() {
            let u = defs[d].0 .0 as usize;
            ps.env[u] = NONE;
            if u < ps.readable.len() {
                ps.readable[u] = false;
            }
            d += 1;
        }
    }

    fn src_row(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, b: usize, k: usize, takes: bool, work: &mut u64) -> RowOut {
        let ins = &f.blocks[b].instrs[k];
        let mut uses: Vec<ValId> = Vec::new();
        instr_uses(ins, &mut uses);
        let args = syms(ar, f, ps, &uses);
        // After every call that interns: an overflowed arena (`MAX_NODES`) means nothing from
        // here on (fail closed at the row, not only after the whole walk).
        if ar.overflow {
            return RowOut::Bad(REJECT_SIZE);
        }
        if has_none(&args) {
            return RowOut::Bad(CC_UNLISTED);
        }
        if let SsaInstr::CallBif { dst, mod_atom, fun_atom, args: bargs, exc, .. } = ins {
            // A non-tail `ApplyMfaPacked` call whose target is not an admitted builtin emits
            // `B_CALL_APPLY` with constant encoded `[m, f]` lead words. In FullSsa `fCallExt` and
            // `fApply (.atom m) (.atom f)` call the same `fInvokeExport` (`.evApply` is erased).
            if !takes && ps.next_bar < ps.bars.len() && ps.bars[ps.next_bar].op == B_CALL_APPLY && exit_block(exc) == NONE {
                return call_bif_apply_row(ar, f, px, ps, *dst, *mod_atom, *fun_atom, bargs, &args, ins, takes, work);
            }
            // Only a BIF-first name is a BIF barrier (`bif_first`); any other import is a call
            // into a module, not related here.
            if !has_key(&ps.bifs, (*mod_atom, *fun_atom, bargs.len())) {
                return RowOut::Bad(CC_UNDEF);
            }
        }
        // A failure edge into an exception handler raises there (the lift's `caughtPrimitive`),
        // it does not jump to a failure block: not related on this side, as `tgt_cover` refuses
        // a target barrier with a handler (`CC_COVER`). A BIF call's handler edge is (U1, below:
        // the target's exception check is a plain branch into the handler).
        if handler_edge_unrelated(f, ins) {
            return RowOut::Bad(CC_UNDEF);
        }
        let s = instr_sym(ar, f, ins, &args);
        if ar.overflow {
            return RowOut::Bad(REJECT_SIZE);
        }
        match arith_kind(ps, px, ins, &s) {
            Kind::Marker => {
                if takes {
                    RowOut::Bad(CC_FORMAT)
                } else {
                    RowOut::Next
                }
            }
            Kind::Pure => {
                if takes || s.defs.len() != 1 {
                    return RowOut::Bad(CC_UNDEF);
                }
                if is_fun_arity_prim(ins) {
                    if !fun_arity_types_ok(f, ins) || args.len() != 2 || args[0] == NONE || args[1] == NONE {
                        return RowOut::Bad(CC_UNDEF);
                    }
                    ps.env[s.defs[0].0 .0 as usize] = ar.intern(Node::Op(OP_IS_FUN_ARITY, args[0], args[1]));
                    return RowOut::Next;
                }
                if s.defs[0].1 == NONE {
                    return RowOut::Bad(CC_UNDEF);
                }
                ps.env[s.defs[0].0 .0 as usize] = s.defs[0].1;
                RowOut::Next
            }
            Kind::Fallible => {
                if s.defs.len() != 1 || s.fails == NONE {
                    return RowOut::Bad(CC_UNDEF);
                }
                let d = match next_dec(ps, px) {
                    Some(d) => d,
                    None => return RowOut::Bad(CC_DECIDE),
                };
                let justified = justifies(ar, ps, px, d, s.fails, takes, work);
                if ar.overflow {
                    return RowOut::Bad(REJECT_SIZE);
                }
                if !justified {
                    return RowOut::Bad(CC_DECIDE);
                }
                ps.decided.push((s.fails, takes));
                if takes {
                    match s.exit {
                        Some(t) => RowOut::Left(t.0, Vec::new()),
                        None => RowOut::Bad(CC_END),
                    }
                } else {
                    ps.env[s.defs[0].0 .0 as usize] = s.defs[0].1;
                    RowOut::Next
                }
            }
            Kind::Unsupported => RowOut::Bad(CC_UNDEF),
            _ => {
                // An effect: the next tgt barrier, by the certificate's pair.
                if !barrier_prim_types_ok(f, ins) {
                    return RowOut::Bad(CC_UNDEF);
                }
                let handler = exit_block(&s.exit);
                if takes_without_edge(takes, handler) {
                    // Exception edges are not related on this side yet (uncovered).
                    return RowOut::Bad(CC_END);
                }
                let key = match barrier_key(ins) {
                    Some(x) => x,
                    None => return RowOut::Bad(CC_UNDEF),
                };
                let paired = pair_barrier(ar, f, px, ps, &key, work);
                if ar.overflow {
                    return RowOut::Bad(REJECT_SIZE);
                }
                let res = match paired {
                    Some(r) => r,
                    None => return RowOut::Bad(CC_SYNC),
                };
                // Branch-only `Prim` (`B_PRIM` with a failure edge) prepends `cret` at `res[0]`.
                if is_prim_branch_only(key.0, handler) {
                    return prim_bo_row(ar, ps, px, &s.defs, &res, handler, takes, work);
                }
                // Results: the src row's defs take the barrier's shared result nodes.
                if s.defs.len() != res.len() {
                    return RowOut::Bad(CC_SYNC);
                }
                // SRC-ROW-AT-DST: each result is this row's own `Val(dst)`, not another row's.
                // On the raised outcome it is a fresh word: the call returned no value.
                if !results_named(ar, &s.defs, &res, takes) {
                    return RowOut::Bad(CC_SYNC);
                }
                // U1: a BIF call with an exception edge decides whether it raised (a helper, so
                // that `src_row`'s continuation is not duplicated per outcome).
                let ex = exc_decide(ar, ps, px, &res, handler, takes, work);
                if ex == EXC_RAISED {
                    clear_defs(ps, &s.defs);
                    return RowOut::Left(handler, Vec::new());
                }
                if ex != VALID {
                    return RowOut::Bad(ex);
                }
                let mut d = 0;
                while d < s.defs.len() {
                    ps.env[s.defs[d].0 .0 as usize] = res[d];
                    d += 1;
                }
                RowOut::Next
            }
        }
    }

    /// `src_row`'s check of a paired barrier's results: the row's own `Val(dst)`s, or, when the
    /// row leaves by its exception edge, fresh words.
    fn results_named(ar: &Arena, defs: &[(ValId, u32)], res: &[u32], takes: bool) -> bool {
        if takes {
            all_fresh(ar, res)
        } else {
            results_are_dsts(ar, defs, res)
        }
    }

    fn all_fresh(ar: &Arena, res: &[u32]) -> bool {
        let mut ok = true;
        let mut d = 0;
        while d < res.len() && ok {
            ok = matches!(ar.get(res[d]), Node::Fresh(_));
            d += 1;
        }
        ok
    }

    /// Is each of a paired barrier's results `res` the leaf `Val(dst)` of the row's destination it is
    /// bound to? The path's start named them from the certificate's pairs (`paired_results`); a
    /// result of another row, or an unpaired barrier's fresh word, has another meaning and lane.
    /// `res` has as many entries as `defs`.
    fn results_are_dsts(ar: &Arena, defs: &[(ValId, u32)], res: &[u32]) -> bool {
        let mut ok = true;
        let mut d = 0;
        while d < defs.len() && ok {
            ok = is_val_of(ar, res[d], defs[d].0);
            d += 1;
        }
        ok
    }

    /// Is node `n` the leaf of value `v`? (A helper outside the loop, for Aeneas.)
    fn is_val_of(ar: &Arena, n: u32, v: ValId) -> bool {
        match ar.get(n) {
            Node::Val(u) => u == v.0,
            _ => false,
        }
    }

    /// The src barrier `key` at the current src step is the next tgt barrier, by the
    /// certificate's next pair: same step pair, op, `imm`, arity, and each operand expands to the
    /// barrier's argument word (`bar_args_ok`). On a match the pair is consumed and the barrier's
    /// shared result nodes are returned; `None` otherwise.
    /// Pairs a handler-free `SsaInstr::CallBif` with a `B_CALL_APPLY` barrier whose constant
    /// `[m, f]` lead words match `(mod_atom, fun_atom)` and whose trailing words match `bargs`.
    /// Extracted as a helper so that `src_row`'s continuation is not split.
    #[allow(clippy::too_many_arguments)]
    fn call_bif_apply_row(
        ar: &mut Arena,
        f: &SsaFunction,
        px: &crate::certfmt::PathExt,
        ps: &mut P,
        dst: ValId,
        mod_atom: u32,
        fun_atom: u32,
        bargs: &[ValId],
        args: &[u32],
        ins: &SsaInstr,
        takes: bool,
        work: &mut u64,
    ) -> RowOut {
        if ps.next_pair >= px.pairs.len() || ps.next_bar >= ps.bars.len() {
            return RowOut::Bad(CC_SYNC);
        }
        let (ts, ss) = px.pairs[ps.next_pair];
        let bar_step = ps.bars[ps.next_bar].step;
        let bar_op = ps.bars[ps.next_bar].op;
        let imm_empty = ps.bars[ps.next_bar].imm.is_empty();
        let bar_args_len = ps.bars[ps.next_bar].args.len();
        if ts != bar_step || ss != ps.step || bar_op != B_CALL_APPLY || !imm_empty || bar_args_len != bargs.len() + 2 {
            return RowOut::Bad(CC_SYNC);
        }
        let m_want = ar.imm(crate::abi::encode_atom(mod_atom));
        let f_want = ar.imm(crate::abi::encode_atom(fun_atom));
        if ar.overflow {
            return RowOut::Bad(REJECT_SIZE);
        }
        let epoch = ps.bars[ps.next_bar].epoch;
        let m_got = ps.bars[ps.next_bar].args[0];
        let f_got = ps.bars[ps.next_bar].args[1];
        if m_got != m_want || f_got != f_want {
            return RowOut::Bad(CC_SYNC);
        }
        let mut ok = true;
        let mut i = 0;
        while i < bargs.len() && ok {
            ok = arg_ok(ar, f, ps, bargs[i].0, epoch, ps.bars[ps.next_bar].args[i + 2], work);
            i += 1;
        }
        if !ok {
            return RowOut::Bad(CC_SYNC);
        }
        let res = ps.bars[ps.next_bar].results.clone();
        ps.next_bar += 1;
        ps.next_pair += 1;
        let s = instr_sym(ar, f, ins, args);
        if ar.overflow {
            return RowOut::Bad(REJECT_SIZE);
        }
        if s.defs.len() != res.len() || !results_named(ar, &s.defs, &res, takes) {
            return RowOut::Bad(CC_SYNC);
        }
        ps.env[dst.0 as usize] = res[0];
        RowOut::Next
    }

    fn pair_barrier(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, key: &(u32, Vec<u64>, Vec<ValId>), work: &mut u64) -> Option<Vec<u32>> {
        if ps.next_pair >= px.pairs.len() || ps.next_bar >= ps.bars.len() {
            return None;
        }
        let (ts, ss) = px.pairs[ps.next_pair];
        let bar = &ps.bars[ps.next_bar];
        if ts != bar.step || ss != ps.step || bar.op != key.0 || bar.imm != key.1 || bar.args.len() != key.2.len() + sp_args(key.0) {
            return None;
        }
        if !bar_args_ok(ar, f, ps, &key.2, work) {
            return None;
        }
        let res = ps.bars[ps.next_bar].results.clone();
        ps.next_bar += 1;
        ps.next_pair += 1;
        Some(res)
    }

    /// Each operand of the src barrier row expands to the paired tgt barrier's argument word, in
    /// the epoch the tgt barrier ran in (BARRIER-ARGS-AT-EPOCH: the walk ends in a later epoch
    /// when a barrier or collection follows this one).
    fn bar_args_ok(ar: &mut Arena, f: &SsaFunction, ps: &P, vs: &[ValId], work: &mut u64) -> bool {
        let epoch = ps.bars[ps.next_bar].epoch;
        let mut ok = true;
        let mut i = 0;
        while i < vs.len() && ok {
            ok = arg_ok(ar, f, ps, vs[i].0, epoch, ps.bars[ps.next_bar].args[i], work);
            i += 1;
        }
        ok
    }

    /// `got` is the word of the src value `u` in `epoch`: `arg_word`, or a word the record gives.
    fn arg_ok(ar: &mut Arena, f: &SsaFunction, ps: &P, u: u32, epoch: u32, got: u32, work: &mut u64) -> bool {
        let w = arg_word(ar, f, ps, u, epoch, work);
        if w != NONE && w == got {
            true
        } else {
            let v = src_val(ar, f, ps, u);
            moved_is(ar, ps, v, epoch, got, work)
        }
    }

    fn arg_word(ar: &mut Arena, f: &SsaFunction, ps: &P, u: u32, epoch: u32, work: &mut u64) -> u32 {
        let v = src_val(ar, f, ps, u);
        if v == NONE {
            NONE
        } else {
            // `W_ALLOC` never applies here: a barrier's epoch is before the path's last one.
            let alive = alive_at(ps, epoch);
            let now = lits_at(ps, epoch);
            wexpand(ar, &now, &alive, v, epoch, work)
        }
    }

    /// Block `b` ends in a direct tail call to the running function.
    fn ends_in_self_tail(f: &SsaFunction, b: usize) -> bool {
        match &f.blocks[b].term {
            SsaTerm::TailCallDirect { callee, .. } => callee.0 == f.id.0,
            _ => false,
        }
    }

    /// SELF-TAIL-ENTRY (P1): a direct tail call to the running function with one argument per
    /// parameter of its entry block is the edge to block 0 with the call's arguments as block 0's
    /// parameters. In FullSsa the call replaces the frame with a fresh frame of the same function
    /// entered at block 0 with the parameters bound to the arguments; nothing else is live at
    /// block 0's entry, so the entry cut's contract (checked by the existing `Edge` path:
    /// `find_cut` at block 0, the rank rule, `end_loc`) judges whatever the target does to get
    /// there. Any other tail call is an exit, as before (a `TailJmpFunc self` target still ends as
    /// `SegEnd::TailCall` and is refused against an edge: fail-closed).
    fn self_tail_entry(f: &SsaFunction, ts: TermSym) -> SrcOut {
        match ts {
            TermSym::TailCall(callee, vs) => {
                if callee == f.id.0 && !f.blocks.is_empty() && vs.len() == f.blocks[0].params.len() {
                    SrcOut::Edge(0, vs)
                } else {
                    SrcOut::Exit(TermSym::TailCall(callee, vs))
                }
            }
            other => SrcOut::Exit(other),
        }
    }

    /// BRANCH-JOIN (RULES.md): a src Branch on `c1` (in block `b`) whose false edge E (`arm ==
    /// 1`) is also the false edge of the Branch on `c2` that ends its true successor T, where T
    /// has no parameters, receives no arguments, holds only `Line` markers and pure one-def rows,
    /// and is neither `b` nor E's target. If decision `d` justifies `c2` false over the path's
    /// facts as they are (nothing assumed), the src takes E with E's arguments whichever value
    /// `c1` has: `c1` false takes E directly; `c1` true runs T (pure) and, `c2` being false,
    /// takes T's false edge, which is E with the same argument symbols. `c1` is not decided:
    /// nothing is pushed to `ps.decided`. Not tried when `done` (`c1` false was justified
    /// directly). One step, the join fixed at E, no arm is walked (unlike the removed Fork).
    #[allow(clippy::too_many_arguments)]
    fn branch_join_step(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, d: Decision, b: usize, edges: &[(crate::ssa::BlockId, Vec<u32>)], arm: u32, done: bool, work: &mut u64) -> bool {
        if done || arm != 1 || edges.len() != 2 {
            return false;
        }
        let c2 = join_cond(ar, f, ps, b, edges);
        if c2 == NONE {
            return false;
        }
        justifies(ar, ps, px, d, c2, false, work)
    }

    /// The condition `c2` of BRANCH-JOIN's block T (the true edge's target), `NONE` when the
    /// shape does not match: T is the Branch's own block `b` or E's target (a loop), T has
    /// parameters or the edge arguments, T has a row other than a marker (`Line`) or a pure
    /// one-def row, T does not end in a Branch, that Branch's false edge passes one of T's own
    /// values, or it is not E with the same argument symbols. T's pure rows are evaluated into
    /// `ps.env` for this check only and unbound (`NONE`, not readable) after it (they have no
    /// effect; a later read of one of T's values is refused).
    fn join_cond(ar: &mut Arena, f: &SsaFunction, ps: &mut P, b: usize, edges: &[(crate::ssa::BlockId, Vec<u32>)]) -> u32 {
        let t = edges[0].0 .0 as usize;
        if t >= f.blocks.len() || t == b || t == edges[1].0 .0 as usize || !edges[0].1.is_empty() || !f.blocks[t].params.is_empty() {
            return NONE;
        }
        if !ends_in_branch(&f.blocks[t]) || false_args_use_defs(&f.blocks[t]) {
            return NONE;
        }
        // T's rows: markers, or pure one-def rows bound into `ps.env` (old values saved).
        let mut saved: Vec<(usize, u32)> = Vec::new();
        let mut ok = true;
        let mut k = 0;
        while k < f.blocks[t].instrs.len() && ok {
            ok = join_row(ar, f, ps, &f.blocks[t].instrs[k], &mut saved);
            k += 1;
        }
        let mut c2 = NONE;
        if ok && !ar.overflow {
            let mut uses: Vec<ValId> = Vec::new();
            term_uses(&f.blocks[t].term, &mut uses);
            let ops = syms(ar, f, ps, &uses);
            if !ar.overflow && !has_none(&ops) {
                c2 = branch_join(term_sym(&f.blocks[t].term, &ops), &edges[1]);
            }
        }
        // T's defs are left unbound (`NONE`, and not readable: `assume_row`), not restored: the
        // walk does not run T on this step, so a later read of one of T's values gets only its
        // constant node (the same on both arms) or is refused (`has_none`); the walk's env
        // relation holds on both arms without an SSA-dominance premise (B3, review B).
        let mut j = 0;
        while j < saved.len() {
            ps.env[saved[j].0] = NONE;
            j += 1;
        }
        c2
    }

    /// Does the false edge of block `blk`'s Branch pass a value one of `blk`'s rows defines?
    /// (Such an argument is not the same value on the `c1`-false edge, which T did not run.)
    fn false_args_use_defs(blk: &SsaBlock) -> bool {
        let mut defs: Vec<ValId> = Vec::new();
        let mut k = 0;
        while k < blk.instrs.len() {
            crate::ssa::verify::instr_defs(&blk.instrs[k], &mut defs);
            k += 1;
        }
        match &blk.term {
            SsaTerm::Branch { else_args, .. } => {
                let mut hit = false;
                let mut i = 0;
                while i < else_args.len() && !hit {
                    let mut j = 0;
                    while j < defs.len() && !hit {
                        hit = defs[j].0 == else_args[i].0;
                        j += 1;
                    }
                    i += 1;
                }
                hit
            }
            _ => true,
        }
    }

    /// Does block `blk` end in a Branch? (A helper, so that `assume_cond` is not split on the
    /// terminator's variant: Aeneas "Could not match the contexts".)
    fn ends_in_branch(blk: &SsaBlock) -> bool {
        matches!(blk.term, SsaTerm::Branch { .. })
    }

    /// One row of BRANCH-JOIN's block T: a marker, or a pure one-def row whose symbol is bound
    /// into `ps.env` (its index recorded in `saved`); `false` for any other row.
    fn join_row(ar: &mut Arena, f: &SsaFunction, ps: &mut P, ins: &SsaInstr, saved: &mut Vec<(usize, u32)>) -> bool {
        let mut uses: Vec<ValId> = Vec::new();
        instr_uses(ins, &mut uses);
        let args = syms(ar, f, ps, &uses);
        if ar.overflow || has_none(&args) || edge_into_handler(f, ins) {
            return false;
        }
        let s = instr_sym(ar, f, ins, &args);
        if ar.overflow {
            return false;
        }
        match s.kind {
            Kind::Marker => true,
            Kind::Pure => {
                if s.defs.len() != 1 || s.defs[0].1 == NONE {
                    return false;
                }
                let u = s.defs[0].0 .0 as usize;
                if u >= ps.env.len() || u >= ps.readable.len() {
                    return false;
                }
                saved.push((u, ps.env[u]));
                ps.env[u] = s.defs[0].1;
                // Not readable from the start contract either: after the step a read of `u`
                // must not fall back to its start value `Val(u)` (`src_val`), which the
                // `c1`-true run (T just redefined `u`) does not have (review B on #1820).
                ps.readable[u] = false;
                true
            }
            _ => false,
        }
    }

    /// `c2` of a Branch term whose false edge equals `fe` (target and argument symbols), else
    /// `NONE`. (A helper, so that `assume_cond` is not split on the term's variant.)
    fn branch_join(ts: TermSym, fe: &(crate::ssa::BlockId, Vec<u32>)) -> u32 {
        match ts {
            TermSym::Goto { cond, edges } => {
                if cond != NONE && edges.len() == 2 && edges[1].0 == fe.0 && same_syms(&edges[1].1, &fe.1) {
                    cond
                } else {
                    NONE
                }
            }
            _ => NONE,
        }
    }

    /// Equal symbol lists, entry by entry.
    fn same_syms(a: &[u32], b: &[u32]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut eq = true;
        let mut i = 0;
        while i < a.len() && eq {
            eq = a[i] == b[i];
            i += 1;
        }
        eq
    }

    /// A dynamic tail call: one barrier `(B_TAIL_APPLY, [], [m, f, args])` or `(B_TAIL_FUN, [], [fun, args])`, a
    /// key no row has, then a return of its result, as a `TailCallBif`. Where the name is an export the callee takes the
    /// function's place, and the return is its own.
    fn src_tail_apply(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, op: u32, operands: Vec<ValId>, arm: u32, work: &mut u64) -> SrcOut {
        if arm != 0 {
            return SrcOut::Bad(CC_FORMAT);
        }
        let key = (op, Vec::new(), operands);
        let paired = pair_barrier(ar, f, px, ps, &key, work);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        match paired {
            Some(res) => {
                if res.len() == 1 {
                    let mut vs = Vec::new();
                    vs.push(res[0]);
                    SrcOut::Exit(TermSym::Return(vs))
                } else {
                    SrcOut::Bad(CC_SYNC)
                }
            }
            None => SrcOut::Bad(CC_SYNC),
        }
    }

    /// Does a `W_I64_CMP` target-word decision justify a `Bool`-typed `Node::Val(v)` branch
    /// condition (e.g. `HasMapFields` or any `PrimResult::Query` boolean)? Only `ValType::Bool`
    /// values (never `Term` / `raw`) are accepted: their machine word `wa = wexpand(cond)` is
    /// `0` or `1`, so `Eq wa 0` / `Ne wa 1` gives `false` and `Ne wa 0` / `Eq wa 1` gives `true`.
    fn bool_val_justified(
        ar: &mut Arena,
        f: &SsaFunction,
        ps: &P,
        d: Decision,
        cond: u32,
        holds: bool,
        work: &mut u64,
    ) -> bool {
        let (step, rule) = match d {
            Decision::FromTgtWord { step, rule, .. } => (step, rule),
            _ => return false,
        };
        if rule != W_I64_CMP {
            return false;
        }
        let v = match ar.get(cond) {
            Node::Val(v) => v as usize,
            _ => return false,
        };
        if v >= f.val_types.len() || f.val_types[v] != crate::ssa::ValType::Bool {
            return false;
        }
        let (lit, pol, ep) = match lit_ep_of(ps, step) {
            Some(x) => x,
            None => return false,
        };
        if !before_next_bar(ps, ep) {
            return false;
        }
        let alive = alive_at(ps, ep);
        let now = lits_at(ps, ep);
        let wa = wexpand(ar, &now, &alive, cond, ep, work);
        if wa == NONE || !value_leaves_kept(ar, cond, NONE, wa, NONE) {
            return false;
        }
        let zero = ar.imm(0);
        let one = ar.imm(1);
        lit_says(ar, lit, pol, cond_code(Cond::Eq), wa, zero, !holds)
            || lit_says(ar, lit, pol, cond_code(Cond::Ne), wa, zero, holds)
            || lit_says(ar, lit, pol, cond_code(Cond::Eq), wa, one, holds)
            || lit_says(ar, lit, pol, cond_code(Cond::Ne), wa, one, !holds)
    }

    fn src_term(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, b: usize, arm: u32, work: &mut u64) -> SrcOut {
        let t = &f.blocks[b].term;
        let mut uses: Vec<ValId> = Vec::new();
        term_uses(t, &mut uses);
        let ops = syms(ar, f, ps, &uses);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        if has_none(&ops) {
            return SrcOut::Bad(CC_UNLISTED);
        }
        if let SsaTerm::Switch { val, kind, cases, default, default_args } = t {
            return src_switch(ar, f, px, ps, *val, *kind, cases, *default, default_args, arm, work);
        }
        if let SsaTerm::TailCallBif { mod_atom, fun_atom, args } = t {
            // A tail call to an admitted builtin (`f0_builtin`): one BIF barrier
            // `(B_CALL_BIF, [m, f], args)`, paired like a `CallBif` row, or otherwise a static
            // tail apply barrier `(B_TAIL_APPLY, [m, f], args)`, then a return of its result.
            if arm != 0 {
                return SrcOut::Bad(CC_FORMAT);
            }
            let key = if has_key(&ps.bifs, (*mod_atom, *fun_atom, args.len())) {
                let imm = crate::mach_verify::segprod::bif_imm(*mod_atom, *fun_atom, false);
                (B_CALL_BIF, imm, args.clone())
            } else {
                let mut imm = Vec::new();
                imm.push(*mod_atom as u64);
                imm.push(*fun_atom as u64);
                (B_TAIL_APPLY, imm, args.clone())
            };
            let paired = pair_barrier(ar, f, px, ps, &key, work);
            if ar.overflow {
                return SrcOut::Bad(REJECT_SIZE);
            }
            return match paired {
                Some(res) => {
                    if res.len() == 1 {
                        let mut vs = Vec::new();
                        vs.push(res[0]);
                        SrcOut::Exit(TermSym::Return(vs))
                    } else {
                        SrcOut::Bad(CC_SYNC)
                    }
                }
                None => SrcOut::Bad(CC_SYNC),
            };
        }
        if let SsaTerm::TailCallApply { mod_val, fun_val, args } = t {
            return src_tail_apply(ar, f, px, ps, B_TAIL_APPLY, apply_operands(*mod_val, *fun_val, args), arm, work);
        }
        if let SsaTerm::TailCallFun { fun_val, args } = t {
            return src_tail_apply(ar, f, px, ps, B_TAIL_FUN, fun_operands(*fun_val, args), arm, work);
        }
        let ts = term_sym(t, &ops);
        match &ts {
            TermSym::Goto { cond, edges } => {
                if (arm as usize) >= edges.len() {
                    return SrcOut::Bad(CC_FORMAT);
                }
                if *cond != NONE {
                    // Branch: edge 0 iff `cond`.
                    if edges.len() != 2 {
                        return SrcOut::Bad(CC_UNDEF);
                    }
                    let d = match next_dec(ps, px) {
                        Some(d) => d,
                        None => return SrcOut::Bad(CC_DECIDE),
                    };
                    let justified0 = justifies(ar, ps, px, d, *cond, arm == 0, work);
                    if ar.overflow {
                        return SrcOut::Bad(REJECT_SIZE);
                    }
                    let justified = if justified0 {
                        true
                    } else {
                        bool_val_justified(ar, f, ps, d, *cond, arm == 0, work)
                    };
                    if ar.overflow {
                        return SrcOut::Bad(REJECT_SIZE);
                    }
                    // BRANCH-JOIN: the false edge, shared with the true successor's `c2` false
                    // edge, taken on `c2` false (only tried when `cond` false is not justified).
                    let joined = branch_join_step(ar, f, px, ps, d, b, edges, arm, justified, work);
                    if ar.overflow {
                        return SrcOut::Bad(REJECT_SIZE);
                    }
                    if !justified && !joined {
                        return SrcOut::Bad(CC_DECIDE);
                    }
                    if justified {
                        ps.decided.push((*cond, arm == 0));
                    }
                }
                let (tb, a) = &edges[arm as usize];
                SrcOut::Edge(tb.0, a.clone())
            }
            TermSym::Return(_) | TermSym::TailCall(_, _) => {
                if arm != 0 {
                    SrcOut::Bad(CC_FORMAT)
                } else {
                    self_tail_entry(f, ts)
                }
            }
            _ => match t {
                SsaTerm::Unreachable => SrcOut::Exit(TermSym::Unreachable),
                // `Raise { class, reason }` (operand: the reason): the exception leaves the
                // function; the target raises the same class with the same reason word.
                SsaTerm::Raise { class, .. } => {
                    if arm != 0 || ops.len() != 1 {
                        SrcOut::Bad(CC_FORMAT)
                    } else {
                        SrcOut::Raise(*class, ops[0])
                    }
                }
                _ => SrcOut::Bad(CC_UNDEF),
            },
        }
    }

    /// A switch key's condition on the selected value's node `v`: `v =:= key` (`Cmp(EqExact)`,
    /// `OP_CMP + 0`, as `instr_sym` builds it) for an exact switch, `TestArity(v, key)`
    /// (`OP_TEST_ARITY`, as `instr_sym` builds `TestArity`) for a tuple-arity switch. `NONE`
    /// for a tuple-arity key that is not a small `>= 0` (no tuple has that arity: refused). A
    /// helper outside the key loop: Aeneas does not expand a match on an enum place inside a
    /// loop body.
    fn switch_cond(ar: &mut Arena, ta: bool, v: u32, key: crate::ssa::SwitchKey) -> u32 {
        match key {
            crate::ssa::SwitchKey::Atom(x) => {
                if ta {
                    NONE
                } else {
                    let k = ar.intern(Node::AtomC(x));
                    ar.intern(Node::Op(OP_CMP, v, k))
                }
            }
            crate::ssa::SwitchKey::Small(x) => {
                if ta && x < 0 {
                    NONE
                } else {
                    let k = ar.intern(Node::Int(x));
                    if ta {
                        ar.intern(Node::Op(OP_TEST_ARITY, v, k))
                    } else {
                        ar.intern(Node::Op(OP_CMP, v, k))
                    }
                }
            }
        }
    }

    /// U2: for a tuple-arity switch (`ta`; an exact switch gives `true`), the one decision that
    /// the selected value's node `v` is a tuple (`TypeTest(Tuple)` true, `OP_TYPE_TEST + 12` as
    /// `instr_sym` builds it), pushed to source 3. Only the tuple outcome: a switch on a value
    /// not shown to be a tuple is refused, its default arm included (fail-closed; the src select
    /// would take the default on a non-tuple, which no decision here relates).
    // The nested match stays: clippy's guard form would put `justifies` (which takes `&mut Arena`)
    // into a match guard, outside the Aeneas subset.
    #[allow(clippy::collapsible_match)]
    fn switch_is_tuple(ar: &mut Arena, ps: &mut P, px: &crate::certfmt::PathExt, ta: bool, v: u32, work: &mut u64) -> u8 {
        if !ta {
            return 1;
        }
        let cond = ar.intern(Node::Op(OP_TYPE_TEST + 12, v, NONE));
        match next_dec(ps, px) {
            Some(d) => {
                if justifies(ar, ps, px, d, cond, true, work) {
                    ps.decided.push((cond, true));
                    1
                } else if justifies(ar, ps, px, d, cond, false, work) {
                    ps.decided.push((cond, false));
                    2
                } else {
                    0
                }
            }
            None => 0,
        }
    }

    /// `Switch { kind: Exact }` on atom / small keys, read as a decision tree: arm `k < n` is
    /// taken iff `val =:= key_k` and `val =/= key_j` for every `j < k`; the default (arm `n`)
    /// iff `val =/= key_j` for every key. Each key compared consumes one decision, justified as
    /// a `Branch` condition (`justifies`: `W_EXACT_EQ_IMM` on the key's immediate word).
    /// `Switch { kind: TupleArity }` (U2) on small keys `>= 0`: the same tree over
    /// `TestArity(val, key)` (`W_HDR_ARITY`, the target's `[w - 2] >> 6` compare), after one
    /// decision whether `val` is a tuple (`TypeTest(Tuple)`): when false, the switch takes the
    /// default arm with no arity decisions; when true, it takes the arity decision tree. A path
    /// that does not decide `is_tuple` is refused (fail-closed).
    fn src_switch(ar: &mut Arena, f: &SsaFunction, px: &crate::certfmt::PathExt, ps: &mut P, val: ValId, kind: crate::ssa::SwitchKind, cases: &[crate::ssa::SwitchCase], default: crate::ssa::BlockId, default_args: &[ValId], arm: u32, work: &mut u64) -> SrcOut {
        // Both switch kinds named: a new kind does not compile here instead of being read as
        // `Exact` (fail-closed).
        let ta = match kind {
            crate::ssa::SwitchKind::Exact => false,
            crate::ssa::SwitchKind::TupleArity => true,
        };
        // The selected value is a `Term`: each case's `Op(OP_CMP, v, key)` is `opSig 200`,
        // both operands `Term` (rule 9 `TypedOps`); the key nodes (`Int` / `AtomC`) are.
        // `TestArity(v, n)` / `TypeTest(Tuple)(v)`: one `Term` operand (the key an `Int`).
        let vi = val.0 as usize;
        if vi >= f.val_types.len() || f.val_types[vi] != crate::ssa::ValType::Term {
            return SrcOut::Bad(CC_UNDEF);
        }
        let n = cases.len();
        let a = arm as usize;
        if a > n {
            return SrcOut::Bad(CC_FORMAT);
        }
        let v = src_val(ar, f, ps, val.0);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        if v == NONE {
            return SrcOut::Bad(CC_UNLISTED);
        }
        // U2: a tuple-arity switch first decides whether the value is a tuple (helpers, no
        // branch here: Aeneas would copy the loop into each arm of a branch before it).
        let tup = switch_is_tuple(ar, ps, px, ta, v, work);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        if tup == 2 {
            if a != n {
                return SrcOut::Bad(CC_DECIDE);
            }
            let edge_args = syms(ar, f, ps, default_args);
            if ar.overflow {
                return SrcOut::Bad(REJECT_SIZE);
            }
            if has_none(&edge_args) {
                return SrcOut::Bad(CC_UNLISTED);
            }
            return SrcOut::Edge(default.0, edge_args);
        }
        let mut ok = tup == 1;
        // Keys `0..=a` (the taken one last, `holds`), or all `n` keys for the default.
        let last = if a < n { a + 1 } else { n };
        // No early return inside the loop (Aeneas): a failed decision stops the walk through `ok`.
        let mut j = 0;
        while ok && j < last {
            let cond = switch_cond(ar, ta, v, cases[j].key);
            if cond == NONE {
                ok = false;
            } else {
                match next_dec(ps, px) {
                    Some(d) => {
                        if justifies(ar, ps, px, d, cond, j == a, work) {
                            ps.decided.push((cond, j == a));
                        } else if !ta && j == a && switch_small_range_taken(ar, ps, px, d, v, cases, a, work) {
                            // Contiguous Small run sharing (target, args) under is_small(w).
                        } else {
                            ok = false;
                        }
                    }
                    None => ok = false,
                }
            }
            if ar.overflow {
                ok = false;
            }
            j += 1;
        }
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        if !ok {
            return SrcOut::Bad(CC_DECIDE);
        }
        let (tb, targs): (crate::ssa::BlockId, &[ValId]) = if a < n { (cases[a].target, &cases[a].args) } else { (default, default_args) };
        let edge_args = syms(ar, f, ps, targs);
        if ar.overflow {
            return SrcOut::Bad(REJECT_SIZE);
        }
        // The edge's arguments are re-resolved here: none may be unlisted (`bind_params` writes
        // them into the target's parameters, `envDenote_edge` needs each one bound).
        if has_none(&edge_args) {
            return SrcOut::Bad(CC_UNLISTED);
        }
        SrcOut::Edge(tb.0, edge_args)
    }

    /// The word of value node `v` on this path: `wexpand`, or for a fresh tuple / cons the
    /// boxed / list pointer of its allocation (`alloc_word`, `W_ALLOC`).
    fn vword(ar: &mut Arena, ps: &P, v: u32, work: &mut u64) -> u32 {
        vword_at(ar, ps, v, ps.epoch, work)
    }

    /// `vword` in epoch `epoch` of this path: `wexpand` at that epoch; `W_ALLOC` only in the
    /// path's last epoch (it reads that epoch's writes, `ps.mem`).
    fn vword_at(ar: &mut Arena, ps: &P, v: u32, epoch: u32, work: &mut u64) -> u32 {
        let alive = alive_at(ps, epoch);
        let w = wexpand(ar, &ps.lits, &alive, v, epoch, work);
        if w != NONE {
            w
        } else if epoch == ps.epoch {
            alloc_word(ar, ps, v, 0, work)
        } else {
            NONE
        }
    }

    // ---- MOVED-OK: a value's word after a collection moved it ----

    /// The words the record gives the value nodes of one query in one epoch, sorted by node.
    /// `first`: every node a collection named; `last`: only those with no word of their own there
    /// (a named value may also be read afresh, `Load`, and the target may use either word).
    struct Moves {
        first: Vec<(u32, u32)>,
        last: Vec<(u32, u32)>,
    }

    /// Did a collection that named a root open epoch `ep`?
    fn has_moved(ps: &P, ep: u32) -> bool {
        let mut found = false;
        let mut i = 0;
        while i < ps.moved.len() && !found {
            found = ps.moved[i].0 == ep;
            i += 1;
        }
        found
    }

    /// Did a collecting boundary (a GC or collecting barrier) open epoch `ep`?
    fn is_gc_ep(ps: &P, ep: u32) -> bool {
        let mut found = false;
        let mut i = 0;
        while i < ps.gc_epochs.len() && !found {
            found = ps.gc_epochs[i] == ep;
            i += 1;
        }
        found
    }

    /// Can `moved_words` step back across epoch `ep`: either a collection that named a root
    /// opened `ep`, or `ep` was not opened by a collecting boundary (no term moved).
    #[allow(clippy::if_same_then_else)] // Separate arms: the shape Aeneas translates (no `||` of calls).
    fn step_carries_moved(ps: &P, ep: u32) -> bool {
        if has_moved(ps, ep) {
            true
        } else if !is_gc_ep(ps, ep) {
            true
        } else {
            is_nc_bar_ep(ps, ep)
        }
    }

    /// The first epoch of the run of collections (or non-collecting epochs) that ends at `ep`:
    /// each epoch after it, up to `ep`, was either opened by a collection that named a root or
    /// was not opened by a collecting boundary. Goes down by one epoch at a time.
    fn moved_start(ps: &P, ep: u32) -> u32 {
        let mut e = ep;
        while e > 0 && step_carries_moved(ps, e) {
            e -= 1;
        }
        e
    }

    /// The names in epoch `ep` of value node `v` and the value nodes it reads (`collect_nodes`),
    /// one epoch after the other from `moved_start`: a node's name in epoch `e + 1` is what the
    /// collection between them made of its word in epoch `e`; a non-collecting epoch keeps the
    /// names unchanged.
    fn moved_words(ar: &mut Arena, ps: &P, v: u32, ep: u32, work: &mut u64) -> Moves {
        let mut m = Moves { first: Vec::new(), last: Vec::new() };
        let mut e = moved_start(ps, ep);
        if e == ep {
            return m;
        }
        let mut nodes: Vec<u32> = Vec::new();
        if !collect_nodes(ar, v, NONE, true, &mut nodes) {
            return m;
        }
        let nodes = sorted(&nodes);
        while e < ep {
            if has_moved(ps, e + 1) {
                m = moved_step(ar, ps, &m, &nodes, e, work);
            }
            e += 1;
        }
        m
    }

    /// `xs` in increasing order: an operand is before the nodes that read it.
    fn sorted(xs: &[u32]) -> Vec<u32> {
        let mut out: Vec<(u32, u32)> = Vec::new();
        let mut i = 0;
        while i < xs.len() {
            memo_put(&mut out, xs[i], 0);
            i += 1;
        }
        let mut v: Vec<u32> = Vec::new();
        let mut i = 0;
        while i < out.len() {
            v.push(out[i].0);
            i += 1;
        }
        v
    }

    /// The names in epoch `e + 1`, from those in epoch `e`.
    fn moved_step(ar: &mut Arena, ps: &P, m: &Moves, nodes: &[u32], e: u32, work: &mut u64) -> Moves {
        let last = epoch_view(ps, e, &m.last);
        let first = epoch_view(ps, e, &m.first);
        let lits = lits_at(ps, e + 1);
        let alive = alive_at(ps, e + 1);
        let mut out = Moves { first: Vec::new(), last: Vec::new() };
        let mut i = 0;
        while i < nodes.len() {
            let n = nodes[i];
            let k = moved_name(ar, ps, &last, &first, n, work);
            if k != NONE {
                memo_put(&mut out.first, n, k);
                if wexpand_from(ar, &lits, &alive, &out.last, n, e + 1, work) == NONE {
                    memo_put(&mut out.last, n, k);
                }
            }
            i += 1;
        }
        out
    }

    /// The name the collection that ends the epoch of the views `last` / `first` gave a word of
    /// `n` there. Only a term is moved with its value (`Relocated` keeps `FullRepr`); a raw-lane
    /// result has no name.
    fn moved_name(ar: &mut Arena, ps: &P, last: &P, first: &P, n: u32, work: &mut u64) -> u32 {
        if !moves(ar, n) {
            return NONE;
        }
        let k = view_name(ar, ps, last, n, work);
        if k != NONE || first.seed.is_empty() {
            k
        } else {
            view_name(ar, ps, first, n, work)
        }
    }

    /// Is `n`'s result a term by its node alone (`LitC`, `term_result_op`)? A `Val` leaf needs no
    /// name: a collection keeps its node (`is_term_value`).
    fn moves(ar: &Arena, n: u32) -> bool {
        match ar.get(n) {
            Node::Op(op, _, _) => term_result_op(op),
            Node::LitC(_) => true,
            _ => false,
        }
    }

    /// Whether epoch `i` opened by a barrier that does not collect (`!barrier_collects(op)`).
    fn is_nc_bar_ep(ps: &P, i: u32) -> bool {
        if i == 0 {
            return false;
        }
        let mut out = false;
        let mut j = 0;
        while j < ps.bars.len() && !out {
            if ps.bars[j].epoch == i - 1 && !barrier_collects(ps.bars[j].op) {
                out = true;
            }
            j += 1;
        }
        out
    }

    /// The earliest epoch `<= ep` with no collecting boundary in `(lo, ep]`: stops only at an
    /// epoch in `gc_epochs` that was not opened by a non-collecting barrier (`!barrier_collects`).
    fn move_floor(ps: &P, ep: u32) -> u32 {
        let mut y = ep;
        while y > 0 && (!is_gc_ep(ps, y) || is_nc_bar_ep(ps, y)) {
            y -= 1;
        }
        y
    }

    /// The name of `n`'s word in the view `q`: of the word the rows give, else of the object built,
    /// else of any uncollected earlier epoch back to `move_floor`.
    fn view_name(ar: &mut Arena, ps: &P, q: &P, n: u32, work: &mut u64) -> u32 {
        let alive = alive_at(q, q.epoch);
        let w = wexpand_from(ar, &q.lits, &alive, &q.seed, n, q.epoch, work);
        let k = name_of(ps, q.epoch + 1, w);
        if k != NONE {
            return k;
        }
        let o = alloc_word(ar, q, n, 0, work);
        let mut out = name_of(ps, q.epoch + 1, o);
        let lo = move_floor(ps, q.epoch);
        let mut y = q.epoch;
        while y > lo && out == NONE {
            y -= 1;
            let qy = epoch_view(ps, y, &[]);
            let alive_y = alive_at(&qy, y);
            let wy = wexpand_from(ar, &qy.lits, &alive_y, &[], n, y, work);
            let ky = name_of(ps, q.epoch + 1, wy);
            if ky != NONE {
                out = ky;
            } else {
                let oy = alloc_word(ar, &qy, n, 0, work);
                out = name_of(ps, q.epoch + 1, oy);
            }
        }
        out
    }

    /// The name the collection that opened epoch `ep` gave a root holding `w`, `NONE` without one.
    fn name_of(ps: &P, ep: u32, w: u32) -> u32 {
        let mut out = NONE;
        let mut i = 0;
        while i < ps.moved.len() && out == NONE {
            if w != NONE && ps.moved[i].0 == ep && ps.moved[i].1 == w {
                out = ps.moved[i].2;
            }
            i += 1;
        }
        out
    }

    /// The path's record as epoch `ep` left it, with the names `seed`: what `wexpand_from` and
    /// `alloc_word` read of it. An epoch no collection closed (before a `B_BIFCMP` boundary) has
    /// no allocation (fail-closed).
    fn epoch_view(ps: &P, ep: u32, seed: &[(u32, u32)]) -> P {
        let mut q = P {
            env: Vec::new(),
            readable: Vec::new(),
            lits: lits_at(ps, ep),
            lit_at: Vec::new(),
            lits_ep: Vec::new(),
            bars: Vec::new(),
            next_bar: 0,
            next_pair: 0,
            next_dec: 0,
            step: 0,
            epoch: ep,
            bifs: Vec::new(),
            mem: Vec::new(),
            heap: NONE,
            heap0: NONE,
            room: 0,
            bar_res: Vec::new(),
            decided: Vec::new(),
            term_res: Vec::new(),
            gc_epochs: Vec::new(),
            stack_lo: ps.stack_lo,
            stack_hi: ps.stack_hi,
            alive: Vec::new(),
            moved: Vec::new(),
            past: Vec::new(),
            seed: seed.to_vec(),
            lit_tuples: ps.lit_tuples.clone(),
            src_projs: Vec::new(),
            src_proj_words: Vec::new(),
        };
        q.alive.push((ep, alive_at(ps, ep)));
        if ep == ps.epoch {
            q.mem = ps.mem.clone();
            q.heap = ps.heap;
            q.heap0 = ps.heap0;
            q.room = ps.room;
        } else {
            let mut i = 0;
            while i < ps.past.len() {
                if ps.past[i].epoch == ep {
                    q.mem = ps.past[i].mem.clone();
                    q.heap = ps.past[i].heap;
                    q.heap0 = ps.past[i].heap0;
                    q.room = ps.past[i].room;
                }
                i += 1;
            }
        }
        q
    }

    /// Is `got` a word of value node `v` in epoch `ep` by the record: its name there, a word that
    /// reads named values, the object the epoch built, or a word it had since the last collection?
    /// A value or a call's result that is not computed from others has no word but its own, which
    /// the caller compared.
    fn moved_is(ar: &mut Arena, ps: &P, v: u32, ep: u32, got: u32, work: &mut u64) -> bool {
        if v == NONE || got == NONE || src_leaf(ar, v) {
            return false;
        }
        if moved_by_name(ar, ps, v, ep, got, work) {
            true
        } else {
            word_carried(ar, ps, v, ep, got, work)
        }
    }

    /// Is `got` a word that value node `v` had in an epoch before `ep`, with no collection since
    /// (BIFCMP-EPOCH-CARRY)? No term moved, so the word stands for the value in `ep` too: the literals and the
    /// leaves are those of `ep`, and a field is a load of the earlier epoch's memory, which holds the view's words.
    fn word_carried(ar: &mut Arena, ps: &P, v: u32, ep: u32, got: u32, work: &mut u64) -> bool {
        let alive = alive_at(ps, ep);
        let now = lits_at(ps, ep);
        let mut y = gc_floor(&ps.gc_epochs, ep);
        while y < ep {
            if wexpand(ar, &now, &alive, v, y, work) == got {
                return true;
            }
            y += 1;
        }
        false
    }

    /// `moved_is` by the names the collections gave.
    fn moved_by_name(ar: &mut Arena, ps: &P, v: u32, ep: u32, got: u32, work: &mut u64) -> bool {
        let m = moved_words(ar, ps, v, ep, work);
        if view_is(ar, ps, &m.last, v, ep, got, work) {
            true
        } else if m.first.is_empty() {
            false
        } else {
            view_is(ar, ps, &m.first, v, ep, got, work)
        }
    }

    /// Is `v` a source value's own leaf, or a call's result?
    fn src_leaf(ar: &Arena, v: u32) -> bool {
        match ar.get(v) {
            Node::Val(_) => true,
            Node::Fresh(_) => true,
            _ => false,
        }
    }

    fn view_is(ar: &mut Arena, ps: &P, seed: &[(u32, u32)], v: u32, ep: u32, got: u32, work: &mut u64) -> bool {
        let q = epoch_view(ps, ep, seed);
        let alive = alive_at(&q, ep);
        if wexpand_from(ar, &q.lits, &alive, &q.seed, v, ep, work) == got {
            return true;
        }
        if alloc_word(ar, &q, v, 0, work) == got {
            return true;
        }
        let lo = move_floor(ps, ep);
        let mut y = ep;
        let mut found = false;
        while y > lo && !found {
            y -= 1;
            let qy = epoch_view(ps, y, &[]);
            let alive_y = alive_at(&qy, y);
            #[allow(clippy::if_same_then_else)] // Separate arms: the shape Aeneas translates (no `||` of calls).
            if wexpand_from(ar, &qy.lits, &alive_y, &[], v, y, work) == got {
                found = true;
            } else if alloc_word(ar, &qy, v, 0, work) == got {
                found = true;
            }
        }
        found
    }

    /// **`W_ALLOC`**: the word of a fresh `MakeTuple(vs)` (`Op(OP_MAKE_TUPLE, list, Int(n))`) or
    /// `MakeCons(h, t)` value, read off the target's writes of the last epoch (`ps.mem`). There
    /// must be a base `h` such that, at `h`, the epoch wrote (8 bytes each, exactly once, no
    /// other write of the epoch at those bytes or after them overlapping the object):
    /// - tuple: the header `make_header(HDR_TUPLE, n)` at `h` and field `i`'s word at
    ///   `h + 8(i+1)`; the word is `h + TAG_PRIMARY_BOXED`;
    /// - cons: the head's word at `h`, the tail's at `h + 8`; the word is `h + TAG_PRIMARY_LIST`;
    ///
    /// and the object lies in the region this epoch pushed the heap top over: the heap-top
    /// register held `top0` when the epoch began and holds `top_final` at the end of the walk,
    /// on the same base as `h`, with `top0 <= h` and `h + size <= top_final` (so `h` is fresh
    /// heap, not some other live object). That `[top0, top_final)` is below the heap limit is
    /// the target's own heap check (the `Gc` barrier before the allocation; the Lean side's
    /// guard on the write), not checked here. Field words are `vword`s (nested allocations, up
    /// to depth 64; bounds recursion depth for stack safety and Aeneas termination).
    /// `NONE` when no such allocation is there (fail-closed).
    fn alloc_word(ar: &mut Arena, ps: &P, v: u32, depth: u32, work: &mut u64) -> u32 {
        use crate::abi::{make_header, HDR_TUPLE, TAG_PRIMARY_BOXED, TAG_PRIMARY_LIST};
        if depth > 64 || ps.heap == NONE || ps.heap0 == NONE || ps.room <= 0 {
            return NONE;
        }
        // The object's words at offsets 0, 8, ..., and its pointer tag.
        let mut want: Vec<u32> = Vec::new();
        let tag: u64 = match ar.get(v) {
            Node::Op(op, l, n) if op == crate::ssa_sym::ssa::OP_MAKE_TUPLE => {
                let arity = match ar.get(n) {
                    Node::Int(k) if k >= 0 && (k as u64) < (1u64 << 32) => k as u64,
                    _ => return NONE,
                };
                let mut items: Vec<u32> = Vec::new();
                if !crate::ssa_sym::ssa::list_items(ar, l, &mut items) || items.len() as u64 != arity {
                    return NONE;
                }
                if items.len() > MAX_ALLOC_FIELDS {
                    return NONE;
                }
                want.push(ar.imm(make_header(HDR_TUPLE, arity)));
                match field_words(ar, ps, &items, 0, depth, work, want) {
                    Some(ws) => want = ws,
                    None => return NONE,
                }
                TAG_PRIMARY_BOXED
            }
            Node::Op(op, hd, tl) if op == crate::ssa_sym::ssa::OP_MAKE_CONS => {
                let a = field_word(ar, ps, hd, depth, work);
                let b = field_word(ar, ps, tl, depth, work);
                if a == NONE || b == NONE {
                    return NONE;
                }
                want.push(a);
                want.push(b);
                TAG_PRIMARY_LIST
            }
            _ => return NONE,
        };
        let size = 8 * want.len() as i64;
        // Candidate bases: the base of each 8-byte write at offset 0 of the epoch whose value is
        // the object's first word.
        let mut found = NONE;
        let mut c = 0;
        while c < ps.mem.len() && found == NONE {
            *work += 1;
            let (a, w, val) = ps.mem[c];
            let (h, off) = base_off(ar, a);
            // `a` = `h + off` is the object's start (its first word).
            if w == 8 && val == want[0] {
                // The object `[a, a + size)` lies in the epoch's fresh young-heap region
                // `[heap0, heap0 + room)` its `Gc` step reserved, and below the final heap top
                // (`a + size <= top_final`), all on one base.
                let (tb, t0) = base_off(ar, ps.heap0);
                let (fb, tf) = base_off(ar, ps.heap);
                let rel = off.wrapping_sub(t0);
                let end = rel.saturating_add(size);
                if h == tb && fb == tb && rel >= 0 && rel % 8 == 0 && end <= ps.room && end <= tf.wrapping_sub(t0) && alloc_at(ar, ps, h, off, &want) {
                    found = a;
                }
            }
            c += 1;
        }
        if found == NONE {
            NONE
        } else {
            let t = ar.imm(tag);
            ar.add(found, t, false)
        }
    }

    /// Bound on the fields of one allocated tuple `alloc_word` relates (more: `NONE`, fail
    /// closed). It bounds `field_words`'s recursion, which is a recursion rather than a loop so
    /// that the extracted `alloc_word` / `field_word` / `field_words` group is plainly mutually
    /// recursive (a loop around a recursive call is not monotone for Lean's `partial_fixpoint`).
    const MAX_ALLOC_FIELDS: usize = 256;

    /// `want` with the `field_word`s of `items[i..]` appended; `None` when one is `NONE`.
    fn field_words(ar: &mut Arena, ps: &P, items: &[u32], i: usize, depth: u32, work: &mut u64, want: Vec<u32>) -> Option<Vec<u32>> {
        if i >= items.len() {
            Some(want)
        } else {
            let w = field_word(ar, ps, items[i], depth, work);
            if w == NONE {
                None
            } else {
                let mut want = want;
                want.push(w);
                field_words(ar, ps, items, i + 1, depth, work, want)
            }
        }
    }

    /// `vword` of a field, one allocation level deeper.
    fn field_word(ar: &mut Arena, ps: &P, x: u32, depth: u32, work: &mut u64) -> u32 {
        let alive = alive_at(ps, ps.epoch);
        let w = wexpand_from(ar, &ps.lits, &alive, &ps.seed, x, ps.epoch, work);
        if w != NONE {
            w
        } else {
            alloc_word(ar, ps, x, depth + 1, work)
        }
    }

    /// `!seen && val == want` (loop-free, so the extraction types it as a `Bool`).
    fn unseen_word(seen: bool, val: u32, want: u32) -> bool {
        if seen {
            false
        } else {
            val == want
        }
    }

    /// Is the 8-byte write at `a` in `RG_CTX` (`Ctx + k` with `ctx_real_offset(k)`)?
    /// Under SEP, `RG_CTX` is separated from `RG_ALLOC` (the object's fresh heap region).
    fn alloc_apart_ctx(ar: &Arena, a: u32, w: u8) -> bool {
        let (ba, ka) = base_off(ar, a);
        w == 8 && matches!(ar.get(ba), Node::Ctx) && ctx_real_offset(ka)
    }

    /// Is the 8-byte write at `a` in `RG_STACK` within the frame below `SpEntry`
    /// (`SpEntry + k` with `k >= -min(stack_lo, STACK_GUARD + 16)` and `k + 8 <= 0`, also
    /// bounded by `stack_hi`)? Under SEP, `RG_STACK` is separated from `RG_ALLOC`.
    fn alloc_apart_stack(ar: &Arena, a: u32, w: u8, stack_lo: i64, stack_hi: i64) -> bool {
        let (ba, ka) = base_off(ar, a);
        let guard = crate::mach_verify::cert::STACK_GUARD as i64 + 16;
        let lo = if stack_lo < guard { stack_lo } else { guard };
        let end = ka.saturating_add(w as i64);
        w == 8 && matches!(ar.get(ba), Node::SpEntry) && stack_lo > 0 && ka >= -lo && end <= 0 && end <= stack_hi
    }

    /// Base `h` holds exactly `want` (word `k` at `h + 8k`): every epoch write on base `h`
    /// overlapping `[h, h + 8 len)` is an aligned 8-byte write of one word, each word is written
    /// exactly once with its value, and every write on another base after the first of them is
    /// provably outside the object (`disjoint`, or in `RG_CTX` under SEP).
    fn alloc_at(ar: &mut Arena, ps: &P, h: u32, o: i64, want: &[u32]) -> bool {
        let n = want.len();
        let size = 8 * n as i64;
        // Offsets below are relative to the object's start `h + o`.
        // The epoch's writes into `[h, h + size)` on base `h`, and the earliest of them.
        let mut first = ps.mem.len();
        let mut i = 0;
        while i < ps.mem.len() {
            let (a, w, _) = ps.mem[i];
            let (b, off0) = base_off(ar, a);
            let off = off0.wrapping_sub(o);
            if b == h && off.saturating_add(w as i64) > 0 && off < size && i < first {
                first = i;
            }
            i += 1;
        }
        let mut seen: Vec<bool> = Vec::new();
        seen.resize(n, false);
        let mut ok = first < ps.mem.len();
        let mut i = 0;
        while i < ps.mem.len() && ok {
            let (a, w, val) = ps.mem[i];
            let (b, off0) = base_off(ar, a);
            let off = off0.wrapping_sub(o);
            if b == h {
                if off.saturating_add(w as i64) > 0 && off < size {
                    // Inside the object: exactly one whole word, written once, the right value.
                    if w != 8 || off % 8 != 0 || off < 0 {
                        ok = false;
                    } else {
                        let k = (off / 8) as usize;
                        ok = unseen_word(seen[k], val, want[k]);
                        seen[k] = true;
                    }
                }
            } else if i > first {
                // A write elsewhere once the object is being written must be provably outside it.
                let mut k = 0;
                while k < n && ok {
                    let kk = ar.imm((o as u64).wrapping_add(8 * k as u64));
                    let wa = ar.add(h, kk, false);
                    ok = disjoint(ar, a, w, wa, 8)
                        || alloc_apart_ctx(ar, a, w)
                        || alloc_apart_stack(ar, a, w, ps.stack_lo, ps.stack_hi);
                    k += 1;
                }
            }
            i += 1;
        }
        let mut k = 0;
        while k < n && ok {
            ok = seen[k];
            k += 1;
        }
        ok
    }

    /// `got` is the word of value node `v` where the path ends: `vword`, or a word the record gives.
    fn exit_word_ok(ar: &mut Arena, ps: &P, v: u32, got: u32, work: &mut u64) -> bool {
        let w = vword(ar, ps, v, work);
        if w != NONE && w == got {
            true
        } else {
            moved_is(ar, ps, v, ps.epoch, got, work)
        }
    }

    fn words_equal(ar: &mut Arena, ps: &P, vals: &[u32], words: &[u32], work: &mut u64) -> bool {
        let mut ok = vals.len() == words.len();
        let mut i = 0;
        while ok && i < vals.len() {
            ok = exit_word_ok(ar, ps, vals[i], words[i], work);
            i += 1;
        }
        ok
    }

    /// A source `Raise { class, reason }` against the target's end: a `Raise` whose class node
    /// is the immediate `class` (the runtime call's class argument, `RtArg::Imm`) and whose reason
    /// is the reason's word.
    fn raise_ok(ar: &mut Arena, ps: &P, class: u64, reason: u32, tgt: &SegEnd, work: &mut u64) -> u8 {
        let ok = match tgt {
            SegEnd::Raise { class: c, reason: r } => {
                let k = ar.imm(class);
                *c == k && words_equal(ar, ps, &[reason], &[*r], work)
            }
            _ => false,
        };
        if ok {
            VALID
        } else {
            CC_END
        }
    }

    /// At a `Raise` every callee-saved register's entry word is in its home (`csr_homes_ok`). The
    /// runtime call is inside the frame: the propagation code after it (`FrameExit; Ret`) reloads the
    /// saved registers from their slots and hands the others back as they are, so the caller
    /// finds its words as at a return (C1). `CC_END` otherwise.
    fn csr_raise_ok(ar: &Arena, st: &MState) -> u8 {
        if csr_homes_ok(ar, st, true) {
            VALID
        } else {
            CC_END
        }
    }

    /// C1: at a `Return` / `TailCall` exit every callee-saved register `r` holds its entry word
    /// `Csr(r)` (the caller's walk keeps a CSR across the call barrier as saved, so the callee
    /// must hand it back unchanged). The CSRs are the target's, `mach::X86_CSR` (the single
    /// source the x86-64 segments of `segprod` use; `segprod` accepts x86-64 only, `ERR_TARGET`, so
    /// no other target's table is reached), not a caller-supplied list. `CC_END`
    /// otherwise; other exits: `VALID`.
    fn csr_exit_ok(ar: &mut Arena, st: &mut MState, src: &TermSym) -> u8 {
        let csrs = crate::mach::X86_CSR;
        let check = match src {
            TermSym::Return(_) => true,
            TermSym::TailCall(_, _) => true,
            _ => false,
        };
        let mut ok = true;
        let mut i = 0;
        while check && i < csrs.len() && ok {
            let r = csrs[i] as u32;
            let v = reg_get(ar, st, r);
            let e = ar.intern(Node::Csr(r as u8));
            ok = v == e;
            i += 1;
        }
        if ok {
            VALID
        } else {
            CC_END
        }
    }

    fn exit_ok(ar: &mut Arena, ps: &P, src: &TermSym, tgt: &SegEnd, work: &mut u64) -> u8 {
        let ok = match (src, tgt) {
            (TermSym::Return(vs), SegEnd::Return { vals }) => words_equal(ar, ps, vs, vals, work),
            (TermSym::TailCall(callee, vs), SegEnd::TailCall { callee: Callee::Direct(c), args, .. }) => {
                *callee == *c && words_equal(ar, ps, vs, args, work)
            }
            (TermSym::Unreachable, SegEnd::Unreachable) => true,
            _ => false,
        };
        if ok {
            VALID
        } else {
            CC_END
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::certfmt::{MachCarry, PathCert, PathExt};
        use crate::opt_verify::cut::{CutCert, CutInv};
        use crate::opt_verify::seg::SymStep;
        use crate::ssa::{BlockId, CallConv, FuncId, SsaBlock, ValType};

        fn func(blocks: Vec<SsaBlock>, val_types: Vec<ValType>) -> SsaFunction {
            SsaFunction {
                id: FuncId(0),
                mod_atom: 0,
                fun_atom: 0,
                arity: blocks[0].params.len() as u16,
                conv: CallConv::Boxed,
                param_types: Vec::new(),
                ret_types: alloc::vec![ValType::Term],
                blocks,
                val_types,
            }
        }

        /// A test contract: `locs`, plus each target CSR the test does not place holding its entry
        /// word (C1 needs it back at a `Return` / `TailCall`), in location order.
        fn contract(locs: Vec<(MachLoc, LocMeaning)>) -> ContractExt {
            let mut locs = locs;
            for r in crate::mach::X86_CSR {
                let l = MachLoc::Reg(r as u32);
                if !locs.iter().any(|(m, _)| *m == l) {
                    locs.push((l, LocMeaning::EntryWord { reg: r as u32 }));
                }
            }
            locs.sort_by_key(|a| a.0);
            ContractExt {
                copies: Vec::new(),
                claims: Vec::new(),
                pending: Vec::new(),
                avail: Vec::new(),
                live: Vec::new(),
                mach: MachCarry { frame_live: false, flags: None, reds_owed: false, must_yield: false },
                mach_locs: locs,
            }
        }

        fn px(decisions: Vec<Decision>) -> PathExt {
            PathExt { pairs: Vec::new(), decisions, tgt_decisions: Vec::new(), infeasible_fact: NONE, word_premises: Vec::new(), derive_steps: Vec::new() }
        }

        fn st(kind: StepKind, writes: Vec<Write>, next: u32) -> SymStep {
            SymStep { kind, writes, fails: NONE, exit: NONE, next }
        }

        fn val(u: u32) -> LocMeaning {
            LocMeaning::Val { lane: crate::certfmt::LANE_I64, e: ValExpr::Val(u) }
        }

        /// `start_term` (LV): only a term value a start location binds is a start term (once);
        /// an unbound term value, a non-term value and an entry word are not.
        #[test]
        fn start_terms_are_the_bound_term_values() {
            let blk = SsaBlock { id: BlockId(0), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let f = func(alloc::vec![blk], alloc::vec![ValType::Term, ValType::Term, ValType::I64]);
            let mut ar = Arena::new();
            let mut st = MState::new();
            start_term(&mut ar, &f, &val(1), &mut st);
            start_term(&mut ar, &f, &val(1), &mut st);
            start_term(&mut ar, &f, &val(2), &mut st);
            start_term(&mut ar, &f, &val(9), &mut st);
            start_term(&mut ar, &f, &LocMeaning::EntryWord { reg: 3 }, &mut st);
            let v1 = ar.val(1);
            assert_eq!(st.terms, alloc::vec![v1]);
            assert!(!contains(&st.terms, ar.val(0)));
        }

        /// `handler_at` is Lean `handlerAt`: a landing row (after runtime checks) or an empty
        /// trampoline into a `GetException` landing; an ordinary failure block is not.
        #[test]
        fn handler_at_finds_landings() {
            let prim = |op: crate::ssa::PrimOp, n: u32| SsaInstr::Prim { dsts: (0..n).map(ValId).collect(), op, args: Vec::new(), fail: None };
            let blk = |id: u32, instrs: Vec<SsaInstr>, term: SsaTerm| SsaBlock { id: BlockId(id), params: Vec::new(), instrs, term };
            let ret = || SsaTerm::Return(alloc::vec![ValId(0)]);
            let f = func(
                alloc::vec![
                    blk(0, Vec::new(), ret()),
                    // try landing behind a heap check
                    blk(1, alloc::vec![SsaInstr::HeapCheck { words: 4 }, prim(crate::ssa::PrimOp::GetException, 3)], ret()),
                    // catch landing
                    blk(2, alloc::vec![prim(crate::ssa::PrimOp::CatchValue, 1)], ret()),
                    // trampoline into the try landing
                    blk(3, alloc::vec![SsaInstr::RedsCheck { cost: 1 }], SsaTerm::Jump { target: BlockId(1), args: Vec::new() }),
                    // trampoline into the catch landing: not a try handler
                    blk(4, Vec::new(), SsaTerm::Jump { target: BlockId(2), args: Vec::new() }),
                    // ordinary failure block
                    blk(5, alloc::vec![prim(crate::ssa::PrimOp::BuildStacktrace, 1)], ret()),
                ],
                alloc::vec![ValType::Term; 3],
            );
            let got: Vec<bool> = (0..7).map(|b| handler_at(&f, b)).collect();
            assert_eq!(got, alloc::vec![false, true, true, true, false, false, false]);
        }

        /// `max(a, b)` on `I64`: block 0 compares and branches; blocks 1 / 2 return a / b.
        /// No verified facts (`Any` for every value): DERIVE source 4 empty.
        fn any_facts(f: &SsaFunction) -> Vec<crate::witness::ValFact> {
            alloc::vec![crate::witness::ValFact::Any; f.val_types.len()]
        }

        fn max_fn() -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::CmpLt { dst: ValId(2), lhs: ValId(0), rhs: ValId(1) }],
                term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(1)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            func(alloc::vec![b0, b1, b2], alloc::vec![ValType::I64, ValType::I64, ValType::Bool])
        }

        /// `cmp r0, r1; jl L1; ret r0; L1: ret r1` as one segment.
        fn max_seg(ar: &mut Arena, swap_returns: bool) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let r1 = ar.intern(in_reg(1));
            let cmp = ar.intern(Node::Sub(r0, r1));
            let fl = ar.intern(in_flags());
            let cond = ar.intern(Node::SetCC(cond_code(Cond::Lt), fl, fl));
            let (x, y) = if swap_returns { (r0, r1) } else { (r1, r0) };
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                    st(StepKind::Branch { cond, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![x] }), (3, SegEnd::Return { vals: alloc::vec![y] })],
            }
        }

        fn max_cert(rule: u16) -> Cert {
            let d = Decision::FromTgtWord { step: 1, rule, first: 0, count: 0 };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(0, 1), path(1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(alloc::vec![d]), px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            }
        }

        fn abi() -> Abi {
            Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() }
        }

        /// C1: a `Return` / `TailCall` exit needs every CSR to hold its entry word `Csr(r)`.
        #[test]
        fn csr_exit_needs_entry_words() {
            let mut ar = Arena::new();
            let mut st = MState::new();
            let mut i = 0;
            while i < crate::mach::X86_CSR.len() {
                let r = crate::mach::X86_CSR[i];
                let c = ar.intern(Node::Csr(r));
                reg_set(&mut st, r as u32, c);
                i += 1;
            }
            let ret = TermSym::Return(Vec::new());
            assert_eq!(csr_exit_ok(&mut ar, &mut st, &ret), VALID);
            let tail = TermSym::TailCall(0, Vec::new());
            assert_eq!(csr_exit_ok(&mut ar, &mut st, &tail), VALID);
            // A CSR overwritten at the exit: refused; one never known (fresh): refused.
            let mut st2 = st.clone();
            let v = ar.val(1);
            reg_set(&mut st2, crate::mach::X86_CSR[1] as u32, v);
            assert_eq!(csr_exit_ok(&mut ar, &mut st2, &ret), CC_END);
            let mut st3 = MState::new();
            assert_eq!(csr_exit_ok(&mut ar, &mut st3, &ret), CC_END);
            // Not a return / tail call: no CSR obligation.
            assert_eq!(csr_exit_ok(&mut ar, &mut st3, &TermSym::Unreachable), VALID);
        }

        /// `loop(A, B) -> loop(B, A)`: block 0 tail-calls `callee` with `args` (value ids).
        fn self_loop_fn(callee: u32, args: Vec<u32>) -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: Vec::new(),
                term: SsaTerm::TailCallDirect { callee: FuncId(callee), args: args.into_iter().map(ValId).collect() },
            };
            func(alloc::vec![b0], alloc::vec![ValType::I64, ValType::I64])
        }

        /// The target loop body: swap (or keep) `r0` / `r1`, then jump to the entry label 0.
        fn self_loop_seg(ar: &mut Arena, swap: bool) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let r1 = ar.intern(in_reg(1));
            let writes = if swap {
                alloc::vec![Write { loc: Loc::Reg(0), val: r1 }, Write { loc: Loc::Reg(1), val: r0 }]
            } else {
                Vec::new()
            };
            Segment {
                steps: alloc::vec![st(StepKind::Float, writes, 1), st(StepKind::End, Vec::new(), NONE)],
                ends: alloc::vec![(1, SegEnd::Edge { block: 0, args: alloc::vec![r0, r1] })],
            }
        }

        fn self_loop_cert() -> Cert {
            let path = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Block(0) };
            Cert {
                cut: CutCert { cuts: alloc::vec![(0, 0)], paths: alloc::vec![path], inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }], pure: Vec::new() },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))])],
                paths: alloc::vec![px(Vec::new())],
                cut_rank: alloc::vec![0],
            }
        }

        /// Two cuts start block 0: the entry (cut 0, arguments in `r0` / `r1`) and block 0's
        /// label after the prologue (cut 9, the parameters in `r2` / `r3`). The entry reaches cut 9
        /// with no SSA step (a stutter, rank 1 > 0); the self tail call loops on cut 9.
        #[test]
        fn self_tail_call_lands_on_the_label_cut() {
            let f = self_loop_fn(0, alloc::vec![1, 0]);
            let run = |swap: bool, ranks: Vec<u32>| {
                let mut ar = Arena::new();
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let r2 = ar.intern(in_reg(2));
                let r3 = ar.intern(in_reg(3));
                let entry = Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(2), val: r0 }, Write { loc: Loc::Reg(3), val: r1 }], 1),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(1, SegEnd::Edge { block: 9, args: alloc::vec![r2, r3] })],
                };
                let ws = if swap {
                    alloc::vec![Write { loc: Loc::Reg(2), val: r3 }, Write { loc: Loc::Reg(3), val: r2 }]
                } else {
                    Vec::new()
                };
                let body = Segment {
                    steps: alloc::vec![st(StepKind::Float, ws, 1), st(StepKind::End, Vec::new(), NONE)],
                    ends: alloc::vec![(1, SegEnd::Edge { block: 9, args: alloc::vec![r2, r3] })],
                };
                let stutter = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: Vec::new(), f_arms: Vec::new(), end: PathEnd::Block(0) };
                let lp = PathCert { g_blocks: alloc::vec![9], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Block(0) };
                let inv = || CutInv { eqs: Vec::new(), facts: Vec::new() };
                let cert = Cert {
                    cut: CutCert { cuts: alloc::vec![(0, 0), (9, 0)], paths: alloc::vec![stutter, lp], inv: alloc::vec![inv(), inv()], pure: Vec::new() },
                    contracts: alloc::vec![
                        contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1))]),
                        contract(alloc::vec![(MachLoc::Reg(2), val(0)), (MachLoc::Reg(3), val(1))]),
                    ],
                    paths: alloc::vec![px(Vec::new()), px(Vec::new())],
                    cut_rank: ranks,
                };
                check_mach(&mut ar, &f, &any_facts(&f), &[entry, body], &cert, &abi())
            };
            assert_eq!(run(true, alloc::vec![1, 0]), VALID);
            // The loop body leaves the arguments unswapped: refused at the label's cut.
            assert_eq!(run(false, alloc::vec![1, 0]), CC_END);
            // The stutter needs the entry ranked above the label's cut.
            assert_eq!(run(true, alloc::vec![0, 0]), CC_RANK);
        }

        /// SELF-TAIL-ENTRY: a direct tail call to the running function is the edge to block 0
        /// with the call's arguments as block 0's parameters; the entry cut's contract judges the
        /// target's jump back to op 0. A tail call to another function, a wrong arity, or an
        /// argument left in the wrong register is refused.
        #[test]
        fn self_tail_call_is_the_entry_edge() {
            let run = |f: &SsaFunction, swap: bool| {
                let mut ar = Arena::new();
                let seg = self_loop_seg(&mut ar, swap);
                check_mach(&mut ar, f, &any_facts(f), &[seg], &self_loop_cert(), &abi())
            };
            // loop(A, B) -> loop(B, A), target swaps the registers: accepted.
            assert_eq!(run(&self_loop_fn(0, alloc::vec![1, 0]), true), VALID);
            // The argument words left in the wrong registers: refused at the entry cut.
            assert_eq!(run(&self_loop_fn(0, alloc::vec![1, 0]), false), CC_END);
            // A tail call to another function stays an exit: not the edge.
            assert_ne!(run(&self_loop_fn(1, alloc::vec![1, 0]), true), VALID);
            // Wrong arity: stays an exit.
            assert_ne!(run(&self_loop_fn(0, alloc::vec![1]), true), VALID);
        }

        /// Block 0's label cut names only block 0's parameters (and constants / entry words).
        #[test]
        fn label0_cut_names_only_parameters() {
            let f = self_loop_fn(0, alloc::vec![1, 0]);
            let k = |m: Vec<(MachLoc, LocMeaning)>| contract(m);
            assert!(label0_ok(&f, &k(alloc::vec![(MachLoc::Reg(2), val(0)), (MachLoc::Reg(3), val(1))])));
            assert!(!label0_ok(&f, &k(alloc::vec![(MachLoc::Reg(2), val(0)), (MachLoc::Reg(3), val(7))])));
        }

        /// CUT-CONTRACT-NAMES: a contract names only values of the function and entry words, at a cut
        /// no path ends at too.
        #[test]
        fn a_contract_names_values_and_entry_words() {
            let f = self_loop_fn(0, alloc::vec![1, 0]);
            let n = f.val_types.len() as u32;
            let named = |m: LocMeaning| locs_named(&f, &contract(alloc::vec![(MachLoc::Reg(2), val(0)), (MachLoc::Reg(3), m)]));
            assert!(named(val(n - 1)));
            assert!(named(LocMeaning::EntryWord { reg: 3 }));
            assert!(!named(val(n)));
            assert!(!named(LocMeaning::Val { lane: 0, e: ValExpr::Const(0) }));
            assert!(!named(LocMeaning::Val { lane: 0, e: ValExpr::UnboxI64(0) }));
            // The id `NONE` is no value's name, however many values the function has.
            assert!(!mean_named(usize::MAX, &val(NONE)));
            assert!(mean_named(usize::MAX, &val(NONE - 1)));
            // Through `check_mach`: the contract of a cut that no path starts or ends at.
            let run = |m: LocMeaning| {
                let mut ar = Arena::new();
                let segs = [self_loop_seg(&mut ar, true), self_loop_seg(&mut ar, true)];
                let mut cert = self_loop_cert();
                cert.cut.cuts.push((1, 0));
                cert.cut.inv.push(CutInv { eqs: Vec::new(), facts: Vec::new() });
                cert.cut_rank.push(0);
                cert.contracts.push(contract(alloc::vec![(MachLoc::Reg(2), m)]));
                check_mach_listed(&mut ar, &f, &any_facts(&f), &segs, &cert, &abi())
            };
            assert_eq!(run(LocMeaning::Val { lane: 0, e: ValExpr::Const(0) }), CC_FORMAT);
            assert_eq!(run(val(0)), VALID);
        }

        /// The self tail call's edge replaces the frame: a src path that walks on past it into
        /// block 0 again (carrying this activation's bindings) is refused.
        #[test]
        fn self_tail_edge_ends_the_src_path() {
            let f = self_loop_fn(0, alloc::vec![1, 0]);
            let mut ar = Arena::new();
            let seg = self_loop_seg(&mut ar, false);
            let mut cert = self_loop_cert();
            cert.cut.paths[0].f_blocks = alloc::vec![0, 0];
            cert.cut.paths[0].f_arms = alloc::vec![0, 0];
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &cert, &abi()), CC_FORMAT);
        }

        #[test]
        fn accepts_max_and_rejects_wrong_return() {
            let f = max_fn();
            let mut ar = Arena::new();
            let seg = max_seg(&mut ar, false);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &max_cert(W_I64_CMP), &abi()), VALID);
            let mut ar2 = Arena::new();
            let bad = max_seg(&mut ar2, true);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[bad], &max_cert(W_I64_CMP), &abi()), CC_END);
        }

        /// A decision on a tuple field read before a GC: the field word is the literal's epoch's
        /// memory (`Load(t + 6, 0)`), not the path's last epoch's (the GC started epoch 1).
        #[test]
        fn decision_before_a_gc_takes_its_own_epoch() {
            let atom = crate::abi::encode_atom(3);
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![
                    SsaInstr::TupleGet { dst: ValId(1), tuple: ValId(0), idx: 0 },
                    SsaInstr::ConstAtom { dst: ValId(2), atom_id: 3 },
                    SsaInstr::Prim { dsts: alloc::vec![ValId(3)], op: crate::ssa::PrimOp::Cmp(crate::ssa::CmpOp::EqExact), args: alloc::vec![ValId(1), ValId(2)], fail: None },
                ],
                term: SsaTerm::Branch { cond: ValId(3), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let f = func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Term, ValType::Term, ValType::Bool]);
            let seg = |ar: &mut Arena, gc: bool| {
                let r0 = ar.intern(in_reg(0));
                let k6 = ar.imm(6);
                let fa = ar.add(r0, k6, false);
                let fw = ar.intern(in_mem(fa, 8));
                let ka = ar.imm(atom);
                let cmp = ar.intern(Node::Sub(fw, ka));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                let g = |next: u32| st(StepKind::Gc { sp: 0, roots: alloc::vec![Loc::Reg(0)], kept: Vec::new(), room: 0 }, Vec::new(), next);
                let tail = |next: u32| if gc { g(next) } else { st(StepKind::Stutter, Vec::new(), next) };
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                        st(StepKind::Branch { cond: eq, then_step: 2, else_step: 4 }, Vec::new(), NONE),
                        tail(3),
                        st(StepKind::End, Vec::new(), NONE),
                        tail(5),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(3, SegEnd::Return { vals: alloc::vec![r0] }), (5, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let d = Decision::FromTgtWord { step: 1, rule: W_EXACT_EQ_IMM, first: 0, count: 0 };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let cert = Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(0, 1), path(1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![px(alloc::vec![d]), px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            };
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let mut ar = Arena::new();
            let plain = seg(&mut ar, false);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[plain], &cert, &one), VALID);
            let mut ar2 = Arena::new();
            let with_gc = seg(&mut ar2, true);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[with_gc], &cert, &one), VALID);
        }

        /// At an epoch boundary only relocation-invariant literals survive: an immediate tag test
        /// on a value's word and a stable word's comparison stay; a tag-clearing mask test, a
        /// raw comparison of a value's word, and a current-epoch load are dropped.
        #[test]
        fn filter_lits_keeps_relocation_invariant_literals() {
            let mut ar = Arena::new();
            let v = ar.val(0);
            let k15 = ar.imm(15);
            let tag = ar.alu(crate::mach::AluOp::And, v, k15);
            let tag_test = ar.intern(Node::SetCC(cond_code(Cond::Eq), tag, k15));
            let hi = ar.imm(!0xFu64);
            let ptr = ar.alu(crate::mach::AluOp::And, v, hi);
            let k48 = ar.imm(48);
            let ptr_test = ar.intern(Node::SetCC(cond_code(Cond::Eq), ptr, k48));
            let raw = ar.intern(Node::SetCC(cond_code(Cond::Eq), v, k48));
            let sp = ar.intern(Node::SpEntry);
            let old = ar.intern(Node::Load(sp, 0));
            let old_cmp = ar.intern(Node::SetCC(cond_code(Cond::Eq), old, k48));
            let cur = ar.intern(Node::Load(sp, 1));
            let cur_cmp = ar.intern(Node::SetCC(cond_code(Cond::Eq), cur, k48));
            let ordered = ar.intern(Node::SetCC(cond_code(Cond::Ult), tag, k15));
            // Pointer arithmetic whose low bits happen to be 11 (B's counterexample).
            let k1 = ar.imm(1);
            let bumped = ar.intern(Node::Add(v, k1));
            let all = ar.imm(!0u64);
            let masked_ptr = ar.intern(Node::And(bumped, all));
            let k_addr = ar.imm(0x1000 | 3);
            let ptr_eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), masked_ptr, k_addr));
            let mut lits = Lits::new();
            for n in [tag_test, ptr_test, raw, old_cmp, cur_cmp, ordered, ptr_eq] {
                lits.push(n, true);
            }
            // "Not this immediate tag" (the word may be a non-root pointer the GC kills).
            lits.push(tag_test, false);
            filter_lits(&ar, &mut lits, 1, &[]);
            assert_eq!(lits.v, alloc::vec![(tag_test, true), (old_cmp, true)]);
        }

        /// `W_LIT_SAME` relates only a word-layer condition that is the literal itself, with the
        /// literal's polarity: a src value node (a leaf, an `Op`) is refused even when it is the
        /// literal.
        #[test]
        fn lit_same_takes_only_a_word_layer_condition() {
            let mut ar = Arena::new();
            let x = ar.val(0);
            let op = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_EQ_I64, x, x));
            let one = ar.imm(1);
            assert!(!lit_same(&ar, x, true, x, true));
            assert!(!lit_same(&ar, op, true, op, true));
            assert!(lit_same(&ar, one, true, one, true));
            assert!(lit_same(&ar, one, false, one, false));
            assert!(!lit_same(&ar, one, false, one, true));
            assert!(!lit_same(&ar, one, true, x, true));
        }

        /// A word that cancelled an SSA value away (`x - x`) does not relate a condition on it; a
        /// word that still reads every value does.
        #[test]
        fn word_rule_needs_every_value_leaf_in_the_words() {
            let mut ar = Arena::new();
            let x = ar.val(0);
            let y = ar.val(1);
            let zero = ar.imm(0);
            let xx = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_SUB_I64, x, x));
            let xy = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_SUB_I64, x, y));
            let wxy = ar.intern(Node::Sub(x, y));
            let c0 = ar.intern(Node::I64C(0));
            assert!(!value_leaves_kept(&ar, xx, c0, zero, zero));
            assert!(value_leaves_kept(&ar, xy, c0, wxy, zero));
            // A value read by neither word is missing.
            assert!(!value_leaves_kept(&ar, xy, c0, x, zero));
        }

        /// The word-side walk stops at a value node (`Op` / `Fails`), like Lean `Live.Kid`: a
        /// value leaf under an `Op` inside a word is not read by the word.
        #[test]
        fn word_walk_stops_at_value_nodes() {
            let mut ar = Arena::new();
            let x = ar.val(0);
            let y = ar.val(1);
            let op = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_SUB_I64, x, y));
            let w = ar.intern(Node::Add(op, x));
            let mut out: Vec<u32> = Vec::new();
            assert!(crate::certcheck_word::collect_nodes(&ar, w, NONE, false, &mut out));
            assert!(contains_u32(&out, op) && contains_u32(&out, x) && !contains_u32(&out, y));
            let fails = ar.intern(Node::Fails(crate::ssa_sym::ssa::OP_SUB_I64, y, y));
            let mut out2: Vec<u32> = Vec::new();
            assert!(crate::certcheck_word::collect_nodes(&ar, fails, NONE, false, &mut out2));
            assert!(!contains_u32(&out2, y));
        }

        /// `W_EXACT_EQ_IMM` relates `=:=` to word equality only against an immediate constant; a
        /// pointer-tagged constant is refused.
        #[test]
        fn exact_eq_imm_needs_an_immediate_constant() {
            let mut ar = Arena::new();
            let a = ar.val(0);
            let imm = ar.imm(0x1003);
            let ptr = ar.imm(0x1002);
            let lit_imm = ar.intern(Node::SetCC(cond_code(Cond::Eq), a, imm));
            let lit_ptr = ar.intern(Node::SetCC(cond_code(Cond::Eq), a, ptr));
            assert!(exact_eq_imm_rule(&mut ar, OP_CMP, a, imm, lit_imm, true, true));
            assert!(!exact_eq_imm_rule(&mut ar, OP_CMP, a, ptr, lit_ptr, true, true));
            assert!(!exact_eq_imm_rule(&mut ar, OP_CMP, a, ptr, lit_ptr, false, false));
        }

        /// Only a tag literal asserting equality survives an epoch boundary: `Eq` false ("not
        /// this immediate") is dropped, `Ne` false (the same equality) is kept.
        #[test]
        fn filter_lits_keeps_only_equality_tag_literals() {
            let mut ar = Arena::new();
            let v = ar.val(0);
            let k3 = ar.imm(3);
            let m = ar.intern(Node::And(v, k3));
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), m, k3));
            let ne = ar.intern(Node::SetCC(cond_code(Cond::Ne), m, k3));
            let mut lits = Lits::new();
            lits.push(eq, false);
            lits.push(ne, false);
            lits.push(eq, true);
            lits.push(ne, true);
            filter_lits(&ar, &mut lits, 1, &[]);
            assert_eq!(lits.v, alloc::vec![(ne, false), (eq, true)]);
        }

        /// A word premise must be a literal of the decision's epoch: one taken before a
        /// collection is refused (NODE-ID 4).
        #[test]
        fn premises_are_of_the_decision_epoch() {
            let f = max_fn();
            let mut ar = Arena::new();
            let v = ar.val(0);
            let k3 = ar.imm(3);
            let m = ar.intern(Node::And(v, k3));
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), m, k3));
            let ps = P {
                env: alloc::vec![NONE; f.val_types.len()],
                readable: alloc::vec![true; f.val_types.len()],
                lits: Lits::new(),
                lit_at: alloc::vec![(4, eq, true, 0), (9, eq, true, 1)],
                lits_ep: Vec::new(),
                bars: Vec::new(),
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 1,
                bifs: Vec::new(),
                mem: Vec::new(),
                heap: NONE,
                heap0: NONE,
                room: 0,
                bar_res: Vec::new(),
                decided: Vec::new(),
                term_res: Vec::new(),
                gc_epochs: Vec::new(),
                stack_lo: 0,
                stack_hi: 0,
                alive: Vec::new(),
                moved: Vec::new(),
                past: Vec::new(),
                seed: Vec::new(),
                lit_tuples: Vec::new(),
                src_projs: Vec::new(),
                src_proj_words: Vec::new(),
            };
            let mut x = px(Vec::new());
            x.word_premises = alloc::vec![
                WordPremise::TgtLit { step: 4, polarity: true },
                WordPremise::TgtLit { step: 9, polarity: true },
            ];
            assert!(premises(&ps, &x, 0, 1, 0).is_some());
            assert!(premises(&ps, &x, 0, 1, 1).is_none());
            assert!(premises(&ps, &x, 1, 1, 1).is_some());
            assert!(premises(&ps, &x, 0, 2, 1).is_none());
        }

        /// WORD-ALIVE at a boundary: a leaf stays alive only if a register or a carried word
        /// holds it (or it is GC-stable); the barrier's results are born; the rest is dead.
        #[test]
        fn boundary_keeps_only_held_leaves() {
            let mut ar = Arena::new();
            let held = ar.val(0);
            let slot = ar.val(1);
            let dead = ar.val(2);
            let unboxed = ar.val(3);
            let res = ar.fresh();
            // An earlier barrier's result, alive before and held by a kept non-root register.
            let r0 = ar.fresh();
            let mut st = MState::new();
            st.epoch = 1;
            st.regs = alloc::vec![(0, held), (1, res), (2, r0)];
            let sp = ar.intern(Node::SpEntry);
            st.mem = alloc::vec![(sp, 8, slot)];
            st.unboxed = alloc::vec![false, false, false, true];
            let now = boundary_alive(&ar, &st, &[held, slot, dead, unboxed, r0], &[res]);
            assert_eq!(now, alloc::vec![held, slot, unboxed, res]);
            // A dead leaf's word is refused in the new epoch, a held one is its own word; an
            // earlier result never survives a collecting boundary, held or not.
            let lits = Lits::new();
            let mut w = 0u64;
            assert_eq!(wexpand(&mut ar, &lits, &now, dead, 1, &mut w), NONE);
            assert_eq!(wexpand(&mut ar, &lits, &now, r0, 1, &mut w), NONE);
            assert_eq!(wexpand(&mut ar, &lits, &now, held, 1, &mut w), held);
        }

        /// An arena that has overflowed (`MAX_NODES`) makes the src row walk refuse at the row,
        /// not only `check_mach` after the whole walk.
        #[test]
        fn src_row_refuses_on_overflowed_arena() {
            let f = max_fn();
            let mut ar = Arena::new();
            let mut ps = P {
                env: alloc::vec![NONE; f.val_types.len()],
                readable: alloc::vec![true; f.val_types.len()],
                lits: Lits::new(),
                lit_at: Vec::new(),
                lits_ep: Vec::new(),
                bars: Vec::new(),
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 0,
                bifs: Vec::new(),
                mem: Vec::new(),
                heap: NONE,
                heap0: NONE,
                room: 0,
                bar_res: Vec::new(),
                decided: Vec::new(),
                term_res: Vec::new(),
                gc_epochs: Vec::new(),
                stack_lo: 0,
                stack_hi: 0,
                alive: Vec::new(),
                moved: Vec::new(),
                past: Vec::new(),
                seed: Vec::new(),
                lit_tuples: Vec::new(),
                src_projs: Vec::new(),
                src_proj_words: Vec::new(),
            };
            ps.env[0] = ar.val(0);
            ps.env[1] = ar.val(1);
            let px = px(Vec::new());
            let mut work = 0u64;
            ar.overflow = true;
            let out = src_row(&mut ar, &f, &px, &mut ps, 0, 0, false, &mut work);
            assert!(matches!(out, RowOut::Bad(REJECT_SIZE)));
        }

        #[test]
        fn rejects_overflowed_arena() {
            let f = max_fn();
            let mut ar = Arena::new();
            let seg = max_seg(&mut ar, false);
            ar.overflow = true;
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &max_cert(W_I64_CMP), &abi()), REJECT_SIZE);
        }

        #[test]
        fn entry_ok_refuses_entry_word_elsewhere() {
            let f = max_fn();
            let ew = LocMeaning::EntryWord { reg: 3 };
            let at = |l: MachLoc| contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1)), (l, ew.clone())]);
            assert!(entry_ok(&f, &at(MachLoc::Reg(3)), &abi()));
            assert!(!entry_ok(&f, &at(MachLoc::Reg(5)), &abi()));
            assert!(!entry_ok(&f, &at(MachLoc::Slot(-8)), &abi()));
            assert!(!entry_ok(&f, &at(MachLoc::CtxWord(0)), &abi()));
            let wide = contract(alloc::vec![(MachLoc::Reg(0), val(0)), (MachLoc::Reg(1), val(1)), (MachLoc::Reg(259), LocMeaning::EntryWord { reg: 259 })]);
            assert!(!entry_ok(&f, &wide, &abi()));
        }

        #[test]
        fn rejects_wrong_rule_and_wrong_entry() {
            let f = max_fn();
            let mut ar = Arena::new();
            let seg = max_seg(&mut ar, false);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &max_cert(W_TERM_ORDER), &abi()), CC_DECIDE);
            let swapped = Abi { arg_locs: alloc::vec![MachLoc::Reg(1), MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &max_cert(W_I64_CMP), &swapped), CC_ENTRY);
        }

        /// `raise error, r0`: the function raises class `EXC` with the reason in its argument.
        fn raise_fn() -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: Vec::new(),
                term: SsaTerm::Raise { class: 1, reason: ValId(0) },
            };
            func(alloc::vec![b0], alloc::vec![ValType::Term])
        }

        /// `mov rsi, class; mov rdx, r0; call raise`: the runtime raise with `(class, reason)`.
        fn raise_seg(ar: &mut Arena, class: u64, reason_reg: u32) -> Segment {
            let k = ar.imm(class);
            let r0 = ar.intern(in_reg(reason_reg));
            let c = ar.intern(in_reg(6));
            let r = ar.intern(in_reg(2));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(6), val: k }], 1),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(2), val: r0 }], 2),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(2, SegEnd::Raise { class: c, reason: r })],
            }
        }

        fn raise_cert() -> Cert {
            let path = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![px(Vec::new())],
                cut_rank: alloc::vec![0],
            }
        }

        /// A `Raise` needs every callee-saved register's word in its home: `rbx` written and not
        /// saved is refused, saved first it passes, and an overwritten save slot is refused.
        #[test]
        fn a_raise_needs_csr_homes() {
            let run = |saved: bool, clobber_reg: bool, clobber_slot: bool| -> u8 {
                let mut ar = Arena::new();
                let mut seg = raise_seg(&mut ar, 1, 0);
                let sp = ar.intern(Node::SpEntry);
                let km8 = ar.imm((-8i64) as u64);
                let slot = Loc::Mem { addr: ar.add(sp, km8, false), width: 8 };
                let rbx = ar.intern(in_reg(3));
                let k = ar.imm(7);
                let mut pre: Vec<Write> = Vec::new();
                if saved {
                    pre.push(Write { loc: slot.clone(), val: rbx });
                }
                if clobber_reg {
                    pre.push(Write { loc: Loc::Reg(3), val: k });
                }
                if clobber_slot {
                    pre.push(Write { loc: slot, val: k });
                }
                let n = pre.len() as u32;
                let mut steps: Vec<SymStep> = Vec::new();
                for (i, w) in pre.into_iter().enumerate() {
                    steps.push(st(StepKind::Float, alloc::vec![w], i as u32 + 1));
                }
                for mut s in seg.steps {
                    if s.next != NONE {
                        s.next += n;
                    }
                    steps.push(s);
                }
                seg.steps = steps;
                seg.ends[0].0 += n;
                let abi = Abi {
                    arg_locs: alloc::vec![MachLoc::Reg(0)],
                    names: Vec::new(),
                    heap_reg: NONE,
                    stack_lo: 64,
                    stack_hi: 64,
                    csr_slots: if saved { alloc::vec![(3, -8)] } else { Vec::new() },
                    reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64),
                    lit_tuples: Vec::new(),
                };
                let f = raise_fn();
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &raise_cert(), &abi)
            };
            assert_eq!(run(false, false, false), VALID);
            assert_eq!(run(false, true, false), CC_END);
            assert_eq!(run(true, true, false), VALID);
            assert_eq!(run(true, true, true), CC_END);
        }

        #[test]
        fn target_paths_must_cover_every_arm() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = atom_test_fn(crate::ssa::TypeTest::Atom);
            // Only the `then` arm of the target branch listed: the `else` arm is unchecked.
            let mut ar = Arena::new();
            let seg = atom_test_seg(&mut ar);
            let mut half = atom_cert();
            half.cut.paths = alloc::vec![half.cut.paths[0].clone()];
            half.paths = alloc::vec![half.paths[0].clone()];
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &half, &one), CC_COVER);
            // The same arms twice.
            let mut ar2 = Arena::new();
            let seg2 = atom_test_seg(&mut ar2);
            let mut dup = atom_cert();
            dup.cut.paths[1] = dup.cut.paths[0].clone();
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), core::slice::from_ref(&seg2), &dup, &one), CC_COVER);
            // Arms that stop short of an end.
            let mut ar3 = Arena::new();
            let seg3 = atom_test_seg(&mut ar3);
            let mut short = atom_cert();
            short.cut.paths[0].g_arms = Vec::new();
            assert_ne!(check_mach(&mut ar3, &f, &any_facts(&f), core::slice::from_ref(&seg3), &short, &one), VALID);
            // A call with an exception handler: refused (the handler edge is not walked).
            let mut ar5 = Arena::new();
            let mut seg5 = atom_test_seg(&mut ar5);
            assert_eq!(tgt_cover(core::slice::from_ref(&seg5), &atom_cert()), VALID);
            seg5.steps[0].kind = StepKind::Barrier { op: 0, imm: Vec::new(), args: Vec::new(), roots: Vec::new() };
            seg5.steps[0].writes = Vec::new();
            seg5.steps[0].exit = 7;
            assert_eq!(tgt_cover(core::slice::from_ref(&seg5), &atom_cert()), CC_COVER);
            // The listed paths alone pass `check_mach_listed` (not a verdict).
            let mut ar4 = Arena::new();
            let seg4 = atom_test_seg(&mut ar4);
            let mut half4 = atom_cert();
            half4.cut.paths = alloc::vec![half4.cut.paths[0].clone()];
            half4.paths = alloc::vec![half4.paths[0].clone()];
            assert_eq!(check_mach_listed(&mut ar4, &f, &any_facts(&f), core::slice::from_ref(&seg4), &half4, &one), VALID);
        }

        #[test]
        fn raise_matches_class_and_reason() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = raise_fn();
            let mut ar = Arena::new();
            let seg = raise_seg(&mut ar, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &raise_cert(), &one), VALID);
            // Another class, or another reason word: rejected.
            let mut ar2 = Arena::new();
            let wrong_class = raise_seg(&mut ar2, 2, 0);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[wrong_class], &raise_cert(), &one), CC_END);
            let mut ar3 = Arena::new();
            let wrong_reason = raise_seg(&mut ar3, 1, 1);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[wrong_reason], &raise_cert(), &one), CC_END);
        }

        fn atom_test_fn(test: crate::ssa::TypeTest) -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(1)], op: crate::ssa::PrimOp::TypeTest(test), args: alloc::vec![ValId(0)], fail: None }],
                term: SsaTerm::Branch { cond: ValId(1), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Unreachable };
            func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Bool])
        }

        /// `and t, r0, 63; cmp t, 0x0B; jne L; ret r0; L: ud2`.
        fn atom_test_seg(ar: &mut Arena) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let m = ar.imm(0x3F);
            let t = ar.intern(Node::And(r0, m));
            let tag = ar.imm(0x0B);
            let cmp = ar.intern(Node::Sub(t, tag));
            let fl = ar.intern(in_flags());
            let cond = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 1),
                    st(StepKind::Branch { cond, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] }), (3, SegEnd::Unreachable)],
            }
        }

        fn atom_cert() -> Cert {
            let d = Decision::FromTgtWord { step: 1, rule: W_TYPE_SET, first: 0, count: 0 };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(0, 1), path(1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![px(alloc::vec![d]), px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            }
        }

        /// `switch x { a5 -> B1; a6 -> B2; _ -> B3 }`, every arm returning `x`.
        fn switch_fn(kind: crate::ssa::SwitchKind) -> SsaFunction {
            use crate::ssa::{SwitchCase, SwitchKey};
            let ret = |i: u32| SsaBlock { id: BlockId(i), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: Vec::new(),
                term: SsaTerm::Switch {
                    val: ValId(0),
                    kind,
                    cases: alloc::vec![
                        SwitchCase { key: SwitchKey::Atom(5), target: BlockId(1), args: Vec::new() },
                        SwitchCase { key: SwitchKey::Atom(6), target: BlockId(2), args: Vec::new() },
                    ],
                    default: BlockId(3),
                    default_args: Vec::new(),
                },
            };
            func(alloc::vec![b0, ret(1), ret(2), ret(3)], alloc::vec![ValType::Term])
        }

        /// `cmp r0, k1; je L1; cmp r0, k2; je L2; ret r0` (each arm returns r0).
        fn switch_seg(ar: &mut Arena, k1: u64, k2: u64) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            let a = ar.imm(k1);
            let b = ar.imm(k2);
            let c1 = ar.intern(Node::Sub(r0, a));
            let c2 = ar.intern(Node::Sub(r0, b));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 4),
                    st(StepKind::Branch { cond: eq, then_step: 5, else_step: 6 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![
                    (2, SegEnd::Return { vals: alloc::vec![r0] }),
                    (5, SegEnd::Return { vals: alloc::vec![r0] }),
                    (6, SegEnd::Return { vals: alloc::vec![r0] }),
                ],
            }
        }

        fn switch_cert() -> Cert {
            let d = |step: u32| Decision::FromTgtWord { step, rule: W_EXACT_EQ_IMM, first: 0, count: 0 };
            let path = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(alloc::vec![0], 0, 1), path(alloc::vec![1, 0], 1, 2), path(alloc::vec![1, 1], 2, 3)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![px(alloc::vec![d(1)]), px(alloc::vec![d(1), d(4)]), px(alloc::vec![d(1), d(4)])],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn exact_switch_is_a_compare_chain() {
            use crate::abi::TAG_ATOM;
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let (w5, w6, w7) = ((5u64 << 6) | TAG_ATOM, (6u64 << 6) | TAG_ATOM, (7u64 << 6) | TAG_ATOM);
            let f = switch_fn(crate::ssa::SwitchKind::Exact);
            let mut ar = Arena::new();
            let seg = switch_seg(&mut ar, w5, w6);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &switch_cert(), &one), VALID);
            // The target tests another key: the arm (and the default) are not justified.
            let mut ar2 = Arena::new();
            let wrong = switch_seg(&mut ar2, w5, w7);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[wrong], &switch_cert(), &one), CC_DECIDE);
            // Arms swapped against the target's order of tests.
            let mut ar3 = Arena::new();
            let swapped = switch_seg(&mut ar3, w6, w5);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[swapped], &switch_cert(), &one), CC_DECIDE);
            // A tuple-arity switch on atom keys: its first decision (`is_tuple`) is not justified
            // by a key compare.
            let g = switch_fn(crate::ssa::SwitchKind::TupleArity);
            let mut ar4 = Arena::new();
            let seg4 = switch_seg(&mut ar4, w5, w6);
            assert_eq!(check_mach(&mut ar4, &g, &any_facts(&g), &[seg4], &switch_cert(), &one), CC_DECIDE);
            // An exact switch on a non-`Term` value is not related.
            let mut h = switch_fn(crate::ssa::SwitchKind::Exact);
            h.val_types[0] = ValType::I64;
            let mut ar5 = Arena::new();
            let seg5 = switch_seg(&mut ar5, w5, w6);
            assert_eq!(check_mach(&mut ar5, &h, &any_facts(&h), &[seg5], &switch_cert(), &one), CC_UNDEF);
        }

        /// `t = is_tuple(x); if t { switch x { {_, _} -> B1; {_, _, _} -> B2; _ -> B3 } } else
        /// { B3 }` (tuple arity behind its `is_tuple` test, as BEAM emits `select_tuple_arity`),
        /// every arm returning `x`.
        fn arity_switch_fn() -> SsaFunction {
            use crate::ssa::{SwitchCase, SwitchKey};
            let ret = |i: u32| SsaBlock { id: BlockId(i), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(1)], op: crate::ssa::PrimOp::TypeTest(crate::ssa::TypeTest::Tuple), args: alloc::vec![ValId(0)], fail: None }],
                term: SsaTerm::Branch { cond: ValId(1), then_bb: BlockId(4), then_args: Vec::new(), else_bb: BlockId(3), else_args: Vec::new() },
            };
            let b4 = SsaBlock {
                id: BlockId(4),
                params: Vec::new(),
                instrs: Vec::new(),
                term: SsaTerm::Switch {
                    val: ValId(0),
                    kind: crate::ssa::SwitchKind::TupleArity,
                    cases: alloc::vec![
                        SwitchCase { key: SwitchKey::Small(2), target: BlockId(1), args: Vec::new() },
                        SwitchCase { key: SwitchKey::Small(3), target: BlockId(2), args: Vec::new() },
                    ],
                    default: BlockId(3),
                    default_args: Vec::new(),
                },
            };
            func(alloc::vec![b0, ret(1), ret(2), ret(3), b4], alloc::vec![ValType::Term, ValType::Bool])
        }

        /// `and t, r0, 3; cmp t, 2; jne D; mov h, [r0-2]; and h, 60; cmp h, sub; jne D;
        /// mov a, [r0-2]; shr a, 6; cmp a, k1; je L1; cmp a, k2; je L2; D: ret r0` (each arm
        /// returns r0), the selection `switch_key_register` emits behind a tuple check.
        fn arity_switch_seg(ar: &mut Arena, sub: u64, k1: u64, k2: u64) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let k3 = ar.imm(3);
            let t = ar.intern(Node::And(r0, k3));
            let two = ar.imm(2);
            let c1 = ar.intern(Node::Sub(t, two));
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.intern(Node::Add(r0, km2));
            let h = ar.intern(in_mem(ha, 8));
            let k60 = ar.imm(60);
            let hs = ar.intern(Node::And(h, k60));
            let sw = ar.imm(sub);
            let c2 = ar.intern(Node::Sub(hs, sw));
            let sh = ar.intern(Node::Shift(shift_code(crate::mach::ShiftOp::Shr), h, 6));
            let a1 = ar.imm(k1);
            let a2 = ar.imm(k2);
            let c3 = ar.intern(Node::Sub(sh, a1));
            let c4 = ar.intern(Node::Sub(sh, a2));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            let fw = |c: u32, next: u32| st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c }], next);
            let br = |then_step: u32, else_step: u32| st(StepKind::Branch { cond: eq, then_step, else_step }, Vec::new(), NONE);
            let end = || st(StepKind::End, Vec::new(), NONE);
            Segment {
                steps: alloc::vec![fw(c1, 1), br(2, 11), fw(c2, 3), br(4, 12), fw(c3, 5), br(6, 7), end(), fw(c4, 8), br(9, 10), end(), end(), end(), end()],
                ends: alloc::vec![
                    (6, SegEnd::Return { vals: alloc::vec![r0] }),
                    (9, SegEnd::Return { vals: alloc::vec![r0] }),
                    (10, SegEnd::Return { vals: alloc::vec![r0] }),
                    (11, SegEnd::Return { vals: alloc::vec![r0] }),
                    (12, SegEnd::Return { vals: alloc::vec![r0] }),
                ],
            }
        }

        /// The paths of `arity_switch_seg`: the src `Branch` on `is_tuple` and the switch's own
        /// `is_tuple` decision both from the subtag compare (step 3, premise: the boxed-tag literal
        /// of step 1), then the arity compares (steps 5, 8); the two non-tuple paths decide the
        /// `Branch` false (to `B3`).
        fn arity_switch_cert() -> Cert {
            use crate::certfmt::WordPremise;
            let ts = Decision::FromTgtWord { step: 3, rule: W_TYPE_SET, first: 0, count: 1 };
            let ka = |step: u32| Decision::FromTgtWord { step, rule: W_HDR_ARITY, first: 0, count: 0 };
            let sw = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, 4, tb], f_arms: alloc::vec![0, arm, 0], end: PathEnd::Exit };
            let no = |g: Vec<u32>| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, 3], f_arms: alloc::vec![1, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let with_pre = |d: Vec<Decision>| {
                let mut p = px(d);
                p.word_premises = alloc::vec![WordPremise::TgtLit { step: 1, polarity: true }];
                p
            };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![
                        sw(alloc::vec![0, 0, 0], 0, 1),
                        sw(alloc::vec![0, 0, 1, 0], 1, 2),
                        sw(alloc::vec![0, 0, 1, 1], 2, 3),
                        no(alloc::vec![0, 1]),
                        no(alloc::vec![1]),
                    ],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![
                    with_pre(alloc::vec![ts, ts, ka(5)]),
                    with_pre(alloc::vec![ts, ts, ka(5), ka(8)]),
                    with_pre(alloc::vec![ts, ts, ka(5), ka(8)]),
                    with_pre(alloc::vec![ts]),
                    px(alloc::vec![Decision::FromTgtWord { step: 1, rule: W_TYPE_SET, first: 0, count: 0 }]),
                ],
                cut_rank: alloc::vec![0],
            }
        }

        /// U2: a tuple-arity switch decides `is_tuple` first, then each arity key on the
        /// target's `[w - 2] >> 6` compare.
        #[test]
        fn tuple_arity_switch_after_is_tuple() {
            use crate::abi::{HDR_MAP, HDR_TUPLE};
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = arity_switch_fn();
            let mut ar = Arena::new();
            let seg = arity_switch_seg(&mut ar, HDR_TUPLE, 2, 3);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &arity_switch_cert(), &one), VALID);
            // The target compares other arities: the arms are not justified.
            let mut ar2 = Arena::new();
            let wrong = arity_switch_seg(&mut ar2, HDR_TUPLE, 2, 4);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[wrong], &arity_switch_cert(), &one), CC_DECIDE);
            // Not shown a tuple (the map subtag): nothing decides `is_tuple`.
            let mut ar3 = Arena::new();
            let map = arity_switch_seg(&mut ar3, HDR_MAP, 2, 3);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[map], &arity_switch_cert(), &one), CC_DECIDE);
            // Without the switch's own `is_tuple` decision (the arity compares right after the
            // `Branch`): refused.
            let mut c4 = arity_switch_cert();
            let ka = |step: u32| Decision::FromTgtWord { step, rule: W_HDR_ARITY, first: 0, count: 0 };
            let ts = Decision::FromTgtWord { step: 3, rule: W_TYPE_SET, first: 0, count: 1 };
            c4.paths[0].decisions = alloc::vec![ts, ka(5)];
            let mut ar4 = Arena::new();
            let seg4 = arity_switch_seg(&mut ar4, HDR_TUPLE, 2, 3);
            assert_eq!(check_mach(&mut ar4, &f, &any_facts(&f), &[seg4], &c4, &one), CC_DECIDE);
            // A negative arity key: refused.
            let mut g = arity_switch_fn();
            if let SsaTerm::Switch { cases, .. } = &mut g.blocks[4].term {
                cases[0].key = crate::ssa::SwitchKey::Small(-1);
            }
            let mut ar5 = Arena::new();
            let seg5 = arity_switch_seg(&mut ar5, HDR_TUPLE, 2, 3);
            assert_eq!(check_mach(&mut ar5, &g, &any_facts(&g), &[seg5], &arity_switch_cert(), &one), CC_DECIDE);
        }

        /// A `TupleArity` switch with no preceding SSA `is_tuple` row accepts the target's own
        /// `is_tuple` check when a non-tuple goes to `default`, and refuses a non-tuple decision
        /// on any case arm.
        #[test]
        fn tuple_arity_switch_nontuple_goes_to_default() {
            use crate::abi::HDR_TUPLE;
            use crate::certfmt::WordPremise;
            use crate::ssa::{SwitchCase, SwitchKey};
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let ret = |i: u32| SsaBlock { id: BlockId(i), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: Vec::new(),
                term: SsaTerm::Switch {
                    val: ValId(0),
                    kind: crate::ssa::SwitchKind::TupleArity,
                    cases: alloc::vec![
                        SwitchCase { key: SwitchKey::Small(2), target: BlockId(1), args: Vec::new() },
                        SwitchCase { key: SwitchKey::Small(3), target: BlockId(2), args: Vec::new() },
                    ],
                    default: BlockId(3),
                    default_args: Vec::new(),
                },
            };
            let f = func(alloc::vec![b0, ret(1), ret(2), ret(3)], alloc::vec![ValType::Term]);
            let ts = Decision::FromTgtWord { step: 3, rule: W_TYPE_SET, first: 0, count: 1 };
            let ka = |step: u32| Decision::FromTgtWord { step, rule: W_HDR_ARITY, first: 0, count: 0 };
            let sw = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let with_pre = |d: Vec<Decision>| {
                let mut p = px(d);
                p.word_premises = alloc::vec![WordPremise::TgtLit { step: 1, polarity: true }];
                p
            };
            let mk_cert = |d_non_boxed: Decision, case0_is_tuple: Decision| Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![
                        sw(alloc::vec![0, 0, 0], 0, 1),
                        sw(alloc::vec![0, 0, 1, 0], 1, 2),
                        sw(alloc::vec![0, 0, 1, 1], 2, 3),
                        sw(alloc::vec![0, 1], 2, 3),
                        sw(alloc::vec![1], 2, 3),
                    ],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![
                    with_pre(alloc::vec![case0_is_tuple, ka(5)]),
                    with_pre(alloc::vec![ts, ka(5), ka(8)]),
                    with_pre(alloc::vec![ts, ka(5), ka(8)]),
                    with_pre(alloc::vec![ts]),
                    px(alloc::vec![d_non_boxed]),
                ],
                cut_rank: alloc::vec![0],
            };
            let tag_ts = Decision::FromTgtWord { step: 1, rule: W_TYPE_SET, first: 0, count: 0 };
            let mut ar = Arena::new();
            let seg = arity_switch_seg(&mut ar, HDR_TUPLE, 2, 3);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &mk_cert(tag_ts, ts), &one), VALID);
            // Claiming a case arm (not default) on `is_tuple = false` is refused.
            let mut ar2 = Arena::new();
            let seg2 = arity_switch_seg(&mut ar2, HDR_TUPLE, 2, 3);
            let mut c_bad = mk_cert(tag_ts, tag_ts);
            c_bad.cut.paths[0] = sw(alloc::vec![1], 0, 1);
            c_bad.paths[0] = px(alloc::vec![tag_ts]);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &c_bad, &one), CC_DECIDE);
        }

        /// The atom table of the BIF tests: `erlang:length/1` resolves BIF first and is
        /// `f0_builtin`, `lists:reverse/1` does not resolve BIF first (a call into another module),
        /// and `erts_internal:garbage_collect/1` resolves BIF first but is not `f0_builtin`.
        fn bif_abi() -> Abi {
            let mut names = Vec::new();
            for n in ["erlang", "length", "lists", "reverse", "apply", "erts_internal", "garbage_collect"] {
                names.push(String::from(n));
            }
            Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names, heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() }
        }

        /// `f(x) -> m:n(x)` as a `TailCallBif` (`tail`) or as `y = CallBif m:n(x); return y`.
        fn bif_fn(m: u32, n: u32, tail: bool) -> SsaFunction {
            let (instrs, term) = if tail {
                (Vec::new(), SsaTerm::TailCallBif { mod_atom: m, fun_atom: n, args: alloc::vec![ValId(0)] })
            } else {
                (
                    alloc::vec![SsaInstr::CallBif { dst: ValId(1), mod_atom: m, fun_atom: n, args: alloc::vec![ValId(0)], exc: None }],
                    SsaTerm::Return(alloc::vec![ValId(1)]),
                )
            };
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0)], instrs, term };
            func(alloc::vec![b0], alloc::vec![ValType::Term, ValType::Term])
        }

        /// The target: one `B_CALL_BIF (m, n)` barrier on `arg_reg`, its result in r0, then `ret r0`.
        fn bif_seg(ar: &mut Arena, m: u64, n: u64, arg_reg: u32) -> Segment {
            let a = ar.intern(in_reg(arg_reg));
            let r0 = ar.intern(in_reg(0));
            let placeholder = ar.imm(0);
            let mut bar = st(
                StepKind::Barrier { op: B_CALL_BIF, imm: alloc::vec![m, n], args: alloc::vec![a], roots: Vec::new() },
                alloc::vec![Write { loc: Loc::Reg(0), val: placeholder }, Write { loc: Loc::Flags, val: NONE }],
                1,
            );
            bar.exit = NONE;
            Segment {
                steps: alloc::vec![bar, st(StepKind::End, Vec::new(), NONE)],
                ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
            }
        }

        fn bif_cert() -> Cert {
            let path = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let mut p = px(Vec::new());
            p.pairs = alloc::vec![(0, 0)];
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![p],
                cut_rank: alloc::vec![0],
            }
        }

        /// EVENT-STEP (LV): `if a < b { f(x) } else { f(x) }` against `f(x); test a < b`: the source
        /// must be decided before the event; a target literal taken after it does not decide it.
        #[test]
        fn ev_decision_after_the_barrier_is_refused() {
            let bif = |id: u32, d: u32| SsaBlock {
                id: BlockId(id),
                params: Vec::new(),
                instrs: alloc::vec![SsaInstr::CallBif { dst: ValId(d), mod_atom: 0, fun_atom: 1, args: alloc::vec![ValId(0)], exc: None }],
                term: SsaTerm::Return(alloc::vec![ValId(d)]),
            };
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1), ValId(2)],
                instrs: alloc::vec![SsaInstr::CmpLt { dst: ValId(3), lhs: ValId(1), rhs: ValId(2) }],
                term: SsaTerm::Branch { cond: ValId(3), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let f = func(alloc::vec![b0, bif(1, 4), bif(2, 5)], alloc::vec![ValType::Term, ValType::I64, ValType::I64, ValType::Bool, ValType::Term, ValType::Term]);
            let run = |test_first: bool| {
                let mut ar = Arena::new();
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let r2 = ar.intern(in_reg(2));
                let cmp = ar.intern(Node::Sub(r1, r2));
                let fl = ar.intern(in_flags());
                let cond = ar.intern(Node::SetCC(cond_code(Cond::Lt), fl, fl));
                let ph = ar.imm(0);
                let call = |next: u32| {
                    st(
                        StepKind::Barrier { op: B_CALL_BIF, imm: alloc::vec![0, 1], args: alloc::vec![r0], roots: Vec::new() },
                        alloc::vec![Write { loc: Loc::Reg(0), val: ph }, Write { loc: Loc::Flags, val: NONE }],
                        next,
                    )
                };
                let test = |next: u32| st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], next);
                let ret = || SegEnd::Return { vals: alloc::vec![r0] };
                let end = || st(StepKind::End, Vec::new(), NONE);
                let (steps, ends, bars, lit) = if test_first {
                    let s = alloc::vec![test(1), st(StepKind::Branch { cond, then_step: 2, else_step: 4 }, Vec::new(), NONE), call(3), end(), call(5), end()];
                    (s, alloc::vec![(3, ret()), (5, ret())], [2, 4], 1)
                } else {
                    let s = alloc::vec![call(1), test(2), st(StepKind::Branch { cond, then_step: 3, else_step: 4 }, Vec::new(), NONE), end(), end()];
                    (s, alloc::vec![(3, ret()), (4, ret())], [0, 0], 2)
                };
                let path = |arm: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, arm + 1], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
                let ext = |arm: usize| {
                    let mut p = px(alloc::vec![Decision::FromTgtWord { step: lit, rule: W_I64_CMP, first: 0, count: 0 }]);
                    p.pairs = alloc::vec![(bars[arm], 2)];
                    p
                };
                let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
                let cert = Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0)],
                        paths: alloc::vec![path(0), path(1)],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term), (MachLoc::Reg(1), val(1)), (MachLoc::Reg(2), val(2))])],
                    paths: alloc::vec![ext(0), ext(1)],
                    cut_rank: alloc::vec![0],
                };
                let mut a3 = bif_abi();
                a3.arg_locs = alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1), MachLoc::Reg(2)];
                check_mach(&mut ar, &f, &any_facts(&f), &[Segment { steps, ends }], &cert, &a3)
            };
            assert_eq!(run(true), VALID);
            assert_eq!(run(false), CC_DECIDE);
        }

        /// U1-EXC-FIRST: only the first literal of the epoch the call's barrier opened decides it.
        #[test]
        fn exc_decision_is_the_first_literal_after_its_call() {
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.bars = alloc::vec![Bar { step: 1, op: B_CALL_BIF, imm: Vec::new(), args: Vec::new(), results: Vec::new(), epoch: 2 }];
            ps.next_bar = 1;
            ps.lit_at = alloc::vec![(0, 5, true, 2), (3, 6, true, 3), (4, 7, true, 3), (6, 8, true, 4)];
            let at = |ps: &P, step: u32| checks_last_call(ps, Decision::FromTgtWord { step, rule: 0, first: 0, count: 0 });
            assert!(at(&ps, 3));
            assert!(!at(&ps, 0) && !at(&ps, 4) && !at(&ps, 6) && !at(&ps, 5));
            assert!(!checks_last_call(&ps, Decision::Const));
            ps.next_bar = 0;
            assert!(!at(&ps, 3));
        }

        /// CUT-PAIR-ROW: `src_row_at` numbers the src steps as `src_walk` does. A block left at its
        /// failure row takes a step per row up to that row and none for its terminator.
        #[test]
        fn src_row_at_counts_a_block_left_at_its_failure_row() {
            let add = SsaInstr::Add { dst: ValId(2), lhs: ValId(0), rhs: ValId(1), overflow: Some(BlockId(1)) };
            let call = |d: u32| SsaInstr::CallBif { dst: ValId(d), mod_atom: 0, fun_atom: 1, args: alloc::vec![ValId(0)], exc: None };
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0), ValId(1)], instrs: alloc::vec![add, call(3)], term: SsaTerm::Return(alloc::vec![ValId(3)]) };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: alloc::vec![call(4), call(5)], term: SsaTerm::Return(alloc::vec![ValId(5)]) };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::I64, ValType::I64, ValType::I64, ValType::Term, ValType::Term, ValType::Term]);
            let path = |f_blocks: Vec<u32>, f_arms: Vec<u32>| PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks, f_arms, end: PathEnd::Exit };
            // Arm 0 of block 0 is the failure of its row 0; the walk is then at step 1.
            let fails = path(alloc::vec![0, 1], alloc::vec![0, 0]);
            assert_eq!(src_row_at(&f, &fails, 0), Some((0, 0, true)));
            assert_eq!(src_row_at(&f, &fails, 1), Some((1, 0, false)));
            assert_eq!(src_row_at(&f, &fails, 2), Some((1, 1, false)));
            assert_eq!(src_row_at(&f, &fails, 3), None);
            // Arm 1 of block 0 is its terminator: every row, then one step.
            let through = path(alloc::vec![0, 1], alloc::vec![1, 0]);
            assert_eq!(src_row_at(&f, &through, 1), Some((0, 1, false)));
            assert_eq!(src_row_at(&f, &through, 2), None);
            assert_eq!(src_row_at(&f, &through, 3), Some((1, 0, false)));
        }

        /// SRC-ROW-AT-DST: a row binds only its own `Val(dst)` leaves.
        #[test]
        fn a_row_binds_its_own_results_only() {
            let mut ar = Arena::new();
            let own = ar.val(4);
            let other = ar.val(5);
            let fresh = ar.fresh();
            let defs = [(ValId(4), NONE)];
            assert!(results_are_dsts(&ar, &defs, &[own]));
            assert!(!results_are_dsts(&ar, &defs, &[other]));
            assert!(!results_are_dsts(&ar, &defs, &[fresh]));
            assert!(results_are_dsts(&ar, &[(ValId(4), NONE), (ValId(5), NONE)], &[own, other]));
            assert!(!results_are_dsts(&ar, &[(ValId(4), NONE), (ValId(5), NONE)], &[own, own]));
            assert!(results_are_dsts(&ar, &[], &[]));
        }

        #[test]
        fn tail_bif_is_a_barrier_then_its_return() {
            let f = bif_fn(0, 1, true);
            let mut ar = Arena::new();
            let seg = bif_seg(&mut ar, 0, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &bif_cert(), &bif_abi()), VALID);
            // Another BIF name on the target, or another argument word: no pair.
            let mut ar2 = Arena::new();
            let other = bif_seg(&mut ar2, 0, 3, 0);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[other], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar3 = Arena::new();
            let wrong_arg = bif_seg(&mut ar3, 0, 1, 1);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[wrong_arg], &bif_cert(), &bif_abi()), CC_SYNC);
            // A tail call to a name that does not resolve BIF first (`lists:reverse/1`), or one the
            // atom table does not name: pairs `(B_TAIL_APPLY, [m, f], args)`, not `B_CALL_BIF`.
            let g = bif_fn(2, 3, true);
            let mut ar4 = Arena::new();
            let seg4 = bif_seg(&mut ar4, 2, 3, 0);
            assert_eq!(check_mach(&mut ar4, &g, &any_facts(&g), &[seg4], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar4b = Arena::new();
            let mut seg4b = bif_seg(&mut ar4b, 2, 3, 0);
            if let StepKind::Barrier { op, .. } = &mut seg4b.steps[0].kind {
                *op = B_TAIL_APPLY;
            }
            assert_eq!(check_mach(&mut ar4b, &g, &any_facts(&g), &[seg4b], &bif_cert(), &bif_abi()), VALID);
            // A `bif_first` name that is not `f0_builtin` (`erts_internal:garbage_collect/1`) also
            // pairs `(B_TAIL_APPLY, [m, f], args)`, not `B_CALL_BIF`.
            let h = bif_fn(5, 6, true);
            let mut ar4c = Arena::new();
            let seg4c = bif_seg(&mut ar4c, 5, 6, 0);
            assert_eq!(check_mach(&mut ar4c, &h, &any_facts(&h), &[seg4c], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar4d = Arena::new();
            let mut seg4d = bif_seg(&mut ar4d, 5, 6, 0);
            if let StepKind::Barrier { op, .. } = &mut seg4d.steps[0].kind {
                *op = B_TAIL_APPLY;
            }
            assert_eq!(check_mach(&mut ar4d, &h, &any_facts(&h), &[seg4d], &bif_cert(), &bif_abi()), VALID);
            let no_names = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let mut ar5 = Arena::new();
            let seg5 = bif_seg(&mut ar5, 0, 1, 0);
            assert_eq!(check_mach(&mut ar5, &f, &any_facts(&f), &[seg5], &bif_cert(), &no_names), CC_SYNC);
            // The target returns something other than the barrier's result.
            let mut ar6 = Arena::new();
            let mut seg6 = bif_seg(&mut ar6, 0, 1, 0);
            let r1 = ar6.intern(in_reg(1));
            seg6.ends = alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r1] })];
            assert_eq!(check_mach(&mut ar6, &f, &any_facts(&f), &[seg6], &bif_cert(), &bif_abi()), CC_END);
        }

        /// `bif_seg` with a GC (`r0` its only root) between the barrier and the return.
        fn bif_gc_seg(ar: &mut Arena) -> Segment {
            let mut s = bif_seg(ar, 0, 1, 0);
            let r0 = ar.intern(in_reg(0));
            s.steps[0].next = 1;
            s.steps.insert(1, st(StepKind::Gc { sp: 0, roots: alloc::vec![Loc::Reg(0)], kept: Vec::new(), room: 0 }, Vec::new(), 2));
            s.ends = alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] })];
            s
        }

        #[test]
        fn barrier_result_survives_a_gc_as_its_value() {
            // `y = abs(x)`, a GC with `y` live in `r0`, `return y`: the result is `Val(y)`, which
            // the GC keeps (the returned value's representation in the moved heap).
            let f = bif_fn(0, 1, false);
            let mut ar = Arena::new();
            let seg = bif_gc_seg(&mut ar);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &bif_cert(), &bif_abi()), VALID);
            // The same row paired twice would name `y` twice: refused.
            let mut c = bif_cert();
            c.paths[0].pairs = alloc::vec![(0, 0), (0, 0)];
            let mut ar2 = Arena::new();
            let seg2 = bif_gc_seg(&mut ar2);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &c, &bif_abi()), CC_SYNC);
        }

        /// CMP-OPERANDS: a comparison call whose result nothing uses is still accepted only on
        /// terms: a raw constant, a register no contract names, the stack pointer, the non-value
        /// and an unresolved word are refused.
        #[test]
        fn bifcmp_on_a_word_that_is_no_term_is_refused() {
            let f = bif_fn(0, 1, false);
            let run = |pick: &dyn Fn(&mut Arena) -> u32| {
                let mut both = Vec::new();
                for left in [true, false] {
                    let mut ar = Arena::new();
                    let mut s = bif_gc_seg(&mut ar);
                    let sp = ar.intern(Node::SpEntry);
                    let r0 = ar.intern(in_reg(0));
                    let w = pick(&mut ar);
                    let (a, b) = if left { (w, r0) } else { (r0, w) };
                    s.steps[0].next = 1;
                    s.steps[1].next = 3;
                    let args = alloc::vec![a, b, r0, sp];
                    let cmp = StepKind::Barrier { op: crate::mach_verify::segprod::B_BIFCMP, imm: alloc::vec![0], args, roots: Vec::new() };
                    s.steps.insert(1, st(cmp, Vec::new(), 2));
                    s.ends = alloc::vec![(3, SegEnd::Return { vals: alloc::vec![r0] })];
                    both.push(check_mach(&mut ar, &f, &any_facts(&f), &[s], &bif_cert(), &bif_abi()));
                }
                assert_eq!(both[0], both[1]);
                both[0]
            };
            assert_eq!(run(&|ar| ar.intern(in_reg(0))), VALID);
            assert_eq!(run(&|ar| ar.imm(crate::abi::encode_small(5).unwrap())), VALID);
            assert_eq!(run(&|ar| ar.imm(0x1234_5678)), CM_ALIAS);
            assert_eq!(run(&|ar| ar.imm(crate::abi::TERM_THE_NON_VALUE)), CM_ALIAS);
            assert_eq!(run(&|ar| ar.intern(in_reg(9))), CM_ALIAS);
            assert_eq!(run(&|ar| ar.intern(Node::SpEntry)), CM_ALIAS);
            assert_eq!(run(&|_| NONE), CM_ALIAS);
        }

        /// BIFCMP-NOT-LIVE-AT-CUT: a word at the next cut's contract (`end_word_code`, and an
        /// edge word at the segment end) that is a term comparison's result, or derived from one,
        /// is refused; a plain register word passes.
        #[test]
        fn term_cmp_result_is_not_carried_to_a_cut() {
            let mut ar = Arena::new();
            let mut st = MState::new();
            let r1 = ar.intern(in_reg(1));
            let r2 = ar.intern(in_reg(2));
            let cmp = ar.intern(term_cmp_seg(0, r1, r2));
            let one = ar.imm(1);
            let derived = ar.intern(Node::Sub(cmp, one));
            let edge = |a: u32| SegEnd::Edge { block: 1, args: alloc::vec![a] };
            assert!(resolve_end(&mut ar, &mut st, &edge(cmp)).is_none());
            assert!(resolve_end(&mut ar, &mut st, &edge(derived)).is_none());
            assert!(resolve_end(&mut ar, &mut st, &edge(r1)).is_some());
            // At the cut's contract (`end_loc`, every location of the next cut): a word equal to
            // its meaning but reaching a comparison is refused; a plain equal word passes.
            assert_eq!(end_word_code(&ar, cmp, cmp), CC_END);
            assert_eq!(end_word_code(&ar, derived, derived), CC_END);
            assert_eq!(end_word_code(&ar, r1, r1), VALID);
            assert_eq!(end_word_code(&ar, r1, r2), CC_END);
            // The resolved form (`TermCmp(exact, a, b, e, n)`) is refused too.
            let resolved = ar.intern(Node::Opaque(OPQ_TERM_CMP, r1, r2));
            assert!(holds_term_cmp(&ar, resolved));
            assert!(!holds_term_cmp(&ar, r2));
            // Not an edge: a return of the comparison is not this rule's.
            assert!(resolve_end(&mut ar, &mut st, &SegEnd::Return { vals: alloc::vec![r1] }).is_some());
        }

        /// MOVED-OK + B2: two roots holding one word get two names, the old word's facts are
        /// dropped, each new name inherits the old word's known term/tag/size facts, and a
        /// register that is no root, or keeps its word, gets no entry.
        #[test]
        fn names_are_per_root_and_say_nothing() {
            let mut ar = Arena::new();
            let mut st = MState::new();
            let t = ar.val(0);
            let six = ar.imm(6);
            let a = ar.add(t, six, false);
            let x = ar.intern(Node::Load(a, 0));
            let c = ar.imm(crate::abi::TERM_NIL);
            st.tags.push((x, crate::abi::TAG_PRIMARY_BOXED));
            st.terms.push(x);
            reg_set(&mut st, 1, x);
            reg_set(&mut st, 2, x);
            reg_set(&mut st, 4, x);
            reg_set(&mut st, 5, c);
            assert!(gc_boundary(&mut ar, &mut st, &[Loc::Reg(1), Loc::Reg(2), Loc::Reg(5)], &[], true).is_some());
            let k1 = reg_get(&mut ar, &mut st, 1);
            let k2 = reg_get(&mut ar, &mut st, 2);
            assert_eq!(st.moved, alloc::vec![(1, x, k1), (1, x, k2)]);
            assert!(k1 != k2 && k1 != x && k2 != x);
            assert_eq!(st.terms, alloc::vec![k1, k2]);
            assert_eq!(
                st.tags,
                alloc::vec![
                    (k1, crate::abi::TAG_PRIMARY_BOXED),
                    (k2, crate::abi::TAG_PRIMARY_BOXED),
                ]
            );
            assert!(st.sizes.is_empty());
        }

        /// MOVED-OK: a term's name is its word in the epoch its collection opened, through
        /// one collection after another; a wrong name, a name of another epoch, a raw-lane
        /// result, and an epoch no collection opened are refused.
        #[test]
        fn a_name_is_the_word_of_the_moved_term() {
            use crate::ssa_sym::ssa::{OP_CONS_HEAD, OP_TUPLE_GET};
            let mut ar = Arena::new();
            let mut w = 0u64;
            let t = ar.val(0);
            let i0 = ar.intern(Node::Int(0));
            let get = ar.intern(Node::Op(OP_TUPLE_GET, t, i0));
            let hd = ar.intern(Node::Op(OP_CONS_HEAD, get, NONE));
            let raw = ar.intern(Node::Op(OP_UNBOX_I64, get, NONE));
            let six = ar.imm(6);
            let a = ar.add(t, six, false);
            let x = ar.intern(Node::Load(a, 0));
            let (k1, k2, k3) = (ar.fresh(), ar.fresh(), ar.fresh());
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.epoch = 3;
            ps.alive.push((0, alloc::vec![t]));
            // Epoch 1 and 2: opened by collections; epoch 3: by a term comparison.
            ps.gc_epochs = alloc::vec![1, 2];
            ps.moved = alloc::vec![(1, x, k1), (2, k1, k2), (2, x, k3)];
            assert!(moved_is(&mut ar, &ps, get, 0, x, &mut w));
            assert!(moved_is(&mut ar, &ps, get, 1, k1, &mut w));
            assert!(moved_is(&mut ar, &ps, get, 2, k2, &mut w));
            assert!(!moved_is(&mut ar, &ps, get, 1, k2, &mut w));
            assert!(!moved_is(&mut ar, &ps, get, 2, k1, &mut w));
            assert!(!moved_is(&mut ar, &ps, get, 2, k3, &mut w));
            // A non-collecting epoch (term comparison) carries the moved name; a collection with no
            // name does not.
            assert!(moved_is(&mut ar, &ps, get, 3, k2, &mut w));
            ps.gc_epochs.push(3);
            assert!(!moved_is(&mut ar, &ps, get, 3, k2, &mut w));
            ps.gc_epochs = alloc::vec![1, 2];
            // A value that reads it: the head of the cons `k2` points to.
            let m1 = ar.imm(1u64.wrapping_neg());
            let b = ar.add(k2, m1, false);
            let h = ar.intern(Node::Load(b, 2));
            assert!(moved_is(&mut ar, &ps, hd, 2, h, &mut w));
            let old = ar.intern(Node::Load(b, 1));
            assert!(!moved_is(&mut ar, &ps, hd, 2, old, &mut w));
            // The result of `UnboxI64` is no term: a collection's name is never its word.
            assert!(!moves(&ar, raw) && !moves(&ar, t) && moves(&ar, get));
        }

        /// BIFCMP-EPOCH-CARRY: a field read in epoch 1 still stands for its value in epoch 2 when epoch 2 was
        /// opened by a term comparison; a collection that opened epoch 2 refuses it, and so does a later epoch's
        /// word, another field's, and a value whose leaf is not alive in epoch 2.
        #[test]
        fn a_word_is_carried_over_a_comparison_and_not_over_a_collection() {
            use crate::ssa_sym::ssa::OP_TUPLE_GET;
            let mut ar = Arena::new();
            let mut w = 0u64;
            let t = ar.val(0);
            let i0 = ar.intern(Node::Int(0));
            let get = ar.intern(Node::Op(OP_TUPLE_GET, t, i0));
            let six = ar.imm(6);
            let a = ar.add(t, six, false);
            let k14 = ar.imm(14);
            let a1 = ar.add(t, k14, false);
            let at0 = ar.intern(Node::Load(a, 0));
            let at1 = ar.intern(Node::Load(a, 1));
            let at3 = ar.intern(Node::Load(a, 3));
            let other = ar.intern(Node::Load(a1, 1));
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.epoch = 3;
            ps.gc_epochs = alloc::vec![1];
            ps.alive.push((2, alloc::vec![t]));
            assert!(moved_is(&mut ar, &ps, get, 2, at1, &mut w));
            // Before the collection that opened epoch 1.
            assert!(!moved_is(&mut ar, &ps, get, 2, at0, &mut w));
            assert!(!moved_is(&mut ar, &ps, get, 2, at3, &mut w));
            assert!(!moved_is(&mut ar, &ps, get, 2, other, &mut w));
            // No leaf is alive in epoch 3.
            assert!(!moved_is(&mut ar, &ps, get, 3, at1, &mut w));
            ps.gc_epochs.push(2);
            assert!(!word_carried(&mut ar, &ps, get, 2, at1, &mut w));
        }

        /// Every barrier starts the words of BIFCMP-EPOCH-CARRY afresh, one that does not collect too.
        #[test]
        fn no_word_is_carried_over_a_barrier() {
            for op in [B_ADD, B_SUB, B_CALL_BIF] {
                let mut ar = Arena::new();
                let mut seg = bif_seg(&mut ar, 0, 1, 0);
                let mut st = MState::new();
                for c in crate::mach::X86_CSR {
                    let n = ar.intern(Node::Csr(c));
                    reg_set(&mut st, c as u32, n);
                }
                let (r, a, sp) = (ar.intern(in_reg(0)), ar.val(0), ar.intern(Node::SpEntry));
                reg_set(&mut st, 0, a);
                seg.steps[0].kind = StepKind::Barrier { op, imm: Vec::new(), args: alloc::vec![r, r, sp], roots: Vec::new() };
                let mut ps = start_p(Vec::new(), Vec::new());
                let ev = Ev::Barrier { step: 0, op, imm: Vec::new(), args: alloc::vec![a, a, sp] };
                assert_eq!(tgt_event(&mut ar, &seg, &mut st, &mut ps, &mut Cursor { step: 0, choice: 0 }, ev), (VALID, None));
                assert_eq!((st.epoch, ps.gc_epochs), (1, alloc::vec![1]));
            }
        }

        /// BIFCMP-EPOCH-CARRY for `W_TERM_CMP`: the comparison made in epoch 1 loads the operand's field from
        /// epoch 1's memory; its literal is taken in epoch 2.
        #[test]
        fn a_comparison_of_a_field_decides_in_the_next_epoch() {
            use crate::ssa_sym::ssa::{OP_CMP, OP_TUPLE_GET};
            let mut ar = Arena::new();
            let mut w = 0u64;
            let t = ar.val(0);
            let b = ar.val(1);
            let i0 = ar.intern(Node::Int(0));
            let get = ar.intern(Node::Op(OP_TUPLE_GET, t, i0));
            let six = ar.imm(6);
            let a = ar.add(t, six, false);
            let z = ar.imm(0);
            let lt = cond_code(Cond::Lt);
            let mut lit = |of: u32, ep: u32| {
                let l = ar.intern(Node::Load(a, of));
                let c = ar.intern(Node::Opaque(OPQ_TERM_CMP + 2 * (TERM_CMP_WRITES * ep + 3), l, b));
                ar.intern(Node::SetCC(lt, c, z))
            };
            let (l1, l0, mixed) = (lit(1, 1), lit(0, 0), lit(0, 1));
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.epoch = 2;
            ps.gc_epochs = alloc::vec![1];
            ps.alive.push((2, alloc::vec![t, b]));
            assert!(term_cmp_carried(&mut ar, &ps, OP_CMP + 4, get, b, l1, true, true, 2, &mut w));
            assert!(term_cmp_carried(&mut ar, &ps, OP_CMP + 5, get, b, l1, true, false, 2, &mut w));
            assert!(!term_cmp_carried(&mut ar, &ps, OP_CMP + 4, get, b, l1, true, false, 2, &mut w));
            assert!(!term_cmp_carried(&mut ar, &ps, OP_CMP + 4, b, get, l1, true, true, 2, &mut w));
            // Made before the collection that opened epoch 1; made in epoch 1 of a word of epoch 0.
            assert!(!term_cmp_carried(&mut ar, &ps, OP_CMP + 4, get, b, l0, true, true, 2, &mut w));
            assert!(!term_cmp_carried(&mut ar, &ps, OP_CMP + 4, get, b, mixed, true, true, 2, &mut w));
            // An operand that is not alive in epoch 2 has no word there.
            ps.alive[0].1 = alloc::vec![b];
            assert!(!term_cmp_carried(&mut ar, &ps, OP_CMP + 4, get, b, l1, true, true, 2, &mut w));
            ps.alive[0].1 = alloc::vec![t, b];
            // A collection opened epoch 2.
            ps.gc_epochs.push(2);
            assert!(!term_cmp_carried(&mut ar, &ps, OP_CMP + 4, get, b, l1, true, true, 2, &mut w));
        }

        /// MOVED-OK: the name of an object the closed epoch built (`MState.past`, `W_ALLOC`).
        #[test]
        fn a_built_object_has_a_name_after_the_collection() {
            use crate::ssa_sym::ssa::OP_MAKE_CONS;
            let mut ar = Arena::new();
            let mut w = 0u64;
            let h = ar.val(0);
            let nil = ar.intern(Node::NilC);
            let cons = ar.intern(Node::Op(OP_MAKE_CONS, h, nil));
            let mut st = MState::new();
            st.heap_reg = 9;
            let top = ar.fresh();
            reg_set(&mut st, 9, top);
            st.heap0 = top;
            st.room = 16;
            let k8 = ar.imm(8);
            let k16 = ar.imm(16);
            let one = ar.imm(crate::abi::TAG_PRIMARY_LIST);
            let a1 = ar.add(top, k8, false);
            let end = ar.add(top, k16, false);
            let ptr = ar.add(top, one, false);
            let nilw = ar.imm(crate::abi::TERM_NIL);
            st.mem = alloc::vec![(top, 8, h), (a1, 8, nilw)];
            reg_set(&mut st, 9, end);
            reg_set(&mut st, 1, ptr);
            assert!(gc_boundary(&mut ar, &mut st, &[Loc::Reg(1)], &[], true).is_some());
            new_epoch(&mut st);
            let k = reg_get(&mut ar, &mut st, 1);
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.epoch = st.epoch;
            ps.moved = st.moved.clone();
            ps.past = st.past.clone();
            ps.alive.push((0, alloc::vec![h]));
            assert!(moved_is(&mut ar, &ps, cons, 1, k, &mut w));
            // A field written wrong: no object, no name.
            ps.past[0].mem[1].2 = h;
            assert!(!moved_is(&mut ar, &ps, cons, 1, k, &mut w));
        }

        /// A cons built in epoch 0 stays named across a non-collecting epoch 1 (not in
        /// `gc_epochs`) and into the collecting epoch 2 that relocates it.
        #[test]
        fn moved_is_bridges_non_collecting_epoch() {
            let mut ar = Arena::new();
            let mut w = 0u64;
            let h = ar.val(0);
            let nil = ar.intern(Node::NilC);
            let cons = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_MAKE_CONS, h, nil));
            let mut st = MState::new();
            st.heap_reg = 9;
            let top = ar.fresh();
            reg_set(&mut st, 9, top);
            st.heap0 = top;
            st.room = 16;
            let k8 = ar.imm(8);
            let k16 = ar.imm(16);
            let one = ar.imm(crate::abi::TAG_PRIMARY_LIST);
            let a1 = ar.add(top, k8, false);
            let end = ar.add(top, k16, false);
            let ptr = ar.add(top, one, false);
            let nilw = ar.imm(crate::abi::TERM_NIL);
            st.mem = alloc::vec![(top, 8, h), (a1, 8, nilw)];
            reg_set(&mut st, 9, end);
            reg_set(&mut st, 1, ptr);
            // Epoch 0 -> 1: non-collecting boundary (not recorded in `gc_epochs`).
            let p0 = closed_epoch(&st);
            st.past.push(p0);
            new_epoch(&mut st);
            // Epoch 1 -> 2: collecting boundary moves `ptr` to `k`.
            assert!(gc_boundary(&mut ar, &mut st, &[Loc::Reg(1)], &[], true).is_some());
            new_epoch(&mut st);
            let k = reg_get(&mut ar, &mut st, 1);
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.epoch = st.epoch;
            ps.gc_epochs = alloc::vec![2];
            ps.moved = st.moved.clone();
            ps.past = st.past.clone();
            ps.alive.push((0, alloc::vec![h]));
            ps.alive.push((1, alloc::vec![h]));
            assert!(moved_is(&mut ar, &ps, cons, 2, k, &mut w));
            // If epoch 1 were a collecting boundary, epoch 0's object cannot bridge it.
            ps.gc_epochs = alloc::vec![1, 2];
            assert!(!moved_is(&mut ar, &ps, cons, 2, k, &mut w));
        }

        /// `bool_val_justified`: a `W_I64_CMP` decision on a `ValType::Bool` `Node::Val(v)` checks
        /// `wa` against `0`/`1` with `Eq`/`Ne` respecting polarity and `holds`, and refuses
        /// non-`Bool` (`Term`) values.
        #[test]
        fn bool_val_justified_checks_bool_lane_and_eq_ne() {
            let mut ar = Arena::new();
            let v0 = ar.val(0);
            let zero = ar.imm(0);
            let one = ar.imm(1);
            let lit_eq0 = ar.intern(Node::SetCC(cond_code(Cond::Eq), v0, zero));
            let lit_ne0 = ar.intern(Node::SetCC(cond_code(Cond::Ne), v0, zero));
            let lit_eq1 = ar.intern(Node::SetCC(cond_code(Cond::Eq), v0, one));
            let lit_ne1 = ar.intern(Node::SetCC(cond_code(Cond::Ne), v0, one));
            let d = Decision::FromTgtWord { step: 0, rule: W_I64_CMP, first: 0, count: 0 };
            let mut f = max_fn();
            f.val_types = alloc::vec![crate::ssa::ValType::Bool];
            let mut w = 0u64;
            let mut run = |ar: &mut Arena, f: &SsaFunction, lit: u32, pol: bool, holds: bool| {
                let mut ps = start_p(Vec::new(), Vec::new());
                ps.alive.push((0, alloc::vec![v0]));
                ps.lit_at.push((0, lit, pol, 0));
                bool_val_justified(ar, f, &ps, d, v0, holds, &mut w)
            };
            // Positive: all 4 Eq/Ne 0/1 forms with matching holds/polarity.
            assert!(run(&mut ar, &f, lit_eq0, true, false));
            assert!(run(&mut ar, &f, lit_eq0, false, true));
            assert!(run(&mut ar, &f, lit_ne0, true, true));
            assert!(run(&mut ar, &f, lit_ne0, false, false));
            assert!(run(&mut ar, &f, lit_eq1, true, true));
            assert!(run(&mut ar, &f, lit_eq1, false, false));
            assert!(run(&mut ar, &f, lit_ne1, true, false));
            assert!(run(&mut ar, &f, lit_ne1, false, true));
            // Negative: inverted holds refused.
            assert!(!run(&mut ar, &f, lit_eq0, true, true));
            assert!(!run(&mut ar, &f, lit_ne0, true, false));
            // Negative: non-Bool (Term) value refused.
            let mut f_term = max_fn();
            f_term.val_types = alloc::vec![crate::ssa::ValType::Term];
            assert!(!run(&mut ar, &f_term, lit_eq0, true, false));
            assert!(!run(&mut ar, &f_term, lit_ne0, true, true));
        }

        /// A non-collecting barrier (`B_ADD`) records its epoch in `gc_epochs` (so word-carry stops
        /// at it), but moves no existing object: `moved_start` bridges it, whereas a collecting
        /// barrier (`B_CALL_BIF`) with no moved entry still stops `moved_start`.
        #[test]
        fn moved_is_bridges_non_collecting_barrier() {
            let mut ar = Arena::new();
            let mut w = 0u64;
            let h = ar.val(0);
            let nil = ar.intern(Node::NilC);
            let cons = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_MAKE_CONS, h, nil));
            let mut st = MState::new();
            st.heap_reg = 9;
            let top = ar.fresh();
            reg_set(&mut st, 9, top);
            st.heap0 = top;
            st.room = 16;
            let k8 = ar.imm(8);
            let k16 = ar.imm(16);
            let one = ar.imm(crate::abi::TAG_PRIMARY_LIST);
            let a1 = ar.add(top, k8, false);
            let end = ar.add(top, k16, false);
            let ptr = ar.add(top, one, false);
            let nilw = ar.imm(crate::abi::TERM_NIL);
            st.mem = alloc::vec![(top, 8, h), (a1, 8, nilw)];
            reg_set(&mut st, 9, end);
            reg_set(&mut st, 1, ptr);
            // Epoch 0 -> 1: collecting boundary moves `ptr` to `k`.
            assert!(gc_boundary(&mut ar, &mut st, &[Loc::Reg(1)], &[], true).is_some());
            new_epoch(&mut st);
            let k = reg_get(&mut ar, &mut st, 1);
            // Epoch 1 -> 2: non-collecting barrier (`B_ADD`), pushed to `gc_epochs` with no moved entry.
            let p1 = closed_epoch(&st);
            st.past.push(p1);
            new_epoch(&mut st);
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.epoch = st.epoch;
            ps.gc_epochs = alloc::vec![1, 2];
            ps.moved = st.moved.clone();
            ps.past = st.past.clone();
            ps.alive.push((0, alloc::vec![h]));
            ps.alive.push((1, alloc::vec![h]));
            ps.bars.push(Bar {
                step: 0,
                op: B_ADD,
                imm: Vec::new(),
                args: Vec::new(),
                results: Vec::new(),
                epoch: 1,
            });
            assert!(step_carries_moved(&ps, 2));
            assert!(moved_is(&mut ar, &ps, cons, 2, k, &mut w));
            // Same epoch opened by a collecting barrier (`B_CALL_BIF`): must NOT bridge.
            ps.bars[0].op = B_CALL_BIF;
            assert!(!step_carries_moved(&ps, 2));
            assert!(!moved_is(&mut ar, &ps, cons, 2, k, &mut w));
        }

        /// A path's src state in epoch 0, before any step.
        fn start_p(env: Vec<u32>, readable: Vec<bool>) -> P {
            P {
                env,
                readable,
                lits: Lits::new(),
                lit_at: Vec::new(),
                lits_ep: Vec::new(),
                bars: Vec::new(),
                next_bar: 0,
                next_pair: 0,
                next_dec: 0,
                step: 0,
                epoch: 0,
                bifs: Vec::new(),
                mem: Vec::new(),
                heap: NONE,
                heap0: NONE,
                room: 0,
                bar_res: Vec::new(),
                decided: Vec::new(),
                term_res: Vec::new(),
                gc_epochs: Vec::new(),
                stack_lo: 0,
                stack_hi: 0,
                alive: Vec::new(),
                moved: Vec::new(),
                past: Vec::new(),
                seed: Vec::new(),
                lit_tuples: Vec::new(),
                src_projs: Vec::new(),
                src_proj_words: Vec::new(),
            }
        }

        #[test]
        fn b1_b2_b5_strict_proj_and_known_carry() {
            // B1: throwing arithmetic closes open projections; field reads do not.
            assert!(row_closes_proj(&SsaInstr::Add {
                dst: ValId(1),
                lhs: ValId(0),
                rhs: ValId(0),
                overflow: None,
            }));
            assert!(row_closes_proj(&SsaInstr::UnboxI64 {
                dst: ValId(1),
                src: ValId(0),
                fail: BlockId(0),
            }));
            assert!(!row_closes_proj(&SsaInstr::TupleGet {
                dst: ValId(1),
                tuple: ValId(0),
                idx: 0,
            }));
            assert!(!row_closes_proj(&SsaInstr::ConsHead { dst: ValId(1), list: ValId(0) }));

            // B1: TupleGet before a throwing op stays at `NONE`; after it is dropped (no deferred backfill).
            let f = func(
                alloc::vec![SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0)],
                    instrs: alloc::vec![
                        SsaInstr::TupleGet { dst: ValId(1), tuple: ValId(0), idx: 0 },
                        SsaInstr::Add { dst: ValId(2), lhs: ValId(0), rhs: ValId(0), overflow: None },
                        SsaInstr::TupleGet { dst: ValId(3), tuple: ValId(0), idx: 1 },
                    ],
                    term: SsaTerm::Return(alloc::vec![ValId(0)]),
                }],
                alloc::vec![ValType::Term; 4],
            );
            let pc = crate::certfmt::PathCert {
                g_blocks: alloc::vec![0],
                g_arms: Vec::new(),
                f_blocks: alloc::vec![0],
                f_arms: alloc::vec![0],
                end: crate::certfmt::PathEnd::Exit,
            };
            let ps = src_projs(&f, &pc, &px(Vec::new()));
            assert_eq!(ps.len(), 1);
            assert_eq!(ps[0].at, NONE);
            assert_eq!(ps[0].dst, 1);
            assert_eq!(ps[0].size, 2);

            // Bug #5: skipped projection kills its dst so a later projection does not read stale st.terms.
            let mut ar_k = Arena::new();
            let stale_v1 = ar_k.val(1);
            let mut st_k = MState::new();
            st_k.terms.push(stale_v1);
            let mut p_k = start_p(Vec::new(), Vec::new());
            p_k.src_projs = alloc::vec![
                SrcProj { at: NONE, obj: 99, tag: crate::abi::TAG_PRIMARY_BOXED, size: 2, dst: 1, off: 6 },
                SrcProj { at: NONE, obj: 1, tag: crate::abi::TAG_PRIMARY_BOXED, size: 2, dst: 2, off: 6 },
            ];
            apply_src_projs(&mut ar_k, &mut st_k, &mut p_k, NONE);
            assert!(p_k.src_proj_words.is_empty());
            assert!(st_k.tags.is_empty());

            // B2: carry_known_moved transfers term, tag, and size to fresh post-GC names.
            let mut ar = Arena::new();
            let old_w = ar.fresh();
            let new_w = ar.fresh();
            let mut st = MState::new();
            st.epoch = 1;
            st.moved.push((2, old_w, new_w));
            let known = alloc::vec![(old_w, crate::abi::TAG_PRIMARY_BOXED, 3)];
            carry_known_moved(&mut st, &known);
            assert!(contains(&st.terms, new_w));
            assert_eq!(fact_of(&st.tags, new_w), crate::abi::TAG_PRIMARY_BOXED);
            assert_eq!(size_of_obj(&st.sizes, new_w), 3);

            // B5: alloc_word refuses depth 65 (past the raised cap 64).
            let mut p = start_p(Vec::new(), Vec::new());
            p.heap = ar.fresh();
            p.heap0 = ar.fresh();
            p.room = 16;
            let mut work = 0u64;
            assert_eq!(alloc_word(&mut ar, &p, old_w, 65, &mut work), NONE);
        }

        /// `end_loc` asks both rules: a value already held as another node is `CC_END`
        /// (CUT-ONE-WORD), a constant whose row the path did not run and the start contract does not
        /// name is `CC_UNDEF` though its register holds the constant's word (CUT-NAMED-DEFINED).
        #[test]
        fn end_loc_asks_one_word_and_named_defined() {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::ConstAtom { dst: ValId(1), atom_id: 3 }],
                term: SsaTerm::Return(alloc::vec![ValId(0)]),
            };
            let f = func(alloc::vec![b0], alloc::vec![ValType::Term, ValType::Term]);
            let mut ar = Arena::new();
            let mut work = 0u64;
            let x = ar.val(0);
            // `x` is alive at the path's start, as `start_alive` has every named value.
            let mut ps = start_p(alloc::vec![NONE, NONE], alloc::vec![true, false]);
            ps.alive.push((0, alloc::vec![x]));
            let c = const_node(&mut ar, &f, 1);
            assert!(c != NONE);
            let mut st = MState::new();
            reg_set(&mut st, 3, x);
            reg_set(&mut st, 4, x);
            let at = |r: u32, u: u32| (MachLoc::Reg(r), LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(u) });
            let mut held: Vec<(u32, u32)> = Vec::new();
            assert_eq!(end_loc(&mut ar, &f, &ps, &st, &at(3, 0), &mut held, &mut work), VALID);
            assert_eq!(end_loc(&mut ar, &f, &ps, &st, &at(4, 0), &mut held, &mut work), VALID);
            assert_eq!(held, alloc::vec![(0, x)]);
            assert_eq!(end_loc(&mut ar, &f, &ps, &st, &at(6, 0), &mut held, &mut work), CC_END, "no word is known in it");
            let mut other = alloc::vec![(0u32, c)];
            assert_eq!(end_loc(&mut ar, &f, &ps, &st, &at(3, 0), &mut other, &mut work), CC_END);
            // The register holds the word the end contract would want of `u1`, had its row run.
            let mut ran = start_p(alloc::vec![NONE, c], alloc::vec![true, false]);
            ran.alive.push((0, alloc::vec![x]));
            let w = want_word(&mut ar, &f, &ran, &at(5, 1).1, 0, &mut work);
            reg_set(&mut st, 5, w);
            let mut held: Vec<(u32, u32)> = Vec::new();
            assert_eq!(end_loc(&mut ar, &f, &ran, &st, &at(5, 1), &mut held, &mut work), VALID);
            let mut held: Vec<(u32, u32)> = Vec::new();
            assert_eq!(end_loc(&mut ar, &f, &ps, &st, &at(5, 1), &mut held, &mut work), CC_UNDEF);
        }

        /// CUT-ONE-WORD: two locations of one end contract that name the same value hold one node;
        /// another node is refused, whatever lies between them. Other values and entry words are not
        /// compared.
        #[test]
        fn one_value_has_one_word_at_a_cut() {
            let val = |u: u32| LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(u) };
            let mut held: Vec<(u32, u32)> = Vec::new();
            assert_eq!(one_word(&mut held, &val(4), 10), VALID);
            assert_eq!(one_word(&mut held, &val(5), 11), VALID);
            assert_eq!(one_word(&mut held, &val(4), 10), VALID);
            assert_eq!(held, alloc::vec![(4, 10), (5, 11)]);
            assert_eq!(one_word(&mut held, &val(4), 11), CC_END);
            assert_eq!(one_word(&mut held, &val(5), 10), CC_END);
            assert_eq!(one_word(&mut held, &LocMeaning::EntryWord { reg: 4 }, 13), VALID);
            assert_eq!(held.len(), 2);
        }

        /// CUT-NAMED-DEFINED: an end contract names a value bound on the path or read from the start
        /// contract, or an entry word; a value the path knows neither way and a constant's row are
        /// refused.
        #[test]
        fn end_contract_names_defined_values() {
            let val = |u: u32| LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(u) };
            let cst = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Const(0) };
            let ps = start_p(alloc::vec![7, NONE, NONE], alloc::vec![false, true, false]);
            assert!(end_named(&ps, &val(0)));
            assert!(end_named(&ps, &val(1)));
            assert!(!end_named(&ps, &val(2)));
            assert!(!end_named(&ps, &val(3)));
            assert!(!end_named(&ps, &cst));
            assert!(end_named(&ps, &LocMeaning::EntryWord { reg: 3 }));
        }

        /// CUT-PAIR-STALE (lead 12-18 07:24, from Fable's read of #1792): a loop whose cut at
        /// block 1 lies after the call `y = abs(x)` in block 2 and names `y` in `rbx`. Around the
        /// loop the call runs again; its paired result is `Val(y)`, the same node as the start
        /// contract's `rbx = Val(y)` (last round's `y`). A target that never stores the new result
        /// into `rbx` must be refused: `rbx` still holds last round's word.
        ///
        /// `b0(x0): jump b2(x0)`; `b2(x): y = erlang:abs(x); jump b1`; `b1: jump b2(y)`.
        #[test]
        fn cut_pair_stale_result_is_refused() {
            let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0)], instrs: Vec::new(), term: SsaTerm::Jump { target: BlockId(2), args: alloc::vec![ValId(0)] } };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Jump { target: BlockId(2), args: alloc::vec![ValId(1)] } };
            let b2 = SsaBlock {
                id: BlockId(2),
                params: alloc::vec![ValId(2)],
                instrs: alloc::vec![SsaInstr::CallBif { dst: ValId(1), mod_atom: 0, fun_atom: 1, args: alloc::vec![ValId(2)], exc: None }],
                term: SsaTerm::Jump { target: BlockId(1), args: Vec::new() },
            };
            let f = func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Term, ValType::Term]);
            let term = |u: u32| LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(u) };
            // `abs(arg_reg)` -> r0, then (when `store`) `rbx := r0`, then the edge to cut 1.
            // `roots`: the barrier's GC roots (`rbx` when the loop keeps last round's `y` live
            // across the call, as a frame-live callee-saved register is).
            let seg = |ar: &mut Arena, arg_reg: u32, store: bool, roots: Vec<Loc>| {
                let a = ar.intern(in_reg(arg_reg));
                let r0 = ar.intern(in_reg(0));
                let placeholder = ar.imm(0);
                let bar = st(
                    StepKind::Barrier { op: B_CALL_BIF, imm: alloc::vec![0, 1], args: alloc::vec![a], roots },
                    alloc::vec![Write { loc: Loc::Reg(0), val: placeholder }, Write { loc: Loc::Flags, val: NONE }],
                    1,
                );
                let ws = if store { alloc::vec![Write { loc: Loc::Reg(3), val: r0 }] } else { Vec::new() };
                Segment {
                    steps: alloc::vec![bar, st(StepKind::Float, ws, 2), st(StepKind::End, Vec::new(), NONE)],
                    ends: alloc::vec![(2, SegEnd::Edge { block: 1, args: Vec::new() })],
                }
            };
            let run = |store_in_loop: bool, roots: Vec<Loc>| {
                let mut ar = Arena::new();
                let entry = seg(&mut ar, 0, true, Vec::new());
                let body = seg(&mut ar, 3, store_in_loop, roots);
                // The call is src step 1 on both paths (block 0 / 1's jump is step 0).
                let mut p0 = px(Vec::new());
                p0.pairs = alloc::vec![(0, 1)];
                let mut p1 = px(Vec::new());
                p1.pairs = alloc::vec![(0, 1)];
                let into = PathCert { g_blocks: alloc::vec![0], g_arms: Vec::new(), f_blocks: alloc::vec![0, 2], f_arms: alloc::vec![0, 0], end: PathEnd::Block(1) };
                let round = PathCert { g_blocks: alloc::vec![1], g_arms: Vec::new(), f_blocks: alloc::vec![1, 2], f_arms: alloc::vec![0, 0], end: PathEnd::Block(1) };
                let inv = || CutInv { eqs: Vec::new(), facts: Vec::new() };
                let cert = Cert {
                    cut: CutCert { cuts: alloc::vec![(0, 0), (1, 1)], paths: alloc::vec![into, round], inv: alloc::vec![inv(), inv()], pure: Vec::new() },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term(0))]), contract(alloc::vec![(MachLoc::Reg(3), term(1))])],
                    paths: alloc::vec![p0, p1],
                    cut_rank: alloc::vec![0, 0],
                };
                check_mach(&mut ar, &f, &any_facts(&f), &[entry, body], &cert, &bif_abi())
            };
            // The target stores each round's result into `rbx`: the honest loop.
            // Minimal fix (fail closed): a pairing whose `dst` the start contract names is
            // refused, the honest loop too (CC_SYNC).
            assert_eq!(run(true, Vec::new()), CC_SYNC);
            assert_eq!(run(true, alloc::vec![Loc::Reg(3)]), CC_SYNC);
            // The target keeps last round's `y` in `rbx` (a root across the call, so the stale
            // word survives as `Val(y)`, or not a root): refused.
            assert_eq!(run(false, Vec::new()), CC_SYNC);
            assert_eq!(run(false, alloc::vec![Loc::Reg(3)]), CC_SYNC);
        }

        #[test]
        fn call_bif_without_handler_pairs_with_its_barrier() {
            let f = bif_fn(0, 1, false);
            let mut ar = Arena::new();
            let seg = bif_seg(&mut ar, 0, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &bif_cert(), &bif_abi()), VALID);
            let mut ar2 = Arena::new();
            let other = bif_seg(&mut ar2, 0, 3, 0);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[other], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar3 = Arena::new();
            let wrong_arg = bif_seg(&mut ar3, 0, 1, 1);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[wrong_arg], &bif_cert(), &bif_abi()), CC_SYNC);
            // With an exception edge the row pairs only with a call the target checks itself
            // (U1-EXC-KEY), and needs that check decided (U1).
            let mut g = bif_fn(0, 1, false);
            if let SsaInstr::CallBif { exc, .. } = &mut g.blocks[0].instrs[0] {
                *exc = Some(BlockId(0));
            }
            let mut ar4 = Arena::new();
            let seg4 = bif_seg(&mut ar4, 0, 1, 0);
            assert_eq!(check_mach(&mut ar4, &g, &any_facts(&g), &[seg4], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar4 = Arena::new();
            let mut seg4 = bif_seg(&mut ar4, 0, 1, 0);
            for stp in &mut seg4.steps {
                if let StepKind::Barrier { imm, .. } = &mut stp.kind {
                    imm.push(1);
                }
            }
            assert_eq!(check_mach(&mut ar4, &g, &any_facts(&g), &[seg4], &bif_cert(), &bif_abi()), CC_DECIDE);
            // A call into a module (`lists:reverse/1`), even against a matching BIF barrier.
            let h = bif_fn(2, 3, false);
            let mut ar5 = Arena::new();
            let seg5 = bif_seg(&mut ar5, 2, 3, 0);
            assert_eq!(check_mach(&mut ar5, &h, &any_facts(&h), &[seg5], &bif_cert(), &bif_abi()), CC_UNDEF);
        }

        #[test]
        fn call_bif_without_handler_pairs_with_call_apply_barrier() {
            let apply_seg = |ar: &mut Arena, m: u32, n: u32, arg: u32| -> Segment {
                let mut seg = bif_seg(ar, m as u64, n as u64, arg);
                let mv = ar.imm(crate::abi::encode_atom(m));
                let fv = ar.imm(crate::abi::encode_atom(n));
                for stp in &mut seg.steps {
                    if let StepKind::Barrier { op, imm, args, .. } = &mut stp.kind {
                        *op = B_CALL_APPLY;
                        imm.clear();
                        let old = args.clone();
                        args.clear();
                        args.push(mv);
                        args.push(fv);
                        args.extend(old);
                    }
                }
                seg
            };
            // Matching export (`lists:reverse/1`) and matching BIF-first (`erlang:abs/1`).
            for (m, n) in [(2, 3), (0, 1)] {
                let f = bif_fn(m, n, false);
                let mut ar = Arena::new();
                let seg = apply_seg(&mut ar, m, n, 0);
                assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &bif_cert(), &bif_abi()), VALID);
            }
            // Wrong module atom, wrong fun atom, wrong argument: refused with CC_SYNC.
            let f = bif_fn(2, 3, false);
            let mut ar = Arena::new();
            let seg_m = apply_seg(&mut ar, 0, 3, 0);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg_m], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar2 = Arena::new();
            let seg_f = apply_seg(&mut ar2, 2, 1, 0);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg_f], &bif_cert(), &bif_abi()), CC_SYNC);
            let mut ar3 = Arena::new();
            let seg_a = apply_seg(&mut ar3, 2, 3, 1);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[seg_a], &bif_cert(), &bif_abi()), CC_SYNC);
            // With an exception edge, `CallBif` does not pair with `B_CALL_APPLY`.
            let mut g = bif_fn(2, 3, false);
            if let SsaInstr::CallBif { exc, .. } = &mut g.blocks[0].instrs[0] {
                *exc = Some(BlockId(0));
            }
            let mut ar4 = Arena::new();
            let seg_e = apply_seg(&mut ar4, 2, 3, 0);
            assert_eq!(check_mach(&mut ar4, &g, &any_facts(&g), &[seg_e], &bif_cert(), &bif_abi()), CC_UNDEF);
        }

        /// `f(x) -> x + x` (`x - x`) by the runtime's slow path alone: the row pairs with a `B_ADD` / `B_SUB`
        /// barrier of its own operator and operands. Unpaired, the row needs the decision that it
        /// does not fail.
        #[test]
        fn term_arithmetic_pairs_with_its_barrier() {
            let row = |sub: bool| {
                let (dst, lhs, rhs, overflow) = (ValId(1), ValId(0), ValId(0), None);
                if sub { SsaInstr::Sub { dst, lhs, rhs, overflow } } else { SsaInstr::Add { dst, lhs, rhs, overflow } }
            };
            let fun = |sub: bool| {
                let mut f = bif_fn(0, 1, false);
                f.blocks[0].instrs[0] = row(sub);
                f
            };
            let go = |f: &SsaFunction, op: u32, regs: [u32; 2], cert: &Cert| {
                let mut ar = Arena::new();
                let mut seg = bif_seg(&mut ar, 0, 1, 0);
                let (a, b) = (ar.intern(in_reg(regs[0])), ar.intern(in_reg(regs[1])));
                let sp = ar.intern(Node::SpEntry);
                seg.steps[0].kind = StepKind::Barrier { op, imm: Vec::new(), args: alloc::vec![a, b, sp], roots: Vec::new() };
                check_mach(&mut ar, f, &any_facts(f), &[seg], cert, &bif_abi())
            };
            assert_eq!(go(&fun(false), B_ADD, [0, 0], &bif_cert()), VALID);
            assert_eq!(go(&fun(true), B_SUB, [0, 0], &bif_cert()), VALID);
            // The other operator; another operand.
            assert_eq!(go(&fun(false), B_SUB, [0, 0], &bif_cert()), CC_SYNC);
            assert_eq!(go(&fun(true), B_SUB, [0, 1], &bif_cert()), CC_SYNC);
            // Not paired.
            let mut c = bif_cert();
            c.paths[0].pairs = Vec::new();
            assert_eq!(go(&fun(false), B_ADD, [0, 0], &c), CC_DECIDE);
            // `div` has no rule.
            let mut m = fun(false);
            m.blocks[0].instrs[0] = SsaInstr::IntDiv { dst: ValId(1), lhs: ValId(0), rhs: ValId(0), fail: BlockId(0) };
            assert_eq!(go(&m, B_ADD, [0, 0], &bif_cert()), CC_UNDEF);
        }

        /// U1: `y = CallBif erlang:abs(x) [handler b1]; return y`, b1 a `GetException` landing
        /// (its own cut). The target: the `B_CALL_BIF` barrier (result r0), then its exception
        /// check `cmp r0, THE_NON_VALUE; je L1` (`exc_check`), `ret r0` / an edge into L1. Each
        /// path decides the call's raising by the check's literal itself (`W_LIT_SAME`).
        #[test]
        fn call_bif_with_handler_decides_by_its_exception_check() {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::CallBif { dst: ValId(1), mod_atom: 0, fun_atom: 1, args: alloc::vec![ValId(0)], exc: Some(BlockId(1)) }],
                term: SsaTerm::Return(alloc::vec![ValId(1)]),
            };
            let b1 = SsaBlock {
                id: BlockId(1),
                params: Vec::new(),
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(2), ValId(3), ValId(4)], op: crate::ssa::PrimOp::GetException, args: Vec::new(), fail: None }],
                term: SsaTerm::Return(alloc::vec![ValId(3)]),
            };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::Term; 5]);
            let seg0 = |ar: &mut Arena, k: u64| {
                let a = ar.intern(in_reg(0));
                let r0 = ar.intern(in_reg(0));
                let placeholder = ar.imm(0);
                let nv = ar.imm(k);
                let cmp = ar.intern(Node::Sub(r0, nv));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Barrier { op: B_CALL_BIF, imm: alloc::vec![0, 1, 1], args: alloc::vec![a], roots: Vec::new() }, alloc::vec![Write { loc: Loc::Reg(0), val: placeholder }, Write { loc: Loc::Flags, val: NONE }], 1),
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 2),
                        st(StepKind::Branch { cond: eq, then_step: 3, else_step: 4 }, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(3, SegEnd::Edge { block: 1, args: Vec::new() }), (4, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let seg1 = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r0] })] }
            };
            let cert = |rule: u16| {
                let d = Decision::FromTgtWord { step: 2, rule, first: 0, count: 0 };
                let raised = PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![0], f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Block(1) };
                let normal = PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![1], f_blocks: alloc::vec![0], f_arms: alloc::vec![1], end: PathEnd::Exit };
                let mut p = px(alloc::vec![d]);
                p.pairs = alloc::vec![(0, 0)];
                let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
                Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0), (1, 1)],
                        paths: alloc::vec![raised, normal],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }, CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)]), contract(Vec::new())],
                    paths: alloc::vec![p.clone(), p],
                    cut_rank: alloc::vec![1, 0],
                }
            };
            let nv = crate::abi::TERM_THE_NON_VALUE;
            let mut ar = Arena::new();
            let (s0, s1) = (seg0(&mut ar, nv), seg1(&mut ar));
            assert_eq!(check_mach_listed(&mut ar, &f, &any_facts(&f), &[s0, s1], &cert(crate::certcheck_word::W_LIT_SAME), &bif_abi()), VALID);
            // The raised row names no result, so the barrier's word is fresh there and no term; the
            // other path's is the row's own `Val(1)`.
            let c = cert(crate::certcheck_word::W_LIT_SAME);
            let mut ar0 = Arena::new();
            let named = |ar: &mut Arena, i: usize| paired_results(ar, &f, &c.cut.paths[i], &c.paths[i], &[]);
            assert_eq!(named(&mut ar0, 0), Some(alloc::vec![(0, Vec::new())]));
            let v1 = ar0.val(1);
            assert_eq!(named(&mut ar0, 1), Some(alloc::vec![(0, alloc::vec![v1])]));
            let r = ar0.fresh();
            assert_eq!(barrier_terms(&ar0, &[(0, Vec::new())], 0, &[r], &[]), Vec::<u32>::new());
            assert_eq!(barrier_terms(&ar0, &[], 0, &[r], &[]), alloc::vec![r]);
            assert_eq!(barrier_terms(&ar0, &[(0, alloc::vec![v1])], 0, &[v1], &[v1]), alloc::vec![v1]);
            // U1-EXC-KEY: a target whose check was folded (the key `[m, f]`) pairs with no row that has
            // a handler, and one with its own check with no row that has none.
            let mut ar1 = Arena::new();
            let (mut s0, s1) = (seg0(&mut ar1, nv), seg1(&mut ar1));
            if let StepKind::Barrier { imm, .. } = &mut s0.steps[0].kind {
                *imm = alloc::vec![0, 1];
            }
            assert_eq!(check_mach_listed(&mut ar1, &f, &any_facts(&f), &[s0, s1], &cert(crate::certcheck_word::W_LIT_SAME), &bif_abi()), CC_SYNC);
            let row = |exc| SsaInstr::CallBif { dst: ValId(1), mod_atom: 0, fun_atom: 1, args: Vec::new(), exc };
            assert_eq!(barrier_key(&row(Some(BlockId(1)))), Some((B_CALL_BIF, alloc::vec![0, 1, 1], Vec::new())));
            assert_eq!(barrier_key(&row(None)), Some((B_CALL_BIF, alloc::vec![0, 1], Vec::new())));
            // Another rule does not decide a word condition.
            let mut ar2 = Arena::new();
            let (s0, s1) = (seg0(&mut ar2, nv), seg1(&mut ar2));
            assert_eq!(check_mach_listed(&mut ar2, &f, &any_facts(&f), &[s0, s1], &cert(W_EXACT_EQ_IMM), &bif_abi()), CC_DECIDE);
            // A check against another word is not the call's exception check.
            let mut ar3 = Arena::new();
            let (s0, s1) = (seg0(&mut ar3, 0), seg1(&mut ar3));
            assert_eq!(check_mach_listed(&mut ar3, &f, &any_facts(&f), &[s0, s1], &cert(crate::certcheck_word::W_LIT_SAME), &bif_abi()), CC_DECIDE);
            // A `Derive` decision is refused at the exception check, even a `⊥` derivation
            // (the kind alone refuses, before any replay).
            let mut ar4 = Arena::new();
            let (s0, s1) = (seg0(&mut ar4, nv), seg1(&mut ar4));
            let mut cd = cert(crate::certcheck_word::W_LIT_SAME);
            let mut q = 0;
            while q < cd.paths.len() {
                cd.paths[q].decisions = alloc::vec![Decision::Derive { step: 2, first: 0, count: 0 }];
                q += 1;
            }
            assert_eq!(check_mach_listed(&mut ar4, &f, &any_facts(&f), &[s0, s1], &cd, &bif_abi()), CC_DECIDE);
        }

        #[test]
        fn call_direct_with_handler_decides_by_its_exception_check() {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::CallDirect { dsts: alloc::vec![ValId(1)], callee: crate::ssa::FuncId(7), args: alloc::vec![ValId(0)], exc: Some(BlockId(1)) }],
                term: SsaTerm::Return(alloc::vec![ValId(1)]),
            };
            let b1 = SsaBlock {
                id: BlockId(1),
                params: Vec::new(),
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(2), ValId(3), ValId(4)], op: crate::ssa::PrimOp::GetException, args: Vec::new(), fail: None }],
                term: SsaTerm::Return(alloc::vec![ValId(3)]),
            };
            let f = func(alloc::vec![b0, b1], alloc::vec![ValType::Term; 5]);
            let seg0 = |ar: &mut Arena, k: u64, own: bool| {
                let a = ar.intern(in_reg(0));
                let r0 = ar.intern(in_reg(0));
                let placeholder = ar.imm(0);
                let nv = ar.imm(k);
                let cmp = ar.intern(Node::Sub(r0, nv));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                let imm = if own { alloc::vec![7, 1] } else { alloc::vec![7] };
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Barrier { op: B_CALL_DIRECT, imm, args: alloc::vec![a], roots: Vec::new() }, alloc::vec![Write { loc: Loc::Reg(0), val: placeholder }, Write { loc: Loc::Flags, val: NONE }], 1),
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 2),
                        st(StepKind::Branch { cond: eq, then_step: 3, else_step: 4 }, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(3, SegEnd::Edge { block: 1, args: Vec::new() }), (4, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let seg1 = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r0] })] }
            };
            let cert = |rule: u16| {
                let d = Decision::FromTgtWord { step: 2, rule, first: 0, count: 0 };
                let raised = PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![0], f_blocks: alloc::vec![0], f_arms: alloc::vec![0], end: PathEnd::Block(1) };
                let normal = PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![1], f_blocks: alloc::vec![0], f_arms: alloc::vec![1], end: PathEnd::Exit };
                let mut p = px(alloc::vec![d]);
                p.pairs = alloc::vec![(0, 0)];
                let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
                Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0), (1, 1)],
                        paths: alloc::vec![raised, normal],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }, CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)]), contract(Vec::new())],
                    paths: alloc::vec![p.clone(), p],
                    cut_rank: alloc::vec![1, 0],
                }
            };
            let nv = crate::abi::TERM_THE_NON_VALUE;
            let mut ar = Arena::new();
            let (s0, s1) = (seg0(&mut ar, nv, true), seg1(&mut ar));
            assert_eq!(check_mach_listed(&mut ar, &f, &any_facts(&f), &[s0, s1], &cert(crate::certcheck_word::W_LIT_SAME), &bif_abi()), VALID);
            // Missing `own` flag in B_CALL_DIRECT imm is rejected (U1-EXC-KEY).
            let mut ar_no_own = Arena::new();
            let (s0, s1) = (seg0(&mut ar_no_own, nv, false), seg1(&mut ar_no_own));
            assert_ne!(check_mach_listed(&mut ar_no_own, &f, &any_facts(&f), &[s0, s1], &cert(crate::certcheck_word::W_LIT_SAME), &bif_abi()), VALID);
            // A non-W_LIT_SAME rule or wrong constant is still rejected.
            let mut ar2 = Arena::new();
            let (s0, s1) = (seg0(&mut ar2, nv, true), seg1(&mut ar2));
            assert_eq!(check_mach_listed(&mut ar2, &f, &any_facts(&f), &[s0, s1], &cert(W_EXACT_EQ_IMM), &bif_abi()), CC_DECIDE);
            let mut ar3 = Arena::new();
            let (s0, s1) = (seg0(&mut ar3, 0, true), seg1(&mut ar3));
            assert_eq!(check_mach_listed(&mut ar3, &f, &any_facts(&f), &[s0, s1], &cert(crate::certcheck_word::W_LIT_SAME), &bif_abi()), CC_DECIDE);
        }

        /// `b0: r = CallBif m:n(x) [exc -> b1]; return r`, `b1` a landing and a cut. The target's
        /// landing segment is the `B_PRIM` barrier, its results in `ctx.x_regs`, then `ret x_regs[k]`.
        /// That the source holds an exception there is no check's: `GetException` has no step
        /// without one, and `handler_at`'s shape lets nothing but runtime checks and one jump come
        /// between the raise and the landing (Lean `CaughtPos`).
        #[test]
        fn a_landing_reads_the_ctx_x_registers() {
            use crate::ssa::PrimOp;
            let prim = |op: PrimOp, ds: &[u32]| SsaInstr::Prim { dsts: ds.iter().map(|d| ValId(*d)).collect(), op, args: Vec::new(), fail: None };
            // `b1` alone is walked: from the landing cut to the return.
            let go = |instrs: Vec<SsaInstr>, ret: u32, (op, nres, k): (PrimOp, i32, i32), pairs: Vec<(u32, u32)>| {
                let b0 = SsaBlock { id: BlockId(0), params: alloc::vec![ValId(0)], instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
                let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs, term: SsaTerm::Return(alloc::vec![ValId(ret)]) };
                let f = func(alloc::vec![b0, b1], alloc::vec![ValType::Term; 5]);
                let mut ar = Arena::new();
                let c = ar.intern(Node::Ctx);
                let zero = ar.imm(0);
                let mut x = |i: i32| {
                    let o = ar.imm((crate::abi::CTX_OFF_X_REGS + 8 * i) as u64);
                    ar.add(c, o, false)
                };
                let mut ws: Vec<Write> = (0..nres).map(|i| Write { loc: Loc::Mem { addr: x(i), width: 8 }, val: zero }).collect();
                ws.push(Write { loc: Loc::Flags, val: NONE });
                let from = x(k);
                let v = ar.intern(in_mem(from, 8));
                let r0 = ar.intern(in_reg(0));
                let s0 = Segment { steps: alloc::vec![st(StepKind::End, Vec::new(), NONE)], ends: alloc::vec![(0, SegEnd::Return { vals: alloc::vec![r0] })] };
                let s1 = Segment {
                    steps: alloc::vec![
                        st(StepKind::Barrier { op: B_PRIM, imm: crate::encode::prim_key(&op).1, args: Vec::new(), roots: Vec::new() }, ws, 1),
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(0), val: v }], 2),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] })],
                };
                let path = |b: u32| PathCert { g_blocks: alloc::vec![b], g_arms: Vec::new(), f_blocks: alloc::vec![b], f_arms: alloc::vec![0], end: PathEnd::Exit };
                let mut p1 = px(Vec::new());
                p1.pairs = pairs;
                let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
                let none = || CutInv { eqs: Vec::new(), facts: Vec::new() };
                let cert = Cert {
                    cut: CutCert { cuts: alloc::vec![(0, 0), (1, 1)], paths: alloc::vec![path(0), path(1)], inv: alloc::vec![none(), none()], pure: Vec::new() },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term)]), contract(Vec::new())],
                    paths: alloc::vec![px(Vec::new()), p1],
                    cut_rank: alloc::vec![1, 0],
                };
                check_mach_listed(&mut ar, &f, &any_facts(&f), &[s0, s1], &cert, &bif_abi())
            };
            let get = || prim(PrimOp::GetException, &[2, 3, 4]);
            let reads = |k| (PrimOp::GetException, 3, k);
            // Each result is the x register of its place, and no other.
            for k in 0..3 {
                for ret in 2..5 {
                    let got = go(alloc::vec![get()], ret, reads(k), alloc::vec![(0, 0)]);
                    assert_eq!(got == VALID, ret as i32 == k + 2, "x{k} as v{ret}: {got}");
                }
            }
            assert_ne!(go(alloc::vec![get()], 2, reads(3), alloc::vec![(0, 0)]), VALID, "an x register it does not write");
            // `CatchValue` is not admitted (STACKTRACE-NIL).
            assert_ne!(go(alloc::vec![prim(PrimOp::CatchValue, &[2])], 2, (PrimOp::CatchValue, 1, 0), alloc::vec![(0, 0)]), VALID);
            assert_eq!(go(alloc::vec![SsaInstr::RedsCheck { cost: 1 }, get()], 2, reads(0), alloc::vec![(0, 1)]), VALID, "behind a runtime check");
            // Another primitive's barrier; fewer results than the row has; no pair.
            assert_eq!(go(alloc::vec![get()], 2, (PrimOp::CatchValue, 1, 0), alloc::vec![(0, 0)]), CC_SYNC);
            assert_ne!(go(alloc::vec![get()], 2, (PrimOp::GetException, 1, 0), alloc::vec![(0, 0)]), VALID);
            assert_ne!(go(alloc::vec![get()], 2, reads(0), Vec::new()), VALID);
            assert_ne!(go(alloc::vec![prim(PrimOp::GetException, &[2, 3])], 2, reads(0), alloc::vec![(0, 0)]), VALID, "two results");
        }

        /// U1 with the exception edge into a plain failure block (no handler, no
        /// `GetException`): `y = CallBif m:n(x) [exc -> b1]; return y`, `b1: return x`, one cut.
        /// The target copies `x` to r3 before the call (the barrier writes only r0 and the
        /// flags) and returns r3 on the raised branch, r0 otherwise. On the raised path the call
        /// defines nothing, so a failure block that returns `y` is refused.
        #[test]
        fn call_bif_exception_edge_into_a_failure_block() {
            let f_of = |ret: u32| {
                let b0 = SsaBlock {
                    id: BlockId(0),
                    params: alloc::vec![ValId(0)],
                    instrs: alloc::vec![SsaInstr::CallBif { dst: ValId(1), mod_atom: 0, fun_atom: 1, args: alloc::vec![ValId(0)], exc: Some(BlockId(1)) }],
                    term: SsaTerm::Return(alloc::vec![ValId(1)]),
                };
                let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(ret)]) };
                func(alloc::vec![b0, b1], alloc::vec![ValType::Term; 2])
            };
            let seg = |ar: &mut Arena| {
                let r0 = ar.intern(in_reg(0));
                let r1 = ar.intern(in_reg(1));
                let placeholder = ar.imm(0);
                let nv = ar.imm(crate::abi::TERM_THE_NON_VALUE);
                let cmp = ar.intern(Node::Sub(r0, nv));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Barrier { op: B_CALL_BIF, imm: alloc::vec![0, 1, 1], args: alloc::vec![r1], roots: alloc::vec![Loc::Reg(1)] }, alloc::vec![Write { loc: Loc::Reg(0), val: placeholder }, Write { loc: Loc::Flags, val: NONE }], 1),
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: cmp }], 2),
                        st(StepKind::Branch { cond: eq, then_step: 3, else_step: 4 }, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(3, SegEnd::Return { vals: alloc::vec![r1] }), (4, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let d = Decision::FromTgtWord { step: 2, rule: crate::certcheck_word::W_LIT_SAME, first: 0, count: 0 };
            let raised = PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![0], f_blocks: alloc::vec![0, 1], f_arms: alloc::vec![0, 0], end: PathEnd::Exit };
            let normal = PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![1], f_blocks: alloc::vec![0], f_arms: alloc::vec![1], end: PathEnd::Exit };
            let mut p = px(alloc::vec![d]);
            p.pairs = alloc::vec![(0, 0)];
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let cert = Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![raised, normal],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(1), term)])],
                paths: alloc::vec![p.clone(), p],
                cut_rank: alloc::vec![0],
            };
            // The argument in r1, so the barrier's result (r0) does not overwrite it.
            let mut abi1 = bif_abi();
            abi1.arg_locs = alloc::vec![MachLoc::Reg(1)];
            let f = f_of(0);
            let mut ar = Arena::new();
            let s0 = seg(&mut ar);
            assert_eq!(check_mach_listed(&mut ar, &f, &any_facts(&f), &[s0], &cert, &abi1), VALID);
            // The raised path defines no `y`: a failure block that returns it is refused.
            let g = f_of(1);
            let mut ar2 = Arena::new();
            let s0 = seg(&mut ar2);
            assert_ne!(check_mach_listed(&mut ar2, &g, &any_facts(&g), &[s0], &cert, &abi1), VALID);
        }

        #[test]
        fn apply_is_not_a_bif_barrier() {
            let names = bif_abi().names;
            assert!(bif_first(&names, 0, 1, 1));
            assert!(!bif_first(&names, 0, 4, 2) && !bif_first(&names, 0, 4, 3));
            assert!(!bif_first(&names, 2, 3, 1) && !bif_first(&names, 0, 9, 1));
        }

        /// A tail apply's barrier pairs with the terminator alone: an apply row has another key.
        #[test]
        fn a_tail_apply_barrier_is_no_row() {
            let row = SsaInstr::CallApply { dst: ValId(3), mod_val: ValId(0), fun_val: ValId(1), args: alloc::vec![ValId(2)], exc: None };
            assert_eq!(barrier_key(&row).map(|k| k.0), Some(B_CALL_APPLY));
            assert_ne!(B_CALL_APPLY, B_TAIL_APPLY);
            assert_eq!(B_TAIL_APPLY, crate::mach_verify::segprod::B_TAIL_APPLY);
            let row = SsaInstr::CallFun { dst: ValId(2), fun_val: ValId(0), args: alloc::vec![ValId(1)], exc: None };
            assert_eq!(barrier_key(&row).map(|k| k.0), Some(B_CALL_FUN));
            assert_ne!(B_CALL_FUN, B_TAIL_FUN);
            assert_eq!(B_CALL_FUN, crate::mach_verify::segprod::B_CALL_FUN);
            assert_eq!(B_TAIL_FUN, crate::mach_verify::segprod::B_TAIL_FUN);
        }

        /// `f(p, m) -> p ! m` (`Send`) against one `B_SEND` barrier on `(pid_reg, msg_reg)`, its result
        /// in r0, then a return.
        #[test]
        fn send_pairs_with_its_barrier() {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::Send { dst: ValId(2), pid: ValId(0), msg: ValId(1), move_unique: false }],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            };
            let f = func(alloc::vec![b0], alloc::vec![ValType::Term, ValType::Term, ValType::Term]);
            let two = Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let term = |u| LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(u) };
            let seg = |ar: &mut Arena, op: u32, a: u32, b: u32, ret_reg: u32| {
                let pa = ar.intern(in_reg(a));
                let pb = ar.intern(in_reg(b));
                let r0 = ar.intern(in_reg(ret_reg));
                let placeholder = ar.imm(0);
                Segment {
                    steps: alloc::vec![
                        // The returned register is a safepoint root (the send may collect), unless the
                        // barrier writes it (ROOTS-UNWRITTEN).
                        st(StepKind::Barrier { op, imm: Vec::new(), args: alloc::vec![pa, pb], roots: if ret_reg == 0 { Vec::new() } else { alloc::vec![Loc::Reg(ret_reg)] } }, alloc::vec![Write { loc: Loc::Reg(0), val: placeholder }], 1),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
                }
            };
            let mut cert = bif_cert();
            cert.contracts = alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term(0)), (MachLoc::Reg(1), term(1))])];
            let mut ar = Arena::new();
            let ok = seg(&mut ar, B_SEND, 0, 1, 0);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[ok], &cert, &two), VALID);
            // Pid and message swapped, or another barrier op: no pair.
            let mut ar2 = Arena::new();
            let swapped = seg(&mut ar2, B_SEND, 1, 0, 0);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[swapped], &cert, &two), CC_SYNC);
            let mut ar3 = Arena::new();
            let other = seg(&mut ar3, B_CALL_BIF, 0, 1, 0);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[other], &cert, &two), CC_SYNC);
            // The send's value is the runtime's result: the message's own register is not it.
            let mut ar4 = Arena::new();
            let message = seg(&mut ar4, B_SEND, 0, 1, 1);
            assert_eq!(check_mach(&mut ar4, &f, &any_facts(&f), &[message], &cert, &two), CC_END);
        }

        /// `f(x, y) -> {x, y}` (`MakeTuple`), the target allocating it at the heap top r13.
        fn tuple_fn() -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: alloc::vec![SsaInstr::MakeTuple { dst: ValId(2), elems: alloc::vec![ValId(0), ValId(1)], stack_alloc: false }],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            };
            func(alloc::vec![b0], alloc::vec![ValType::Term, ValType::Term, ValType::Term])
        }

        /// A heap check with room 32, then `[h+8] = r0; [h+16] = r1; [h] = header; r13 = h + bump;
        /// r0 = h + 2; ret r0`, with the
        /// field writes as listed (`(offset, source register)`).
        fn tuple_seg(ar: &mut Arena, fields: &[(u64, u32)], header: u64, bump: u64) -> Segment {
            tuple_seg_at(ar, 13, fields, header, bump, 32)
        }

        /// A GC reserving `room` bytes (roots `r0`, `r1`; `room == 0`: none), then the tuple's
        /// writes at `base`, then the heap top bumped by `bump` and `r0` the tagged pointer.
        fn tuple_seg_at(ar: &mut Arena, base: u32, fields: &[(u64, u32)], header: u64, bump: u64, room: u32) -> Segment {
            tuple_seg_from(ar, base, 0, fields, header, bump, room)
        }

        /// `tuple_seg_at` with the object starting at `base + start`.
        fn tuple_seg_from(ar: &mut Arena, base: u32, start: u64, fields: &[(u64, u32)], header: u64, bump: u64, room: u32) -> Segment {
            let h0 = ar.intern(in_reg(base));
            let ks = ar.imm(start);
            let h = if start == 0 { h0 } else { ar.add(h0, ks, false) };
            let mut steps = Vec::new();
            // The heap check before the allocation (STORE-REGION: the object's words are written
            // in this epoch's fresh room, at or above the heap register).
            steps.push(st(StepKind::Gc { sp: 0, roots: alloc::vec![Loc::Reg(0), Loc::Reg(1)], kept: Vec::new(), room }, Vec::new(), 1));
            for &(off, r) in fields {
                let k = ar.imm(off);
                let a = ar.add(h, k, false);
                let v = ar.intern(in_reg(r));
                let next = steps.len() as u32 + 1;
                steps.push(st(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: a, width: 8 }, val: v }], next));
            }
            let hv = ar.imm(header);
            let next = steps.len() as u32 + 1;
            steps.push(st(StepKind::Float, alloc::vec![Write { loc: Loc::Mem { addr: h, width: 8 }, val: hv }], next));
            let kb = ar.imm(bump);
            let top = ar.add(h0, kb, false);
            let k2 = ar.imm(start + 2);
            let ptr = ar.add(h0, k2, false);
            let next = steps.len() as u32 + 1;
            steps.push(st(StepKind::Float, alloc::vec![Write { loc: Loc::Reg(13), val: top }, Write { loc: Loc::Reg(0), val: ptr }], next));
            let end = steps.len() as u32;
            steps.push(st(StepKind::End, Vec::new(), NONE));
            let r0 = ar.intern(in_reg(0));
            Segment { steps, ends: alloc::vec![(end, SegEnd::Return { vals: alloc::vec![r0] })] }
        }

        #[test]
        fn alloc_word_handles_deep_nested_cons() {
            // 10 nested cons cells exceed the old depth > 8 cap and succeed under depth > 64.
            use crate::abi::TAG_PRIMARY_LIST;
            let mut ar = Arena::new();
            let h = ar.intern(Node::Fresh(1));
            let nil = ar.imm(crate::abi::TERM_NIL);
            let nil_val = ar.intern(Node::Val(0));
            let k0 = ar.imm(0);
            let k_tag = ar.imm(TAG_PRIMARY_LIST);
            let k160 = ar.imm(160);
            let k144 = ar.imm(144);
            let mut cur_val = nil_val;
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.seed.push((nil_val, nil));
            ps.heap0 = ar.add(h, k0, false);
            ps.room = 160;
            for i in 0..10u64 {
                let off = i * 16;
                let elem = ar.imm(((i + 1) << 4) | 0xf);
                let elem_val = ar.intern(Node::Val(i as u32 + 1));
                ps.seed.push((elem_val, elem));
                let tail_word = if i == 0 {
                    nil
                } else {
                    let k_prev = ar.imm((i - 1) * 16);
                    let prev_addr = ar.add(h, k_prev, false);
                    ar.add(prev_addr, k_tag, false)
                };
                let k_off = ar.imm(off);
                let k_off8 = ar.imm(off + 8);
                let a0 = ar.add(h, k_off, false);
                let a8 = ar.add(h, k_off8, false);
                ps.mem.push((a0, 8, elem));
                ps.mem.push((a8, 8, tail_word));
                cur_val = ar.intern(Node::Op(crate::ssa_sym::ssa::OP_MAKE_CONS, elem_val, cur_val));
            }
            ps.heap = ar.add(h, k160, false);
            let mut work = 0u64;
            let got = alloc_word(&mut ar, &ps, cur_val, 0, &mut work);
            let expect_addr = ar.add(h, k144, false);
            let expect = ar.add(expect_addr, k_tag, false);
            assert_eq!(got, expect);
        }

        #[test]
        fn alloc_at_allows_ctx_write_after_object() {
            let mut ar = Arena::new();
            let h = ar.intern(Node::Fresh(1));
            let ctx = ar.intern(Node::Ctx);
            let k0 = ar.imm(0);
            let k104 = ar.imm(104);
            let k8 = ar.imm(8);
            let k16 = ar.imm(16);
            let v0 = ar.imm(0x111);
            let v1 = ar.imm(0x222);
            let a0 = ar.add(h, k0, false);
            let a8 = ar.add(h, k8, false);
            let ctx104 = ar.add(ctx, k104, false);
            let other = ar.intern(Node::Fresh(2));
            let other0 = ar.add(other, k0, false);
            let mut ps = start_p(Vec::new(), Vec::new());
            ps.mem.push((a0, 8, v0));
            ps.mem.push((a8, 8, v1));
            ps.mem.push((ctx104, 8, v0));
            assert!(ctx_real_offset(104));
            assert!(alloc_at(&mut ar, &ps, h, 0, &[v0, v1]));
            // A write to an unknown base after the object is still refused.
            ps.mem.push((other0, 8, v0));
            assert!(!alloc_at(&mut ar, &ps, h, 0, &[v0, v1]));
            // Non-8-byte write to ctx is still refused.
            let mut ps2 = start_p(Vec::new(), Vec::new());
            ps2.mem.push((a0, 8, v0));
            ps2.mem.push((a8, 8, v1));
            ps2.mem.push((ar.add(ctx, k16, false), 4, v0));
            assert!(!alloc_at(&mut ar, &ps2, h, 0, &[v0, v1]));

            // An 8-byte write into the function's own stack frame below SpEntry is apart from
            // RG_ALLOC when bounded by stack_lo / STACK_GUARD; crossing SpEntry or unframed fails.
            let sp = ar.intern(Node::SpEntry);
            let neg88 = ar.imm((-88i64) as u64);
            let neg4 = ar.imm((-4i64) as u64);
            let pos8 = ar.imm(8);
            let mut ps3 = start_p(Vec::new(), Vec::new());
            ps3.stack_lo = 128;
            ps3.stack_hi = 0;
            let s88 = ar.add(sp, neg88, false);
            let s4 = ar.add(sp, neg4, false);
            let s8 = ar.add(sp, pos8, false);
            ps3.mem.push((a0, 8, v0));
            ps3.mem.push((a8, 8, v1));
            ps3.mem.push((s88, 8, v0));
            assert!(alloc_at(&mut ar, &ps3, h, 0, &[v0, v1]));
            assert!(!alloc_apart_stack(&ar, s4, 8, 128, 0));
            assert!(!alloc_apart_stack(&ar, s8, 8, 128, 8));
            assert!(!alloc_apart_stack(&ar, s88, 8, 0, 0));
            assert!(!alloc_apart_stack(&ar, s88, 8, 64, 0));
        }

        #[test]
        fn alloc_word_is_the_written_tuple() {
            let f = tuple_fn();
            let term = |u| LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(u) };
            let mut cert = bif_cert();
            cert.contracts = alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term(0)), (MachLoc::Reg(1), term(1))])];
            cert.paths = alloc::vec![px(Vec::new())];
            let abi = |heap_reg| Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let hdr = crate::abi::make_header(crate::abi::HDR_TUPLE, 2);
            let check = |fields: &[(u64, u32)], header: u64, bump: u64, heap_reg: u32| {
                let mut ar = Arena::new();
                let seg = tuple_seg(&mut ar, fields, header, bump);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &cert, &abi(heap_reg))
            };
            assert_eq!(check(&[(8, 0), (16, 1)], hdr, 24, 13), VALID);
            // Fields in another order of writes: still the same object.
            assert_eq!(check(&[(16, 1), (8, 0)], hdr, 24, 13), VALID);
            // Fields swapped, a wrong header, a field missing or written twice, the heap top not
            // past the object: no word for the tuple.
            assert_eq!(check(&[(8, 1), (16, 0)], hdr, 24, 13), CC_END);
            assert_eq!(check(&[(8, 0), (16, 1)], hdr + 64, 24, 13), CC_END);
            assert_eq!(check(&[(8, 0)], hdr, 24, 13), CC_END);
            assert_eq!(check(&[(8, 0), (16, 1), (16, 1)], hdr, 24, 13), CC_END);
            assert_eq!(check(&[(8, 0), (16, 1)], hdr, 16, 13), CC_END);
            // No heap register: no fresh room, so STORE-REGION refuses the field stores first.
            assert_eq!(check(&[(8, 0), (16, 1)], hdr, 24, NONE), CM_ALIAS);
            // Built at another register's address (not the heap top), the heap top then moved
            // past it: not a fresh object; STORE-REGION refuses the stores themselves.
            let mut ar = Arena::new();
            let seg = tuple_seg_at(&mut ar, 5, &[(8, 0), (16, 1)], hdr, 24, 32);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &cert, &abi(13)), CM_ALIAS);
            // W_ALLOC-ROOM: the object lies in `[heap0, heap0 + room)`. Room 24 fits the 24-byte
            // tuple; with room 16 or none, STORE-REGION already refuses the field stores past it.
            let at = |room: u32, bump: u64| {
                let mut ar = Arena::new();
                let seg = tuple_seg_at(&mut ar, 13, &[(8, 0), (16, 1)], hdr, bump, room);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &cert, &abi(13))
            };
            assert_eq!(at(24, 24), VALID);
            // The object starts on a word of the room: at `heap0 + 8` it is the tuple, at
            // `heap0 + 4` (unaligned) it is not (`rel % 8 == 0`).
            let from = |start: u64| {
                let mut ar = Arena::new();
                let seg = tuple_seg_from(&mut ar, 13, start, &[(8, 0), (16, 1)], hdr, 32, 40);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &cert, &abi(13))
            };
            assert_eq!(from(8), VALID);
            assert_ne!(from(4), VALID);
            assert_eq!(at(16, 24), CM_ALIAS);
            assert_eq!(at(0, 24), CM_ALIAS);
        }

        /// `and t, r0, 3; cmp t, 2; jne L; mov h, [r0-2]; and h, 60; cmp h, sub; jne L; ret r0;
        /// L: ud2`.
        fn boxed_test_seg(ar: &mut Arena, sub: u64) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let k3 = ar.imm(3);
            let t = ar.intern(Node::And(r0, k3));
            let two = ar.imm(2);
            let c1 = ar.intern(Node::Sub(t, two));
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.intern(Node::Add(r0, km2));
            let h = ar.intern(in_mem(ha, 8));
            let k60 = ar.imm(60);
            let hs = ar.intern(Node::And(h, k60));
            let sw = ar.imm(sub);
            let c2 = ar.intern(Node::Sub(hs, sw));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 2, else_step: 6 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 3),
                    st(StepKind::Branch { cond: eq, then_step: 4, else_step: 5 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(4, SegEnd::Return { vals: alloc::vec![r0] }), (5, SegEnd::Unreachable), (6, SegEnd::Unreachable)],
            }
        }

        fn boxed_test_cert() -> Cert {
            use crate::certfmt::WordPremise;
            let d = |step: u32, count: u32| Decision::FromTgtWord { step, rule: W_TYPE_SET, first: 0, count };
            let path = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let with_pre = |d: Decision| {
                let mut p = px(alloc::vec![d]);
                p.word_premises = alloc::vec![WordPremise::TgtLit { step: 1, polarity: true }];
                p
            };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(alloc::vec![0, 0], 0, 1), path(alloc::vec![0, 1], 1, 2), path(alloc::vec![1], 1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![with_pre(d(3, 1)), with_pre(d(3, 1)), px(alloc::vec![d(1, 0)])],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn type_set_decides_boxed_type_tests() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = atom_test_fn(crate::ssa::TypeTest::Tuple);
            let mut ar = Arena::new();
            let seg = boxed_test_seg(&mut ar, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), &[seg], &boxed_test_cert(), &one), VALID);
            let g = atom_test_fn(crate::ssa::TypeTest::Map);
            let mut ar2 = Arena::new();
            let seg2 = boxed_test_seg(&mut ar2, crate::abi::HDR_MAP);
            assert_eq!(check_mach(&mut ar2, &g, &any_facts(&g), &[seg2], &boxed_test_cert(), &one), VALID);
            // The map subtag does not decide `is_tuple`.
            let mut ar3 = Arena::new();
            let seg3 = boxed_test_seg(&mut ar3, crate::abi::HDR_MAP);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[seg3], &boxed_test_cert(), &one), CC_DECIDE);
            // Without the boxed-tag premise the subtag decides nothing.
            let mut ar4 = Arena::new();
            let seg4 = boxed_test_seg(&mut ar4, crate::abi::HDR_TUPLE);
            let mut c4 = boxed_test_cert();
            c4.paths[0].word_premises = Vec::new();
            c4.paths[0].decisions = alloc::vec![Decision::FromTgtWord { step: 3, rule: W_TYPE_SET, first: 0, count: 0 }];
            assert_eq!(check_mach(&mut ar4, &f, &any_facts(&f), &[seg4], &c4, &one), CC_DECIDE);
            // `is_function` (subtags FUN, EXPORT): one subtag compare decides true, but false
            // needs every subtag of the set ruled out.
            let fu = atom_test_fn(crate::ssa::TypeTest::Function);
            let mut ar6 = Arena::new();
            let seg6 = boxed_test_seg(&mut ar6, crate::abi::HDR_FUN);
            assert_eq!(check_mach(&mut ar6, &fu, &any_facts(&fu), &[seg6], &boxed_test_cert(), &one), CC_DECIDE);
            // `is_binary` true needs the bit-size test after a heap-binary subtag.
            let h = atom_test_fn(crate::ssa::TypeTest::Binary);
            let mut ar5 = Arena::new();
            let seg5 = boxed_test_seg(&mut ar5, crate::abi::HDR_HEAP_BIN);
            assert_eq!(check_mach(&mut ar5, &h, &any_facts(&h), &[seg5], &boxed_test_cert(), &one), CC_DECIDE);
        }

        /// A certificate's cut facts are not trusted: any non-empty `inv.facts` is refused, so an
        /// unverified `SmallInt` fact never becomes a path literal (`start_facts`).
        #[test]
        fn cut_facts_are_refused() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = atom_test_fn(crate::ssa::TypeTest::Tuple);
            let mut ar = Arena::new();
            let seg = boxed_test_seg(&mut ar, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &boxed_test_cert(), &one), VALID);
            let mut c = boxed_test_cert();
            c.cut.inv[0].facts = alloc::vec![(0, crate::witness::ValFact::SmallInt { lo: 0, hi: 1 })];
            let mut ar2 = Arena::new();
            let seg2 = boxed_test_seg(&mut ar2, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &c, &one), CC_FORMAT);
            // An `inv` list of the wrong length is refused, not indexed out of range.
            let mut c3 = boxed_test_cert();
            c3.cut.inv = Vec::new();
            let mut ar3 = Arena::new();
            let seg3 = boxed_test_seg(&mut ar3, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[seg3], &c3, &one), CC_FORMAT);
        }

        /// `check_segment` refuses a `Gc` / barrier root or kept location `Reg(NONE)` (the
        /// producer's out-of-range callee-saved index), fail-closed.
        #[test]
        fn segment_refuses_reg_none_roots() {
            use crate::opt_verify::seg::check_segment;
            let ar = Arena::new();
            let gc = |roots: Vec<Loc>, kept: Vec<Loc>| Segment {
                steps: alloc::vec![st(StepKind::Gc { sp: 0, roots, kept, room: 0 }, Vec::new(), 1), st(StepKind::End, Vec::new(), NONE)],
                ends: alloc::vec![(1, SegEnd::Unreachable)],
            };
            assert!(check_segment(&ar, &gc(alloc::vec![Loc::Reg(3)], alloc::vec![Loc::Reg(5)])));
            assert!(!check_segment(&ar, &gc(alloc::vec![Loc::Reg(NONE)], Vec::new())));
            assert!(!check_segment(&ar, &gc(Vec::new(), alloc::vec![Loc::Reg(NONE)])));
            let bar = |roots: Vec<Loc>| Segment {
                steps: alloc::vec![st(StepKind::Barrier { op: 0, imm: Vec::new(), args: Vec::new(), roots }, Vec::new(), 1), st(StepKind::End, Vec::new(), NONE)],
                ends: alloc::vec![(1, SegEnd::Unreachable)],
            };
            assert!(check_segment(&ar, &bar(alloc::vec![Loc::Reg(3)])));
            assert!(!check_segment(&ar, &bar(alloc::vec![Loc::Reg(NONE)])));
        }

        /// ROOTS-UNWRITTEN: `check_segment` refuses a barrier that writes one of its roots.
        #[test]
        fn segment_refuses_a_written_root() {
            use crate::opt_verify::seg::check_segment;
            let ar = Arena::new();
            let bar = |root: u32, written: u32| Segment {
                steps: alloc::vec![
                    st(StepKind::Barrier { op: 0, imm: Vec::new(), args: Vec::new(), roots: alloc::vec![Loc::Reg(root)] }, alloc::vec![Write { loc: Loc::Flags, val: NONE }, Write { loc: Loc::Reg(written), val: NONE }], 1),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(1, SegEnd::Unreachable)],
            };
            assert!(check_segment(&ar, &bar(3, 0)));
            assert!(!check_segment(&ar, &bar(3, 3)));
        }

        /// The src walk starts at the start cut's src block: a certificate whose src path starts
        /// at another block (or stutters at another block) is refused, not walked from there.
        #[test]
        fn src_walk_starts_at_the_start_cut() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = atom_test_fn(crate::ssa::TypeTest::Tuple);
            let mut ar = Arena::new();
            let seg = boxed_test_seg(&mut ar, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &boxed_test_cert(), &one), VALID);
            // A forged start: the src path begins at block 1 (the `then` block), not block 0.
            let mut c = boxed_test_cert();
            c.cut.paths[0].f_blocks = alloc::vec![1];
            c.cut.paths[0].f_arms = alloc::vec![0];
            let mut ar2 = Arena::new();
            let seg2 = boxed_test_seg(&mut ar2, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &c, &one), CC_FORMAT);
            // A forged stutter: no src block walked, but the path claims to end at block 1.
            let mut c3 = boxed_test_cert();
            c3.cut.paths[0].f_blocks = Vec::new();
            c3.cut.paths[0].f_arms = Vec::new();
            c3.cut.paths[0].end = PathEnd::Block(1);
            let mut ar3 = Arena::new();
            let seg3 = boxed_test_seg(&mut ar3, crate::abi::HDR_TUPLE);
            assert_eq!(check_mach(&mut ar3, &f, &any_facts(&f), &[seg3], &c3, &one), CC_FORMAT);
        }

        /// `W_TYPE_SET` reads the header subtag only from a header load of the literal's own
        /// epoch: a load taken before a collection (an older epoch) is about the old copy.
        #[test]
        fn type_set_refuses_an_old_epoch_header_load() {
            let mut ar = Arena::new();
            let w = ar.val(0);
            let m2 = ar.imm((-2i64) as u64);
            let a = ar.intern(Node::Add(w, m2));
            let mask = ar.imm(crate::abi::HDR_SUBTAG_MASK);
            let tup = ar.imm(crate::abi::HDR_TUPLE);
            let h1 = ar.intern(Node::Load(a, 1));
            let p1 = ar.alu(crate::mach::AluOp::And, h1, mask);
            let cur = ar.intern(Node::SetCC(cond_code(Cond::Eq), p1, tup));
            let h0 = ar.intern(Node::Load(a, 0));
            let p0 = ar.alu(crate::mach::AluOp::And, h0, mask);
            let old = ar.intern(Node::SetCC(cond_code(Cond::Eq), p0, tup));
            assert!(header_subtag_of(&mut ar, cur, w, 1).is_some());
            assert!(header_subtag_of(&mut ar, old, w, 1).is_none());
        }

        /// A word of epoch `ep` at `[w + off]`.
        fn bin_load(ar: &mut Arena, w: u32, off: i64, ep: u32) -> u32 {
            let k = ar.imm(off as u64);
            let a = ar.alu(crate::mach::AluOp::Add, w, k);
            ar.intern(Node::Load(a, ep))
        }

        /// The literals the target's `is_binary` / `is_bitstring` chain takes about `w`
        /// (`mach::type_guard::binary`), each read in epoch `ep`, `None` when not taken: `boxed`
        /// (`w & 3 == 2`), header subtag compares `(sub, equal)`, `flag_clear`
        /// (`([w + 14] >> 62) & 1 == 0`), `whole` (`[w + 6] & 7 == 0`).
        fn bin_lits(ar: &mut Arena, w: u32, ep: u32, boxed: Option<bool>, hdr: &[(u64, bool)], flag_clear: Option<bool>, whole: Option<bool>) -> Lits {
            use crate::mach::{AluOp, ShiftOp};
            let eq = cond_code(Cond::Eq);
            let mut l = Lits::new();
            if let Some(b) = boxed {
                let k3 = ar.imm(3);
                let t = ar.alu(AluOp::And, w, k3);
                let two = ar.imm(2);
                l.push(ar.intern(Node::SetCC(eq, t, two)), b);
            }
            let mut i = 0;
            while i < hdr.len() {
                let h = bin_load(ar, w, -2, ep);
                let m = ar.imm(crate::abi::HDR_SUBTAG_MASK);
                let hs = ar.alu(AluOp::And, h, m);
                let sv = ar.imm(hdr[i].0);
                l.push(ar.intern(Node::SetCC(eq, hs, sv)), hdr[i].1);
                i += 1;
            }
            let zero = ar.imm(0);
            if let Some(c) = flag_clear {
                let o = bin_load(ar, w, 14, ep);
                let sh = ar.shift(ShiftOp::Shr, o, 62);
                let one = ar.imm(1);
                let f = ar.alu(AluOp::And, sh, one);
                l.push(ar.intern(Node::SetCC(eq, f, zero)), c);
            }
            if let Some(c) = whole {
                let z = bin_load(ar, w, 6, ep);
                let seven = ar.imm(7);
                let b = ar.alu(AluOp::And, z, seven);
                l.push(ar.intern(Node::SetCC(eq, b, zero)), c);
            }
            l
        }

        /// R3 D5: `is_binary` (8) / `is_bitstring` (9) from the target's binary chain, one
        /// case per header subtag, and the refusals.
        #[test]
        fn binary_rule_decides_each_subtag() {
            use crate::abi::{HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUB_BIN, HDR_TUPLE};
            let (b, s) = (8u16, 9u16);
            let mut ar = Arena::new();
            let w = ar.val(0);
            let rf = (HDR_REFC_BIN, true);
            let (nrf, nhp, nsb) = ((HDR_REFC_BIN, false), (HDR_HEAP_BIN, false), (HDR_SUB_BIN, false));
            // REFC: a binary (and a bitstring), no size test.
            let l = bin_lits(&mut ar, w, 1, Some(true), &[rf], None, None);
            assert!(type_set_rule(&mut ar, &l, b, w, true, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, b, w, false, 1));
            // HEAP: a bitstring; a binary iff the bit size is whole bytes.
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, (HDR_HEAP_BIN, true)], None, None);
            assert!(type_set_rule(&mut ar, &l, s, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, b, w, true, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, (HDR_HEAP_BIN, true)], None, Some(true));
            assert!(type_set_rule(&mut ar, &l, b, w, true, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, (HDR_HEAP_BIN, true)], None, Some(false));
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            assert!(!type_set_rule(&mut ar, &l, b, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, s, w, false, 1));
            // SUB: flag clear and whole bytes is a binary; flag set is neither.
            let sb = [nrf, nhp, (HDR_SUB_BIN, true)];
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, Some(true), Some(true));
            assert!(type_set_rule(&mut ar, &l, b, w, true, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, true, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, Some(false), None);
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, false, 1));
            assert!(!type_set_rule(&mut ar, &l, s, w, true, 1));
            // SUB with odd bits is not a binary, flag or not; it is a bitstring only with the flag
            // literal: without it, bitstring true is refused.
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, None, Some(false));
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, None, None);
            assert!(!type_set_rule(&mut ar, &l, s, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, b, w, true, 1));
            // Any other subtag: neither; it must be ruled out against all three.
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, nhp, nsb], None, None);
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, false, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &[nrf, nhp], None, None);
            assert!(!type_set_rule(&mut ar, &l, s, w, false, 1));
            let l = bin_lits(&mut ar, w, 1, Some(true), &[(HDR_TUPLE, true)], None, None);
            assert!(!type_set_rule(&mut ar, &l, s, w, false, 1));
            // Not boxed: neither.
            let l = bin_lits(&mut ar, w, 1, Some(false), &[], None, None);
            assert!(type_set_rule(&mut ar, &l, b, w, false, 1));
            assert!(type_set_rule(&mut ar, &l, s, w, false, 1));
            // No boxed literal: a REFC subtag decides nothing.
            let l = bin_lits(&mut ar, w, 1, None, &[rf], None, None);
            assert!(!type_set_rule(&mut ar, &l, b, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, s, w, true, 1));
        }

        /// R3 D5: every word the binary rule reads (header, flag, bit size) is a load of the
        /// decision's own epoch.
        #[test]
        fn binary_rule_refuses_other_epoch_loads() {
            use crate::abi::{HDR_HEAP_BIN, HDR_REFC_BIN, HDR_SUB_BIN};
            let mut ar = Arena::new();
            let w = ar.val(0);
            let sb = [(HDR_REFC_BIN, false), (HDR_HEAP_BIN, false), (HDR_SUB_BIN, true)];
            // All in epoch 1: decided in epoch 1, not in epoch 2.
            let l = bin_lits(&mut ar, w, 1, Some(true), &sb, Some(true), Some(true));
            assert!(type_set_rule(&mut ar, &l, 8, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, 8, w, true, 2));
            // Header of epoch 1, flag / size of epoch 0.
            let mut l = bin_lits(&mut ar, w, 1, Some(true), &sb, None, None);
            let old = bin_lits(&mut ar, w, 0, None, &[], Some(true), Some(true));
            let mut i = 0;
            while i < old.v.len() {
                l.push(old.v[i].0, old.v[i].1);
                i += 1;
            }
            assert!(!type_set_rule(&mut ar, &l, 8, w, true, 1));
            assert!(!type_set_rule(&mut ar, &l, 9, w, true, 1));
            // Flag / size of epoch 1, header of epoch 0.
            let mut l = bin_lits(&mut ar, w, 0, Some(true), &sb, None, None);
            let cur = bin_lits(&mut ar, w, 1, None, &[], Some(true), Some(true));
            let mut i = 0;
            while i < cur.v.len() {
                l.push(cur.v[i].0, cur.v[i].1);
                i += 1;
            }
            assert!(!type_set_rule(&mut ar, &l, 8, w, true, 1));
        }

        fn tuple_test_fn(op: crate::ssa::PrimOp) -> SsaFunction {
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(1)], op, args: alloc::vec![ValId(0)], fail: None }],
                term: SsaTerm::Branch { cond: ValId(1), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(2), else_args: Vec::new() },
            };
            let b1 = SsaBlock { id: BlockId(1), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Unreachable };
            func(alloc::vec![b0, b1, b2], alloc::vec![ValType::Term, ValType::Bool])
        }

        /// `cmp [r0 - 2], k` (`shr` by 6 first when `shifted`); `je ret; ud2`.
        fn arity_seg(ar: &mut Arena, k: u64, shifted: bool) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.intern(Node::Add(r0, km2));
            let h0 = ar.intern(in_mem(ha, 8));
            let h = if shifted { ar.intern(Node::Shift(shift_code(crate::mach::ShiftOp::Shr), h0, 6)) } else { h0 };
            let kk = ar.imm(k);
            let c = ar.intern(Node::Sub(h, kk));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 2, else_step: 3 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![(2, SegEnd::Return { vals: alloc::vec![r0] }), (3, SegEnd::Unreachable)],
            }
        }

        fn arity_cert() -> Cert {
            let d = Decision::FromTgtWord { step: 1, rule: W_HDR_ARITY, first: 0, count: 0 };
            let path = |arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: alloc::vec![arm], f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(0, 1), path(1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![px(alloc::vec![d]), px(alloc::vec![d])],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn header_word_decides_test_arity() {
            use crate::abi::{make_header, HDR_MAP, HDR_TUPLE};
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = tuple_test_fn(crate::ssa::PrimOp::TestArity(2));
            let check = |k: u64, shifted: bool| {
                let mut ar = Arena::new();
                let seg = arity_seg(&mut ar, k, shifted);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &arity_cert(), &one)
            };
            assert_eq!(check(make_header(HDR_TUPLE, 2), false), VALID);
            assert_eq!(check(2, true), VALID);
            // Another arity, another subtag, or the unshifted header against the bare arity.
            assert_eq!(check(make_header(HDR_TUPLE, 3), false), CC_DECIDE);
            assert_eq!(check(make_header(HDR_MAP, 2), false), CC_DECIDE);
            assert_eq!(check(2, false), CC_DECIDE);
            assert_eq!(check(make_header(HDR_TUPLE, 2), true), CC_DECIDE);
        }

        /// BRANCH-JOIN: `is_tuple(v) -> [test_arity(v, 2) -> ret v | fail] | fail` against the
        /// fused target `r0 & 3 == 2; [r0 - 2] == k; ret r0` (each `jne ud2`). On the target path
        /// where the header is not `k`, neither outcome of `is_tuple` is derivable, but
        /// `test_arity(v, 2)` is false (`W_HDR_ARITY` on the header literal, nothing assumed), and
        /// both src arms reach the fail block with the same arguments: one decision takes src there.
        #[test]
        fn branch_join_takes_a_fused_tuple_arity_test() {
            use crate::abi::{make_header, HDR_TUPLE};
            use crate::certfmt::WordPremise;
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let b0 = SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(1)], op: crate::ssa::PrimOp::TypeTest(crate::ssa::TypeTest::Tuple), args: alloc::vec![ValId(0)], fail: None }],
                term: SsaTerm::Branch { cond: ValId(1), then_bb: BlockId(1), then_args: Vec::new(), else_bb: BlockId(3), else_args: Vec::new() },
            };
            let b1 = SsaBlock {
                id: BlockId(1),
                params: Vec::new(),
                instrs: alloc::vec![SsaInstr::Prim { dsts: alloc::vec![ValId(2)], op: crate::ssa::PrimOp::TestArity(2), args: alloc::vec![ValId(0)], fail: None }],
                term: SsaTerm::Branch { cond: ValId(2), then_bb: BlockId(2), then_args: Vec::new(), else_bb: BlockId(3), else_args: Vec::new() },
            };
            let b2 = SsaBlock { id: BlockId(2), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Return(alloc::vec![ValId(0)]) };
            let b3 = SsaBlock { id: BlockId(3), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Unreachable };
            let f = func(alloc::vec![b0, b1, b2, b3], alloc::vec![ValType::Term, ValType::Bool, ValType::Bool]);
            // The fused target: the tag test, then one header compare (no separate subtag test).
            let seg = |ar: &mut Arena, hdr: u64| {
                let r0 = ar.intern(in_reg(0));
                let k3 = ar.imm(3);
                let t = ar.intern(Node::And(r0, k3));
                let two = ar.imm(2);
                let c1 = ar.intern(Node::Sub(t, two));
                let km2 = ar.imm((-2i64) as u64);
                let ha = ar.intern(Node::Add(r0, km2));
                let h = ar.intern(in_mem(ha, 8));
                let kh = ar.imm(hdr);
                let c2 = ar.intern(Node::Sub(h, kh));
                let fl = ar.intern(in_flags());
                let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
                Segment {
                    steps: alloc::vec![
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                        st(StepKind::Branch { cond: eq, then_step: 2, else_step: 6 }, Vec::new(), NONE),
                        st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 3),
                        st(StepKind::Branch { cond: eq, then_step: 4, else_step: 5 }, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                        st(StepKind::End, Vec::new(), NONE),
                    ],
                    ends: alloc::vec![(4, SegEnd::Return { vals: alloc::vec![r0] }), (5, SegEnd::Unreachable), (6, SegEnd::Unreachable)],
                }
            };
            let cert = |hdr_fail: Decision| {
                let d = |step: u32, rule: u16, count: u32| Decision::FromTgtWord { step, rule, first: 0, count };
                let path = |g: Vec<u32>, fb: Vec<u32>, fa: Vec<u32>| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: fb, f_arms: fa, end: PathEnd::Exit };
                let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
                let boxed = |ds: Vec<Decision>| {
                    let mut p = px(ds);
                    p.word_premises = alloc::vec![WordPremise::TgtLit { step: 1, polarity: true }];
                    p
                };
                Cert {
                    cut: CutCert {
                        cuts: alloc::vec![(0, 0)],
                        paths: alloc::vec![
                            path(alloc::vec![0, 0], alloc::vec![0, 1, 2], alloc::vec![0, 0, 0]),
                            path(alloc::vec![0, 1], alloc::vec![0, 3], alloc::vec![1, 0]),
                            path(alloc::vec![1], alloc::vec![0, 3], alloc::vec![1, 0]),
                        ],
                        inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                        pure: Vec::new(),
                    },
                    contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                    paths: alloc::vec![
                        boxed(alloc::vec![d(3, W_HDR_ARITY, 1), d(3, W_HDR_ARITY, 1)]),
                        boxed(alloc::vec![hdr_fail]),
                        px(alloc::vec![d(1, W_TYPE_SET, 0)]),
                    ],
                    cut_rank: alloc::vec![0],
                }
            };
            let check = |hdr: u64, hdr_fail: Decision| {
                let mut ar = Arena::new();
                let s0 = seg(&mut ar, hdr);
                check_mach(&mut ar, &f, &any_facts(&f), &[s0], &cert(hdr_fail), &one)
            };
            let h2 = make_header(HDR_TUPLE, 2);
            let on_hdr = Decision::FromTgtWord { step: 3, rule: W_HDR_ARITY, first: 0, count: 1 };
            assert_eq!(check(h2, on_hdr), VALID);
            // The header compared is not the arity the src tests: `test_arity(v, 2)` false is
            // not derivable, so the joined step is refused.
            assert_eq!(check(make_header(HDR_TUPLE, 3), on_hdr), CC_DECIDE);
            // A word rule that does not decide `test_arity` false refuses it too.
            assert_eq!(check(h2, Decision::FromTgtWord { step: 3, rule: W_TYPE_SET, first: 0, count: 1 }), CC_DECIDE);
            // A T def that the start contract makes readable (a value of an earlier iteration)
            // and is read after F: after the joined step it is neither bound nor readable, so the
            // read cannot fall back to its start value (`Val(2)`) and the path is refused; the
            // same read is fine when `is_tuple` false is decided directly (the tag fails).
            let mut g = f.clone();
            g.blocks[0].params = alloc::vec![ValId(0), ValId(2)];
            g.blocks[3].term = SsaTerm::Return(alloc::vec![ValId(2)]);
            let two = Abi { arg_locs: alloc::vec![MachLoc::Reg(0), MachLoc::Reg(1)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let check2 = |hdr: u64| {
                let mut ar = Arena::new();
                let mut s0 = seg(&mut ar, hdr);
                let r1 = ar.intern(in_reg(1));
                s0.ends[1] = (5, SegEnd::Return { vals: alloc::vec![r1] });
                s0.ends[2] = (6, SegEnd::Return { vals: alloc::vec![r1] });
                let mut c = cert(on_hdr);
                let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
                let t2 = LocMeaning::Val { lane: crate::certfmt::LANE_BOOL, e: ValExpr::Val(2) };
                c.contracts = alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term), (MachLoc::Reg(1), t2)])];
                check_mach(&mut ar, &g, &any_facts(&g), &[s0], &c, &two)
            };
            assert_eq!(check2(h2), CC_UNLISTED);
            // T's false edge passes one of T's own values, here `is_tuple(v)` recomputed in T (the
            // same symbol as `c1`'s false edge passes): refused all the same (a T value on E is
            // not a value the `c1`-false edge has; the check is on the SSA value, not the symbol).
            let mut h = f.clone();
            h.val_types.push(ValType::Bool);
            h.val_types.push(ValType::Bool);
            h.blocks[3].params = alloc::vec![ValId(4)];
            h.blocks[1].instrs.push(SsaInstr::Prim { dsts: alloc::vec![ValId(3)], op: crate::ssa::PrimOp::TypeTest(crate::ssa::TypeTest::Tuple), args: alloc::vec![ValId(0)], fail: None });
            if let SsaTerm::Branch { else_args, .. } = &mut h.blocks[0].term {
                *else_args = alloc::vec![ValId(1)];
            }
            if let SsaTerm::Branch { else_args, .. } = &mut h.blocks[1].term {
                *else_args = alloc::vec![ValId(3)];
            }
            let mut ar = Arena::new();
            let s0 = seg(&mut ar, h2);
            assert_eq!(check_mach(&mut ar, &h, &any_facts(&h), &[s0], &cert(on_hdr), &one), CC_DECIDE);
        }

        /// `IsTaggedTuple`: `r0 & 3 == 2`, `[r0 - 2] == hdr`, `[r0 + 6] == atom`, each `jne ud2`.
        fn tagged_seg(ar: &mut Arena, hdr: u64, atom: u64) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let k3 = ar.imm(3);
            let t = ar.intern(Node::And(r0, k3));
            let two = ar.imm(2);
            let c1 = ar.intern(Node::Sub(t, two));
            let km2 = ar.imm((-2i64) as u64);
            let ha = ar.intern(Node::Add(r0, km2));
            let h = ar.intern(in_mem(ha, 8));
            let kh = ar.imm(hdr);
            let c2 = ar.intern(Node::Sub(h, kh));
            let k6 = ar.imm(6);
            let fa = ar.intern(Node::Add(r0, k6));
            let fw = ar.intern(in_mem(fa, 8));
            let ka = ar.imm(atom);
            let c3 = ar.intern(Node::Sub(fw, ka));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 2, else_step: 9 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 3),
                    st(StepKind::Branch { cond: eq, then_step: 4, else_step: 8 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c3 }], 5),
                    st(StepKind::Branch { cond: eq, then_step: 6, else_step: 7 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![
                    (6, SegEnd::Return { vals: alloc::vec![r0] }),
                    (7, SegEnd::Unreachable),
                    (8, SegEnd::Unreachable),
                    (9, SegEnd::Unreachable),
                ],
            }
        }

        fn tagged_cert(premises: u32) -> Cert {
            use crate::certfmt::WordPremise;
            let d = |step: u32, count: u32| Decision::FromTgtWord { step, rule: W_HDR_ARITY, first: 0, count };
            let path = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let pre = |d: Decision, n: u32| {
                let mut p = px(alloc::vec![d]);
                let all = [WordPremise::TgtLit { step: 1, polarity: true }, WordPremise::TgtLit { step: 3, polarity: true }];
                p.word_premises = all[..n as usize].to_vec();
                p
            };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![
                        path(alloc::vec![0, 0, 0], 0, 1),
                        path(alloc::vec![0, 0, 1], 1, 2),
                        path(alloc::vec![0, 1], 1, 2),
                        path(alloc::vec![1], 1, 2),
                    ],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![pre(d(5, premises), premises), pre(d(5, 2), 2), pre(d(3, 1), 1), px(alloc::vec![d(1, 0)])],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn header_and_field_decide_tagged_tuples() {
            use crate::abi::{encode_atom, make_header, HDR_TUPLE};
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = tuple_test_fn(crate::ssa::PrimOp::IsTaggedTuple { arity: 3, tag_atom: 7 });
            let check = |hdr: u64, atom: u64, premises: u32| {
                let mut ar = Arena::new();
                let seg = tagged_seg(&mut ar, hdr, atom);
                check_mach(&mut ar, &f, &any_facts(&f), &[seg], &tagged_cert(premises), &one)
            };
            let (h3, a7) = (make_header(HDR_TUPLE, 3), encode_atom(7));
            assert_eq!(check(h3, a7, 2), VALID);
            // True needs both premises: boxed and the header.
            assert_eq!(check(h3, a7, 1), CC_DECIDE);
            // Another arity or another tag atom decides nothing.
            assert_eq!(check(make_header(HDR_TUPLE, 2), a7, 2), CC_DECIDE);
            assert_eq!(check(h3, encode_atom(8), 2), CC_DECIDE);
        }

        /// `is_list`: `cmp r0, NIL; je yes; t = r0 & 3; cmp t, 1; je yes; ud2`.
        fn list_test_seg(ar: &mut Arena) -> Segment {
            let r0 = ar.intern(in_reg(0));
            let nil = ar.imm(crate::abi::TERM_NIL);
            let c1 = ar.intern(Node::Sub(r0, nil));
            let k3 = ar.imm(3);
            let t = ar.intern(Node::And(r0, k3));
            let one = ar.imm(1);
            let c2 = ar.intern(Node::Sub(t, one));
            let fl = ar.intern(in_flags());
            let eq = ar.intern(Node::SetCC(cond_code(Cond::Eq), fl, fl));
            Segment {
                steps: alloc::vec![
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c1 }], 1),
                    st(StepKind::Branch { cond: eq, then_step: 5, else_step: 2 }, Vec::new(), NONE),
                    st(StepKind::Float, alloc::vec![Write { loc: Loc::Flags, val: c2 }], 3),
                    st(StepKind::Branch { cond: eq, then_step: 4, else_step: 6 }, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                    st(StepKind::End, Vec::new(), NONE),
                ],
                ends: alloc::vec![
                    (4, SegEnd::Return { vals: alloc::vec![r0] }),
                    (5, SegEnd::Return { vals: alloc::vec![r0] }),
                    (6, SegEnd::Unreachable),
                ],
            }
        }

        fn list_cert(premises: bool) -> Cert {
            use crate::certfmt::WordPremise;
            let d = |step: u32, count: u32| Decision::FromTgtWord { step, rule: W_TYPE_SET, first: 0, count };
            let path = |g: Vec<u32>, arm: u32, tb: u32| PathCert { g_blocks: alloc::vec![0], g_arms: g, f_blocks: alloc::vec![0, tb], f_arms: alloc::vec![arm, 0], end: PathEnd::Exit };
            let term = LocMeaning::Val { lane: crate::certfmt::LANE_TERM, e: ValExpr::Val(0) };
            let with_pre = |d: Decision| {
                let mut p = px(alloc::vec![d]);
                if premises {
                    p.word_premises = alloc::vec![WordPremise::TgtLit { step: 1, polarity: false }];
                }
                p
            };
            let n = if premises { 1 } else { 0 };
            Cert {
                cut: CutCert {
                    cuts: alloc::vec![(0, 0)],
                    paths: alloc::vec![path(alloc::vec![0], 0, 1), path(alloc::vec![1, 0], 0, 1), path(alloc::vec![1, 1], 1, 2)],
                    inv: alloc::vec![CutInv { eqs: Vec::new(), facts: Vec::new() }],
                    pure: Vec::new(),
                },
                contracts: alloc::vec![contract(alloc::vec![(MachLoc::Reg(0), term.clone())])],
                paths: alloc::vec![px(alloc::vec![d(1, 0)]), with_pre(d(3, n)), with_pre(d(3, n))],
                cut_rank: alloc::vec![0],
            }
        }

        #[test]
        fn type_set_decides_lists_by_either_test() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let f = atom_test_fn(crate::ssa::TypeTest::List);
            let mut ar = Arena::new();
            let seg = list_test_seg(&mut ar);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &list_cert(true), &one), VALID);
            // False needs both tests ruled out: without the `!= NIL` premise it is not decided.
            let mut ar2 = Arena::new();
            let seg2 = list_test_seg(&mut ar2);
            assert_eq!(check_mach(&mut ar2, &f, &any_facts(&f), &[seg2], &list_cert(false), &one), CC_DECIDE);
            // `is_nonempty_list` is not true on the `== NIL` arm.
            let g = atom_test_fn(crate::ssa::TypeTest::NonEmptyList);
            let mut ar3 = Arena::new();
            let seg3 = list_test_seg(&mut ar3);
            assert_eq!(check_mach(&mut ar3, &g, &any_facts(&g), &[seg3], &list_cert(true), &one), CC_DECIDE);
        }

        #[test]
        fn type_set_decides_immediate_type_tests() {
            let one = Abi { arg_locs: alloc::vec![MachLoc::Reg(0)], names: Vec::new(), heap_reg: NONE, stack_lo: 0, stack_hi: 0, csr_slots: Vec::new(), reg_roles: crate::mach_verify::segprod::reg_roles(crate::Target::LinuxX86_64), lit_tuples: Vec::new() };
            let mut ar = Arena::new();
            let seg = atom_test_seg(&mut ar);
            let f = atom_test_fn(crate::ssa::TypeTest::Atom);
            assert_eq!(check_mach(&mut ar, &f, &any_facts(&f), core::slice::from_ref(&seg), &atom_cert(), &one), VALID);
            // `is_pid` has boxed forms (external pids): a failed tag test does not decide false.
            let g = atom_test_fn(crate::ssa::TypeTest::Pid);
            assert_eq!(check_mach(&mut ar, &g, &any_facts(&g), &[seg], &atom_cert(), &one), CC_DECIDE);
        }
    }
}

#[cfg(test)]
mod cut_tests {
    use super::*;
    use crate::mach::{MachOp, PhysMachFunction, PhysMachProgram, RegAllocSource};
    use crate::witness::FuncRegAllocWitness;
    use crate::ssa::FuncId;

    fn one_fn_mach() -> PhysMachProgram {
        let f = PhysMachFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            nparams: 0,
            nrets: 1,
            frame_size: 0,
            saved_csr_mask: 0,
            num_labels: 1,
            ops: alloc::vec![MachOp::Label(0), MachOp::Trap],
            jump_tables: Vec::new(),
            safepoints: Vec::new(),
            regalloc: FuncRegAllocWitness { func: FuncId(0), frame_size: 0, assignments: Vec::new() },
            regalloc_source: RegAllocSource::Baseline,
            prims: Vec::new(),
        };
        PhysMachProgram {
            atom_table: Vec::new(),
            functions: alloc::vec![f],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        }
    }

    /// Lowered and selected programs of different lengths: refused before any function is
    /// looked at.
    #[test]
    fn function_count_mismatch_is_refused() {
        let low = crate::lower_rt::LowProgram {
            atom_table: Vec::new(),
            functions: Vec::new(),
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        assert_eq!(check_program_cut(&low, crate::Target::LinuxX86_64, &one_fn_mach(), &[]), (0, CUT_NO_SEGMENTS));
    }

    /// The selected function's `nparams` must be the source function's entry parameter count
    /// (the producer's `sigs` come from the source, B 12-18 05:11): a mismatch is `CUT_ABI`.
    #[test]
    fn machine_arity_must_be_the_sources() {
        use crate::ssa::{BlockId, CallConv, FuncId as SFuncId, SsaBlock, SsaFunction, SsaTerm, ValType};
        let ssa = SsaFunction {
            id: SFuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            conv: CallConv::Boxed,
            param_types: Vec::new(),
            ret_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock { id: BlockId(0), params: Vec::new(), instrs: Vec::new(), term: SsaTerm::Unreachable }],
            val_types: Vec::new(),
        };
        let low = crate::lower_rt::LowProgram {
            atom_table: Vec::new(),
            functions: alloc::vec![crate::lower_rt::LowFunction { ssa, safepoints: Vec::new() }],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        };
        let mut mach = one_fn_mach();
        mach.functions[0].nparams = 1;
        assert_eq!(check_program_cut(&low, crate::Target::LinuxX86_64, &mach, &[]), (0, CUT_ABI));
        // The same arity on both sides gets past the check (and stops later: no certificate).
        mach.functions[0].nparams = 0;
        assert_ne!(check_program_cut(&low, crate::Target::LinuxX86_64, &mach, &[]).1, CUT_ABI);
    }

    /// One lowered function of arity 0 whose entry block takes `nparams` parameters, as the
    /// selected program `one_fn_mach` (id 0, arity 0) expects.
    fn one_fn_low(nparams: usize) -> crate::lower_rt::LowProgram {
        use crate::ssa::{BlockId, CallConv, FuncId as SFuncId, SsaBlock, SsaFunction, SsaTerm, ValId, ValType};
        let mut params = Vec::new();
        let mut i = 0;
        while i < nparams {
            params.push(ValId(i as u32));
            i += 1;
        }
        let ssa = SsaFunction {
            id: SFuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 0,
            conv: CallConv::Boxed,
            param_types: Vec::new(),
            ret_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock { id: BlockId(0), params, instrs: Vec::new(), term: SsaTerm::Unreachable }],
            val_types: alloc::vec![ValType::Term; nparams],
        };
        crate::lower_rt::LowProgram {
            atom_table: Vec::new(),
            functions: alloc::vec![crate::lower_rt::LowFunction { ssa, safepoints: Vec::new() }],
            exports: Vec::new(),
            literals: Vec::new(),
            on_load: Vec::new(),
            records: Vec::new(),
        }
    }

    /// The program header checks (`cut_header`, before any function is checked): a selected
    /// function's id, arity or number of results other than its source's is `CUT_HEADER`; an export out of range or
    /// of an arity other than its function's entry parameter count is `CUT_EXPORT_ARITY`.
    #[test]
    fn program_header_is_the_lowered_programs() {
        let t = crate::Target::LinuxX86_64;
        let low = one_fn_low(0);
        assert_eq!(path_check::cut_header(&low, &one_fn_mach()), (0, crate::opt_verify::VALID));
        // The header holds, so the check stops later (no certificate).
        let past = check_program_cut(&low, t, &one_fn_mach(), &[]).1;
        assert!(past != CUT_HEADER && past != CUT_EXPORT_ARITY);

        let mut mach = one_fn_mach();
        mach.functions[0].id = FuncId(1);
        assert_eq!(check_program_cut(&low, t, &mach, &[]), (0, CUT_HEADER));

        let mut mach = one_fn_mach();
        mach.functions[0].arity = 1;
        assert_eq!(check_program_cut(&low, t, &mach, &[]), (0, CUT_HEADER));

        let mut mach = one_fn_mach();
        mach.functions[0].nrets = 2;
        assert_eq!(check_program_cut(&low, t, &mach, &[]), (0, CUT_HEADER));

        let mut bad_arity = one_fn_low(0);
        bad_arity.exports.push((0, 1, 1, crate::ssa::FuncId(0)));
        assert_eq!(check_program_cut(&bad_arity, t, &one_fn_mach(), &[]), (0, CUT_EXPORT_ARITY));

        let mut out_of_range = one_fn_low(0);
        out_of_range.exports.push((0, 1, 0, crate::ssa::FuncId(1)));
        assert_eq!(check_program_cut(&out_of_range, t, &one_fn_mach(), &[]), (1, CUT_EXPORT_ARITY));

        let mut good = one_fn_low(0);
        good.exports.push((0, 1, 0, crate::ssa::FuncId(0)));
        assert_eq!(path_check::cut_header(&good, &one_fn_mach()), (0, crate::opt_verify::VALID));
    }

    /// The function count bound: `CUT_MAX_FUNCS` is `u32::MAX - 24`, and the header check
    /// refuses at it (a program that large cannot be built here; the bound is checked on its own).
    #[test]
    fn function_count_bound() {
        assert_eq!(CUT_MAX_FUNCS as u64, u32::MAX as u64 - 24);
    }

    /// The certificate's cut labels must be the producer's exactly and in order; the second
    /// component (the src block) is `check_mach`'s to check.
    #[test]
    fn cut_labels_must_be_the_producers() {
        assert!(path_check::cut_labels_match(&[(0, 0), (3, 7)], &[0, 3]));
        assert!(path_check::cut_labels_match(&[(0, 9), (3, 9)], &[0, 3]));
        assert!(!path_check::cut_labels_match(&[(0, 0)], &[0, 3]));
        assert!(!path_check::cut_labels_match(&[(0, 0), (3, 0), (5, 0)], &[0, 3]));
        assert!(!path_check::cut_labels_match(&[(0, 0), (4, 0)], &[0, 3]));
        assert!(!path_check::cut_labels_match(&[(3, 0), (0, 0)], &[0, 3]));
        assert!(path_check::cut_labels_match(&[], &[]));
    }

    #[test]
    fn src_must_facts_derives_tags_and_sizes_soundly() {
        use alloc::vec;
        use crate::ssa::{BlockId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
        let mut ar = Arena::new();
        let v0 = ar.intern(Node::Val(0));
        let v1 = ar.intern(Node::Val(1));
        let v2 = ar.intern(Node::Val(2));
        let v3 = ar.intern(Node::Val(3));

        let mut st = MState::new();
        st.terms.push(v0);
        st.terms.push(v1);
        st.terms.push(v2);
        st.terms.push(v3);
        st.raw.resize(4, false);
        st.raw[3] = true; // raw stack trace: no fact may be recorded for it

        let f = SsaFunction {
            id: crate::ssa::FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 4,
            conv: crate::ssa::CallConv::Boxed,
            param_types: vec![ValType::Term; 4],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 4],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1), ValId(2), ValId(3)],
                    instrs: vec![
                        SsaInstr::RedsCheck { cost: 1 },
                        // Overwrite v2 before jumping: v2 must NOT get a fact in block 1.
                        SsaInstr::ConstSmall { dst: ValId(2), val: 7 },
                    ],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(0), ValId(1)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(10), ValId(11)],
                    instrs: vec![
                        SsaInstr::TupleGet { dst: ValId(12), tuple: ValId(10), idx: 3 },
                        SsaInstr::ConsHead { dst: ValId(13), list: ValId(11) },
                        // v2 was shadowed by ConstSmall in block 0, so no fact for v2.
                        SsaInstr::TupleGet { dst: ValId(14), tuple: ValId(2), idx: 0 },
                        // v3 is raw, so no fact for v3.
                        SsaInstr::TupleGet { dst: ValId(15), tuple: ValId(3), idx: 1 },
                    ],
                    term: SsaTerm::Branch {
                        cond: ValId(12),
                        then_bb: BlockId(2),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![SsaInstr::ConsTail { dst: ValId(16), list: ValId(0) }],
                    term: SsaTerm::Unreachable,
                },
            ],
        };

        path_check::src_must_facts(&ar, &f, &mut st, 0);

        assert_eq!(fact_of(&st.tags, v0), crate::abi::TAG_PRIMARY_BOXED);
        assert_eq!(size_of_obj(&st.sizes, v0), 5);
        assert_eq!(fact_of(&st.tags, v1), crate::abi::TAG_PRIMARY_LIST);
        assert_eq!(size_of_obj(&st.sizes, v1), 1);
        assert_eq!(fact_of(&st.tags, v2), u64::MAX);
        assert_eq!(size_of_obj(&st.sizes, v2), 1);
        assert_eq!(fact_of(&st.tags, v3), u64::MAX);
        assert_eq!(size_of_obj(&st.sizes, v3), 1);
    }

    #[test]
    fn smf_after_branch_requires_justified_decision_and_tracks_aliases() {
        use alloc::vec;
        use crate::certfmt::{Decision, PathCert, PathEnd, PathExt};
        use crate::ssa::{BlockId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
        let mut ar = Arena::new();
        let v0 = ar.intern(Node::Val(0));
        let v1 = ar.intern(Node::Val(1));
        let b_true = ar.intern(Node::BoolC(true));

        let f = SsaFunction {
            id: crate::ssa::FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: crate::ssa::CallConv::Boxed,
            param_types: vec![ValType::Term; 2],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 12],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1)],
                    instrs: vec![],
                    term: SsaTerm::Branch {
                        cond: ValId(0),
                        then_bb: BlockId(1),
                        then_args: vec![ValId(1)],
                        else_bb: BlockId(2),
                        else_args: vec![ValId(1)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(10)],
                    instrs: vec![SsaInstr::ConsHead { dst: ValId(11), list: ValId(10) }],
                    term: SsaTerm::Unreachable,
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![ValId(10)],
                    instrs: vec![SsaInstr::ConsHead { dst: ValId(11), list: ValId(10) }],
                    term: SsaTerm::Unreachable,
                },
            ],
        };

        let px = PathExt {
            pairs: vec![],
            decisions: vec![Decision::Const],
            tgt_decisions: vec![],
            infeasible_fact: 0,
            word_premises: vec![],
            derive_steps: vec![],
        };

        // Unjustified branch decision (cond = BoolC(true), arm = 1): must NOT emit tag fact.
        let pc_bad = PathCert { g_blocks: vec![], g_arms: vec![], f_blocks: vec![0, 2], f_arms: vec![1], end: PathEnd::Exit };
        let mut st_bad = MState::new();
        st_bad.terms.push(v0);
        st_bad.terms.push(v1);
        let bi_bad = path_check::test_advance_smf_after_branch(&mut ar, &f, &pc_bad, &px, &mut st_bad, b_true, 0);
        assert_eq!(fact_of(&st_bad.tags, v1), u64::MAX);
        assert_eq!(bi_bad, 0);

        // Justified branch decision (cond = BoolC(true), arm = 0): tracks ValId(10) -> v1 and emits TAG_PRIMARY_LIST.
        let pc_ok = PathCert { g_blocks: vec![], g_arms: vec![], f_blocks: vec![0, 1], f_arms: vec![0], end: PathEnd::Exit };
        let mut st_ok = MState::new();
        st_ok.terms.push(v0);
        st_ok.terms.push(v1);
        let bi_ok = path_check::test_advance_smf_after_branch(&mut ar, &f, &pc_ok, &px, &mut st_ok, b_true, 0);
        assert_eq!(fact_of(&st_ok.tags, v1), crate::abi::TAG_PRIMARY_LIST);
        assert_eq!(fact_of(&st_ok.tags, v0), u64::MAX);
        assert_eq!(bi_ok, 1);

        // P1/P2 regression: non-param ValIds remapped via Jump or defined to non-Val nodes must
        // keep their remapped/NONE alias across Branch (never fall back to Node::Val(x)).
        let f_remap = SsaFunction {
            id: crate::ssa::FuncId(1),
            mod_atom: 0,
            fun_atom: 0,
            arity: 3,
            conv: crate::ssa::CallConv::Boxed,
            param_types: vec![ValType::Term; 3],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 13],
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1), ValId(2)],
                    instrs: vec![],
                    term: SsaTerm::Jump {
                        target: BlockId(1),
                        args: vec![ValId(1)],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![ValId(0)],
                    instrs: vec![SsaInstr::ConstSmall { dst: ValId(2), val: 7 }],
                    term: SsaTerm::Branch {
                        cond: ValId(10),
                        then_bb: BlockId(2),
                        then_args: vec![],
                        else_bb: BlockId(2),
                        else_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![
                        SsaInstr::ConsHead { dst: ValId(11), list: ValId(0) },
                        SsaInstr::TupleGet { dst: ValId(12), tuple: ValId(2), idx: 0 },
                    ],
                    term: SsaTerm::Unreachable,
                },
            ],
        };
        let v2 = ar.intern(Node::Val(2));
        let pc_rm = PathCert { g_blocks: vec![], g_arms: vec![], f_blocks: vec![0, 1, 2], f_arms: vec![0, 0], end: PathEnd::Exit };
        let mut st_rm = MState::new();
        st_rm.terms.push(v0);
        st_rm.terms.push(v1);
        st_rm.terms.push(v2);
        let bi_rm = path_check::test_advance_smf_after_branch(&mut ar, &f_remap, &pc_rm, &px, &mut st_rm, b_true, 10);
        assert_eq!(bi_rm, 2);
        assert_eq!(fact_of(&st_rm.tags, v1), crate::abi::TAG_PRIMARY_LIST);
        assert_eq!(fact_of(&st_rm.tags, v0), u64::MAX);
        assert_eq!(fact_of(&st_rm.tags, v2), u64::MAX);
    }

    #[test]
    fn smf_barrier_fresh_binds_call_result_and_tags_tuple_get() {
        use alloc::vec;
        use crate::certfmt::{PathCert, PathEnd, PathExt};
        use crate::ssa::{BlockId, SsaBlock, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
        let mut ar = Arena::new();
        let fr_term = ar.intern(Node::Fresh(42));
        let fr_unlisted = ar.intern(Node::Fresh(99));
        let raw_v = ar.intern(Node::Val(1));

        let f = SsaFunction {
            id: crate::ssa::FuncId(2),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: crate::ssa::CallConv::Boxed,
            param_types: vec![ValType::Term; 2],
            ret_types: vec![ValType::Term],
            val_types: vec![ValType::Term; 6],
            blocks: vec![SsaBlock {
                id: BlockId(0),
                params: vec![ValId(0), ValId(1)],
                instrs: vec![
                    SsaInstr::CallBif {
                        dst: ValId(2),
                        mod_atom: 0,
                        fun_atom: 0,
                        args: vec![ValId(0)],
                        exc: None,
                    },
                    SsaInstr::TupleGet {
                        dst: ValId(3),
                        tuple: ValId(2),
                        idx: 0,
                    },
                ],
                term: SsaTerm::Unreachable,
            }],
        };

        let mut st = MState::new();
        st.terms.push(fr_term);
        st.terms.push(raw_v);
        st.raw = vec![false, true];
        let pc = PathCert { g_blocks: vec![], g_arms: vec![], f_blocks: vec![0], f_arms: vec![], end: PathEnd::Exit };
        let px = PathExt {
            pairs: vec![],
            decisions: vec![],
            tgt_decisions: vec![],
            infeasible_fact: 0,
            word_premises: vec![],
            derive_steps: vec![],
        };

        // Direct guard checks: non-st.terms and raw_word nodes must NOT be tagged.
        path_check::test_record_must_tag_node(&ar, &mut st, fr_unlisted, crate::abi::TAG_PRIMARY_BOXED, 2);
        path_check::test_record_must_tag_node(&ar, &mut st, raw_v, crate::abi::TAG_PRIMARY_BOXED, 2);
        assert_eq!(fact_of(&st.tags, fr_unlisted), u64::MAX);
        assert_eq!(fact_of(&st.tags, raw_v), u64::MAX);

        // End-to-end smf advance over boundary barrier (B_BIFCMP) + matching B_CALL_BIF -> TupleGet.
        let (env_dst, done) = path_check::test_advance_smf_with_bars(
            &mut ar,
            &f,
            &pc,
            &px,
            &mut st,
            vec![(crate::mach_verify::segprod::B_BIFCMP, vec![]), (crate::certcheck_mach::path_check::B_CALL_BIF, vec![fr_term])],
            2,
        );
        assert_eq!(env_dst, fr_term);
        assert!(done); // stops at SsaTerm::Unreachable after TupleGet
        assert_eq!(fact_of(&st.tags, fr_term), crate::abi::TAG_PRIMARY_BOXED);
        assert_eq!(size_of_obj(&st.sizes, fr_term), 2);

        // Mismatched barrier op must stop cleanly without tagging.
        let mut st_bad = MState::new();
        st_bad.terms.push(fr_term);
        let (env_bad, done_bad) = path_check::test_advance_smf_with_bars(
            &mut ar,
            &f,
            &pc,
            &px,
            &mut st_bad,
            vec![(crate::certcheck_mach::path_check::B_CALL_DIRECT, vec![fr_term])],
            2,
        );
        assert_eq!(env_bad, NONE);
        assert!(done_bad);
        assert_eq!(fact_of(&st_bad.tags, fr_term), u64::MAX);
    }

    #[test]
    fn cursor_region_and_write_checks() {
        let mut ar = Arena::new();
        let mut st = MState::new();
        let ctx_val = ar.intern(Node::Val(0));
        let other_val = ar.intern(Node::Val(1));
        st.ctx_slots.push(ctx_val);

        let off_size = ar.intern(Node::Imm(6));
        let off_pos = ar.intern(Node::Imm(14));
        let off_hdr = ar.intern(Node::Imm(-2i64 as u64));
        let off_orig = ar.intern(Node::Imm(22));
        let a_size = ar.intern(Node::Add(ctx_val, off_size));
        let a_pos = ar.intern(Node::Add(ctx_val, off_pos));
        let a_hdr = ar.intern(Node::Add(ctx_val, off_hdr));
        let a_orig = ar.intern(Node::Add(ctx_val, off_orig));
        let a_other = ar.intern(Node::Add(other_val, off_size));

        assert_eq!(region_of(&ar, &st, a_size, 8), RG_CURSOR);
        assert_eq!(region_of(&ar, &st, a_pos, 8), RG_CURSOR);
        assert_eq!(region_of(&ar, &st, a_size, 4), RG_NONE);
        assert_eq!(region_of(&ar, &st, a_hdr, 8), RG_NONE);
        assert_eq!(region_of(&ar, &st, a_orig, 8), RG_NONE);
        assert_eq!(region_of(&ar, &st, a_other, 8), RG_NONE);

        // RG_CURSOR takes precedence over RG_HEAP even if the node is also in terms/tags/sizes.
        st.terms.push(ctx_val);
        st.tags.push((ctx_val, crate::abi::TAG_PRIMARY_BOXED));
        st.sizes.push((ctx_val, 4));
        assert_eq!(region_of(&ar, &st, a_size, 8), RG_CURSOR);
        assert_eq!(region_of(&ar, &st, a_pos, 8), RG_CURSOR);
        assert_eq!(region_of(&ar, &st, a_hdr, 8), RG_HEAP);

        let flag = crate::abi_names::term_layout::MATCH_CTX_FLAG;
        let v_size = ar.intern(Node::Imm(16));
        let v_pos_ok = ar.intern(Node::Imm(flag | 8));
        let v_pos_no_flag = ar.intern(Node::Imm(8));
        let v_delta_ok = ar.intern(Node::Imm(8));
        let v_add_ok = ar.intern(Node::Add(v_pos_ok, v_delta_ok));
        let v_pos_hi = ar.intern(Node::Imm(flag | (flag - 4)));
        let v_add_carry = ar.intern(Node::Add(v_pos_hi, v_delta_ok));

        let w8 = Write { loc: Loc::Mem { addr: a_size, width: 8 }, val: v_size };
        let w4 = Write { loc: Loc::Mem { addr: a_size, width: 4 }, val: v_size };
        assert!(cursor_write_ok(&ar, &st, a_size, v_size, &w8));
        assert!(!cursor_write_ok(&ar, &st, a_size, v_size, &w4));
        assert!(cursor_write_ok(&ar, &st, a_pos, v_pos_ok, &Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_pos_ok }));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_pos_no_flag, &Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_pos_no_flag }));
        assert!(cursor_write_ok(&ar, &st, a_pos, v_add_ok, &Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_add_ok }));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_add_carry, &Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_add_carry }));
        assert!(!cursor_write_ok(&ar, &st, a_orig, v_pos_ok, &Write { loc: Loc::Mem { addr: a_orig, width: 8 }, val: v_pos_ok }));

        // Fail-closed: dynamic `Add(Load(ctx + 14, ep), Imm(delta))` without a dominating
        // `remaining >= delta` guard must be rejected (prevents bit 61 -> 62 carry clearing `MATCH_CTX_FLAG`).
        let load_pos = ar.intern(Node::Load(a_pos, 0));
        let v_load_add = ar.intern(Node::Add(load_pos, v_delta_ok));
        let v_load_add_comm = ar.intern(Node::Add(v_delta_ok, load_pos));
        let v_delta_max = ar.intern(Node::Imm(flag - 1));
        let v_load_add_max = ar.intern(Node::Add(load_pos, v_delta_max));
        let w_load_add = Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_load_add };
        let w_load_add_comm = Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_load_add_comm };
        let w_load_add_max = Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_load_add_max };
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_load_add, &w_load_add));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_load_add_comm, &w_load_add_comm));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_load_add_max, &w_load_add_max));

        // Guarded dynamic advance (`branch_facts` records `Load(ctx + 6, ep) >= 16` from `Ult` not taken).
        let load_size = ar.intern(Node::Load(a_size, 0));
        let v_guard_u64max = ar.intern(Node::Imm(u64::MAX));
        let c_u64max = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Ult), load_size, v_guard_u64max));
        branch_facts(&mut ar, &mut st, c_u64max, false);
        assert!(st.ctx_rem_bounds.is_empty(), "u64::MAX guard must not be recorded");

        let v_guard_16 = ar.intern(Node::Imm(16));
        let c_ult_16 = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Ult), load_size, v_guard_16));
        branch_facts(&mut ar, &mut st, c_ult_16, false);
        assert_eq!(st.ctx_rem_bounds, alloc::vec![(ctx_val, 0, 16)]);
        assert!(cursor_write_ok(&ar, &st, a_pos, v_load_add, &w_load_add));
        assert!(cursor_write_ok(&ar, &st, a_pos, v_load_add_comm, &w_load_add_comm));
        // Insufficient guard (`delta = 24 > 16`) is rejected.
        let v_delta_24 = ar.intern(Node::Imm(24));
        let v_load_add_24 = ar.intern(Node::Add(load_pos, v_delta_24));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_load_add_24, &Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_load_add_24 }));

        // Disjoint stack store does not invalidate the guard.
        st.stack_lo = 64;
        let sp = ar.intern(Node::SpEntry);
        let sp_off = ar.intern(Node::Imm(-8i64 as u64));
        let a_sp = ar.intern(Node::Add(sp, sp_off));
        st.mem.push((a_sp, 8, v_size));
        assert!(cursor_write_ok(&ar, &st, a_pos, v_load_add, &w_load_add));

        let base_mem = st.mem.clone();
        // Same-epoch overwrite of `ctx + 6` invalidates the guard.
        st.mem.push((a_size, 8, v_size));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_load_add, &w_load_add));
        st.mem = base_mem.clone();
        // Same-epoch overwrite of `ctx + 14` invalidates the position load.
        st.mem.push((a_pos, 8, v_pos_ok));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_load_add, &w_load_add));
        st.mem = base_mem.clone();
        // Unknown base write conservatively invalidates the guard (potential alias).
        st.mem.push((a_other, 8, v_size));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_load_add, &w_load_add));
        st.mem = base_mem;

        // Cross-epoch stale position load is rejected even if a bound exists in the new epoch.
        let old_ep_load_pos = load_pos;
        new_epoch(&mut st);
        assert!(st.ctx_rem_bounds.is_empty(), "new_epoch must clear ctx_rem_bounds");
        let load_size_e1 = ar.intern(Node::Load(a_size, 1));
        let c_uge_16_e1 = ar.intern(Node::SetCC(crate::ssa_sym::sym::cond_code(crate::mach::Cond::Uge), load_size_e1, v_guard_16));
        // Stale epoch guard load (`ep = 0 != 1`) is ignored.
        branch_facts(&mut ar, &mut st, c_ult_16, false);
        assert!(st.ctx_rem_bounds.is_empty());
        branch_facts(&mut ar, &mut st, c_uge_16_e1, true);
        assert_eq!(st.ctx_rem_bounds, alloc::vec![(ctx_val, 1, 16)]);
        // Stale epoch position load (`ep = 0 != 1`) is rejected.
        let v_stale_add = ar.intern(Node::Add(old_ep_load_pos, v_delta_ok));
        assert!(!cursor_write_ok(&ar, &st, a_pos, v_stale_add, &Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_stale_add }));
        let load_pos_e1 = ar.intern(Node::Load(a_pos, 1));
        let v_fresh_add = ar.intern(Node::Add(load_pos_e1, v_delta_ok));
        assert!(cursor_write_ok(&ar, &st, a_pos, v_fresh_add, &Write { loc: Loc::Mem { addr: a_pos, width: 8 }, val: v_fresh_add }));

        // `B_PRIM` (`BsStartMatch`) producer key matches `encode::prim_key`.
        let (code, key) = crate::encode::prim_key(&crate::ssa::PrimOp::BsStartMatch);
        assert_eq!(code, 35);
        assert_eq!(key, alloc::vec![35]);
        assert!(path_check::is_bs_start_match_barrier(path_check::B_PRIM, &key));
        assert!(!path_check::is_bs_start_match_barrier(path_check::B_PRIM, &[34]));
        assert!(!path_check::is_bs_start_match_barrier(path_check::B_CALL_BIF, &key));

        // GC retains only live-root ctx_slots (red line 4) and clears ctx_rem_bounds.
        st.ctx_slots.push(other_val);
        st.regs.push((0, ctx_val));
        st.regs.push((1, other_val));
        gc_filter_facts(&ar, &mut st, &[Loc::Reg(0)], &[]);
        assert_eq!(st.ctx_slots, alloc::vec![ctx_val]);
        assert!(st.ctx_rem_bounds.is_empty());
    }
}
