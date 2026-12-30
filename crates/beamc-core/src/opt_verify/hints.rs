//! Route B v1 hints (spec r3 §4, r4): the correspondence a CFG-changing pass invocation creates,
//! recovered from the pass's input and output by `derive`, so
//! that `opt_verify` can check the output against the input without searching.
//!
//! Hints are **untrusted**: the validator checks every claim a hint makes, and a wrong or
//! missing hint can only make it reject (keep the pass's input), never accept a wrong output.
//! They therefore need no proof; they exist only to keep validation linear.
//!
//! Conventions:
//! * Block ids are `BlockId.0` of the function the field names: `f` is the pass input, `g` the
//!   output. Value ids likewise (`ValId.0`). `NONE` (`u32::MAX`) means "no counterpart".
//! * Vectors are dense arenas indexed by the `g` id where the field says so, otherwise lists in
//!   ascending order of their first field (binary-searchable, no maps: Aeneas subset).
//! * A pass that records nothing it changed has an empty hint and the validator uses the
//!   same-CFG path (`validate_same_cfg`).

use alloc::vec::Vec;

pub const NONE: u32 = u32::MAX;

/// For every block of `g`, the block of `f` it corresponds to (`NONE`: new block, which a hint
/// below must explain), and the iteration / version it represents (0 for an unchanged block).
/// Recorded for every CFG-changing pass (derived after the fact, `derive`): merge_blocks, remove_unreachable, unroll, spec_loops,
/// licm (preheaders), tco (loop entry).
pub struct BlockMap {
    /// Indexed by `g` block id.
    pub source: Vec<u32>,
    /// Indexed by `g` block id; currently always 0 (an unroll group's iterations share one
    /// block, see `ValueMap.copy`; spec_loops' generic version is a separate function, see
    /// `ResumeFnHint`).
    pub copy: Vec<u32>,
}

/// For every value of `g` defined in a copied block, the value of `f` it is a copy of (same
/// representation unless `ReprMap` says otherwise), or that is equal to (spec_loops' preheader
/// rebox `ob = BoxI64(UnboxI64(v))` -> `v`). Indexed by `g` value id; `NONE` for values that
/// keep their id or are new (a constant, a hoisted copy, a shadow listed in `ReprMap`).
pub struct ValueMap {
    pub source: Vec<u32>,
    /// Indexed by `g` value id: the unroll iteration (`0..factor`) the copy belongs to, else 0
    /// (all iterations of an unroll group share one block, so `BlockMap.copy` cannot say it).
    pub copy: Vec<u32>,
}

/// One instruction moved without being changed (licm hoist, sink, bsm `bs_start_match` hoist).
/// `from_*` index `f`, `to_*` index `g`; listed in ascending `(to_block, to_index)` order.
pub struct Moved {
    pub from_block: u32,
    pub from_index: u32,
    pub to_block: u32,
    pub to_index: u32,
}

pub struct PointMap {
    pub moved: Vec<Moved>,
}

/// An instruction of `g` with no counterpart in `f` (tco's `RedsCheck { cost: 1 }` before a
/// former self tail call, spec_loops' `BsGetPosition` at the top of the header, ...).
/// Ascending by `(block, index)` of `g`.
pub struct Inserted {
    pub block: u32,
    pub index: u32,
}

/// bsm `hoist_starts`: `f` block `header` instruction `from_index` (`m = BsStartMatch(c)`,
/// `c` its param `param_index`) is gone from `g`; `m` is replaced by `c`, and every in-edge whose
/// argument at `param_index` was not already a match context got a fresh
/// `new_val = BsStartMatch(arg)` appended to its (`Jump`) predecessor and carries `new_val`
/// instead. `copies` are `(g pred block, g index, new_val)`, ascending by pred.
pub struct EdgeHoist {
    pub header: u32,
    pub from_index: u32,
    pub param_index: u32,
    pub copies: Vec<(u32, u32, u32)>,
}

/// tco: `g` block 0 is new (fresh params, `Jump header(params)`), `g` block `header` is `f`
/// block 0, every other block keeps its id; each former self `TailCallDirect(args)` is a
/// `Jump header(args)` (arguments match the header's params by position), possibly after an
/// `Inserted` `RedsCheck { cost: 1 }`.
pub struct TcoHint {
    pub header: u32,
}

/// Representation change of one value (unbox_ints / unbox_floats / spec_loops shadows /
/// sroa_phis): `g`'s `shadow` holds the unboxed form of `f`'s `value`.
pub struct Repr {
    pub value: u32,
    pub shadow: u32,
    /// 1: `I64` shadow of a fixnum `Term`; 2: `F64` shadow of a float `Term`;
    /// 3: tuple element `index` of an aggregate (sroa_phis, `index` below).
    pub kind: u8,
    pub index: u32,
}

pub struct ReprMap {
    /// Ascending by `shadow`.
    pub reprs: Vec<Repr>,
}

/// A deoptimization edge of `g` (spec_loops `D`, `P_fail`; unroll `D4`): taking it resumes the
/// source at the start of `f` block `resume_block` (the loop header) with its parameters bound
/// to `args` (values of `g`, boxed back where `ReprMap` says so).
pub struct Resume {
    pub deopt_block: u32,
    pub resume_block: u32,
    pub args: Vec<u32>,
}

pub struct ResumeMap {
    /// Ascending by `deopt_block`.
    pub resumes: Vec<Resume>,
}

/// Unroll (`spec::unroll_counted`): `g` group header `group_header` runs `factor` iterations of
/// `f` loop `source_header` per trip; group blocks are in `BlockMap` with `copy` = iteration.
/// Reassociated reductions (`tree_sum`) are listed so the validator can apply the wrapping
/// associativity rule (lead ruling W) instead of matching the sequential chain.
pub struct UnrollHint {
    pub group_header: u32,
    pub source_header: u32,
    pub factor: u32,
    /// Index of the counter among the header params; per-iteration step (signed); the value
    /// the counter is compared with in `f`; the group guard's bound; counting down?
    /// (Integer loops; the validator recomputes and checks the guard from these.)
    pub counter_param: u32,
    pub step: i64,
    pub exit_value: i64,
    pub group_limit: i64,
    pub descending: bool,
    /// Binary-match loops (`bs_ctx_param != NONE`): the context param, bits consumed per
    /// iteration, the header's `bs_ensure_at_least(bits, unit)`.
    pub bs_ctx_param: u32,
    pub bs_step: u64,
    pub bs_bits: u64,
    pub bs_unit: u64,
    /// `g` values that are a reassociated sum of the iteration addends of `f` value `source`
    /// (one per reduction): `(g value, f value)`, ascending by `g` value.
    pub reductions: Vec<(u32, u32)>,
}

/// spec_loops' generic version is a new function `func` (the resume function `g_H`): its block
/// `i` is a copy of `f` block `block_source[i]` (`NONE` for its entry, which jumps to the copy of
/// the header, and for the `Unreachable` target of restarted contexts). Its params are fresh
/// copies of the header params (by position) followed by the `f` values `outer`; the header
/// params at indices `restarted_ctx` arrive as bitstring tails and are re-started.
/// Every other value id is shared with `f`.
pub struct ResumeFnHint {
    pub func: u32,
    pub block_source: Vec<u32>,
    pub outer: Vec<u32>,
    pub restarted_ctx: Vec<u32>,
}

/// `merge_blocks`: `g` block `into` is `f` block `into` with the instructions of `f` block
/// `from` appended at index `at` (its terminator taken over); `g` block `from` is left empty
/// (`Unreachable`, no params), and `from`'s params are replaced by the jump arguments of
/// `into` everywhere. A chain `a <- b <- c` is two entries with the same `into`.
/// Ascending by `(into, at)`; at most one entry per `from` (bounded by the block count).
pub struct Merge {
    pub into: u32,
    pub from: u32,
    pub at: u32,
}

/// Everything one validated pass invocation may emit. Fields a pass does not use stay empty.
pub struct Hints {
    pub blocks: BlockMap,
    pub values: ValueMap,
    pub points: PointMap,
    pub reprs: ReprMap,
    pub resumes: ResumeMap,
    pub unroll: Vec<UnrollHint>,
    pub merges: Vec<Merge>,
    pub inserted: Vec<Inserted>,
    pub edge_hoists: Vec<EdgeHoist>,
    pub tco: Vec<TcoHint>,
    pub resume_fns: Vec<ResumeFnHint>,
}

impl Hints {
    /// The empty hint (same-CFG passes; also the identity of every field).
    pub fn empty() -> Hints {
        Hints {
            blocks: BlockMap { source: Vec::new(), copy: Vec::new() },
            values: ValueMap { source: Vec::new(), copy: Vec::new() },
            points: PointMap { moved: Vec::new() },
            reprs: ReprMap { reprs: Vec::new() },
            resumes: ResumeMap { resumes: Vec::new() },
            unroll: Vec::new(),
            merges: Vec::new(),
            inserted: Vec::new(),
            edge_hoists: Vec::new(),
            tco: Vec::new(),
            resume_fns: Vec::new(),
        }
    }
}
