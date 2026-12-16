//! Certificate format of the small checker (E⁺, engine plan P1; interface draft r1+, 12-11).
//!
//! Engines (`opt_verify::sim`, the Mach segment engine) are untrusted generators: on accept they
//! emit a `Cert`; the certified build trusts only the small checker's verdict on it. This module
//! holds the data only; the checker is `certcheck`.
//!
//! The SSA → SSA types of Front K's cut-point validator (`opt_verify::cut`: `CutCert`,
//! `PathCert`, `CutInv`, `PathEnd`, `ValExpr`, `PureNode`, `Leaf`) are the shared core and are
//! re-exported here; the E⁺ extensions are defined here.

pub use crate::opt_verify::cut::{CutCert, CutInv, Leaf, PathCert, PathEnd, PureNode, ValExpr};
use alloc::vec::Vec;

/// A src or tgt step that needs a decision (`LitKind` of the literal that justifies it).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LitKind {
    /// A fallible row's outcome (fails / does not fail); a passed raising barrier is a
    /// `Fails` literal with polarity `false`.
    Fails,
    /// A `Branch` terminator's condition.
    Cond,
    /// A `Switch` terminator's arm.
    Switch(u32),
}

/// How one decision of a path is justified.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    /// The condition node is a constant.
    Const,
    /// The tgt literal at `step` (kind `kind`, `polarity`), by equal normalized condition nodes,
    /// or `negated`: the opposite polarity of the complementary compare.
    FromTgt {
        step: u32,
        kind: LitKind,
        polarity: bool,
        negated: bool,
    },
    /// Owed exit: an undecided src fallible row runs as not failing because the later row
    /// `discharged_at` of the same block fails into the same block `target`.
    Owed { target: u32, discharged_at: u32 },
    /// Start contract fact `fact`.
    FromFact { fact: u32 },
    /// Start contract eq `eq` (`MatchCtx(x)` ⇒ ¬`Fails(BS_START, x)`).
    FromContract { eq: u32 },
    /// Decided by a checker rule (BS_START on a live ctx).
    Resume,
    /// Reserved (G5 path facts); rejected.
    FromPath,
    /// SSA → Mach: the src condition is decided by the tgt literal at segment step `step` (a
    /// `Branch` condition or a fallible step's failure predicate, resolved) through word rule
    /// `rule` (`W_*`, L2 rule table, B3), whose premises are `PathExt.word_premises[first ..
    /// first + count]`. The checker matches the rule's shape against the two nodes and checks
    /// each premise; it searches nothing.
    FromTgtWord { step: u32, rule: u16, first: u32, count: u32 },
    /// SSA → Mach, DERIVE (`RULES.md` "DERIVE"): the src condition is concluded by the
    /// derivation `PathExt.derive_steps[first .. first + count]`, replayed over the path's fact
    /// set of the epoch of the target literal at `step` (`lit_ep_of`).
    Derive { step: u32, first: u32, count: u32 },
    /// SSA → Mach, the src fork (`RULES.md` "DERIVE" §6), at a src `Branch` only: the checker
    /// walks both arms (pure rows only) to block `merge`, the `c` arm's decisions first, then the
    /// `¬c` arm's, all from this same decision list; the walk goes on at `merge`.
    Fork { merge: u32 },
}

/// A premise of a word rule (SSA → Mach).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordPremise {
    /// Start contract fact `fact` (`CutInv.facts` index).
    Fact { fact: u32 },
    /// The tgt literal at segment step `step` of this path with polarity `polarity`.
    TgtLit { step: u32, polarity: bool },
    /// An earlier src decision of this path (index into `PathExt.decisions`).
    Decided { index: u32 },
}

/// A Mach location of a cut contract (SSA → Mach). Memory locations are 8-byte words.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum MachLoc {
    /// Register `r` (the producer's numbering: GPR hardware number, FPR `32 + n`).
    Reg(u32),
    /// Frame word at `SpEntry + off` (`off % 8 == 0`, `-frame_size <= off < 0`).
    Slot(i32),
    /// Process-context word at `Ctx + off` (a frozen `abi` x-register / field offset).
    CtxWord(u32),
}

/// Lane of a Mach location's meaning (`LaneRepr`).
pub const LANE_TERM: u8 = 0;
pub const LANE_I64: u8 = 1;
pub const LANE_F64: u8 = 2;
pub const LANE_BOOL: u8 = 3;
pub const LANE_MATCH_CTX: u8 = 4;

/// What a Mach location holds at a cut (SSA → Mach).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LocMeaning {
    /// `LaneRepr lane` of `⟦e⟧` (normal form).
    Val { lane: u8, e: ValExpr },
    /// The callee-saved register's word at function entry (not saved by this frame).
    EntryWord { reg: u32 },
}

/// An SSA-side boolean the flags at a cut decide.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoolMeaning {
    /// The truth of a Bool-lane expression.
    Expr(ValExpr),
}

/// Machine state carried across a cut (SSA → Mach; all empty for SSA → SSA).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachCarry {
    /// The frame is live: `sp = SpEntry - frame_size` (else `sp = SpEntry`).
    pub frame_live: bool,
    /// `Jcc cond` right after the cut equals the meaning; `None`: flags clobbered.
    pub flags: Option<(u8, BoolMeaning)>,
    /// A RedsCheck retired without its decrement / the budget ran out.
    pub reds_owed: bool,
    pub must_yield: bool,
}

/// A contract claim; only `IsCtx(v)` (`σ(v) = .matchCtx a ∧ heap[a]?.isSome`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Claim {
    IsCtx(u32),
}

/// E⁺ extension of a cut's relation (parallel to `CutCert.inv`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContractExt {
    /// SSA → SSA: copy roots `(p, a)` (`p`'s only in-edge is a `Jump` passing `a`).
    /// SSA → Mach: `(location id, eqs row)` further locations holding an `eqs` row's meaning.
    pub copies: Vec<(u32, u32)>,
    pub claims: Vec<Claim>,
    /// Pending ctxs `(vf, vg)`, sorted (g started, f not).
    pub pending: Vec<(u32, u32)>,
    /// SSA → SSA: src values available at the cut's src block (sorted), checked by one linear
    /// pass over the segment graph.
    pub avail: Vec<u32>,
    /// SSA → SSA: non-constant tgt values live into the cut's tgt block (sorted). The checker
    /// rejects a path that reads a tgt value neither defined on the path nor listed here, and
    /// checks every listed value at the end of every path into the cut.
    pub live: Vec<u32>,
    pub mach: MachCarry,
    /// SSA → Mach: what each listed location holds at the cut (sorted by location, no
    /// duplicate). A location not listed holds nothing the path may rely on.
    pub mach_locs: Vec<(MachLoc, LocMeaning)>,
}

/// E⁺ extension of a path (parallel to `CutCert.paths`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathExt {
    /// Barrier pairs `(tgt step, src step)`, strictly increasing on both sides.
    pub pairs: Vec<(u32, u32)>,
    /// The src decisions in walk order.
    pub decisions: Vec<Decision>,
    /// Tgt-side decisions `(tgt step, d)`; `d` is `FromTgt` (earlier step), `FromFact` or
    /// `FromContract`.
    pub tgt_decisions: Vec<(u32, Decision)>,
    /// `PathEnd::Infeasible`: the start contract fact the failure contradicts.
    pub infeasible_fact: u32,
    /// SSA → Mach: premises of the path's `FromTgtWord` decisions.
    pub word_premises: Vec<WordPremise>,
    /// SSA → Mach: the steps of the path's `Derive` decisions.
    pub derive_steps: Vec<crate::certcheck_derive::Step>,
}

/// A certificate: the cut-point certificate plus its E⁺ extensions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cert {
    pub cut: CutCert,
    pub contracts: Vec<ContractExt>,
    pub paths: Vec<PathExt>,
    /// Rank of each cut (parallel to `CutCert.cuts`): every path whose src walk is empty ends
    /// at a cut of strictly lower rank than its start (`SelfTail` ends at the entry cut), so no
    /// cycle of cuts is made only of such paths. The generator computes it as the longest chain
    /// of empty-src-walk paths; the checker only compares (LV ③, `RouteB/CutRank.lean`).
    pub cut_rank: Vec<u32>,
}

/// Work budget factor: the checker charges every path its blocks' rows + terminators on both
/// sides *before* walking it, and rejects once the total exceeds
/// `MAX_WORK_FACTOR × (rows + blocks of f and g)`. 64 = the next power of two above the repo
/// corpus maximum of work / size (identity certificates, 13,260 functions, 12-11: p50 1.36,
/// p99 3.25, max 35.55, none over 64; V2 12-11); the Lean `Sound` theorem does not mention it
/// (over budget only rejects).
pub const MAX_WORK_FACTOR: u64 = 64;
