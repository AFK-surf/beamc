//! The symbolic part of the cut-point validator (R2; LV cutsim v0.2 §2, G1 with `EqRel`):
//! every path of a structurally valid `CutCert` (`cut::check_structure`) is run symbolically on
//! both sides, `g` along its blocks and `f` along its walk, and the path is accepted when `f`'s
//! run simulates `g`'s:
//!
//! * **Start state.** At the start cut `(gc, fc)` every value of `f` read before the walk
//!   defines it is `Node::Val(u)` (its value in `f`'s state at the cut), or its constant when
//!   `f` defines it by a constant instruction. A `g` value read before the path defines it is
//!   its constant when `g` defines it by a constant instruction, otherwise `⟦e⟧` of its
//!   `inv.eqs` entry `e` over `f`'s start state, otherwise `f`'s value of the same id.
//! * **Floating rows** (`instr_sym` `Pure`, and `Fallible` with an exit edge) define their
//!   symbols on their own side; they are never paired (allocation and pure computation are
//!   unobservable). A `g` path records, as *literals*, the outcome of every decision it takes:
//!   `(fails, true/false)` for its fallible rows, `(cond, arm == then)` for a `Branch`, the
//!   scrutinee, keys and arm of a `Switch`.
//! * **Decisions of `f`** must follow from the `g` path: every `f` branch arm, fallible
//!   outcome and switch arm of the walk is either decided by a `Bool` constant or is one of the
//!   `g` path's literals (same node, same polarity; for a switch, same scrutinee node, same
//!   kind and keys, same arm). So on every execution taking the `g` path, `f` takes the walk.
//! * **Barriers** (every other row except the markers `Line` / `RedsCheck` / `HeapCheck`,
//!   which are stutters on both sides) are paired in order: same shape modulo block ids and
//!   value ids (`shape::same_instr_shape` on edge-erased copies), equal operand symbols, the
//!   same outcome (both take their exception / failure edge, or neither); the values they
//!   define get one fresh symbol per position, shared by both sides. Both sides run the same
//!   number of barriers.
//! * **End.** `PathEnd::Exit`: both last blocks end in exit terminators of the same shape whose
//!   operand symbols are equal. `PathEnd::Block` / `SelfTail`: the end edges bind the target
//!   blocks' parameters (`SelfTail`: `f`'s self tail call binds `f` block 0's), then every
//!   non-constant value live into the `g` end cut has the symbol its invariant entry (or the
//!   same id) denotes over `f`'s end state.
//! * **Entry.** At the entry cut `(0, 0)` the invariant maps `g`'s parameters to `f`'s
//!   positionally (both are the function's arguments).
//! * **Availability** (checked once per cut, statically): every `f` value an invariant entry
//!   refers to, and the `f` value of every unlisted live `g` value, is defined at the start of
//!   the cut's `f` block on every path (a parameter of that block, a constant, or its
//!   definition dominates the block in the segment graph, `verify::avail_at_entry`), with the
//!   same value type as the `g` value for `Val` / `Const` / unlisted entries.
//!
//! R2 denotes `ValExpr::Val`, `Const` and `Pure`; `UnboxI64` / `BoxI64` / `UnboxF64` /
//! `BoxF64` / `TupleField` / `MatchCtx` need the representation lemmas and facts of R4 and are
//! rejected (`REJECT_EXPR`).
//!
//! A `g` path is acyclic (every reachable cycle of `g` passes through a cut), so `g`'s
//! environment is single-assignment along it; an `f` walk may repeat blocks (unroll), and a
//! later definition replaces the earlier one in `f`'s environment, as in `f`'s execution.

#![allow(
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::slow_vector_initialization,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::collapsible_match
)]

use super::cut::{block_edges, find_cut, is_exit, CutCert, Leaf, PathCert, PathEnd, ValExpr};
use super::shape::{same_instr_shape, same_term_shape};
use super::{REJECT_SIZE, VALID};
use crate::ssa::verify::{avail_at_entry, avail_info, instr_defs, instr_edge, instr_uses, term_uses, AvailInfo};
use crate::ssa::{BlockId, SsaFunction, SsaInstr, SsaTerm, SwitchKey, SwitchKind, ValId};
use crate::ssa_sym::ssa::{instr_sym, Kind};
use crate::ssa_sym::sym::{Arena, Node, NONE};
use alloc::vec::Vec;

/// A live `g` value or an invariant entry refers to an `f` value not available at the cut's
/// `f` block (or of another type).
pub const REJECT_AVAIL: u8 = 18;
/// An invariant entry uses a `ValExpr` R2 does not denote, or a `Const` of a non-constant.
pub const REJECT_EXPR: u8 = 19;
/// The barriers of the two sides differ (count, shape, operands or outcome).
pub const REJECT_SYNC: u8 = 20;
/// A decision of the `f` walk does not follow from the `g` path.
pub const REJECT_DECIDE: u8 = 21;
/// The relation at the end of a path fails (end cut invariant, or exit terminators).
pub const REJECT_END: u8 = 22;
/// The entry cut's invariant does not map `g`'s parameters to `f`'s.
pub const REJECT_ENTRY: u8 = 23;
/// A row's operand has no symbol (an undefined value: `verify_code` rules this out).
pub const REJECT_UNDEF: u8 = 24;

/// Arena size after which the arena is cleared between two paths.
const ARENA_SOFT_LIMIT: usize = 1 << 16;

/// A side's symbolic environment.
struct Env {
    /// `ValId → Sym` for values defined (or looked up) on the current path, `NONE` otherwise.
    env: Vec<u32>,
    touched: Vec<u32>,
    /// `(block, row)` of the constant instruction defining a value, `(NONE, NONE)` otherwise.
    konst: Vec<(u32, u32)>,
}

fn env_new(fun: &SsaFunction) -> Env {
    let n = fun.val_types.len();
    let mut konst: Vec<(u32, u32)> = Vec::new();
    konst.resize(n, (NONE, NONE));
    let mut b = 0;
    while b < fun.blocks.len() {
        let mut k = 0;
        while k < fun.blocks[b].instrs.len() {
            let ins = &fun.blocks[b].instrs[k];
            if super::is_const(ins) {
                let mut d: Vec<ValId> = Vec::new();
                instr_defs(ins, &mut d);
                if d.len() == 1 && (d[0].0 as usize) < n {
                    konst[d[0].0 as usize] = (b as u32, k as u32);
                }
            }
            k += 1;
        }
        b += 1;
    }
    let mut env: Vec<u32> = Vec::new();
    env.resize(n, NONE);
    Env { env, touched: Vec::new(), konst }
}

fn env_set(s: &mut Env, v: u32, sym: u32) {
    let i = v as usize;
    if i < s.env.len() {
        if s.env[i] == NONE {
            s.touched.push(v);
        }
        s.env[i] = sym;
    }
}

fn env_reset(s: &mut Env) {
    let mut i = 0;
    while i < s.touched.len() {
        s.env[s.touched[i] as usize] = NONE;
        i += 1;
    }
    s.touched = Vec::new();
}

fn is_konst(s: &Env, v: u32) -> bool {
    (v as usize) < s.konst.len() && s.konst[v as usize].0 != NONE
}

fn konst_sym(ar: &mut Arena, fun: &SsaFunction, s: &Env, v: u32) -> u32 {
    let (b, k) = s.konst[v as usize];
    super::const_sym(ar, fun, &fun.blocks[b as usize].instrs[k as usize])
}

/// `f`'s symbol of `u` at the current point of the walk.
fn f_sym(ar: &mut Arena, f: &SsaFunction, sf: &Env, u: u32) -> u32 {
    let i = u as usize;
    if i >= sf.env.len() {
        NONE
    } else if sf.env[i] != NONE {
        sf.env[i]
    } else if is_konst(sf, u) {
        konst_sym(ar, f, sf, u)
    } else {
        ar.intern(Node::Val(u))
    }
}

/// `⟦e⟧` over `f`'s current state (`NONE`: not denoted in R2).
fn denote(ar: &mut Arena, f: &SsaFunction, sf: &Env, c: &CutCert, e: &ValExpr) -> u32 {
    match e {
        ValExpr::Val(u) => f_sym(ar, f, sf, *u),
        ValExpr::Const(u) => {
            if is_konst(sf, *u) {
                konst_sym(ar, f, sf, *u)
            } else {
                NONE
            }
        }
        ValExpr::Pure(n) => denote_pure(ar, f, sf, c, *n as usize),
        _ => NONE,
    }
}

fn leaf_sym(ar: &mut Arena, f: &SsaFunction, sf: &Env, built: &[u32], l: &Leaf) -> u32 {
    match l {
        Leaf::FVal(u) => f_sym(ar, f, sf, *u),
        Leaf::Node(k) => built[*k as usize],
        Leaf::Int(i) => ar.intern(Node::Int(*i)),
        Leaf::Absent => NONE,
    }
}

/// Node `n` of `c.pure` (its leaves refer to earlier nodes only: `cut::inv_ok`).
fn denote_pure(ar: &mut Arena, f: &SsaFunction, sf: &Env, c: &CutCert, n: usize) -> u32 {
    let mut built: Vec<u32> = Vec::with_capacity(n + 1);
    let mut k = 0;
    while k <= n {
        let p = &c.pure[k];
        let a = leaf_sym(ar, f, sf, &built, &p.a);
        let b = leaf_sym(ar, f, sf, &built, &p.b);
        let s = if a == NONE && !matches!(p.a, Leaf::Absent) {
            NONE
        } else {
            ar.intern(Node::Op(p.op, a, b))
        };
        built.push(s);
        k += 1;
    }
    built[n]
}

/// Entry `i` of `inv.eqs` for `g` value `v`, or `NONE`.
fn find_eq(eqs: &[(u32, ValExpr)], v: u32) -> u32 {
    let mut lo = 0;
    let mut hi = eqs.len();
    let mut found = NONE;
    while lo < hi && found == NONE {
        let mid = lo + (hi - lo) / 2;
        if eqs[mid].0 == v {
            found = mid as u32;
        } else if eqs[mid].0 < v {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    found
}

/// The symbol cut `ci`'s invariant gives `g` value `v` over `f`'s current state.
fn inv_sym(ar: &mut Arena, f: &SsaFunction, sf: &Env, c: &CutCert, ci: usize, v: u32) -> u32 {
    let k = find_eq(&c.inv[ci].eqs, v);
    if k == NONE {
        f_sym(ar, f, sf, v)
    } else {
        denote(ar, f, sf, c, &c.inv[ci].eqs[k as usize].1)
    }
}

/// `g`'s symbol of `v` on a path that started at cut `ci`.
fn g_sym(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, v: u32) -> u32 {
    let i = v as usize;
    if i >= st.sg.env.len() {
        NONE
    } else if st.sg.env[i] != NONE {
        st.sg.env[i]
    } else if is_konst(&st.sg, v) {
        konst_sym(ar, g, &st.sg, v)
    } else {
        // Read before the path defines it: live into the start cut (`live`), related by the
        // invariant to `f`'s start state (`f`'s environment is still empty while `g` runs).
        let s = if has_sorted(&st.live[ci], v) { inv_sym(ar, f, &st.sf, c, ci, v) } else { NONE };
        env_set(&mut st.sg, v, s);
        s
    }
}

fn has_sorted(xs: &[u32], v: u32) -> bool {
    let mut lo = 0;
    let mut hi = xs.len();
    let mut found = false;
    while lo < hi && !found {
        let mid = lo + (hi - lo) / 2;
        if xs[mid] == v {
            found = true;
        } else if xs[mid] < v {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    found
}

/// A barrier run by `g`: the row, its operand symbols, its outcome and the fresh symbols of
/// its results.
struct Bar {
    block: u32,
    row: u32,
    args: Vec<u32>,
    raised: bool,
    outs: Vec<u32>,
}

/// A switch decision of the `g` path.
struct SwLit {
    scrut: u32,
    block: u32,
    arm: u32,
}

/// Per-validation state.
struct St {
    sf: Env,
    sg: Env,
    /// Sorted non-constant `g` values live into each cut's `g` block (parallel to `cuts`).
    live: Vec<Vec<u32>>,
    lits: Vec<(u32, bool)>,
    sws: Vec<SwLit>,
    bars: Vec<Bar>,
    /// Next `g` barrier the `f` walk must pair with.
    next_bar: usize,
}

/// How a block's run left it.
enum Out {
    /// Along a terminator edge into `target` with argument symbols.
    Edge(u32, Vec<u32>),
    /// Along a row's failure / exception edge into `target` (no arguments).
    Fail(u32),
    /// Through the exit arm (the terminator returns, raises, tail-calls or is unreachable).
    Exit,
    /// Rejected with this code.
    Bad(u8),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    G,
    F,
}

fn sym_of(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, role: Role, v: u32) -> u32 {
    match role {
        Role::G => g_sym(ar, f, g, st, c, ci, v),
        Role::F => f_sym(ar, f, &st.sf, v),
    }
}

fn syms_of(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, role: Role, vs: &[ValId]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::with_capacity(vs.len());
    let mut i = 0;
    while i < vs.len() {
        out.push(sym_of(ar, f, g, st, c, ci, role, vs[i].0));
        i += 1;
    }
    out
}

fn any_none(xs: &[u32]) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < xs.len() {
        if xs[i] == NONE {
            found = true;
        }
        i += 1;
    }
    found
}

fn set_sym(st: &mut St, role: Role, v: u32, s: u32) {
    match role {
        Role::G => env_set(&mut st.sg, v, s),
        Role::F => env_set(&mut st.sf, v, s),
    }
}

/// `g` records the literal; `f` must find it decided.
fn literal(ar: &Arena, st: &mut St, role: Role, cond: u32, holds: bool) -> bool {
    match role {
        Role::G => {
            st.lits.push((cond, holds));
            true
        }
        Role::F => decided(ar, st, cond, holds),
    }
}

fn decided(ar: &Arena, st: &St, cond: u32, holds: bool) -> bool {
    let by_const = match ar.get(cond) {
        Node::BoolC(b) => b == holds,
        _ => false,
    };
    let mut found = by_const;
    let mut i = 0;
    while i < st.lits.len() && !found {
        if st.lits[i].0 == cond && st.lits[i].1 == holds {
            found = true;
        }
        i += 1;
    }
    found
}

/// A copy of `ins` with its failure / exception edge (if any) redirected to block 0, for shape
/// comparison modulo block ids.
fn erase_edge(ins: &SsaInstr) -> SsaInstr {
    let mut x = ins.clone();
    match &mut x {
        SsaInstr::UnboxI64 { fail, .. } | SsaInstr::IntDiv { fail, .. } | SsaInstr::IntRem { fail, .. } => {
            *fail = BlockId(0);
        }
        SsaInstr::Add { overflow, .. } | SsaInstr::Sub { overflow, .. } | SsaInstr::Mul { overflow, .. } => {
            if overflow.is_some() {
                *overflow = Some(BlockId(0));
            }
        }
        SsaInstr::CallDirect { exc, .. }
        | SsaInstr::CallBif { exc, .. }
        | SsaInstr::CallApply { exc, .. }
        | SsaInstr::CallFun { exc, .. } => {
            if exc.is_some() {
                *exc = Some(BlockId(0));
            }
        }
        SsaInstr::RecvWait { timeout_bb, .. } => {
            if timeout_bb.is_some() {
                *timeout_bb = Some(BlockId(0));
            }
        }
        SsaInstr::Prim { fail, .. } => {
            if fail.is_some() {
                *fail = Some(BlockId(0));
            }
        }
        _ => {}
    }
    x
}

/// A barrier of the current side: `g` records it and gives its results fresh symbols; `f`
/// pairs it with `g`'s next barrier and takes over that barrier's symbols.
fn barrier(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    role: Role,
    b: usize,
    k: usize,
    args: Vec<u32>,
    raised: bool,
) -> u8 {
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let ins = &fun.blocks[b].instrs[k];
    let mut defs: Vec<ValId> = Vec::new();
    instr_defs(ins, &mut defs);
    match role {
        Role::G => {
            let mut outs: Vec<u32> = Vec::with_capacity(defs.len());
            let mut d = 0;
            while d < defs.len() {
                let o = ar.fresh();
                outs.push(o);
                if !raised {
                    env_set(&mut st.sg, defs[d].0, o);
                }
                d += 1;
            }
            st.bars.push(Bar { block: b as u32, row: k as u32, args, raised, outs });
            VALID
        }
        Role::F => {
            let i = st.next_bar;
            if i >= st.bars.len() {
                return REJECT_SYNC;
            }
            st.next_bar += 1;
            let gb = &st.bars[i];
            let gins = &g.blocks[gb.block as usize].instrs[gb.row as usize];
            if gb.raised != raised
                || gb.args != args
                || gb.outs.len() != defs.len()
                || !same_instr_shape(&erase_edge(ins), &erase_edge(gins))
            {
                return REJECT_SYNC;
            }
            let mut d = 0;
            while d < defs.len() {
                if !raised {
                    env_set(&mut st.sf, defs[d].0, st.bars[i].outs[d]);
                }
                d += 1;
            }
            VALID
        }
    }
}

/// Run block `b` of the current side, leaving through arm `arm`.
fn run_block(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    c: &CutCert,
    ci: usize,
    role: Role,
    b: usize,
    arm: u32,
) -> Out {
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let blk = &fun.blocks[b];
    let mut code = VALID;
    let mut out = Out::Bad(REJECT_UNDEF);
    let mut left = false;
    // Index of the next failure edge among the block's rows (arm numbering).
    let mut edge_no: u32 = 0;
    let mut k = 0;
    while k < blk.instrs.len() && code == VALID && !left {
        let ins = &blk.instrs[k];
        let edge = instr_edge(ins);
        let takes = match edge {
            Some(_) => edge_no == arm,
            None => false,
        };
        if edge.is_some() {
            edge_no += 1;
        }
        let mut uses: Vec<ValId> = Vec::new();
        instr_uses(ins, &mut uses);
        let args = syms_of(ar, f, g, st, c, ci, role, &uses);
        if any_none(&args) {
            code = REJECT_UNDEF;
        } else {
            let s = instr_sym(ar, fun, ins, &args);
            let floating = match s.kind {
                Kind::Pure => s.exit.is_none() && s.fails == NONE && s.defs.len() == 1 && s.defs[0].1 != NONE,
                Kind::Fallible => s.exit.is_some() && s.fails != NONE && s.defs.len() == 1 && s.defs[0].1 != NONE,
                _ => false,
            };
            if s.kind == Kind::Marker && edge.is_none() {
                // Stutter on both sides.
            } else if floating {
                if s.fails != NONE {
                    if !literal(ar, st, role, s.fails, takes) {
                        code = REJECT_DECIDE;
                    }
                }
                if code == VALID {
                    if takes {
                        left = true;
                    } else {
                        set_sym(st, role, s.defs[0].0 .0, s.defs[0].1);
                    }
                }
            } else {
                code = barrier(ar, f, g, st, role, b, k, args, takes);
                if takes {
                    left = true;
                }
            }
            if left && code == VALID {
                out = match edge {
                    Some(t) => Out::Fail(t.0),
                    None => Out::Bad(REJECT_UNDEF),
                };
            }
        }
        k += 1;
    }
    if code != VALID {
        return Out::Bad(code);
    }
    if left {
        return out;
    }
    run_term(ar, f, g, st, c, ci, role, &blk.term, arm - edge_no)
}

fn run_term(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    c: &CutCert,
    ci: usize,
    role: Role,
    t: &SsaTerm,
    arm: u32,
) -> Out {
    match t {
        SsaTerm::Jump { target, args } => {
            let a = syms_of(ar, f, g, st, c, ci, role, args);
            if any_none(&a) {
                Out::Bad(REJECT_UNDEF)
            } else {
                Out::Edge(target.0, a)
            }
        }
        SsaTerm::Branch { cond, then_bb, then_args, else_bb, else_args } => {
            let cs = sym_of(ar, f, g, st, c, ci, role, cond.0);
            let (tgt, args) = if arm == 0 { (then_bb.0, then_args) } else { (else_bb.0, else_args) };
            let a = syms_of(ar, f, g, st, c, ci, role, args);
            if cs == NONE || any_none(&a) {
                Out::Bad(REJECT_UNDEF)
            } else if !literal(ar, st, role, cs, arm == 0) {
                Out::Bad(REJECT_DECIDE)
            } else {
                Out::Edge(tgt, a)
            }
        }
        SsaTerm::Switch { val, cases, default, default_args, .. } => {
            let vs = sym_of(ar, f, g, st, c, ci, role, val.0);
            let (tgt, args) = if (arm as usize) < cases.len() {
                (cases[arm as usize].target.0, &cases[arm as usize].args)
            } else {
                (default.0, default_args)
            };
            let a = syms_of(ar, f, g, st, c, ci, role, args);
            if vs == NONE || any_none(&a) {
                Out::Bad(REJECT_UNDEF)
            } else if !switch_literal(g, st, role, t, vs, arm) {
                Out::Bad(REJECT_DECIDE)
            } else {
                Out::Edge(tgt, a)
            }
        }
        _ => Out::Exit,
    }
}

fn switch_literal(g: &SsaFunction, st: &mut St, role: Role, t: &SsaTerm, scrut: u32, arm: u32) -> bool {
    match role {
        Role::G => {
            // `g`'s block is recorded by the caller through `cur_block`.
            st.sws.push(SwLit { scrut, block: NONE, arm });
            true
        }
        Role::F => {
            let mut found = false;
            let mut i = 0;
            while i < st.sws.len() && !found {
                let w = &st.sws[i];
                if w.scrut == scrut && w.arm == arm && w.block != NONE {
                    found = same_switch(t, &g.blocks[w.block as usize].term);
                }
                i += 1;
            }
            found
        }
    }
}

fn kind_code(k: SwitchKind) -> u8 {
    match k {
        SwitchKind::Exact => 0,
        SwitchKind::TupleArity => 1,
    }
}

fn same_key(a: SwitchKey, b: SwitchKey) -> bool {
    match (a, b) {
        (SwitchKey::Small(x), SwitchKey::Small(y)) => x == y,
        (SwitchKey::Atom(x), SwitchKey::Atom(y)) => x == y,
        _ => false,
    }
}

/// Same switch kind and the same keys in the same order (targets and arguments aside).
fn same_switch(a: &SsaTerm, b: &SsaTerm) -> bool {
    match (a, b) {
        (SsaTerm::Switch { kind: ka, cases: ca, .. }, SsaTerm::Switch { kind: kb, cases: cb, .. }) => {
            let mut same = kind_code(*ka) == kind_code(*kb) && ca.len() == cb.len();
            let mut i = 0;
            while same && i < ca.len() {
                if !same_key(ca[i].key, cb[i].key) {
                    same = false;
                }
                i += 1;
            }
            same
        }
        _ => false,
    }
}

/// Bind `fun` block `b`'s parameters to `args` on the current side.
fn bind(fun: &SsaFunction, st: &mut St, role: Role, b: usize, args: &[u32]) -> u8 {
    let ps = &fun.blocks[b].params;
    if ps.len() != args.len() {
        return REJECT_UNDEF;
    }
    let mut i = 0;
    while i < ps.len() {
        set_sym(st, role, ps[i].0, args[i]);
        i += 1;
    }
    VALID
}

/// Run one side along `blocks` / `arms`; returns how the last block was left. Interior edges
/// bind the next block's parameters.
fn run_side(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    c: &CutCert,
    ci: usize,
    role: Role,
    blocks: &[u32],
    arms: &[u32],
) -> Out {
    let fun = match role {
        Role::G => g,
        Role::F => f,
    };
    let mut last = Out::Bad(REJECT_UNDEF);
    let mut i = 0;
    let mut stop = false;
    while i < blocks.len() && !stop {
        let b = blocks[i] as usize;
        let n_sw = st.sws.len();
        let o = run_block(ar, f, g, st, c, ci, role, b, arms[i]);
        // Tag the switch literal `g` just recorded with its block.
        if role == Role::G && st.sws.len() > n_sw {
            st.sws[n_sw].block = b as u32;
        }
        if i + 1 < blocks.len() {
            match &o {
                Out::Edge(_, a) => {
                    let code = bind(fun, st, role, blocks[i + 1] as usize, a);
                    if code != VALID {
                        last = Out::Bad(code);
                        stop = true;
                    }
                }
                Out::Fail(_) => {}
                _ => {
                    last = o;
                    stop = true;
                }
            }
        } else {
            last = o;
        }
        i += 1;
    }
    last
}

/// The `f` values `e` refers to are available at `f` block `fb` (and, for `Val` / `Const`, of
/// `g` value `v`'s type).
fn expr_avail(f: &SsaFunction, g: &SsaFunction, av: &AvailInfo, sf: &Env, c: &CutCert, fb: usize, v: u32, e: &ValExpr) -> u8 {
    match e {
        ValExpr::Val(u) => {
            if f.val_types[*u as usize] != g.val_types[v as usize] {
                REJECT_AVAIL
            } else if f_avail(f, av, sf, fb, *u) {
                VALID
            } else {
                REJECT_AVAIL
            }
        }
        ValExpr::Const(u) => {
            if is_konst(sf, *u) && f.val_types[*u as usize] == g.val_types[v as usize] {
                VALID
            } else {
                REJECT_EXPR
            }
        }
        ValExpr::Pure(n) => {
            let mut code = VALID;
            let mut k = 0;
            while k <= *n as usize && code == VALID {
                code = leaf_avail(f, av, sf, fb, &c.pure[k].a);
                if code == VALID {
                    code = leaf_avail(f, av, sf, fb, &c.pure[k].b);
                }
                k += 1;
            }
            code
        }
        _ => REJECT_EXPR,
    }
}

fn leaf_avail(f: &SsaFunction, av: &AvailInfo, sf: &Env, fb: usize, l: &Leaf) -> u8 {
    match l {
        Leaf::FVal(u) => {
            if f_avail(f, av, sf, fb, *u) {
                VALID
            } else {
                REJECT_AVAIL
            }
        }
        _ => VALID,
    }
}

fn f_avail(f: &SsaFunction, av: &AvailInfo, sf: &Env, fb: usize, u: u32) -> bool {
    if is_konst(sf, u) {
        return true;
    }
    let ps = &f.blocks[fb].params;
    let mut found = false;
    let mut i = 0;
    while i < ps.len() {
        if ps[i].0 == u {
            found = true;
        }
        i += 1;
    }
    found || avail_at_entry(av, ValId(u), fb)
}

/// Static checks of every cut (module docs, Availability).
fn cuts_avail(f: &SsaFunction, g: &SsaFunction, av: &AvailInfo, st: &St, c: &CutCert) -> u8 {
    let mut code = VALID;
    let mut i = 0;
    while i < c.cuts.len() && code == VALID {
        let fb = c.cuts[i].1 as usize;
        let eqs = &c.inv[i].eqs;
        let mut k = 0;
        while k < eqs.len() && code == VALID {
            code = expr_avail(f, g, av, &st.sf, c, fb, eqs[k].0, &eqs[k].1);
            k += 1;
        }
        let live = &st.live[i];
        k = 0;
        while k < live.len() && code == VALID {
            let v = live[k];
            if find_eq(eqs, v) == NONE {
                if (v as usize) >= f.val_types.len()
                    || f.val_types[v as usize] != g.val_types[v as usize]
                    || !f_avail(f, av, &st.sf, fb, v)
                {
                    code = REJECT_AVAIL;
                }
            }
            k += 1;
        }
        i += 1;
    }
    code
}

/// Sorted non-constant `g` values live into each cut's `g` block: for every use outside its
/// definition's block, a backward walk over reachable predecessors up to the defining block.
fn live_at_cuts(g: &SsaFunction, sg: &Env, c: &CutCert) -> Vec<Vec<u32>> {
    let nb = g.blocks.len();
    let nv = g.val_types.len();
    // Definition block of every value.
    let mut defb: Vec<u32> = Vec::new();
    defb.resize(nv, NONE);
    // Block parameters are bound on entry: live into their own block when used there.
    let mut param: Vec<bool> = Vec::new();
    param.resize(nv, false);
    let mut b = 0;
    while b < nb {
        let blk = &g.blocks[b];
        let mut i = 0;
        while i < blk.params.len() {
            if (blk.params[i].0 as usize) < nv {
                defb[blk.params[i].0 as usize] = b as u32;
                param[blk.params[i].0 as usize] = true;
            }
            i += 1;
        }
        let mut k = 0;
        while k < blk.instrs.len() {
            let mut d: Vec<ValId> = Vec::new();
            instr_defs(&blk.instrs[k], &mut d);
            i = 0;
            while i < d.len() {
                if (d[i].0 as usize) < nv {
                    defb[d[i].0 as usize] = b as u32;
                }
                i += 1;
            }
            k += 1;
        }
        b += 1;
    }
    // Reachability and predecessors.
    let mut edges: Vec<Vec<u32>> = Vec::with_capacity(nb);
    b = 0;
    while b < nb {
        edges.push(block_edges(&g.blocks[b]));
        b += 1;
    }
    let mut reach: Vec<bool> = Vec::new();
    reach.resize(nb, false);
    let mut work: Vec<u32> = Vec::new();
    if nb > 0 {
        reach[0] = true;
        work.push(0);
    }
    let mut w = 0;
    while w < work.len() {
        let x = work[w] as usize;
        let mut e = 0;
        while e < edges[x].len() {
            let t = edges[x][e] as usize;
            if t < nb && !reach[t] {
                reach[t] = true;
                work.push(t as u32);
            }
            e += 1;
        }
        w += 1;
    }
    let mut npred: Vec<u32> = Vec::new();
    npred.resize(nb + 1, 0);
    b = 0;
    while b < nb {
        if reach[b] {
            let mut e = 0;
            while e < edges[b].len() {
                let t = edges[b][e] as usize;
                if t < nb {
                    npred[t + 1] += 1;
                }
                e += 1;
            }
        }
        b += 1;
    }
    b = 0;
    while b < nb {
        npred[b + 1] += npred[b];
        b += 1;
    }
    let mut fill: Vec<u32> = npred.clone();
    let mut preds: Vec<u32> = Vec::new();
    preds.resize(npred[nb] as usize, 0);
    b = 0;
    while b < nb {
        if reach[b] {
            let mut e = 0;
            while e < edges[b].len() {
                let t = edges[b][e] as usize;
                if t < nb {
                    preds[fill[t] as usize] = b as u32;
                    fill[t] += 1;
                }
                e += 1;
            }
        }
        b += 1;
    }
    // Uses outside the defining block, bucketed by value.
    let mut ucount: Vec<u32> = Vec::new();
    ucount.resize(nv + 1, 0);
    let mut upairs: Vec<(u32, u32)> = Vec::new();
    b = 0;
    while b < nb {
        if reach[b] {
            let blk = &g.blocks[b];
            let mut us: Vec<ValId> = Vec::new();
            let mut k = 0;
            while k < blk.instrs.len() {
                instr_uses(&blk.instrs[k], &mut us);
                k += 1;
            }
            term_uses(&blk.term, &mut us);
            let mut i = 0;
            while i < us.len() {
                let v = us[i].0 as usize;
                if v < nv && (defb[v] != b as u32 || param[v]) && !is_konst(sg, v as u32) {
                    ucount[v + 1] += 1;
                    upairs.push((v as u32, b as u32));
                }
                i += 1;
            }
        }
        b += 1;
    }
    let mut v = 0;
    while v < nv {
        ucount[v + 1] += ucount[v];
        v += 1;
    }
    let mut ufill: Vec<u32> = ucount.clone();
    let mut ublocks: Vec<u32> = Vec::new();
    ublocks.resize(upairs.len(), 0);
    let mut i = 0;
    while i < upairs.len() {
        let (x, y) = upairs[i];
        ublocks[ufill[x as usize] as usize] = y;
        ufill[x as usize] += 1;
        i += 1;
    }
    let mut cut_of: Vec<u32> = Vec::new();
    cut_of.resize(nb, NONE);
    i = 0;
    while i < c.cuts.len() {
        cut_of[c.cuts[i].0 as usize] = i as u32;
        i += 1;
    }
    let mut live: Vec<Vec<u32>> = Vec::with_capacity(c.cuts.len());
    i = 0;
    while i < c.cuts.len() {
        live.push(Vec::new());
        i += 1;
    }
    let mut stamp: Vec<u32> = Vec::new();
    stamp.resize(nb, NONE);
    v = 0;
    while v < nv {
        let mut stack: Vec<u32> = Vec::new();
        let mut j = ucount[v] as usize;
        while j < ucount[v + 1] as usize {
            stack.push(ublocks[j]);
            j += 1;
        }
        let mut sp = stack.len();
        while sp > 0 {
            sp -= 1;
            let x = stack[sp] as usize;
            let at_def = x as u32 == defb[v];
            if (!at_def || param[v]) && stamp[x] != v as u32 {
                stamp[x] = v as u32;
                if cut_of[x] != NONE {
                    live[cut_of[x] as usize].push(v as u32);
                }
                // A parameter's defining block binds it: no further back.
                let mut p = if at_def { npred[x + 1] as usize } else { npred[x] as usize };
                while p < npred[x + 1] as usize {
                    if sp < stack.len() {
                        stack[sp] = preds[p];
                    } else {
                        stack.push(preds[p]);
                    }
                    sp += 1;
                    p += 1;
                }
            }
        }
        v += 1;
    }
    live
}

/// The entry cut maps `g`'s parameters to `f`'s, positionally.
fn entry_ok(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &St, c: &CutCert) -> u8 {
    let ci = find_cut(&c.cuts, 0);
    if ci == NONE || f.blocks.is_empty() || g.blocks.is_empty() {
        return REJECT_ENTRY;
    }
    let gp = &g.blocks[0].params;
    let fp = &f.blocks[0].params;
    if gp.len() != fp.len() {
        return REJECT_ENTRY;
    }
    let mut code = VALID;
    let mut i = 0;
    while i < gp.len() && code == VALID {
        let v = gp[i].0;
        if has_sorted(&st.live[ci as usize], v) {
            let want = ar.intern(Node::Val(fp[i].0));
            let got = inv_sym(ar, f, &st.sf, c, ci as usize, v);
            if got != want {
                code = REJECT_ENTRY;
            }
        }
        i += 1;
    }
    code
}

/// The `f` side's end of a path into a cut: bind the end block's parameters.
fn f_end(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, p: &PathCert, o: Out) -> u8 {
    match p.end {
        PathEnd::Block(fb) => match o {
            Out::Edge(_, a) => bind(f, st, Role::F, fb as usize, &a),
            Out::Fail(_) => VALID,
            Out::Bad(x) => x,
            Out::Exit => REJECT_END,
        },
        PathEnd::SelfTail => match o {
            Out::Exit => {
                let last = p.f_blocks[p.f_blocks.len() - 1] as usize;
                match &f.blocks[last].term {
                    SsaTerm::TailCallDirect { args, .. } => {
                        let a = syms_of(ar, f, g, st, c, ci, Role::F, args);
                        if any_none(&a) {
                            REJECT_UNDEF
                        } else {
                            bind(f, st, Role::F, 0, &a)
                        }
                    }
                    _ => REJECT_END,
                }
            }
            Out::Bad(x) => x,
            _ => REJECT_END,
        },
        PathEnd::Exit | PathEnd::Infeasible => REJECT_END,
    }
}

/// Check one path (module docs).
fn path(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, p: &PathCert) -> u8 {
    if p.end == PathEnd::Infeasible {
        return super::cut::REJECT_INFEASIBLE;
    }
    let ci = find_cut(&c.cuts, p.g_blocks[0]) as usize;
    st.lits = Vec::new();
    st.sws = Vec::new();
    st.bars = Vec::new();
    st.next_bar = 0;
    let go = run_side(ar, f, g, st, c, ci, Role::G, &p.g_blocks, &p.g_arms);
    if let Out::Bad(x) = go {
        return x;
    }
    // `g`'s end edge binds the end cut's parameters.
    let gl = p.g_blocks[p.g_blocks.len() - 1];
    let mut code = VALID;
    let mut end_cut = NONE;
    match &go {
        Out::Edge(t, a) => {
            end_cut = find_cut(&c.cuts, *t);
            code = bind(g, st, Role::G, *t as usize, a);
        }
        Out::Fail(t) => end_cut = find_cut(&c.cuts, *t),
        _ => {}
    }
    if code != VALID {
        return code;
    }
    let fo = if p.f_blocks.is_empty() {
        // Stutter: `f` stays at the start of its block.
        Out::Fail(NONE)
    } else {
        run_side(ar, f, g, st, c, ci, Role::F, &p.f_blocks, &p.f_arms)
    };
    if let Out::Bad(x) = fo {
        return x;
    }
    if st.next_bar != st.bars.len() {
        return REJECT_SYNC;
    }
    match p.end {
        PathEnd::Exit => {
            let fl = p.f_blocks[p.f_blocks.len() - 1] as usize;
            exit_ok(ar, f, g, st, c, ci, &f.blocks[fl].term, &g.blocks[gl as usize].term, &go, &fo)
        }
        _ => {
            if end_cut == NONE {
                return REJECT_END;
            }
            code = f_end(ar, f, g, st, c, ci, p, fo);
            if code != VALID {
                return code;
            }
            inv_end(ar, f, g, st, c, ci, end_cut as usize)
        }
    }
}

fn exit_ok(
    ar: &mut Arena,
    f: &SsaFunction,
    g: &SsaFunction,
    st: &mut St,
    c: &CutCert,
    ci: usize,
    tf: &SsaTerm,
    tg: &SsaTerm,
    go: &Out,
    fo: &Out,
) -> u8 {
    let both = match (go, fo) {
        (Out::Exit, Out::Exit) => true,
        _ => false,
    };
    if !both || !is_exit(tf) || !is_exit(tg) || !same_term_shape(tf, tg) {
        return REJECT_END;
    }
    let mut uf: Vec<ValId> = Vec::new();
    let mut ug: Vec<ValId> = Vec::new();
    term_uses(tf, &mut uf);
    term_uses(tg, &mut ug);
    let sf = syms_of(ar, f, g, st, c, ci, Role::F, &uf);
    let sg = syms_of(ar, f, g, st, c, ci, Role::G, &ug);
    if any_none(&sf) || sf != sg {
        REJECT_END
    } else {
        VALID
    }
}

/// Every non-constant `g` value live into end cut `ei` has the symbol its invariant gives over
/// `f`'s end state.
fn inv_end(ar: &mut Arena, f: &SsaFunction, g: &SsaFunction, st: &mut St, c: &CutCert, ci: usize, ei: usize) -> u8 {
    let mut code = VALID;
    let mut k = 0;
    while k < st.live[ei].len() && code == VALID {
        let v = st.live[ei][k];
        let gs = g_sym(ar, f, g, st, c, ci, v);
        let want = inv_sym(ar, f, &st.sf, c, ei, v);
        if gs == NONE || want == NONE || gs != want {
            code = REJECT_END;
        }
        k += 1;
    }
    code
}

/// The symbolic part (module docs) on a structurally valid certificate: `VALID` or a reject
/// code.
pub fn check_paths(f: &SsaFunction, g: &SsaFunction, c: &CutCert) -> u8 {
    let av = match avail_info(f) {
        Some(a) => a,
        None => return super::REJECT_VERIFY,
    };
    let sf = env_new(f);
    let sg = env_new(g);
    let live = live_at_cuts(g, &sg, c);
    let mut st = St { sf, sg, live, lits: Vec::new(), sws: Vec::new(), bars: Vec::new(), next_bar: 0 };
    let mut code = cuts_avail(f, g, &av, &st, c);
    let mut ar = Arena::new();
    if code == VALID {
        code = entry_ok(&mut ar, f, g, &st, c);
    }
    let mut p = 0;
    while p < c.paths.len() && code == VALID {
        env_reset(&mut st.sf);
        env_reset(&mut st.sg);
        code = path(&mut ar, f, g, &mut st, c, &c.paths[p]);
        // An overflowed arena answers 0 for every new node: never accept on it.
        if ar.overflow {
            code = REJECT_SIZE;
        }
        if ar.nodes.len() > ARENA_SOFT_LIMIT {
            ar.clear();
        }
        p += 1;
    }
    if ar.overflow {
        code = REJECT_SIZE;
    }
    code
}
