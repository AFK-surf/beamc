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
//!   except (`Gc`) the frame slots it keeps as roots / `kept`.
//! * **Gc** (one-sided): a root or `kept` location keeps its node when the node is a value-layer
//!   node (`Node::Val` and the value constants denote "the representation in the current heap",
//!   so they survive relocation); every other location becomes fresh.
//!
//! The walk follows the certificate's branch choices (`PathCert.g_arms`: 0 = `then`, 1 = `else`)
//! and stops at each event the path checker must see (`Ev`): a barrier (its arguments resolved;
//! the caller pairs it and rebinds its writes), a branch literal, a `Gc`, the end.

#![allow(
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::too_many_arguments,
    clippy::collapsible_else_if,
    clippy::collapsible_if,
    clippy::new_without_default,
    clippy::ptr_arg
)]

use crate::mach::AluOp;
use crate::opt_verify::seg::{Loc, SegEnd, Segment, StepKind, Write};
use crate::ssa_sym::sym::{Arena, Node, NONE};
use alloc::vec::Vec;

/// `Opaque` code of a branch condition on flags that are not a compare (`Add` flags, clobbered
/// flags): `Opaque(OPQ_FLAGS_COND, Imm(c), flags)`.
pub const OPQ_FLAGS_COND: u32 = 0xF1A6;
/// `Opaque` code of a non-8-byte memory read with no write to resolve it:
/// `Opaque(OPQ_LOAD_NARROW + w, addr, Imm(epoch))`.
pub const OPQ_LOAD_NARROW: u32 = 0x10AD_0000;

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
}

impl MState {
    pub fn new() -> MState {
        MState {
            regs: Vec::new(),
            flags: NONE,
            mem: Vec::new(),
            epoch: 0,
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

/// The node register `r` holds; a register the path never bound gets a fresh node (recorded,
/// so two reads agree).
pub fn reg_get(ar: &mut Arena, st: &mut MState, r: u32) -> u32 {
    let i = find_reg(&st.regs, r);
    if i < st.regs.len() && st.regs[i].0 == r {
        st.regs[i].1
    } else {
        let x = ar.fresh();
        st.regs.insert(i, (r, x));
        x
    }
}

pub fn reg_set(st: &mut MState, r: u32, x: u32) {
    let i = find_reg(&st.regs, r);
    if i < st.regs.len() && st.regs[i].0 == r {
        st.regs[i].1 = x;
    } else {
        st.regs.insert(i, (r, x));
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

fn is_region(ar: &Arena, b: u32) -> bool {
    match ar.get(b) {
        Node::SpEntry => true,
        Node::Ctx => true,
        _ => false,
    }
}

/// Are `[a, a + wa)` and `[b, b + wb)` provably disjoint (same base and disjoint offsets, or
/// two different region bases)?
pub fn disjoint(ar: &Arena, a: u32, wa: u8, b: u32, wb: u8) -> bool {
    let (ba, ka) = base_off(ar, a);
    let (bb, kb) = base_off(ar, b);
    if ba == bb {
        ka.wrapping_add(wa as i64) <= kb || kb.wrapping_add(wb as i64) <= ka
    } else {
        is_region(ar, ba) && is_region(ar, bb)
    }
}

/// The value of `width` bytes at `addr` (both already resolved) in `st`: the latest equal write,
/// else the epoch's entry memory; `NONE` when a write in between may alias it.
pub fn mem_read(ar: &mut Arena, st: &MState, addr: u32, width: u8) -> u32 {
    let mut i = st.mem.len();
    let mut out = NONE;
    let mut done = false;
    while i > 0 && !done {
        i -= 1;
        let (a, w, v) = st.mem[i];
        if (a == addr || base_off(ar, a) == base_off(ar, addr)) && w == width {
            out = v;
            done = true;
        } else if !disjoint(ar, a, w, addr, width) {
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
    memo.insert(i, (x, r));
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
        Node::InMem(a, _) => [a, NONE, NONE],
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
    match n {
        Node::InReg(r) => reg_get(ar, st, r),
        Node::InFlags => {
            if st.flags == NONE {
                st.flags = ar.fresh();
            }
            st.flags
        }
        Node::InMem(a, w) => mem_read(ar, st, m(memo, a), w),
        Node::SetCC(c, a, b) => {
            // `SetCC(c, InFlags, InFlags)`: a branch on the flags before the step.
            let fa = ar.get(a) == Node::InFlags && ar.get(b) == Node::InFlags;
            if fa {
                let fl = m(memo, a);
                match ar.get(fl) {
                    Node::Sub(p, q) => ar.intern(Node::SetCC(c, p, q)),
                    _ => {
                        let ci = ar.imm(c as u64);
                        ar.intern(Node::Opaque(OPQ_FLAGS_COND, ci, fl))
                    }
                }
            } else {
                ar.intern(Node::SetCC(c, m(memo, a), m(memo, b)))
            }
        }
        Node::Op(o, a, b) => ar.intern(Node::Op(o, m(memo, a), m(memo, b))),
        Node::Fails(o, a, b) => ar.intern(Node::Fails(o, m(memo, a), m(memo, b))),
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
        Node::Opaque(o, a, b) => ar.intern(Node::Opaque(o, m(memo, a), m(memo, b))),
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
        _ => subst(ar, st, n),
    }
}

/// Apply a step's writes: every value is resolved in the state before the step, then all are
/// written (`NONE`: clobber to a fresh node). `false` when a value cannot be resolved.
pub fn apply_writes(ar: &mut Arena, st: &mut MState, ws: &[Write]) -> bool {
    let mut vals: Vec<u32> = Vec::new();
    let mut addrs: Vec<u32> = Vec::new();
    let mut ok = true;
    let mut i = 0;
    while i < ws.len() && ok {
        let v = if ws[i].val == NONE {
            ar.fresh()
        } else if ws[i].loc == Loc::Flags {
            subst_flags(ar, st, ws[i].val)
        } else {
            subst(ar, st, ws[i].val)
        };
        let a = match &ws[i].loc {
            Loc::Mem { addr, .. } => subst(ar, st, *addr),
            _ => 0,
        };
        if v == NONE || a == NONE {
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
    st.epoch += 1;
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

fn loc_in(ls: &[Loc], l: &Loc) -> bool {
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

/// A one-sided GC step: roots and `kept` locations keep value-layer nodes, every other
/// register and the flags become fresh; frame slots among roots / `kept` carry over into the new
/// epoch, every other write is dropped. `false` when a root's address cannot be resolved.
pub fn apply_gc(ar: &mut Arena, st: &mut MState, roots: &[Loc], kept: &[Loc]) -> bool {
    let mut ok = true;
    // Memory roots, resolved before the epoch changes.
    let mut carry: Vec<(u32, u8, u32)> = Vec::new();
    let mut i = 0;
    while i < roots.len() + kept.len() && ok {
        let l = if i < roots.len() { &roots[i] } else { &kept[i - roots.len()] };
        if let Loc::Mem { addr, width } = l {
            let a = subst(ar, st, *addr);
            if a == NONE {
                ok = false;
            } else {
                let v = mem_read(ar, st, a, *width);
                if v == NONE {
                    ok = false;
                } else if is_value_node(ar, v) || i >= roots.len() {
                    carry.push((a, *width, v));
                }
            }
        }
        i += 1;
    }
    let mut r = 0;
    while r < st.regs.len() {
        let l = Loc::Reg(st.regs[r].0);
        let keep = (loc_in(roots, &l) && is_value_node(ar, st.regs[r].1)) || loc_in(kept, &l);
        if !keep {
            st.regs[r].1 = ar.fresh();
        }
        r += 1;
    }
    st.flags = NONE;
    new_epoch(st);
    st.mem = carry;
    ok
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
            if any_none(&a) {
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
                StepKind::Barrier { op, imm, args } => {
                    let a = resolve_all(ar, st, args);
                    if any_none(&a) {
                        ev = Ev::Bad(CM_ALIAS);
                    } else {
                        ev = Ev::Barrier { step: i, op: *op, imm: imm.clone(), args: a };
                    }
                    running = false;
                }
                StepKind::Gc { roots, kept, .. } => {
                    if !apply_gc(ar, st, roots, kept) {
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
                            cur.step = if taken { *then_step } else { *else_step };
                        }
                    }
                    running = false;
                }
                StepKind::End => {
                    match end_of(s, i) {
                        Some(e) => match resolve_end(ar, st, &e) {
                            Some(r) => ev = Ev::End { step: i, end: r },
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

/// Finish barrier step `step` after pairing: its writes take the shared result nodes `results`
/// (one per non-clobber write, in order; clobbers become fresh on this side only), then a new
/// epoch starts. `false` when the counts differ.
pub fn finish_barrier(ar: &mut Arena, s: &Segment, st: &mut MState, step: u32, results: &[u32], cur: &mut Cursor) -> bool {
    let stp = &s.steps[step as usize];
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
        // Barrier writes go to registers / flags (results are fresh shared nodes, no leaves);
        // memory written by the callee is covered by the new epoch.
        new_epoch(st);
        let mut j = 0;
        while j < ws.len() && ok {
            let v = if ws[j].val == NONE { ar.fresh() } else { ws[j].val };
            match &ws[j].loc {
                Loc::Reg(r) => reg_set(st, *r, v),
                Loc::Flags => st.flags = v,
                Loc::Mem { .. } => ok = false,
            }
            j += 1;
        }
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

    fn step(kind: StepKind, writes: Vec<Write>, next: u32) -> SymStep {
        SymStep { kind, writes, fails: NONE, exit: NONE, next }
    }

    #[test]
    fn read_then_write_and_flags_compare() {
        let mut ar = Arena::new();
        let r0 = ar.intern(Node::InReg(0));
        let r1 = ar.intern(Node::InReg(1));
        let sum = ar.intern(Node::Add(r0, r1));
        let cmp = ar.intern(Node::Sub(r0, r1));
        let fl = ar.intern(Node::InFlags);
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
        ar.intern(Node::InReg(2))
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
        // ctx is a different region: read of entry memory.
        let l = mem_read(&mut ar, &st, c8, 8);
        assert_eq!(ar.get(l), Node::Load(c8, 0));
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
    fn gc_keeps_value_roots_only() {
        let mut ar = Arena::new();
        let v = ar.val(5);
        let w = ar.intern(Node::Load(v, 0));
        let mut st = MState::new();
        reg_set(&mut st, 0, v);
        reg_set(&mut st, 1, w);
        reg_set(&mut st, 2, v);
        assert!(apply_gc(&mut ar, &mut st, &[Loc::Reg(0), Loc::Reg(1)], &[]));
        assert_eq!(reg_get(&mut ar, &mut st, 0), v);
        assert_ne!(reg_get(&mut ar, &mut st, 1), w);
        assert_ne!(reg_get(&mut ar, &mut st, 2), v);
        assert_eq!(st.epoch, 1);
    }

    #[test]
    fn barrier_rebinds_results_and_opens_epoch() {
        let mut ar = Arena::new();
        let r0 = ar.intern(Node::InReg(0));
        let s = Segment {
            steps: alloc::vec![
                step(StepKind::Barrier { op: 7, imm: alloc::vec![1], args: alloc::vec![r0] }, alloc::vec![Write { loc: Loc::Reg(0), val: 0 }, Write { loc: Loc::Reg(3), val: NONE }], 1),
                step(StepKind::End, alloc::vec![], NONE),
            ],
            ends: alloc::vec![(1, SegEnd::Return { vals: alloc::vec![r0] })],
        };
        let a = ar.val(1);
        let mut st = MState::new();
        reg_set(&mut st, 0, a);
        st.mem.push((a, 8, a));
        let mut cur = Cursor { step: 0, choice: 0 };
        let ev = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        assert_eq!(ev, Ev::Barrier { step: 0, op: 7, imm: alloc::vec![1], args: alloc::vec![a] });
        let res = ar.fresh();
        assert!(finish_barrier(&mut ar, &s, &mut st, 0, &[res], &mut cur));
        assert!(st.mem.is_empty());
        let ev2 = next_event(&mut ar, &s, &mut st, &[], &mut cur);
        assert_eq!(ev2, Ev::End { step: 1, end: SegEnd::Return { vals: alloc::vec![res] } });
        assert!(!finish_barrier(&mut ar, &s, &mut st, 0, &[], &mut Cursor { step: 0, choice: 0 }));
    }
}
