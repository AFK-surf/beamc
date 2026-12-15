//! Hash-consed symbolic expressions shared by the translation validators (`mach_verify`:
//! SSA → Mach, `opt_verify`: SSA → SSA).
//!
//! Two layers live in one arena. *Value* nodes (`Val`, `Int`, `AtomC`, `NilC`, `FloatC`,
//! `LitC`, `Op`, `Fails`) denote `FullVal`-level values and predicates and are what
//! `ssa_sym::ssa` produces; they carry no representation assumption. *Word* nodes (`Imm`,
//! `Add`…`SetCC`, `Load`, machine leaves) denote 64-bit machine words and are only built by
//! `mach_verify`, whose rule table relates the two (`Val(v)` is shared: as a word it is the
//! representation of `v` in the current heap).
//!
//! Every node lives in one flat arena (`Vec<Node>`); structurally equal nodes get the same
//! index through an open-addressing table on `Vec<u32>` (linear probing, power-of-two size,
//! doubled at 50 % load). Lookup and insertion cost O(1) expected per probe sequence; the
//! arena is bounded by `MAX_NODES` per function (exceeding it is reported as "uncovered").
//!
//! Additions and subtractions are kept in a canonical affine form: `Add(x, y)` with
//! `x <= y` (node index order) for non-constant operands, and every constant pulled out to
//! a single outer `Add(t, Imm(c))`, so `(b - 15) + a`, `(a - 15) + b` and `a + b - 15`
//! are one node.

// Aeneas-subset style (`AGENTS.md`): explicit index loops and comparisons instead of
// closures, iterator adapters, `Range::contains` or `swap`.
#![allow(
    clippy::manual_range_contains,
    clippy::manual_swap,
    clippy::manual_map,
    clippy::unnecessary_map_or,
    clippy::new_without_default,
    clippy::vec_init_then_push,
    clippy::ptr_arg,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::collapsible_else_if,
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::identity_op,
    clippy::len_zero,
    clippy::if_same_then_else
)]

use crate::mach::{AluOp, Cond, ShiftOp};
use alloc::vec::Vec;

/// Hard per-function bound on symbolic nodes.
pub const MAX_NODES: usize = 1 << 20;
/// Hard bound on the operands of one affine sum.
const MAX_TERMS: usize = 16;

pub const NONE: u32 = u32::MAX;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Node {
    /// SSA value `v` (as a word: its representation in the current heap).
    Val(u32),
    /// Value-level term constants: small integer, atom, `[]`, boxed float bits, literal-pool node.
    Int(i64),
    AtomC(u32),
    NilC,
    FloatC(u64),
    LitC(u32),
    /// Typed unboxed constants (A1): `Int`/`FloatC` above denote boxed terms only; these
    /// denote `.i64 n`, `.bool b` and `.f64 bits`, so hash-consing never equates values of
    /// different lane types.
    I64C(i64),
    BoolC(bool),
    F64C(u64),
    /// Value-level operation `op` (`ssa_sym::ssa::OP_*`) of up to two operands (`NONE` when
    /// absent); a third immediate parameter (tuple index…) is folded into `op`'s operand `b`
    /// as an `Int` node.
    Op(u16, u32, u32),
    /// Failure predicate of the partial operation `op` on its operands.
    Fails(u16, u32, u32),
    Imm(u64),
    /// A word nothing is known about (distinct per id).
    Fresh(u32),
    /// Value of the stack pointer at function entry.
    SpEntry,
    /// Pinned registers at function entry (`ctx`, `reds`, `heap`) and callee-saved register
    /// `i` at entry (`Csr(i)`, canonical CSR index).
    Ctx,
    Csr(u8),
    /// Returned word `k` of call `c` (before its exception check resolves).
    CallRet(u32, u8),
    /// `ctx.exc_class` after call `c`.
    CallExc(u32),
    Add(u32, u32),
    Sub(u32, u32),
    And(u32, u32),
    Or(u32, u32),
    Xor(u32, u32),
    Mul(u32, u32),
    /// Shift `shift_code(op)` of `a` by `k` (codes, not `mach::ShiftOp`: the Opt slice that
    /// extracts this type must not translate the Mach enums the Encode slice owns).
    Shift(u8, u32, u8),
    /// 64-bit load from `addr` in heap epoch `e` (objects never change until a GC moves them).
    Load(u32, u32),
    /// `boolWord(cond(a, b))`.
    SetCC(u8, u32, u32),
    /// Address of literal-pool node `n` / x-entry of function `n` / `beamc_xret`.
    Literal(u32),
    XEntry(u32),
    XRet,
    PrimDesc(u32),
    /// Any other operation of a word (float ops, byte swaps, loads by index, division).
    Opaque(u32, u32, u32),
}

pub struct Arena {
    pub nodes: Vec<Node>,
    table: Vec<u32>,
    fresh: u32,
    /// Set once `MAX_NODES` is reached; from then on `intern`/`fresh` return node 0, so node
    /// equality means nothing. **Every caller must check it before trusting any result** and
    /// treat the function as not validated (`mach_verify` counts it as uncovered).
    pub overflow: bool,
}

fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(23)
}

/// Code of a condition in `Node::SetCC`. Codes must stay pairwise distinct (injective):
/// hash-consing equality of two `SetCC` nodes is equality of their conditions.
pub fn cond_code(c: Cond) -> u8 {
    match c {
        Cond::Eq => 0,
        Cond::Ne => 1,
        Cond::Lt => 2,
        Cond::Le => 3,
        Cond::Gt => 4,
        Cond::Ge => 5,
        Cond::Ult => 6,
        Cond::Ule => 7,
        Cond::Ugt => 8,
        Cond::Uge => 9,
        Cond::Ovf => 10,
        Cond::NoOvf => 11,
        Cond::MulOvf => 12,
        Cond::Unord => 13,
        Cond::Ord => 14,
    }
}

/// Code of a shift in `Node::Shift` (pairwise distinct, as `cond_code`).
pub fn shift_code(s: ShiftOp) -> u8 {
    match s {
        ShiftOp::Shl => 0,
        ShiftOp::Sar => 1,
        ShiftOp::Shr => 2,
    }
}

fn hash_node(n: &Node) -> u64 {
    match *n {
        Node::Val(v) => mix(1, v as u64),
        Node::Int(i) => mix(23, i as u64),
        Node::AtomC(a) => mix(24, a as u64),
        Node::NilC => 25,
        Node::FloatC(b) => mix(26, b),
        Node::LitC(n) => mix(27, n as u64),
        Node::I64C(i) => mix(30, i as u64),
        Node::BoolC(b) => mix(31, b as u64),
        Node::F64C(b) => mix(32, b),
        Node::Op(o, a, b) => mix(mix(mix(28, o as u64), a as u64), b as u64),
        Node::Fails(o, a, b) => mix(mix(mix(29, o as u64), a as u64), b as u64),
        Node::Imm(c) => mix(2, c),
        Node::Fresh(i) => mix(3, i as u64),
        Node::SpEntry => 4,
        Node::Ctx => 5,
        Node::Csr(i) => mix(6, i as u64),
        Node::CallRet(c, k) => mix(mix(7, c as u64), k as u64),
        Node::CallExc(c) => mix(8, c as u64),
        Node::Add(a, b) => mix(mix(9, a as u64), b as u64),
        Node::Sub(a, b) => mix(mix(10, a as u64), b as u64),
        Node::And(a, b) => mix(mix(11, a as u64), b as u64),
        Node::Or(a, b) => mix(mix(12, a as u64), b as u64),
        Node::Xor(a, b) => mix(mix(13, a as u64), b as u64),
        Node::Mul(a, b) => mix(mix(14, a as u64), b as u64),
        Node::Shift(s, a, k) => mix(mix(mix(15, s as u64), a as u64), k as u64),
        Node::Load(a, e) => mix(mix(16, a as u64), e as u64),
        Node::SetCC(c, a, b) => mix(mix(mix(17, c as u64), a as u64), b as u64),
        Node::Literal(n) => mix(18, n as u64),
        Node::XEntry(n) => mix(19, n as u64),
        Node::XRet => 20,
        Node::PrimDesc(n) => mix(21, n as u64),
        Node::Opaque(k, a, b) => mix(mix(mix(22, k as u64), a as u64), b as u64),
    }
}

impl Arena {
    pub fn new() -> Arena {
        let mut table = Vec::new();
        table.resize(1024, NONE);
        Arena {
            nodes: Vec::new(),
            table,
            fresh: 0,
            overflow: false,
        }
    }

    pub fn clear(&mut self) {
        self.nodes = Vec::new();
        let n = self.table.len();
        self.table = Vec::new();
        self.table.resize(n, NONE);
        self.fresh = 0;
        self.overflow = false;
    }

    fn grow(&mut self) {
        let n = self.table.len() * 2;
        self.table = Vec::new();
        self.table.resize(n, NONE);
        let mask = (n - 1) as u64;
        let mut i = 0;
        while i < self.nodes.len() {
            if let Node::Fresh(_) = self.nodes[i] {
                i += 1;
                continue;
            }
            let mut slot = (hash_node(&self.nodes[i]) & mask) as usize;
            while self.table[slot] != NONE {
                slot = (slot + 1) & (n - 1);
            }
            self.table[slot] = i as u32;
            i += 1;
        }
    }

    /// Intern `n` exactly as given (no normalization).
    pub fn intern(&mut self, n: Node) -> u32 {
        if self.nodes.len() * 2 >= self.table.len() {
            self.grow();
        }
        let size = self.table.len();
        let mut slot = (hash_node(&n) & ((size - 1) as u64)) as usize;
        let mut found = NONE;
        let mut searching = true;
        while searching {
            let e = self.table[slot];
            if e == NONE {
                searching = false;
            } else if self.nodes[e as usize] == n {
                found = e;
                searching = false;
            } else {
                slot = (slot + 1) & (size - 1);
            }
        }
        if found != NONE {
            return found;
        }
        if self.nodes.len() >= MAX_NODES {
            self.overflow = true;
            return 0;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(n);
        self.table[slot] = id;
        id
    }

    /// ARENA-CHILDREN-BELOW (B3's `KidsIn`): every operand of `n` that is not `NONE` is an
    /// existing node (`< nodes.len()`). `NONE` operands are allowed (read leaves, unary opaque
    /// operations, value nodes with one operand; P1 ruling 12-15 10:07, Lean's WF is NONE-tolerant).
    #[allow(clippy::needless_bool, clippy::if_same_then_else)] // Literal-bool branches: extracted as `Bool`, not `Prop`.
    pub fn kids_below(&self, n: Node) -> bool {
        let len = self.nodes.len() as u64;
        let (a, b) = match n {
            Node::Op(_, a, b) | Node::Fails(_, a, b) | Node::SetCC(_, a, b) | Node::Opaque(_, a, b) => (a, b),
            Node::Add(a, b) | Node::Sub(a, b) | Node::And(a, b) | Node::Or(a, b) | Node::Xor(a, b) | Node::Mul(a, b) => (a, b),
            Node::Shift(_, a, _) | Node::Load(a, _) => (a, NONE),
            _ => (NONE, NONE),
        };
        // Literal `true` / `false` branches (a bare `<` bound to a name extracts as a `Prop`).
        let ok_a = if a == NONE { true } else if (a as u64) < len { true } else { false };
        let ok_b = if b == NONE { true } else if (b as u64) < len { true } else { false };
        if ok_a { ok_b } else { false }
    }

    /// `intern` for the Route B checker and producer (`certcheck_mach`, `certcheck_word`,
    /// `certcheck_derive`, `mach_verify::segprod`, and the arena's own builders below): a node
    /// with an operand that is neither `NONE` nor an existing node sets `overflow` and is not interned
    /// (ARENA-CHILDREN-BELOW, B3's `KidsIn`; fail-closed: every caller checks `overflow`). The
    /// src side's `instr_sym` nodes keep `intern`: their kids-below is `Arena.WF` (P2's
    /// `KidsIn.grow`, `src_val_wf` / `SrcGrowW`).
    pub fn intern_ck(&mut self, n: Node) -> u32 {
        if !self.kids_below(n) {
            self.overflow = true;
            return 0;
        }
        self.intern(n)
    }

    pub fn get(&self, id: u32) -> Node {
        self.nodes[id as usize]
    }

    /// Whether `id` names a node of this arena.
    pub fn has(&self, id: u32) -> bool {
        (id as usize) < self.nodes.len()
    }

    pub fn imm(&mut self, c: u64) -> u32 {
        self.intern_ck(Node::Imm(c))
    }

    pub fn val(&mut self, v: u32) -> u32 {
        self.intern_ck(Node::Val(v))
    }

    /// A new unknown word. Fresh nodes are unique by construction, so they bypass the
    /// hash-cons table (no structural twin can ever be interned).
    pub fn fresh(&mut self) -> u32 {
        self.fresh += 1;
        if self.nodes.len() >= MAX_NODES {
            self.overflow = true;
            return 0;
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(Node::Fresh(self.fresh));
        id
    }

    pub fn imm_of(&self, id: u32) -> Option<u64> {
        match self.get(id) {
            Node::Imm(c) => Some(c),
            _ => None,
        }
    }

    /// Flatten an affine sum into signed terms and a constant.
    fn flatten(&self, id: u32, sign: bool, terms: &mut Vec<(u32, bool)>, k: &mut u64) -> bool {
        if terms.len() > MAX_TERMS {
            return false;
        }
        match self.get(id) {
            Node::Imm(c) => {
                *k = if sign {
                    k.wrapping_sub(c)
                } else {
                    k.wrapping_add(c)
                };
                true
            }
            Node::Add(a, b) => self.flatten(a, sign, terms, k) && self.flatten(b, sign, terms, k),
            Node::Sub(a, b) => self.flatten(a, sign, terms, k) && self.flatten(b, !sign, terms, k),
            _ => {
                terms.push((id, sign));
                true
            }
        }
    }

    /// Canonical affine sum of `a + b` (`neg`: `a - b`).
    pub fn add(&mut self, a: u32, b: u32, neg: bool) -> u32 {
        let mut terms: Vec<(u32, bool)> = Vec::new();
        let mut k = 0u64;
        let ok =
            self.flatten(a, false, &mut terms, &mut k) && self.flatten(b, neg, &mut terms, &mut k);
        if !ok {
            let n = if neg {
                Node::Sub(a, b)
            } else {
                Node::Add(a, b)
            };
            return self.intern_ck(n);
        }
        self.rebuild(&mut terms, k)
    }

    fn rebuild(&mut self, terms: &mut Vec<(u32, bool)>, k: u64) -> u32 {
        // Cancel `x - x`, then sort by (node, sign) with an insertion sort (sums are short).
        let mut i = 0;
        while i < terms.len() {
            let mut j = i + 1;
            let mut cancelled = false;
            while j < terms.len() && !cancelled {
                if terms[j].0 == terms[i].0 && terms[j].1 != terms[i].1 {
                    terms[j] = (NONE, false);
                    terms[i] = (NONE, false);
                    cancelled = true;
                }
                j += 1;
            }
            i += 1;
        }
        let mut live: Vec<(u32, bool)> = Vec::new();
        let mut i = 0;
        while i < terms.len() {
            if terms[i].0 != NONE {
                let mut at = live.len();
                live.push(terms[i]);
                while at > 0
                    && (live[at - 1].0 > live[at].0
                        || (live[at - 1].0 == live[at].0 && !live[at - 1].1 && live[at].1))
                {
                    let t = live[at - 1];
                    live[at - 1] = live[at];
                    live[at] = t;
                    at -= 1;
                }
            }
            i += 1;
        }
        // Positive terms first build the sum; negative ones subtract.
        let mut acc = NONE;
        let mut i = 0;
        while i < live.len() {
            if !live[i].1 {
                acc = if acc == NONE {
                    live[i].0
                } else {
                    self.intern_ck(Node::Add(acc, live[i].0))
                };
            }
            i += 1;
        }
        let mut i = 0;
        while i < live.len() {
            if live[i].1 {
                let base = if acc == NONE { self.imm(0) } else { acc };
                acc = self.intern_ck(Node::Sub(base, live[i].0));
            }
            i += 1;
        }
        if acc == NONE {
            return self.imm(k);
        }
        if k == 0 {
            return acc;
        }
        let c = self.imm(k);
        self.intern_ck(Node::Add(acc, c))
    }

    pub fn alu(&mut self, op: AluOp, a: u32, b: u32) -> u32 {
        let ca = self.imm_of(a);
        let cb = self.imm_of(b);
        match op {
            AluOp::Add => self.add(a, b, false),
            AluOp::Sub => self.add(a, b, true),
            AluOp::And => match (ca, cb) {
                (Some(x), Some(y)) => self.imm(x & y),
                _ => {
                    let (x, y) = if a <= b { (a, b) } else { (b, a) };
                    if x == y {
                        return x;
                    }
                    self.intern_ck(Node::And(x, y))
                }
            },
            AluOp::Or => match (ca, cb) {
                (Some(x), Some(y)) => self.imm(x | y),
                _ => {
                    let (x, y) = if a <= b { (a, b) } else { (b, a) };
                    if x == y {
                        return x;
                    }
                    self.intern_ck(Node::Or(x, y))
                }
            },
            AluOp::Xor => match (ca, cb) {
                (Some(x), Some(y)) => self.imm(x ^ y),
                _ => {
                    if a == b {
                        return self.imm(0);
                    }
                    let (x, y) = if a <= b { (a, b) } else { (b, a) };
                    self.intern_ck(Node::Xor(x, y))
                }
            },
            AluOp::Mul => match (ca, cb) {
                (Some(x), Some(y)) => self.imm(x.wrapping_mul(y)),
                _ => {
                    let (x, y) = if a <= b { (a, b) } else { (b, a) };
                    self.intern_ck(Node::Mul(x, y))
                }
            },
        }
    }

    pub fn shift(&mut self, op: ShiftOp, a: u32, amt: u8) -> u32 {
        let n = (amt % 64) as u32;
        if n == 0 {
            return a;
        }
        match self.imm_of(a) {
            Some(x) => {
                let r = match op {
                    ShiftOp::Shl => x << n,
                    ShiftOp::Shr => x >> n,
                    ShiftOp::Sar => ((x as i64) >> n) as u64,
                };
                self.imm(r)
            }
            None => self.intern_ck(Node::Shift(shift_code(op), a, n as u8)),
        }
    }
}

#[cfg(test)]
mod code_tests {
    use super::{cond_code, shift_code};
    use crate::mach::{Cond, ShiftOp};

    #[test]
    fn codes_are_injective() {
        let conds = [
            Cond::Eq, Cond::Ne, Cond::Lt, Cond::Le, Cond::Gt, Cond::Ge, Cond::Ult, Cond::Ule,
            Cond::Ugt, Cond::Uge, Cond::Ovf, Cond::NoOvf, Cond::MulOvf, Cond::Unord, Cond::Ord,
        ];
        let mut seen = alloc::vec::Vec::new();
        for c in conds {
            assert!(!seen.contains(&cond_code(c)));
            seen.push(cond_code(c));
        }
        let shifts = [ShiftOp::Shl, ShiftOp::Sar, ShiftOp::Shr];
        let mut seen = alloc::vec::Vec::new();
        for s in shifts {
            assert!(!seen.contains(&shift_code(s)));
            seen.push(shift_code(s));
        }
    }

    /// ARENA-CHILDREN-BELOW: `intern_ck` refuses a node whose operand is not an existing node
    /// (sets `overflow`, interns nothing); leaves and in-range operands intern as `intern`.
    #[test]
    fn intern_ck_refuses_forward_kids() {
        use super::{Arena, Node, NONE};
        let mut ar = Arena::new();
        let x = ar.val(0);
        let k = ar.imm(3);
        let len = ar.nodes.len();
        let a = ar.intern_ck(Node::And(x, k));
        assert!(!ar.overflow);
        assert_eq!(a as usize, len);
        assert!(ar.kids_below(Node::Op(7, x, NONE)));
        assert!(ar.kids_below(Node::Opaque(9, NONE, NONE)));
        let before = ar.nodes.len();
        let bad = ar.intern_ck(Node::Add(x, before as u32));
        assert_eq!(bad, 0);
        assert!(ar.overflow);
        assert_eq!(ar.nodes.len(), before);
        let mut ar2 = Arena::new();
        let y = ar2.val(1);
        let _ = ar2.intern_ck(Node::Load(y + 5, 0));
        assert!(ar2.overflow);
        let mut ar3 = Arena::new();
        let _ = ar3.intern_ck(Node::Shift(0, NONE, 4));
        assert!(!ar3.overflow);
    }
}
