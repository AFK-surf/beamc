//! The types of facts: what a value may be. `ValFact` is the part of them that fits in two words
//! ([`Types::of`]), which is all that is asked for unless a program is to be proved
//! memory safe.
//!
//! A type is a set of values, written as the union of what it says about each kind of term. The
//! kinds an ordinary term can have are `ANY_BITS`; `ANY` is all of them. The other kinds are the
//! things compiled code keeps in registers that are not terms of the language: a match context,
//! a position in one, the raw stack trace of a caught exception, a receive marker. They are
//! outside `ANY`, so asking `a ⊑ ANY` is what keeps them out of data structures, messages,
//! built-in functions and return values.
//!
//! Types are nodes of a table and compared by index: a node is made once. The depth of a type
//! is bounded (`MAX_DEPTH`), and so are the numbers of atoms, tuple shapes and tuple elements
//! kept: whatever is beyond is forgotten, never guessed. So the lattice has no infinite
//! ascending chain, and recursion over the structure of a type is bounded by `MAX_DEPTH`.

use super::{FIX_MAX, FIX_MIN};
use crate::abi::{ATOM_FALSE, ATOM_TRUE};
pub use crate::ssa::bifs::{
    ANY_BITS, ATOM, BITS, BYTES, CONS, FLOAT, FUN, INT, MAP, NIL, PART, PID, PORT, RECORD, REF, TUPLE,
};
use crate::witness::ValFact;
use alloc::vec::Vec;

/// A type: the index of its node in a `Types` table.
pub type Ty = u32;

/// No value at all: the type of what cannot be reached.
pub const NONE: Ty = 0;
/// Any term.
pub const ANY: Ty = 1;

/// A match context.
pub const CTX: u32 = 1 << 17;
/// A position in the match context `Node::pos`.
pub const POS: u32 = 1 << 14;
/// The raw stack trace of a caught exception.
pub const TRACE: u32 = 1 << 15;
/// A receive marker.
pub const MARKER: u32 = 1 << 16;

/// `Node::row` of any other fun.
pub const NO_ROW: u32 = u32::MAX;
/// `Node::arity` of funs of any arity.
pub const ANY_ARITY: u32 = u32::MAX;
/// `Node::pos` of a position in no known context.
pub const NO_CTX: u32 = u32::MAX;

pub const MAX_DEPTH: u32 = 5;
const MAX_ATOMS: usize = 12;
const MAX_TUPLES: usize = 16;
const MAX_ELEMS: usize = 32;
pub const LEAST: i64 = i64::MIN;
pub const MOST: i64 = i64::MAX;

/// One shape of tuple: `size` elements, or at least `size` if not `exact`; the types of the
/// first `elems.len()` of them (the others are `ANY`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shape {
    pub size: u32,
    pub exact: bool,
    pub elems: Vec<Ty>,
    /// The last element may also be a tuple of this shape, as the tail of a list may be a cons cell
    /// of the same list: `{K1, V1, {K2, V2, none}}`. All elements are in `elems` then, and `exact`.
    pub again: bool,
}

/// What a type says. The fields after `bits` matter only for the kinds in `bits`, and hold
/// their neutral value otherwise, so that equal types are equal nodes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
    pub bits: u32,
    /// `ATOM`: the atoms it may be, ascending; empty for any atom.
    pub atoms: Vec<u32>,
    /// `INT`: the least and the greatest it may be, `LEAST` and `MOST` for no bound.
    pub lo: i64,
    pub hi: i64,
    /// `CONS`: the join of the elements, and what the last tail may be: never a cons cell, so
    /// without `CONS` unless it is `ANY`, which says nothing.
    pub elem: Ty,
    pub term: Ty,
    /// `TUPLE`: the shapes it may have.
    pub tuples: Vec<Shape>,
    /// `MAP`: the joins of the keys and of the values.
    pub key: Ty,
    pub val: Ty,
    /// `FUN`: what it returns, whatever it is called with.
    pub ret: Ty,
    /// `FUN`: the built-in it is, a row of `bifs::ROWS`, or `NO_ROW`.
    pub row: u32,
    /// `FUN`: how many arguments it takes, or `ANY_ARITY`.
    pub arity: u32,
    /// `POS`: the context it is a position of.
    pub pos: u32,
    /// Not `0`: only values of a set nothing else is known of. What is proved with such a type
    /// holds for any set in its place.
    pub var: u32,
    /// Whether `var` is given here or further down.
    pub open: bool,
    pub depth: u32,
}

impl Node {
    pub fn empty() -> Node {
        Node {
            bits: 0,
            atoms: Vec::new(),
            lo: 0,
            hi: 0,
            elem: NONE,
            term: NONE,
            tuples: Vec::new(),
            key: NONE,
            val: NONE,
            ret: NONE,
            row: NO_ROW,
            arity: ANY_ARITY,
            pos: NO_CTX,
            var: 0,
            open: false,
            depth: 0,
        }
    }
}

fn any_shape() -> Shape {
    Shape { size: 0, exact: false, elems: Vec::new(), again: false }
}

/// The table of types.
#[derive(Debug, Clone)]
pub struct Types {
    nodes: Vec<Node>,
    /// Open addressing, a power of two of slots: a node index, or `u32::MAX`.
    slots: Vec<u32>,
    memo: Memo,
}

/// Answers already found, `(a, b, answer)` at the place `a` and `b` hash to: a type has far
/// more paths than nodes, so without them every question would walk the paths.
#[derive(Debug, Clone)]
struct Memo {
    leq: Vec<(Ty, Ty, bool)>,
    join: Vec<(Ty, Ty, Ty)>,
    meet: Vec<(Ty, Ty, Ty)>,
    /// `(type, levels, answer)`.
    limit: Vec<(Ty, Ty, Ty)>,
    /// `(before, now, answer)`.
    widened: Vec<(Ty, Ty, Ty)>,
}

const MEMO: usize = 1 << 13;

fn place(a: Ty, b: Ty) -> usize {
    (mix(a as u64, b as u64) >> 40) as usize & (MEMO - 1)
}

impl Default for Types {
    fn default() -> Self {
        Types::new()
    }
}

fn mix(h: u64, x: u64) -> u64 {
    let y = (h ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    y ^ (y >> 29)
}

fn mix_all(h: u64, v: &[u32]) -> u64 {
    let mut h = mix(h, v.len() as u64);
    let mut k = 0;
    while k < v.len() {
        h = mix(h, v[k] as u64);
        k += 1;
    }
    h
}

fn hash_node(n: &Node) -> u64 {
    let mut h = mix(0, n.bits as u64);
    h = mix_all(h, &n.atoms);
    h = mix(mix(h, n.lo as u64), n.hi as u64);
    h = mix(h, n.elem as u64);
    h = mix(h, n.term as u64);
    h = mix(h, n.key as u64);
    h = mix(h, n.val as u64);
    h = mix(h, n.pos as u64);
    h = mix(h, n.var as u64);
    h = mix(h, ((n.ret as u64) << 32) | n.row as u64);
    h = mix(h, n.arity as u64);
    let mut k = 0;
    while k < n.tuples.len() {
        h = mix(h, ((n.tuples[k].size as u64) << 2) | ((n.tuples[k].again as u64) << 1) | n.tuples[k].exact as u64);
        h = mix_all(h, &n.tuples[k].elems);
        k += 1;
    }
    h
}

/// Sorted union.
fn union_atoms(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let mut i = 0;
    let mut j = 0;
    while i < a.len() || j < b.len() {
        if j >= b.len() || (i < a.len() && a[i] < b[j]) {
            out.push(a[i]);
            i += 1;
        } else if i >= a.len() || b[j] < a[i] {
            out.push(b[j]);
            j += 1;
        } else {
            out.push(a[i]);
            i += 1;
            j += 1;
        }
    }
    out
}

fn has_atom(a: &[u32], x: u32) -> bool {
    let mut found = false;
    let mut k = 0;
    while k < a.len() {
        found |= a[k] == x;
        k += 1;
    }
    found
}

/// The atoms of `a` that are in `b` (`keep`), or that are not.
fn select_atoms(a: &[u32], b: &[u32], keep: bool) -> Vec<u32> {
    let mut out = Vec::new();
    let mut k = 0;
    while k < a.len() {
        if has_atom(b, a[k]) == keep {
            out.push(a[k]);
        }
        k += 1;
    }
    out
}

/// Element `i` of `s`; the last one of a shape that goes on is only what it may end in.
fn elem_of(s: &Shape, i: usize) -> Ty {
    if i < s.elems.len() {
        s.elems[i]
    } else {
        ANY
    }
}

fn elems_max(a: &Shape, b: &Shape) -> usize {
    if a.elems.len() > b.elems.len() {
        a.elems.len()
    } else {
        b.elems.len()
    }
}

/// `v` without the `ANY`s at its end.
fn trimmed(v: &[Ty]) -> Vec<Ty> {
    let mut n = if v.len() > MAX_ELEMS { MAX_ELEMS } else { v.len() };
    while n > 0 && v[n - 1] == ANY {
        n -= 1;
    }
    v[..n].to_vec()
}

/// The shape of so many elements: what may end in anything may as well go on, so that is not said.
fn shape(size: u32, exact: bool, elems: &[Ty], again: bool) -> Shape {
    let elems = trimmed(elems);
    let again = again && exact && elems.len() == size as usize;
    Shape { size, exact, elems, again }
}

/// `a ⊑ b`: every value of `a` is a value of `b`.
fn leq(nodes: &[Node], memo: &mut Vec<(Ty, Ty, bool)>, a: Ty, b: Ty) -> bool {
    if a == b || a == NONE {
        return true;
    }
    let x = &nodes[a as usize];
    let y = &nodes[b as usize];
    if x.bits & !y.bits != 0 || (y.var != 0 && x.var != y.var) {
        return false;
    }
    if b == ANY {
        return true;
    }
    let at = place(a, b);
    if (memo[at].0, memo[at].1) == (a, b) {
        return memo[at].2;
    }
    let ok = leq_nodes(nodes, memo, x, y);
    memo[at] = (a, b, ok);
    ok
}

fn leq_nodes(nodes: &[Node], memo: &mut Vec<(Ty, Ty, bool)>, x: &Node, y: &Node) -> bool {
    let few = x.bits & ATOM != 0 && !y.atoms.is_empty();
    if few && (x.atoms.is_empty() || !select_atoms(&x.atoms, &y.atoms, false).is_empty()) {
        return false;
    }
    if x.bits & INT != 0 && (x.lo < y.lo || x.hi > y.hi) {
        return false;
    }
    if x.bits & POS != 0 && y.pos != NO_CTX && x.pos != y.pos {
        return false;
    }
    if x.bits & CONS != 0 && !(leq(nodes, memo, x.elem, y.elem) && leq(nodes, memo, x.term, y.term)) {
        return false;
    }
    if x.bits & MAP != 0 && !(leq(nodes, memo, x.key, y.key) && leq(nodes, memo, x.val, y.val)) {
        return false;
    }
    if x.bits & FUN != 0 {
        let same = (y.row == NO_ROW || x.row == y.row) && (y.arity == ANY_ARITY || x.arity == y.arity);
        if !same || !leq(nodes, memo, x.ret, y.ret) {
            return false;
        }
    }
    x.bits & TUPLE == 0 || leq_tuples(nodes, memo, &x.tuples, &y.tuples)
}

/// `leq` element by element, of lists of one length.
fn leq_all(nodes: &[Node], memo: &mut Vec<(Ty, Ty, bool)>, a: &[Ty], b: &[Ty]) -> bool {
    let mut ok = a.len() == b.len();
    let mut k = 0;
    while ok && k < a.len() {
        ok = leq(nodes, memo, a[k], b[k]);
        k += 1;
    }
    ok
}

fn leq_shape(nodes: &[Node], memo: &mut Vec<(Ty, Ty, bool)>, a: &Shape, b: &Shape) -> bool {
    let mut ok = if b.exact { a.exact && a.size == b.size } else { a.size >= b.size };
    let mut k = 0;
    while ok && k < b.elems.len() {
        let e = elem_of(a, k);
        ok = leq(nodes, memo, e, b.elems[k]);
        if b.again && k + 1 == b.elems.len() {
            // If `a` goes on, it does so as `a`, which is what is asked.
            ok = ok || leq_last(nodes, memo, e, b);
        } else if a.again && k + 1 == a.elems.len() {
            // As deep as `b.elems[k]` is at most.
            let y = &nodes[b.elems[k] as usize];
            ok = ok && y.var == 0 && y.bits & TUPLE != 0 && leq_tuples(nodes, memo, core::slice::from_ref(a), &y.tuples);
        }
        k += 1;
    }
    ok
}

/// `x ⊑ b.last ∪ b`, of a `b` that goes on. The tuples in `x` are less deep than the one it is of.
fn leq_last(nodes: &[Node], memo: &mut Vec<(Ty, Ty, bool)>, x: Ty, b: &Shape) -> bool {
    let end = &nodes[b.elems[b.elems.len() - 1] as usize];
    let mut rest = nodes[x as usize].clone();
    let shapes = core::mem::take(&mut rest.tuples);
    rest.bits &= !TUPLE;
    let mut ok = rest.bits & !end.bits == 0 && (end.var == 0 || rest.var == end.var) && leq_nodes(nodes, memo, &rest, end);
    let mut k = 0;
    while ok && k < shapes.len() {
        ok = leq_shape(nodes, memo, &shapes[k], b) || leq_tuples(nodes, memo, &shapes[k..k + 1], &end.tuples);
        k += 1;
    }
    ok
}

fn leq_tuples(nodes: &[Node], memo: &mut Vec<(Ty, Ty, bool)>, a: &[Shape], b: &[Shape]) -> bool {
    let mut ok = true;
    let mut k = 0;
    while ok && k < a.len() {
        let mut one = false;
        let mut j = 0;
        while j < b.len() && !one {
            one = leq_shape(nodes, memo, &a[k], &b[j]);
            j += 1;
        }
        ok = one;
        k += 1;
    }
    ok
}

impl Types {
    pub fn new() -> Types {
        let mut memo = Memo { leq: Vec::new(), join: Vec::new(), meet: Vec::new(), limit: Vec::new(), widened: Vec::new() };
        // `NONE` is below `NONE`, joined with it and met with it `NONE`: true answers.
        memo.leq.resize(MEMO, (NONE, NONE, true));
        memo.join.resize(MEMO, (NONE, NONE, NONE));
        memo.meet.resize(MEMO, (NONE, NONE, NONE));
        memo.limit.resize(MEMO, (NONE, NONE, NONE));
        memo.widened.resize(MEMO, (NONE, NONE, NONE));
        let mut t = Types { nodes: Vec::new(), slots: Vec::new(), memo };
        t.slots.resize(1024, u32::MAX);
        t.intern(Node::empty());
        t.intern(Node {
            bits: ANY_BITS,
            atoms: Vec::new(),
            lo: LEAST,
            hi: MOST,
            elem: ANY,
            term: ANY,
            tuples: alloc::vec![any_shape()],
            key: ANY,
            val: ANY,
            ret: ANY,
            row: NO_ROW,
            arity: ANY_ARITY,
            pos: NO_CTX,
            var: 0,
            open: false,
            depth: 0,
        });
        t
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn get(&self, t: Ty) -> &Node {
        &self.nodes[t as usize]
    }

    pub fn bits(&self, t: Ty) -> u32 {
        self.nodes[t as usize].bits
    }

    fn slot_of(&self, n: &Node) -> usize {
        let mask = self.slots.len() - 1;
        let mut i = hash_node(n) as usize & mask;
        let mut done = false;
        while !done {
            let x = self.slots[i];
            if x == u32::MAX || self.nodes[x as usize] == *n {
                done = true;
            } else {
                i = (i + 1) & mask;
            }
        }
        i
    }

    fn grow(&mut self) {
        let n = self.slots.len() * 2;
        self.slots = Vec::new();
        self.slots.resize(n, u32::MAX);
        let mut k = 0;
        while k < self.nodes.len() {
            let i = self.slot_of(&self.nodes[k]);
            self.slots[i] = k as u32;
            k += 1;
        }
    }

    /// The type of node `n`, whose children are already within `MAX_DEPTH`.
    fn intern(&mut self, n: Node) -> Ty {
        let i = self.slot_of(&n);
        if self.slots[i] != u32::MAX {
            return self.slots[i];
        }
        let t = self.nodes.len() as u32;
        self.slots[i] = t;
        self.nodes.push(n);
        if self.nodes.len() * 2 > self.slots.len() {
            self.grow();
        }
        t
    }

    /// `t` with nothing said more than `d` levels down (`d <= MAX_DEPTH` bounds the recursion).
    pub fn limit(&mut self, t: Ty, d: u32) -> Ty {
        if self.nodes[t as usize].depth <= d {
            return t;
        }
        let at = place(t, d);
        if (self.memo.limit[at].0, self.memo.limit[at].1) == (t, d) {
            return self.memo.limit[at].2;
        }
        let less = self.limit_node(t, d);
        self.memo.limit[at] = (t, d, less);
        less
    }

    fn limit_node(&mut self, t: Ty, d: u32) -> Ty {
        let mut n = self.nodes[t as usize].clone();
        if d == 0 {
            // What is a kind of term says at least that; `ANY` says as much of the rest.
            n.elem = if n.bits & CONS != 0 { ANY } else { NONE };
            n.term = n.elem;
            n.key = if n.bits & MAP != 0 { ANY } else { NONE };
            n.val = n.key;
            n.ret = if n.bits & FUN != 0 { ANY } else { NONE };
            n.row = NO_ROW;
            n.lo = LEAST;
            n.hi = MOST;
            let mut k = 0;
            while k < n.tuples.len() {
                n.tuples[k].elems = Vec::new();
                n.tuples[k].again = false;
                k += 1;
            }
        } else {
            n.elem = self.limit(n.elem, d - 1);
            n.term = self.limit(n.term, d - 1);
            n.key = self.limit(n.key, d - 1);
            n.val = self.limit(n.val, d - 1);
            n.ret = self.limit(n.ret, d - 1);
            let mut k = 0;
            while k < n.tuples.len() {
                let mut j = 0;
                while j < n.tuples[k].elems.len() {
                    n.tuples[k].elems[j] = self.limit(n.tuples[k].elems[j], d - 1);
                    j += 1;
                }
                k += 1;
            }
        }
        // Shapes that nothing tells apart any more are one.
        let mut shapes = Vec::new();
        let mut k = 0;
        while k < n.tuples.len() {
            self.add_shape(&mut shapes, &n.tuples[k]);
            k += 1;
        }
        n.tuples = shapes;
        self.make(n)
    }

    fn child(&mut self, t: Ty, depth: &mut u32, open: &mut bool) -> Ty {
        let c = if self.nodes[t as usize].depth >= MAX_DEPTH { self.limit(t, MAX_DEPTH - 1) } else { t };
        *open |= self.nodes[c as usize].open;
        let d = self.nodes[c as usize].depth + 1;
        if d > *depth {
            *depth = d;
        }
        c
    }

    /// The type of node `n` brought to its canonical form.
    fn make(&mut self, mut n: Node) -> Ty {
        if n.bits & ATOM == 0 || n.atoms.len() > MAX_ATOMS {
            n.atoms = Vec::new();
        }
        if n.bits & POS == 0 {
            n.pos = NO_CTX;
        }
        if n.bits & INT == 0 {
            n.lo = 0;
            n.hi = 0;
        } else if n.lo == n.hi && (n.lo == LEAST || n.lo == MOST) {
            // No bound is no integer.
            n.lo = LEAST;
            n.hi = MOST;
        }
        let mut depth = 0;
        let mut open = n.var != 0;
        if n.bits & CONS != 0 {
            n.elem = self.child(n.elem, &mut depth, &mut open);
            n.term = self.child(n.term, &mut depth, &mut open);
        } else {
            n.elem = NONE;
            n.term = NONE;
        }
        if n.bits & MAP != 0 {
            n.key = self.child(n.key, &mut depth, &mut open);
            n.val = self.child(n.val, &mut depth, &mut open);
        } else {
            n.key = NONE;
            n.val = NONE;
        }
        if n.bits & FUN != 0 {
            n.ret = self.child(n.ret, &mut depth, &mut open);
        } else {
            n.ret = NONE;
            n.row = NO_ROW;
            n.arity = ANY_ARITY;
        }
        if n.bits & TUPLE == 0 {
            n.tuples = Vec::new();
        }
        let mut k = 0;
        while k < n.tuples.len() {
            n.tuples[k] = shape(n.tuples[k].size, n.tuples[k].exact, &n.tuples[k].elems, n.tuples[k].again);
            let mut j = 0;
            while j < n.tuples[k].elems.len() {
                n.tuples[k].elems[j] = self.child(n.tuples[k].elems[j], &mut depth, &mut open);
                j += 1;
            }
            n.tuples[k] = shape(n.tuples[k].size, n.tuples[k].exact, &n.tuples[k].elems, n.tuples[k].again);
            k += 1;
        }
        n.depth = depth;
        n.open = open;
        if n.bits == 0 {
            return NONE;
        }
        if n.bits == ANY_BITS && self.is_any(&n) {
            return ANY;
        }
        self.intern(n)
    }

    fn is_any(&self, n: &Node) -> bool {
        let mut any_tuple = false;
        let mut k = 0;
        while k < n.tuples.len() {
            any_tuple |= n.tuples[k] == any_shape();
            k += 1;
        }
        any_tuple && n.var == 0 && n.lo == LEAST && n.hi == MOST && n.atoms.is_empty() && n.elem == ANY && n.term == ANY && n.key == ANY && n.val == ANY && n.ret == ANY && n.row == NO_ROW && n.arity == ANY_ARITY
    }

    // ---- Making types ----

    /// The values of which `f` holds.
    pub fn of(&mut self, f: ValFact) -> Ty {
        match f {
            ValFact::Any => ANY,
            ValFact::SmallInt { lo, hi } => self.ints(lo, hi),
            ValFact::Atom { id } => self.atom(id),
            ValFact::Boolean => self.atoms(ATOM_TRUE, ATOM_FALSE),
            ValFact::Nil => self.kinds(NIL),
            ValFact::Tuple { arity } => self.tuple_of_size(arity, true),
            ValFact::Float => self.kinds(FLOAT),
        }
    }

    /// What a value of type `t` is if `f` holds of it as well. `ValFact::Any` holds of all there is,
    /// also of what is no term.
    pub fn both(&mut self, t: Ty, f: ValFact) -> Ty {
        if f == ValFact::Any {
            return t;
        }
        let of = self.of(f);
        self.meet(t, of)
    }

    /// The one integer that a `t` is.
    pub fn constant(&self, t: Ty) -> Option<i64> {
        let n = &self.nodes[t as usize];
        if n.bits == INT && n.lo == n.hi {
            Some(n.lo)
        } else {
            None
        }
    }

    /// The one atom that a `t` is.
    pub fn one_atom(&self, t: Ty) -> Option<u32> {
        let n = &self.nodes[t as usize];
        if n.bits == ATOM && n.atoms.len() == 1 {
            Some(n.atoms[0])
        } else {
            None
        }
    }

    /// Every value of the kinds in `bits`.
    pub fn kinds(&mut self, bits: u32) -> Ty {
        let mut n = Node::empty();
        n.bits = bits;
        n.lo = LEAST;
        n.hi = MOST;
        if bits & CONS != 0 {
            n.elem = ANY;
            n.term = ANY;
        }
        if bits & MAP != 0 {
            n.key = ANY;
            n.val = ANY;
        }
        if bits & FUN != 0 {
            n.ret = ANY;
        }
        if bits & TUPLE != 0 {
            n.tuples = alloc::vec![any_shape()];
        }
        self.make(n)
    }

    /// The integers from `lo` to `hi`.
    pub fn ints(&mut self, lo: i64, hi: i64) -> Ty {
        let mut n = Node::empty();
        n.bits = INT;
        n.lo = lo;
        n.hi = hi;
        self.make(n)
    }

    /// The integer `x`.
    pub fn int(&mut self, x: i64) -> Ty {
        self.ints(x, x)
    }

    pub fn atom(&mut self, a: u32) -> Ty {
        let mut n = Node::empty();
        n.bits = ATOM;
        n.atoms = alloc::vec![a];
        self.make(n)
    }

    pub fn atoms(&mut self, a: u32, b: u32) -> Ty {
        let mut n = Node::empty();
        n.bits = ATOM;
        n.atoms = union_atoms(&[a], &[b]);
        self.make(n)
    }

    /// A tuple of exactly these elements.
    pub fn tuple(&mut self, elems: Vec<Ty>) -> Ty {
        let mut n = Node::empty();
        n.bits = TUPLE;
        n.tuples = alloc::vec![Shape { size: elems.len() as u32, exact: true, elems, again: false }];
        self.make(n)
    }

    /// A tuple of `elems`, the last of which may also be such a tuple again.
    pub fn chain(&mut self, elems: Vec<Ty>) -> Ty {
        self.one_shape(Shape { size: elems.len() as u32, exact: true, elems, again: true })
    }

    fn one_shape(&mut self, s: Shape) -> Ty {
        let mut n = Node::empty();
        n.bits = TUPLE;
        n.tuples = alloc::vec![s];
        self.make(n)
    }

    /// Element `i` of a tuple of shape `s`, all of what it may be.
    fn elem_at(&mut self, s: &Shape, i: usize) -> Ty {
        let e = elem_of(s, i);
        if s.again && i + 1 == s.elems.len() {
            let more = self.one_shape(s.clone());
            self.join(e, more)
        } else {
            e
        }
    }

    /// `s` as a shape that does not go on, with the same tuples.
    fn unrolled(&mut self, s: &Shape) -> Shape {
        let mut one = s.clone();
        if s.again {
            let last = s.elems.len() - 1;
            one.elems[last] = self.elem_at(s, last);
            one.again = false;
        }
        one
    }

    /// A tuple of `size` elements, or at least that many.
    pub fn tuple_of_size(&mut self, size: u32, exact: bool) -> Ty {
        let mut n = Node::empty();
        n.bits = TUPLE;
        n.tuples = alloc::vec![Shape { size, exact, elems: Vec::new(), again: false }];
        self.make(n)
    }

    /// A cons cell of a list with elements of type `elem` that ends in `term`.
    pub fn cons(&mut self, elem: Ty, term: Ty) -> Ty {
        let mut n = Node::empty();
        n.bits = CONS;
        n.elem = elem;
        n.term = term;
        self.make(n)
    }

    /// A proper list of `elem`, empty or not.
    pub fn list(&mut self, elem: Ty) -> Ty {
        let nil = self.kinds(NIL);
        if elem == NONE {
            return nil;
        }
        let mut n = Node::empty();
        n.bits = CONS | NIL;
        n.elem = elem;
        n.term = nil;
        self.make(n)
    }

    pub fn map(&mut self, key: Ty, val: Ty) -> Ty {
        let mut n = Node::empty();
        n.bits = MAP;
        n.key = key;
        n.val = val;
        self.make(n)
    }

    /// The built-in of row `row`, which takes `arity` arguments.
    pub fn built_in(&mut self, row: u32, arity: u32) -> Ty {
        let mut n = Node::empty();
        n.bits = FUN;
        n.ret = ANY;
        n.row = row;
        n.arity = arity;
        self.make(n)
    }

    /// A fun of `arity` arguments that returns a `ret`.
    pub fn fun(&mut self, ret: Ty, arity: u32) -> Ty {
        let mut n = Node::empty();
        n.bits = FUN;
        n.ret = ret;
        n.arity = arity;
        self.make(n)
    }

    /// Any term, but of the funs only those that return a `ret`.
    pub fn any_fun_of(&mut self, ret: Ty) -> Ty {
        let mut n = self.nodes[ANY as usize].clone();
        n.ret = ret;
        self.make(n)
    }

    /// Any term, but of the tuples of two elements only `pair`.
    pub fn any_but_pair(&mut self, pair: Ty) -> Ty {
        let less = self.tuple_of_size(0, true);
        let one = self.tuple_of_size(1, true);
        let more = self.tuple_of_size(3, false);
        let rest = self.kinds(ANY_BITS & !TUPLE);
        let mut all = self.join(pair, rest);
        all = self.join(all, less);
        all = self.join(all, one);
        self.join(all, more)
    }

    /// Any value of the set `var`.
    pub fn variable(&mut self, var: u32) -> Ty {
        let mut n = self.nodes[ANY as usize].clone();
        n.var = var;
        self.make(n)
    }

    /// Any term, but if it is a list, one of `elem` with an end from `end`; nothing else is from `end`.
    pub fn list_ending(&mut self, elem: Ty, end: Ty) -> Ty {
        let cells = self.kinds(CONS);
        let end = self.without(end, cells);
        if elem == ANY && end == self.kinds(ANY_BITS & !CONS) {
            // The same terms, so the same type.
            return ANY;
        }
        let mut n = self.nodes[end as usize].clone();
        n.bits |= CONS;
        n.elem = elem;
        n.term = end;
        self.make(n)
    }

    /// What may be equal (`==`) to a `t`: `1 == 1.0`, wherever it is in a term.
    pub fn equal_to(&mut self, t: Ty) -> Ty {
        // Bounded by `depth`.
        let mut n = self.nodes[t as usize].clone();
        if n.bits & (INT | FLOAT) != 0 {
            n.bits |= INT | FLOAT;
            n.lo = LEAST;
            n.hi = MOST;
        }
        n.var = 0;
        if n.depth > 0 {
            n.elem = self.equal_to(n.elem);
            n.term = self.equal_to(n.term);
            n.key = self.equal_to(n.key);
            n.val = self.equal_to(n.val);
            let mut k = 0;
            while k < n.tuples.len() {
                let mut j = 0;
                while j < n.tuples[k].elems.len() {
                    n.tuples[k].elems[j] = self.equal_to(n.tuples[k].elems[j]);
                    j += 1;
                }
                k += 1;
            }
        }
        self.make(n)
    }

    /// `now`, which `was` has grown to, with the bounds that grew at the next of a few places,
    /// also those of what is in it. (`MAX_DEPTH` bounds the recursion.)
    pub fn widened(&mut self, was: Ty, now: Ty) -> Ty {
        // `ANY` alone is made of itself, and nothing grows from it or beyond it.
        if was == now || was == NONE || now == NONE || was == ANY || now == ANY {
            return now;
        }
        let at = place(was, now);
        if (self.memo.widened[at].0, self.memo.widened[at].1) == (was, now) {
            return self.memo.widened[at].2;
        }
        let more = self.widened_node(was, now);
        self.memo.widened[at] = (was, now, more);
        more
    }

    fn widened_node(&mut self, was: Ty, now: Ty) -> Ty {
        let old = self.nodes[was as usize].clone();
        let mut n = self.nodes[now as usize].clone();
        if old.bits & n.bits & INT != 0 {
            if n.lo < old.lo {
                n.lo = if n.lo >= 0 {
                    0
                } else if n.lo >= FIX_MIN {
                    FIX_MIN
                } else {
                    LEAST
                };
            }
            if n.hi > old.hi {
                n.hi = if n.hi <= FIX_MAX { FIX_MAX } else { MOST };
            }
        }
        n.elem = self.widened(old.elem, n.elem);
        n.term = self.widened(old.term, n.term);
        n.key = self.widened(old.key, n.key);
        n.val = self.widened(old.val, n.val);
        n.ret = self.widened(old.ret, n.ret);
        let mut k = 0;
        while k < n.tuples.len() {
            let mut of = 0;
            while of < old.tuples.len() && self.shape_key(&old.tuples[of]) != self.shape_key(&n.tuples[k]) {
                of += 1;
            }
            let mut e = 0;
            while of < old.tuples.len() && e < old.tuples[of].elems.len() && e < n.tuples[k].elems.len() {
                n.tuples[k].elems[e] = self.widened(old.tuples[of].elems[e], n.tuples[k].elems[e]);
                e += 1;
            }
            k += 1;
        }
        self.make(n)
    }

    /// Any term, but of a list only the elements `elem`.
    pub fn any_list_of(&mut self, elem: Ty) -> Ty {
        let end = self.kinds(ANY_BITS & !CONS);
        self.list_ending(elem, end)
    }

    /// Any element of the list `t`, up to wherever it ends.
    pub fn in_list(&self, t: Ty) -> Ty {
        let n = &self.nodes[t as usize];
        if self.nodes[n.term as usize].bits & CONS != 0 {
            ANY
        } else {
            n.elem
        }
    }

    /// Whether what `v` says rests on a variable.
    pub fn open(&self, v: &[Ty]) -> bool {
        let mut open = false;
        let mut k = 0;
        while k < v.len() {
            open |= self.nodes[v[k] as usize].open;
            k += 1;
        }
        open
    }

    /// `t`, where it is a position as one in `ctx`.
    pub fn with_position(&mut self, t: Ty, ctx: u32) -> Ty {
        let mut n = self.nodes[t as usize].clone();
        n.pos = ctx;
        self.make(n)
    }

    pub fn position(&mut self, ctx: u32) -> Ty {
        let mut n = Node::empty();
        n.bits = POS;
        n.pos = ctx;
        self.make(n)
    }

    // ---- Lattice ----

    /// `a ⊑ b`: every value of `a` is a value of `b`.
    pub fn leq(&mut self, a: Ty, b: Ty) -> bool {
        leq(&self.nodes, &mut self.memo.leq, a, b)
    }

    /// `leq` element by element, of lists of one length.
    pub fn leq_all(&mut self, a: &[Ty], b: &[Ty]) -> bool {
        leq_all(&self.nodes, &mut self.memo.leq, a, b)
    }

    fn leq_tuples(&mut self, a: &[Shape], b: &[Shape]) -> bool {
        leq_tuples(&self.nodes, &mut self.memo.leq, a, b)
    }

    /// The least type (as far as this lattice says) holding both.
    pub fn join(&mut self, a: Ty, b: Ty) -> Ty {
        if a == b || b == NONE {
            return a;
        }
        if a == NONE {
            return b;
        }
        if self.leq(a, b) {
            return b;
        }
        if self.leq(b, a) {
            return a;
        }
        let at = place(a, b);
        if (self.memo.join[at].0, self.memo.join[at].1) == (a, b) {
            return self.memo.join[at].2;
        }
        let both = self.join_nodes(a, b);
        self.memo.join[at] = (a, b, both);
        both
    }

    fn join_nodes(&mut self, a: Ty, b: Ty) -> Ty {
        let x = self.nodes[a as usize].clone();
        let y = self.nodes[b as usize].clone();
        let mut n = Node::empty();
        n.bits = x.bits | y.bits;
        n.var = if x.var == y.var { x.var } else { 0 };
        if x.bits & ATOM == 0 {
            n.atoms = y.atoms.clone();
        } else if y.bits & ATOM == 0 {
            n.atoms = x.atoms.clone();
        } else if !x.atoms.is_empty() && !y.atoms.is_empty() {
            n.atoms = union_atoms(&x.atoms, &y.atoms);
        }
        if x.bits & INT == 0 {
            n.lo = y.lo;
            n.hi = y.hi;
        } else if y.bits & INT == 0 {
            n.lo = x.lo;
            n.hi = x.hi;
        } else {
            n.lo = if x.lo < y.lo { x.lo } else { y.lo };
            n.hi = if x.hi > y.hi { x.hi } else { y.hi };
        }
        n.pos = if x.bits & POS == 0 {
            y.pos
        } else if y.bits & POS == 0 || x.pos == y.pos {
            x.pos
        } else {
            NO_CTX
        };
        n.elem = self.join(x.elem, y.elem);
        n.term = self.join(x.term, y.term);
        n.key = self.join(x.key, y.key);
        n.val = self.join(x.val, y.val);
        n.ret = self.join(x.ret, y.ret);
        n.row = if x.bits & FUN == 0 {
            y.row
        } else if y.bits & FUN == 0 || x.row == y.row {
            x.row
        } else {
            NO_ROW
        };
        n.arity = if x.bits & FUN == 0 {
            y.arity
        } else if y.bits & FUN == 0 || x.arity == y.arity {
            x.arity
        } else {
            ANY_ARITY
        };
        n.tuples = self.join_tuples(&x.tuples, &y.tuples);
        self.make(n)
    }

    /// What a shape is tagged with, if its first element is one atom or one integer.
    fn tag_of(&self, s: &Shape) -> (u32, u64) {
        if s.elems.is_empty() {
            return (0, 0);
        }
        let n = &self.nodes[s.elems[0] as usize];
        if n.bits == ATOM && n.atoms.len() == 1 {
            (ATOM, n.atoms[0] as u64)
        } else if n.bits == INT && n.lo == n.hi {
            (INT, n.lo as u64)
        } else {
            (0, 0)
        }
    }

    fn join_shape(&mut self, a: &Shape, b: &Shape) -> Shape {
        if a.again || b.again {
            if leq_shape(&self.nodes, &mut self.memo.leq, a, b) {
                return b.clone();
            }
            if leq_shape(&self.nodes, &mut self.memo.leq, b, a) {
                return a.clone();
            }
        }
        let exact = a.exact && b.exact && a.size == b.size;
        let mut elems = Vec::new();
        let m = elems_max(a, b);
        let mut k = 0;
        while k < m {
            let last = (a.again && k + 1 == a.elems.len()) || (b.again && k + 1 == b.elems.len());
            // What goes on as one of them goes on as both, if they are of one size.
            elems.push(if last && !exact { ANY } else { self.join(elem_of(a, k), elem_of(b, k)) });
            k += 1;
        }
        shape(if a.size < b.size { a.size } else { b.size }, exact, &elems, a.again || b.again)
    }

    /// Shapes of the same size and tag are one; the list is ordered by those, and collapses
    /// to one shape when it is too long.
    fn join_tuples(&mut self, a: &[Shape], b: &[Shape]) -> Vec<Shape> {
        if a.is_empty() {
            return b.to_vec();
        }
        let mut out = a.to_vec();
        let mut k = 0;
        while k < b.len() {
            self.add_shape(&mut out, &b[k]);
            k += 1;
        }
        self.few_shapes(out)
    }

    fn few_shapes(&mut self, v: Vec<Shape>) -> Vec<Shape> {
        if v.len() <= MAX_TUPLES {
            return v;
        }
        let mut one = v[0].clone();
        let mut k = 1;
        while k < v.len() {
            one = self.join_shape(&one, &v[k]);
            k += 1;
        }
        alloc::vec![one]
    }

    fn shape_key(&self, s: &Shape) -> (u32, bool, (u32, u64)) {
        (s.size, s.exact, self.tag_of(s))
    }

    fn add_shape(&mut self, out: &mut Vec<Shape>, s: &Shape) {
        let key = self.shape_key(s);
        // Where it goes: the first shape whose key is not below it.
        let mut at = 0;
        while at < out.len() && self.shape_key(&out[at]) < key {
            at += 1;
        }
        if at < out.len() && self.shape_key(&out[at]) == key {
            out[at] = self.join_shape(&out[at].clone(), s);
        } else {
            out.insert(at, s.clone());
        }
    }

    /// What both say: the values of `a` that are values of `b` (or some more: never fewer).
    pub fn meet(&mut self, a: Ty, b: Ty) -> Ty {
        if a == b || b == NONE || a == NONE {
            return if a == b { a } else { NONE };
        }
        if self.leq(a, b) {
            return a;
        }
        if self.leq(b, a) {
            return b;
        }
        let at = place(a, b);
        if (self.memo.meet[at].0, self.memo.meet[at].1) == (a, b) {
            return self.memo.meet[at].2;
        }
        let both = self.meet_nodes(a, b);
        self.memo.meet[at] = (a, b, both);
        both
    }

    fn meet_nodes(&mut self, a: Ty, b: Ty) -> Ty {
        let x = self.nodes[a as usize].clone();
        let y = self.nodes[b as usize].clone();
        let mut n = Node::empty();
        n.bits = x.bits & y.bits;
        n.var = if x.var != 0 { x.var } else { y.var };
        if n.bits & ATOM != 0 {
            if x.atoms.is_empty() {
                n.atoms = y.atoms.clone();
            } else if y.atoms.is_empty() {
                n.atoms = x.atoms.clone();
            } else {
                n.atoms = select_atoms(&x.atoms, &y.atoms, true);
                if n.atoms.is_empty() {
                    n.bits &= !ATOM;
                }
            }
        }
        if n.bits & INT != 0 {
            n.lo = if x.lo > y.lo { x.lo } else { y.lo };
            n.hi = if x.hi < y.hi { x.hi } else { y.hi };
            if n.lo > n.hi {
                n.bits &= !INT;
            }
        }
        if n.bits & POS != 0 {
            n.pos = if x.pos == NO_CTX { y.pos } else { x.pos };
            if y.pos != NO_CTX && y.pos != n.pos {
                n.bits &= !POS;
            }
        }
        if n.bits & CONS != 0 {
            n.elem = self.meet(x.elem, y.elem);
            n.term = self.meet(x.term, y.term);
            if n.elem == NONE || n.term == NONE {
                n.bits &= !CONS;
            }
        }
        if n.bits & MAP != 0 {
            n.key = self.meet(x.key, y.key);
            n.val = self.meet(x.val, y.val);
        }
        if n.bits & FUN != 0 {
            n.ret = self.meet(x.ret, y.ret);
            n.row = if x.row == NO_ROW { y.row } else { x.row };
            n.arity = if x.arity == ANY_ARITY { y.arity } else { x.arity };
            if y.arity != ANY_ARITY && y.arity != n.arity {
                n.bits &= !FUN;
            }
        }
        if n.bits & TUPLE != 0 {
            n.tuples = self.meet_tuples(&x.tuples, &y.tuples);
            if n.tuples.is_empty() {
                n.bits &= !TUPLE;
            }
        }
        self.make(n)
    }

    /// `None` if no tuple has both shapes.
    fn meet_shape(&mut self, a: &Shape, b: &Shape) -> Option<Shape> {
        let size = if a.size > b.size { a.size } else { b.size };
        if (a.exact && a.size != size) || (b.exact && b.size != size) {
            return None;
        }
        if a.again || b.again {
            if leq_shape(&self.nodes, &mut self.memo.leq, a, b) {
                return Some(a.clone());
            }
            if leq_shape(&self.nodes, &mut self.memo.leq, b, a) {
                return Some(b.clone());
            }
        }
        let both = a.again && b.again;
        let m = elems_max(a, b);
        let mut elems = Vec::new();
        let mut empty = false;
        let mut k = 0;
        while k < m {
            let (x, y) = (self.elem_at(a, k), self.elem_at(b, k));
            let e = if both && k + 1 == m {
                // One ends, as the other ends or goes on; or both go on.
                let (x, y) = (self.meet(x, elem_of(b, k)), self.meet(elem_of(a, k), y));
                self.join(x, y)
            } else {
                self.meet(x, y)
            };
            empty |= e == NONE;
            elems.push(e);
            k += 1;
        }
        if empty {
            None
        } else {
            Some(shape(size, a.exact || b.exact, &elems, both))
        }
    }

    fn meet_tuples(&mut self, a: &[Shape], b: &[Shape]) -> Vec<Shape> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < a.len() {
            let mut j = 0;
            while j < b.len() {
                if let Some(s) = self.meet_shape(&a[i], &b[j]) {
                    self.add_shape(&mut out, &s);
                }
                j += 1;
            }
            i += 1;
        }
        self.few_shapes(out)
    }

    /// `a` without the values of `b`, where that can be said: whole kinds of term, single
    /// atoms, shapes of tuples. What is left holds at least every value of `a` not in `b`.
    pub fn without(&mut self, a: Ty, b: Ty) -> Ty {
        let x = self.nodes[a as usize].clone();
        let y = self.nodes[b as usize].clone();
        if y.var != 0 {
            return a;
        }
        let mut n = x;
        n.bits &= !(y.bits & (FLOAT | NIL | PID | PORT | REF | RECORD | BITS | CTX));
        if y.bits & INT != 0 && n.bits & INT != 0 {
            // From one end only: what is left has no holes.
            let low = y.lo <= n.lo;
            let high = y.hi >= n.hi;
            if low && high {
                n.bits &= !INT;
            } else if low && y.hi >= n.lo {
                n.lo = y.hi + 1;
            } else if high && y.lo <= n.hi {
                n.hi = y.lo - 1;
            }
        }
        if y.bits & ATOM != 0 && n.bits & ATOM != 0 {
            if y.atoms.is_empty() {
                n.bits &= !ATOM;
            } else if !n.atoms.is_empty() {
                n.atoms = select_atoms(&n.atoms, &y.atoms, false);
                if n.atoms.is_empty() {
                    n.bits &= !ATOM;
                }
            }
        }
        if y.bits & CONS != 0 && self.leq(n.elem, y.elem) && self.leq(n.term, y.term) {
            n.bits &= !CONS;
        }
        if y.bits & MAP != 0 && self.leq(n.key, y.key) && self.leq(n.val, y.val) {
            n.bits &= !MAP;
        }
        let arity = y.arity == ANY_ARITY || y.arity == n.arity;
        if y.bits & FUN != 0 && y.row == NO_ROW && arity && self.leq(n.ret, y.ret) {
            n.bits &= !FUN;
        }
        if n.bits & TUPLE != 0 && y.bits & TUPLE != 0 {
            let mut left = Vec::new();
            let mut k = 0;
            while k < n.tuples.len() {
                if !self.leq_tuples(&n.tuples[k..k + 1], &y.tuples) {
                    left.push(n.tuples[k].clone());
                }
                k += 1;
            }
            if left.is_empty() {
                n.bits &= !TUPLE;
            }
            n.tuples = left;
        }
        self.make(n)
    }

    // ---- Reading types ----

    /// Element `i` of a tuple of type `t`; `None` if `t` may be something else than a tuple
    /// with that element.
    pub fn element(&mut self, t: Ty, i: u32) -> Option<Ty> {
        let n = self.nodes[t as usize].clone();
        if n.bits & !TUPLE != 0 {
            return None;
        }
        let mut out = NONE;
        let mut ok = true;
        let mut k = 0;
        while k < n.tuples.len() {
            ok &= n.tuples[k].size > i;
            let e = self.elem_at(&n.tuples[k], i as usize);
            out = self.join(out, e);
            k += 1;
        }
        if ok {
            Some(out)
        } else {
            None
        }
    }

    /// Any element of a tuple of type `t`.
    pub fn some_element(&mut self, t: Ty) -> Ty {
        let n = self.nodes[t as usize].clone();
        let mut out = NONE;
        let mut k = 0;
        while k < n.tuples.len() {
            let s = &self.unrolled(&n.tuples[k]);
            if !s.exact || s.size as usize > s.elems.len() {
                out = ANY;
            }
            let mut j = 0;
            while j < s.elems.len() {
                out = self.join(out, s.elems[j]);
                j += 1;
            }
            k += 1;
        }
        out
    }

    /// `t` (a tuple) with any element replaced: only its size is still known.
    pub fn sizes(&mut self, t: Ty) -> Ty {
        let mut n = self.nodes[t as usize].clone();
        n.var = 0;
        n.bits &= TUPLE;
        let shapes = core::mem::take(&mut n.tuples);
        let mut k = 0;
        while k < shapes.len() {
            let s = Shape { size: shapes[k].size, exact: shapes[k].exact, elems: Vec::new(), again: false };
            self.add_shape(&mut n.tuples, &s);
            k += 1;
        }
        self.make(n)
    }

    /// The tuples of `t` whose element `i` may be an `e`, with that said of it.
    pub fn with_element(&mut self, t: Ty, i: u32, e: Ty) -> Ty {
        if i as usize >= MAX_ELEMS {
            return t;
        }
        let mut elems = Vec::new();
        elems.resize(i as usize, ANY);
        elems.push(e);
        let mut n = Node::empty();
        n.bits = TUPLE;
        n.tuples = alloc::vec![Shape { size: i + 1, exact: false, elems, again: false }];
        let want = self.make(n);
        self.meet(t, want)
    }

    /// `t` (a tuple) with element `i` replaced by an `e`.
    pub fn set_element(&mut self, t: Ty, i: u32, e: Ty) -> Ty {
        let mut n = self.nodes[t as usize].clone();
        n.var = 0;
        n.bits &= TUPLE;
        let i = i as usize;
        let shapes = core::mem::take(&mut n.tuples);
        let mut k = 0;
        while k < shapes.len() {
            let mut s = self.unrolled(&shapes[k]);
            if i < MAX_ELEMS {
                while s.elems.len() <= i {
                    s.elems.push(ANY);
                }
                s.elems[i] = e;
            }
            self.add_shape(&mut n.tuples, &s);
            k += 1;
        }
        self.make(n)
    }

    /// The tail of a cons cell of type `t`.
    pub fn tail(&mut self, t: Ty) -> Ty {
        let (elem, term) = {
            let n = &self.nodes[t as usize];
            (n.elem, n.term)
        };
        let c = self.cons(elem, term);
        self.join(c, term)
    }

    /// The cons cell of `head` on `tail`.
    pub fn push(&mut self, head: Ty, tail: Ty) -> Ty {
        if head == NONE || tail == NONE {
            return NONE;
        }
        if tail == ANY {
            return self.cons(ANY, ANY);
        }
        let n = self.nodes[tail as usize].clone();
        let elem = self.join(head, n.elem);
        let mut end = n.clone();
        end.bits &= !CONS;
        let end = self.make(end);
        let term = self.join(end, n.term);
        self.cons(elem, term)
    }

    /// Whether `t` holds exactly one value that a comparison can rule out: one atom, one small
    /// integer, or `[]`.
    pub fn is_single(&self, t: Ty) -> bool {
        let n = &self.nodes[t as usize];
        n.bits == NIL || (n.bits == ATOM && n.atoms.len() == 1) || (n.bits == INT && n.lo == n.hi)
    }

    /// Copy type `t` of table `from` into this one.
    pub fn import(&mut self, from: &Types, t: Ty) -> Ty {
        if t <= ANY {
            return t;
        }
        let mut n = from.nodes[t as usize].clone();
        n.elem = self.import(from, n.elem);
        n.term = self.import(from, n.term);
        n.key = self.import(from, n.key);
        n.val = self.import(from, n.val);
        n.ret = self.import(from, n.ret);
        let mut k = 0;
        while k < n.tuples.len() {
            let mut j = 0;
            while j < n.tuples[k].elems.len() {
                n.tuples[k].elems[j] = self.import(from, n.tuples[k].elems[j]);
                j += 1;
            }
            k += 1;
        }
        self.make(n)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{join, leq};
    use super::*;

    /// A bound that grows inside of a type is widened as one that is a type of its own, whatever
    /// the rest of the type is.
    #[test]
    fn bounds_inside_of_types_are_widened() {
        let t = &mut Types::new();
        let (tag, list) = (t.atom(77), t.kinds(NIL | CONS));
        let (few, more, all) = (t.ints(0, 1), t.ints(0, 2), t.ints(0, FIX_MAX));
        assert_eq!(t.widened(few, more), all);
        let mut state = |n: Ty| {
            let pair = t.tuple(alloc::vec![tag, list, n]);
            let some = t.cons(pair, NONE);
            let nil = t.kinds(NIL);
            t.join(some, nil)
        };
        let (was, now, says) = (state(few), state(more), state(all));
        assert_eq!(t.widened(was, now), says);
        for other in [NONE, ANY, tag, list, few] {
            assert_eq!(t.widened(ANY, other), other);
            assert_eq!(t.widened(NONE, other), other);
            assert_eq!(t.widened(other, ANY), ANY);
        }
    }

    /// A tuple that goes on is of every length, and no other.
    #[test]
    fn a_chain_is_what_it_is_made_of() {
        let t = &mut Types::new();
        let (k, v, end) = (t.atom(77), t.ints(0, 9), t.atom(78));
        let chain = t.chain(alloc::vec![k, v, end]);
        let mut link = end;
        for _ in 0..4 {
            link = t.tuple(alloc::vec![k, v, link]);
            assert!(t.leq(link, chain));
            assert!(!t.leq(chain, link));
            assert_eq!(t.join(link, chain), chain);
            assert_eq!(t.meet(link, chain), link);
        }
        let more = t.join(chain, end);
        assert_eq!(t.element(chain, 0), Some(k));
        assert_eq!(t.element(chain, 2), Some(more));
        let once = t.tuple(alloc::vec![k, v, more]);
        assert!(t.leq(once, chain) && t.leq(chain, once));
        // Something else at the end, or on the way.
        let nil = t.kinds(NIL);
        let bad = t.tuple(alloc::vec![k, v, nil]);
        let deep = t.tuple(alloc::vec![k, v, bad]);
        let other = t.tuple(alloc::vec![v, v, end]);
        let other = t.tuple(alloc::vec![k, v, other]);
        for x in [bad, deep, other, ANY] {
            assert!(!t.leq(x, chain));
            let both = t.join(x, chain);
            assert!(t.leq(x, both) && t.leq(chain, both));
        }
        // Of two that go on, what both may be.
        let wide = t.chain(alloc::vec![k, ANY, nil]);
        assert_eq!(t.meet(chain, wide), NONE);
        let ends = t.join(nil, end);
        let wide = t.chain(alloc::vec![k, ANY, ends]);
        assert!(t.leq(chain, wide) && !t.leq(wide, chain));
        assert_eq!((t.join(chain, wide), t.meet(chain, wide)), (wide, chain));
        let three = t.tuple_of_size(3, true);
        assert_eq!((t.meet(chain, three), t.join(chain, three)), (chain, three));
        assert_eq!(t.limit(chain, 0), three);
        let anything = t.tuple(alloc::vec![k, v, ANY]);
        assert_eq!(t.chain(alloc::vec![k, v, ANY]), anything);
        // Many other tuples are one with it.
        let mut all = chain;
        for tag in 100..100 + 2 * MAX_TUPLES as u32 {
            let tag = t.atom(tag);
            let one = t.tuple(alloc::vec![tag, all]);
            all = t.join(all, one);
        }
        assert!(t.leq(chain, all));
    }

    /// What is said of one tuple of a chain is not said of the next.
    #[test]
    fn the_tuples_of_a_chain_differ() {
        let t = &mut Types::new();
        let (k, one, two, v, end) = (t.ints(0, 9), t.int(1), t.int(2), t.atom(77), t.atom(78));
        let chain = t.chain(alloc::vec![k, v, end]);
        let last = t.tuple(alloc::vec![two, v, end]);
        let term = t.tuple(alloc::vec![one, v, last]);
        assert!(t.leq(term, chain));
        // Its first key is looked at, or replaced.
        let rest = t.join(chain, end);
        let looked = t.with_element(chain, 0, one);
        let put = t.set_element(chain, 0, v);
        let term_put = t.set_element(term, 0, v);
        assert!(t.leq(term, looked) && t.leq(term_put, put) && !t.leq(chain, looked));
        assert_eq!((t.element(looked, 0), t.element(looked, 2)), (Some(one), Some(rest)));
        assert_eq!((t.element(put, 0), t.element(put, 2)), (Some(v), Some(rest)));
        // So is what comes next: then nothing goes on.
        let cut = t.set_element(chain, 2, one);
        assert_eq!(t.element(cut, 2), Some(one));
        let ends = t.with_element(chain, 2, end);
        assert_eq!(t.element(ends, 2), Some(end));
        // Any element is any of the first tuple, which may be the rest of the chain.
        let any = t.some_element(chain);
        assert!(t.leq(k, any) && t.leq(v, any) && t.leq(rest, any));
        let any = t.some_element(term);
        let of_chain = t.some_element(chain);
        assert!(t.leq(any, of_chain));
    }

    /// Tuples that only differed in what is left out are one.
    #[test]
    fn a_limited_type_has_no_shape_twice() {
        let t = &mut Types::new();
        let (a, b) = (t.atom(77), t.atom(78));
        let (x, y) = (t.tuple(alloc::vec![a, a]), t.tuple(alloc::vec![b, a]));
        let both = t.join(x, y);
        let (less, pair) = (t.limit(both, 0), t.tuple_of_size(2, true));
        assert_eq!(less, pair);
    }

    /// Facts and the types of the same values say the same of each other.
    #[test]
    fn facts_have_types() {
        let mut facts = alloc::vec![ValFact::Any, ValFact::Boolean, ValFact::Nil, ValFact::Float];
        for id in [ATOM_TRUE, ATOM_FALSE, 77] {
            facts.push(ValFact::Atom { id });
        }
        for (lo, hi) in [(FIX_MIN, FIX_MAX), (0, 0), (-5, 9), (9, FIX_MAX)] {
            facts.push(ValFact::SmallInt { lo, hi });
        }
        for arity in [0, 1, 2, 255, 70_000] {
            facts.push(ValFact::Tuple { arity });
        }
        let mut t = Types::new();
        for a in &facts {
            let x = t.of(*a);
            for b in &facts {
                let y = t.of(*b);
                assert_eq!(t.leq(x, y), leq(*a, *b), "{a:?} {b:?}");
                let both = t.join(x, y);
                let least = t.of(join(*a, *b));
                assert!(t.leq(both, least), "{a:?} {b:?}");
            }
        }
    }
}
