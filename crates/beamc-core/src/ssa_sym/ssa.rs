//! Representation-free symbolic semantics of SSA instructions and terminators (layer L2,
//! shared by `mach_verify` and `opt_verify`).
//!
//! `instr_sym` / `term_sym` are pure functions of the instruction and the symbols of its
//! operands (in `lower_rt::instr_uses` / `term_uses` order): callers keep their own
//! environments (several functions may share one arena). Each result says how the
//! instruction may be executed:
//!
//! * `Pure`: defines `defs[i] = sym_i`, no effect, never fails (it may be *stuck* on
//!   ill-typed operands, which the source-safety premise P-PROG excludes);
//! * `Fallible`: as `Pure` when `fails` is false, otherwise control leaves to `exit`;
//! * `Raising`: as `Pure` when `fails` is false, otherwise an exception is raised (handled by
//!   the block's handler or propagated);
//! * `Effect`: a call / runtime interaction the target must perform itself;
//! * `Marker`: no value semantics (`Line`, `RedsCheck` — yields are erased from traces,
//!   `HeapCheck` — its GC safepoint is the target's business).
//!
//! Every `instr_sym` arm is meant to carry one Lean lemma relating it to `FullSsa.execPrim`
//! through `CoreToFullSsa` (`BeamcProofs/SsaSym/`).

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

use super::sym::{Arena, Node, NONE};
use crate::ssa::{BlockId, SsaFunction, SsaInstr, SsaTerm, ValId, ValType};
use alloc::vec::Vec;

pub const OP_ADD_TERM: u16 = 1;
pub const OP_SUB_TERM: u16 = 2;
pub const OP_ADD_I64: u16 = 3;
pub const OP_SUB_I64: u16 = 4;
pub const OP_EQ_I64: u16 = 5;
pub const OP_LT_I64: u16 = 6;
/// `b` is `Int(index)`.
pub const OP_TUPLE_GET: u16 = 7;
pub const OP_CONS_HEAD: u16 = 8;
pub const OP_CONS_TAIL: u16 = 9;
/// `TypeTest(t)`: `OP_TYPE_TEST + t as u16` (Bool).
pub const OP_TYPE_TEST: u16 = 100;
/// `TestArity(n)`: `b` is `Int(n)` (Bool; operand must be a tuple).
pub const OP_TEST_ARITY: u16 = 10;
/// `IsTaggedTuple`: `b` is `Int(arity << 32 | tag_atom)` (Bool).
pub const OP_IS_TAGGED_TUPLE: u16 = 11;
/// Term comparisons `Cmp(c)`: `OP_CMP + c as u16` (Bool).
pub const OP_CMP: u16 = 200;
pub const OP_MUL_I64: u16 = 12;
/// `MakeTuple`: `a` is an operand list (`OP_LIST` chain), `b` is `Int(arity)`.
pub const OP_MAKE_TUPLE: u16 = 14;
/// `MakeCons(head, tail)`.
pub const OP_MAKE_CONS: u16 = 15;
/// Operand list cell `(head, rest)`; `NONE` ends the list.
pub const OP_LIST: u16 = 16;
/// `BoxI64`: the integer of an i64 lane.
pub const OP_BOX_I64: u16 = 17;
/// `UnboxI64`: the i64 of a fixnum-range integer (fails otherwise).
pub const OP_UNBOX_I64: u16 = 18;

/// Hash-consed operand list of `xs`.
pub fn list(ar: &mut Arena, xs: &[u32]) -> u32 {
    let mut acc = NONE;
    let mut i = xs.len();
    while i > 0 {
        i -= 1;
        acc = ar.intern(Node::Op(OP_LIST, xs[i], acc));
    }
    acc
}

/// Elements of an operand list.
pub fn list_items(ar: &Arena, mut l: u32, out: &mut Vec<u32>) -> bool {
    while l != NONE {
        match ar.get(l) {
            Node::Op(OP_LIST, h, rest) => {
                out.push(h);
                l = rest;
            }
            _ => return false,
        }
    }
    true
}
pub const OP_MUL_TERM: u16 = 13;
/// Wrapping (two's-complement, never failing) I64 arithmetic: the SSA forms without an
/// overflow exit (`Prim.wrapI64`). Distinct from the checked `OP_*_I64` so that hash-consing
/// never identifies a wrapping result with a checked one.
pub const OP_ADD_I64_WRAP: u16 = 19;
pub const OP_SUB_I64_WRAP: u16 = 20;
pub const OP_MUL_I64_WRAP: u16 = 21;

pub fn type_test_code(t: crate::ssa::TypeTest) -> u16 {
    use crate::ssa::TypeTest as T;
    match t {
        T::Integer => 0,
        T::Float => 1,
        T::Number => 2,
        T::Atom => 3,
        T::Pid => 4,
        T::Reference => 5,
        T::Port => 6,
        T::Nil => 7,
        T::Binary => 8,
        T::Bitstring => 9,
        T::List => 10,
        T::NonEmptyList => 11,
        T::Tuple => 12,
        T::Map => 13,
        T::Function => 14,
        T::Boolean => 15,
        T::AnyNativeRecord => 16,
    }
}

pub fn cmp_code(c: crate::ssa::CmpOp) -> u16 {
    use crate::ssa::CmpOp as C;
    match c {
        C::EqExact => 0,
        C::NeExact => 1,
        C::Eq => 2,
        C::Ne => 3,
        C::Lt => 4,
        C::Ge => 5,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Pure,
    Fallible,
    Raising,
    Effect,
    Marker,
    /// No rule yet (the caller reports the function as uncovered).
    Unsupported,
}

#[derive(Debug, Clone)]
pub struct InstrSym {
    pub kind: Kind,
    /// Values defined and their symbols (`NONE` for results of effects).
    pub defs: Vec<(ValId, u32)>,
    /// Failure predicate (`Fallible` / `Raising`), `NONE` otherwise.
    pub fails: u32,
    pub exit: Option<BlockId>,
}

fn vt(f: &SsaFunction, v: &ValId) -> ValType {
    f.val_types[v.0 as usize]
}

fn all3(f: &SsaFunction, a: &ValId, b: &ValId, c: &ValId, t: ValType) -> bool {
    vt(f, a) == t && vt(f, b) == t && vt(f, c) == t
}

fn all_of(f: &SsaFunction, vs: &[ValId], t: ValType) -> bool {
    let mut i = 0;
    while i < vs.len() {
        if vt(f, &vs[i]) != t {
            return false;
        }
        i += 1;
    }
    true
}

fn pure(dst: ValId, s: u32) -> InstrSym {
    let mut defs = Vec::new();
    defs.push((dst, s));
    InstrSym {
        kind: Kind::Pure,
        defs,
        fails: NONE,
        exit: None,
    }
}

fn other(kind: Kind) -> InstrSym {
    InstrSym {
        kind,
        defs: Vec::new(),
        fails: NONE,
        exit: None,
    }
}

fn arg(args: &[u32], i: usize) -> u32 {
    if i < args.len() {
        args[i]
    } else {
        NONE
    }
}

/// `t` boxed as the atom `true` / `false` (`OP_BOX_BOOL`) when `boxed`, else `t`.
fn box_bool_if(ar: &mut Arena, t: u32, boxed: bool) -> u32 {
    if boxed {
        ar.intern(Node::Op(OP_BOX_BOOL, t, NONE))
    } else {
        t
    }
}

/// Symbolic meaning of `ins` with operand symbols `args` (in `instr_uses` order).
pub fn instr_sym(ar: &mut Arena, f: &SsaFunction, ins: &SsaInstr, args: &[u32]) -> InstrSym {
    match ins {
        SsaInstr::ConstSmall { dst, val } => {
            // A1: the node carries the lane type (`CoreToFullSsa` lowers by `dst`'s type).
            let ty = vt(f, dst);
            if ty == ValType::Term {
                let n = ar.intern(Node::Int(*val));
                pure(*dst, n)
            } else if ty == ValType::I64 {
                let n = ar.intern(Node::I64C(*val));
                pure(*dst, n)
            } else if ty == ValType::Bool && (*val == 0 || *val == 1) {
                let n = ar.intern(Node::BoolC(*val == 1));
                pure(*dst, n)
            } else {
                other(Kind::Unsupported)
            }
        }
        SsaInstr::ConstAtom { dst, atom_id } => {
            // `CoreToFullSsa` lowers it to `.atom a` whatever `dst`'s type, so only the
            // `Term` lane has a meaning (a `Bool` lane would be stuck at `condBr`).
            if vt(f, dst) == ValType::Term {
                let n = ar.intern(Node::AtomC(*atom_id));
                pure(*dst, n)
            } else {
                other(Kind::Unsupported)
            }
        }
        SsaInstr::ConstNil { dst } => {
            // `NilC` is a `Term`-lane node: the binding keeps `laneOf s = val_types[dst]`.
            if vt(f, dst) != ValType::Term {
                return other(Kind::Unsupported);
            }
            let n = ar.intern(Node::NilC);
            pure(*dst, n)
        }
        SsaInstr::ConstFloatBits { dst, bits } => {
            let ty = vt(f, dst);
            if ty == ValType::F64 {
                let n = ar.intern(Node::F64C(*bits));
                pure(*dst, n)
            } else if ty == ValType::Term {
                let n = ar.intern(Node::FloatC(*bits));
                pure(*dst, n)
            } else {
                other(Kind::Unsupported)
            }
        }
        SsaInstr::ConstLiteral { dst, lit } => {
            // `LitC` is a `Term`-lane node (as `ConstNil`).
            if vt(f, dst) != ValType::Term {
                return other(Kind::Unsupported);
            }
            let n = ar.intern(Node::LitC(*lit));
            pure(*dst, n)
        }
        SsaInstr::Add {
            dst,
            lhs,
            rhs,
            overflow,
        }
        | SsaInstr::Sub {
            dst,
            lhs,
            rhs,
            overflow,
        } => {
            let sub = matches!(ins, SsaInstr::Sub { .. });
            let (a, b) = (arg(args, 0), arg(args, 1));
            if all3(f, dst, lhs, rhs, ValType::I64) {
                if overflow.is_some() {
                    let op = if sub { OP_SUB_I64 } else { OP_ADD_I64 };
                    let s = ar.intern(Node::Op(op, a, b));
                    let mut r = pure(*dst, s);
                    r.kind = Kind::Fallible;
                    r.fails = ar.intern(Node::Fails(op, a, b));
                    r.exit = *overflow;
                    r
                } else {
                    // No overflow exit: wrapping and pure (lead ruling 05:11, `Prim.wrapI64`).
                    let op = if sub {
                        OP_SUB_I64_WRAP
                    } else {
                        OP_ADD_I64_WRAP
                    };
                    let s = ar.intern(Node::Op(op, a, b));
                    pure(*dst, s)
                }
            } else if all3(f, dst, lhs, rhs, ValType::Term) && overflow.is_none() {
                let op = if sub { OP_SUB_TERM } else { OP_ADD_TERM };
                let s = ar.intern(Node::Op(op, a, b));
                let mut r = pure(*dst, s);
                r.kind = Kind::Raising;
                r.fails = ar.intern(Node::Fails(op, a, b));
                r
            } else {
                other(Kind::Unsupported)
            }
        }
        SsaInstr::Mul {
            dst,
            lhs,
            rhs,
            overflow,
        } => {
            let (a, b) = (arg(args, 0), arg(args, 1));
            if all3(f, dst, lhs, rhs, ValType::I64) {
                if overflow.is_some() {
                    let s = ar.intern(Node::Op(OP_MUL_I64, a, b));
                    let mut r = pure(*dst, s);
                    r.kind = Kind::Fallible;
                    r.fails = ar.intern(Node::Fails(OP_MUL_I64, a, b));
                    r.exit = *overflow;
                    r
                } else {
                    let s = ar.intern(Node::Op(OP_MUL_I64_WRAP, a, b));
                    pure(*dst, s)
                }
            } else if all3(f, dst, lhs, rhs, ValType::Term) && overflow.is_none() {
                let s = ar.intern(Node::Op(OP_MUL_TERM, a, b));
                let mut r = pure(*dst, s);
                r.kind = Kind::Raising;
                r.fails = ar.intern(Node::Fails(OP_MUL_TERM, a, b));
                r
            } else {
                other(Kind::Unsupported)
            }
        }
        SsaInstr::CmpEq { dst, lhs, rhs } | SsaInstr::CmpLt { dst, lhs, rhs } => {
            if vt(f, lhs) == ValType::I64
                && vt(f, rhs) == ValType::I64
                && vt(f, dst) == ValType::Bool
            {
                let op = if matches!(ins, SsaInstr::CmpEq { .. }) {
                    OP_EQ_I64
                } else {
                    OP_LT_I64
                };
                let s = ar.intern(Node::Op(op, arg(args, 0), arg(args, 1)));
                pure(*dst, s)
            } else {
                other(Kind::Unsupported)
            }
        }
        SsaInstr::TupleGet { dst, tuple, idx } => {
            if vt(f, tuple) == ValType::Term && vt(f, dst) == ValType::Term {
                let i = ar.intern(Node::Int(*idx as i64));
                let s = ar.intern(Node::Op(OP_TUPLE_GET, arg(args, 0), i));
                pure(*dst, s)
            } else {
                other(Kind::Unsupported)
            }
        }
        SsaInstr::ConsHead { dst, list } | SsaInstr::ConsTail { dst, list } => {
            if vt(f, list) == ValType::Term && vt(f, dst) == ValType::Term {
                let op = if matches!(ins, SsaInstr::ConsHead { .. }) {
                    OP_CONS_HEAD
                } else {
                    OP_CONS_TAIL
                };
                let s = ar.intern(Node::Op(op, arg(args, 0), NONE));
                pure(*dst, s)
            } else {
                other(Kind::Unsupported)
            }
        }
        SsaInstr::Prim {
            dsts,
            op,
            args: pargs,
            fail,
        } => {
            use crate::ssa::PrimOp as P;
            if fail.is_some() || dsts.len() != 1 {
                return other(Kind::Unsupported);
            }
            let dt = vt(f, &dsts[0]);
            if dt != ValType::Bool && dt != ValType::Term {
                return other(Kind::Unsupported);
            }
            if !all_of(f, pargs, ValType::Term) {
                return other(Kind::Unsupported);
            }
            let n = match op {
                P::TypeTest(t) if pargs.len() == 1 => {
                    Node::Op(OP_TYPE_TEST + type_test_code(*t), arg(args, 0), NONE)
                }
                P::TestArity(k) if pargs.len() == 1 => {
                    let i = ar.intern(Node::Int(*k as i64));
                    Node::Op(OP_TEST_ARITY, arg(args, 0), i)
                }
                P::IsTaggedTuple { arity, tag_atom } if pargs.len() == 1 => {
                    let i = ar.intern(Node::Int(
                        (((*arity as u64) << 32) | *tag_atom as u64) as i64,
                    ));
                    Node::Op(OP_IS_TAGGED_TUPLE, arg(args, 0), i)
                }
                P::Cmp(c) if pargs.len() == 2 => {
                    Node::Op(OP_CMP + cmp_code(*c), arg(args, 0), arg(args, 1))
                }
                _ => return other(Kind::Unsupported),
            };
            let t = ar.intern(n);
            // A `Term` result is the test's boolean boxed as the atom `true` / `false`, a value
            // other than the `Bool` lane's: its own node, so hash-consing never merges the two.
            let s = box_bool_if(ar, t, dt == ValType::Term);
            pure(dsts[0], s)
        }
        SsaInstr::MakeTuple {
            dst,
            elems,
            stack_alloc,
        } => {
            // Every element a `Term` (a tuple holds terms at every depth: rule 8 `denoteTyped`).
            if *stack_alloc || vt(f, dst) != ValType::Term || !all_of(f, elems, ValType::Term) {
                return other(Kind::Unsupported);
            }
            let l = list(ar, args);
            let n = ar.intern(Node::Int(elems.len() as i64));
            let s = ar.intern(Node::Op(OP_MAKE_TUPLE, l, n));
            pure(*dst, s)
        }
        SsaInstr::BoxI64 { dst, src } => {
            if vt(f, src) != ValType::I64 || vt(f, dst) != ValType::Term {
                return other(Kind::Unsupported);
            }
            let s = ar.intern(Node::Op(OP_BOX_I64, arg(args, 0), NONE));
            pure(*dst, s)
        }
        SsaInstr::UnboxI64 { dst, src, fail } => {
            if vt(f, src) != ValType::Term || vt(f, dst) != ValType::I64 {
                return other(Kind::Unsupported);
            }
            let s = ar.intern(Node::Op(OP_UNBOX_I64, arg(args, 0), NONE));
            let mut r = pure(*dst, s);
            r.kind = Kind::Fallible;
            r.fails = ar.intern(Node::Fails(OP_UNBOX_I64, arg(args, 0), NONE));
            r.exit = Some(*fail);
            r
        }
        SsaInstr::MakeCons { dst, head, tail } => {
            // Head and tail `Term`s (a cons holds terms at every depth: rule 8 `denoteTyped`);
            // the result is a `Term` too (`OP_MAKE_CONS`'s lane).
            if vt(f, head) != ValType::Term || vt(f, tail) != ValType::Term || vt(f, dst) != ValType::Term {
                return other(Kind::Unsupported);
            }
            let s = ar.intern(Node::Op(OP_MAKE_CONS, arg(args, 0), arg(args, 1)));
            pure(*dst, s)
        }
        SsaInstr::Line { .. } | SsaInstr::RedsCheck { .. } | SsaInstr::HeapCheck { .. } => {
            other(Kind::Marker)
        }
        SsaInstr::CallDirect { exc, dsts, .. } => {
            if exc.is_some() || dsts.len() > 1 {
                return other(Kind::Unsupported);
            }
            let mut r = other(Kind::Effect);
            let mut i = 0;
            while i < dsts.len() {
                r.defs.push((dsts[i], NONE));
                i += 1;
            }
            r
        }
        _ => other(Kind::Unsupported),
    }
}

#[derive(Debug, Clone)]
pub enum TermSym {
    /// Successor edges: (target, argument symbols). For `Branch`, edge 0 is taken iff
    /// `cond` is true.
    Goto {
        cond: u32,
        edges: Vec<(BlockId, Vec<u32>)>,
    },
    Return(Vec<u32>),
    TailCall(u32, Vec<u32>),
    Unreachable,
    Unsupported,
}

/// Symbolic meaning of a terminator, given the symbol of every operand (`sym_of`, indexed
/// in `term_uses` order).
pub fn term_sym(t: &SsaTerm, ops: &[u32]) -> TermSym {
    match t {
        SsaTerm::Jump { target, args } => {
            let mut e = Vec::new();
            e.push((*target, take(ops, 0, args.len())));
            TermSym::Goto {
                cond: NONE,
                edges: e,
            }
        }
        SsaTerm::Branch {
            then_bb,
            then_args,
            else_bb,
            else_args,
            ..
        } => {
            let mut e = Vec::new();
            e.push((*then_bb, take(ops, 1, then_args.len())));
            e.push((*else_bb, take(ops, 1 + then_args.len(), else_args.len())));
            TermSym::Goto {
                cond: arg(ops, 0),
                edges: e,
            }
        }
        SsaTerm::Return(vs) => TermSym::Return(take(ops, 0, vs.len())),
        SsaTerm::TailCallDirect { callee, args } => {
            TermSym::TailCall(callee.0, take(ops, 0, args.len()))
        }
        SsaTerm::Unreachable => TermSym::Unreachable,
        _ => TermSym::Unsupported,
    }
}

fn take(ops: &[u32], from: usize, n: usize) -> Vec<u32> {
    let mut v = Vec::with_capacity(n);
    let mut i = 0;
    while i < n {
        v.push(arg(ops, from + i));
        i += 1;
    }
    v
}

// Validator-only extensions (`opt_verify`, `certcheck`), kept after every extracted item so
// that the extracted call graph and its line-numbered comments stay as they are.

/// `Prim FloatBox`: the boxed float term of an `F64` lane.
pub const OP_FLOAT_BOX: u16 = 22;
/// `Prim FloatUnbox` with a failure edge: the `F64` of a float term (fails otherwise).
pub const OP_FLOAT_UNBOX: u16 = 23;
/// Read-only binary-match queries (`opt_verify::sim` only): `a` is the context, `b` is
/// `OP_LIST(Int(param), Int(epoch))`, `epoch` the number of barriers the side has run on the
/// current path (`BsGetPosition`'s param is 0, `BsTestTail`'s its bits, `BsTestUnit`'s its unit).
pub const OP_BS_GET_POSITION: u16 = 24;
pub const OP_BS_TEST_TAIL: u16 = 25;
pub const OP_BS_TEST_UNIT: u16 = 26;
/// `BsEnsureAtLeast`: param is `OP_LIST(Int(bits), Int(unit))`.
pub const OP_BS_ENSURE_AT_LEAST: u16 = 27;
pub const OP_BS_ENSURE_EXACTLY: u16 = 28;
/// `BsStartMatch` with a failure edge (`opt_verify::sim`, in functions whose certificate uses
/// `ValExpr::MatchCtx`): the match context over the operand; `Fails(OP_BS_START, x)` when `x` is
/// neither a bitstring nor a match context.
pub const OP_BS_START: u16 = 29;
/// A boolean test (`TypeTest` / `TestArity` / `IsTaggedTuple` / `Cmp`) whose result is a `Term`:
/// the operand node's boolean boxed as the atom `true` / `false` (FullSsa `boxResult`).
pub const OP_BOX_BOOL: u16 = 30;

/// G3 table T, pairing key: a `CallBif mod:fun(args)` and its inline form `Prim Bif { mod,
/// fun }` (`opt::fold`) call the same BIF (the inline fast path is the BIF's own result, its
/// other inputs call the BIF on a cold path), so both give the key `(mod_atom, fun_atom, arity,
/// exception edge)` and a checker pairs two barriers with equal keys and equal argument
/// symbols. `None` for any other row.
pub fn bif_call_key(ins: &crate::ssa::SsaInstr) -> Option<(u32, u32, usize, Option<crate::ssa::BlockId>)> {
    use crate::ssa::{PrimOp, SsaInstr};
    match ins {
        SsaInstr::CallBif { mod_atom, fun_atom, args, exc, .. } => Some((*mod_atom, *fun_atom, args.len(), *exc)),
        SsaInstr::Prim {
            dsts,
            op: PrimOp::Bif { mod_atom, fun_atom, .. },
            args,
            fail,
        } => {
            if dsts.len() == 1 {
                Some((*mod_atom, *fun_atom, args.len(), *fail))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `instr_sym` extended for the translation validators (`opt_verify`, `certcheck`): also
/// `Prim FloatBox` (pure) and `Prim FloatUnbox` with a failure edge (fallible). Kept apart from
/// `instr_sym`, whose callers are extracted, so that this extension stays out of the extracted
/// call graph.
pub fn instr_sym_ext(ar: &mut Arena, f: &SsaFunction, ins: &SsaInstr, args: &[u32]) -> InstrSym {
    if let SsaInstr::Prim {
        dsts,
        op,
        args: pargs,
        fail,
    } = ins
    {
        use crate::ssa::PrimOp as P;
        if dsts.len() == 1 && pargs.len() == 1 {
            match op {
                P::FloatBox => {
                    if fail.is_none() && vt(f, &dsts[0]) == ValType::Term && vt(f, &pargs[0]) == ValType::F64 {
                        let s = ar.intern(Node::Op(OP_FLOAT_BOX, arg(args, 0), NONE));
                        return pure(dsts[0], s);
                    }
                    return other(Kind::Unsupported);
                }
                P::FloatUnbox => {
                    if fail.is_some() && vt(f, &dsts[0]) == ValType::F64 && vt(f, &pargs[0]) == ValType::Term {
                        let s = ar.intern(Node::Op(OP_FLOAT_UNBOX, arg(args, 0), NONE));
                        let mut r = pure(dsts[0], s);
                        r.kind = Kind::Fallible;
                        r.fails = ar.intern(Node::Fails(OP_FLOAT_UNBOX, arg(args, 0), NONE));
                        r.exit = *fail;
                        return r;
                    }
                    return other(Kind::Unsupported);
                }
                _ => {}
            }
        }
    }
    instr_sym(ar, f, ins, args)
}

#[cfg(test)]
mod op_code_tests {
    use super::*;

    /// Hash-consing identifies nodes by op code: no two operations may share one. `OP_TYPE_TEST`
    /// and `OP_CMP` start ranges of 100 codes each.
    #[test]
    fn op_codes_are_distinct() {
        let single = [
            OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET,
            OP_CONS_HEAD, OP_CONS_TAIL, OP_TEST_ARITY, OP_IS_TAGGED_TUPLE, OP_MUL_I64,
            OP_MAKE_TUPLE, OP_MAKE_CONS, OP_LIST, OP_BOX_I64, OP_UNBOX_I64, OP_FLOAT_BOX,
            OP_FLOAT_UNBOX, OP_BS_GET_POSITION, OP_BS_TEST_TAIL, OP_BS_TEST_UNIT,
            OP_BS_ENSURE_AT_LEAST, OP_BS_ENSURE_EXACTLY, OP_BS_START, OP_MUL_TERM,
            OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP, OP_BOX_BOOL,
        ];
        for (i, a) in single.iter().enumerate() {
            assert!(*a < OP_TYPE_TEST, "op {a} inside a range");
            for b in &single[i + 1..] {
                assert_ne!(a, b, "op code {a} used twice");
            }
        }
        const { assert!(OP_TYPE_TEST + 100 <= OP_CMP) };
    }

    /// A tuple or cons with a non-`Term` part is not related (a `Term` node holds terms at
    /// every depth).
    #[test]
    fn non_term_parts_are_unsupported() {
        use crate::ssa::{BlockId, CallConv, FuncId, SsaBlock};
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: Vec::new(),
            ret_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0), ValId(1)],
                instrs: Vec::new(),
                term: SsaTerm::Return(alloc::vec![ValId(0)]),
            }],
            val_types: alloc::vec![ValType::Term, ValType::I64, ValType::Term],
        };
        let mut ar = Arena::new();
        let (a, b) = (ar.val(0), ar.val(1));
        let cons = |h: u32, t: u32| SsaInstr::MakeCons { dst: ValId(2), head: ValId(h), tail: ValId(t) };
        let tuple = |e: Vec<ValId>| SsaInstr::MakeTuple { dst: ValId(2), elems: e, stack_alloc: false };
        assert!(matches!(instr_sym(&mut ar, &f, &cons(0, 0), &[a, a]).kind, Kind::Pure));
        assert!(matches!(instr_sym(&mut ar, &f, &cons(1, 0), &[b, a]).kind, Kind::Unsupported));
        assert!(matches!(instr_sym(&mut ar, &f, &cons(0, 1), &[a, b]).kind, Kind::Unsupported));
        assert!(matches!(instr_sym(&mut ar, &f, &tuple(alloc::vec![ValId(0)]), &[a]).kind, Kind::Pure));
        assert!(matches!(instr_sym(&mut ar, &f, &tuple(alloc::vec![ValId(0), ValId(1)]), &[a, b]).kind, Kind::Unsupported));
        // A non-`Term` destination (`ValId(1)` is `I64`) is refused for a cons, `[]` and a literal.
        let cons_to_i64 = SsaInstr::MakeCons { dst: ValId(1), head: ValId(0), tail: ValId(0) };
        assert!(matches!(instr_sym(&mut ar, &f, &cons_to_i64, &[a, a]).kind, Kind::Unsupported));
        assert!(matches!(instr_sym(&mut ar, &f, &SsaInstr::ConstNil { dst: ValId(2) }, &[]).kind, Kind::Pure));
        assert!(matches!(instr_sym(&mut ar, &f, &SsaInstr::ConstNil { dst: ValId(1) }, &[]).kind, Kind::Unsupported));
        assert!(matches!(instr_sym(&mut ar, &f, &SsaInstr::ConstLiteral { dst: ValId(2), lit: 0 }, &[]).kind, Kind::Pure));
        assert!(matches!(instr_sym(&mut ar, &f, &SsaInstr::ConstLiteral { dst: ValId(1), lit: 0 }, &[]).kind, Kind::Unsupported));
    }

    /// The same test on the same operand: a `Bool` result and a `Term` result (the atom
    /// `true` / `false`) are different values, so different nodes.
    #[test]
    fn term_test_result_is_boxed() {
        use crate::ssa::{BlockId, CallConv, FuncId, PrimOp, SsaBlock, TypeTest};
        let test = |dst: u32| SsaInstr::Prim { dsts: alloc::vec![ValId(dst)], op: PrimOp::TypeTest(TypeTest::Atom), args: alloc::vec![ValId(0)], fail: None };
        let f = SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 0,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: Vec::new(),
            ret_types: alloc::vec![ValType::Term],
            blocks: alloc::vec![SsaBlock {
                id: BlockId(0),
                params: alloc::vec![ValId(0)],
                instrs: alloc::vec![test(1), test(2)],
                term: SsaTerm::Return(alloc::vec![ValId(2)]),
            }],
            val_types: alloc::vec![ValType::Term, ValType::Bool, ValType::Term],
        };
        let mut ar = Arena::new();
        let x = ar.val(0);
        let b = instr_sym(&mut ar, &f, &f.blocks[0].instrs[0], &[x]);
        let t = instr_sym(&mut ar, &f, &f.blocks[0].instrs[1], &[x]);
        let (nb, nt) = (b.defs[0].1, t.defs[0].1);
        assert_ne!(nb, nt);
        assert_eq!(ar.get(nt), Node::Op(OP_BOX_BOOL, nb, NONE));
    }
}
