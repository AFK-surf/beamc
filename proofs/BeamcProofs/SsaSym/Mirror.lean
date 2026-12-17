import BeamcProofs.Opt.Extracted.CoreToFullSsa

/-!
# Lean mirror of `crates/beamc-core/src/ssa_sym` (scaffolding)

This file mirrors the value layer of `ssa_sym::sym` and the transfer functions
`ssa_sym::ssa::{instr_sym, term_sym}` (`feat/v2-verify-selection` @ `8f466d8`).
**It is scaffolding only.** The target form of every theorem in `BeamcProofs/SsaSym/` is
the same statement about the Aeneas-extracted definitions. V2's PR extracts `ssa_sym` into
the Opt slice under rule R1. At that point these definitions are deleted, and each
theorem is restated against `BeamcCore.Opt.ssa_sym.*`, plus one bridge lemma per function
(`extracted = ok mirror`).

Deliberate differences from `8f466d8`, proposed to V2 as interface changes:
* **Typed constants.** `Node::Int` / `Node::FloatC` carry no type, but `CoreToFullSsa`
  lowers `ConstSmall` / `ConstFloatBits` by the destination type (`.int` / `.i64` /
  `.bool`, `.floatBits` / `.f64`). One hash-consed node would then denote two different
  values. The mirror adds `i64C`, `boolC` and `f64C`, so that `int` / `floatC` are the
  boxed term forms only.
* **`Mul` on `I64`** (`OP_MUL_I64` = 12), requested by Front K for
  schedule, and `Mul` on `Term` without an exit (`OP_MUL_TERM` = 13, `Raising`).
* **I64 arithmetic without an exit wraps and is pure** (lead ruling W, 2026-12-10).
  `CoreToFullSsa` lowers it to `Prim.wrapI64`, and the mirror gives it its own codes
  `OP_ADD/SUB/MUL_I64_WRAP` (19/20/21, Rust `ssa_sym` uses the same numbers): pure, with
  no `Fails` node. `OP_*_I64` keeps the checked meaning (`checkedI64`) that the forms with
  an overflow exit need. One code cannot serve both: with wrapping, `Fails` would always
  be false and the exit would never be taken.
* The arena's `MAX_NODES` overflow (Rust returns node 0 and sets `overflow`) is not
  modelled. The extracted statements carry `ar.overflow = false` as a premise.
* Word nodes (`Imm`, `Add` … `Opaque`) have no value-level meaning and are collapsed
  into one `word` constructor. Arena indices therefore line up with the Rust arena only on
  the value layer: two distinct Rust word nodes are equal here. The bridge lemma to the
  extracted definitions must state its index correspondence for value nodes only.
-/

namespace BeamcProofs.SsaSym

open BeamcCore.Opt
open Aeneas.Std

/-- `ssa_sym::sym::NONE`. -/
def NONE : Nat := 4294967295

/-- `ssa_sym::ssa::OP_*`. -/
def OP_ADD_TERM : Nat := 1
def OP_SUB_TERM : Nat := 2
def OP_ADD_I64 : Nat := 3
def OP_SUB_I64 : Nat := 4
def OP_EQ_I64 : Nat := 5
def OP_LT_I64 : Nat := 6
/-- The second operand is `int index`. -/
def OP_TUPLE_GET : Nat := 7
def OP_CONS_HEAD : Nat := 8
def OP_CONS_TAIL : Nat := 9
/-- `OP_MUL_I64` (V2, for schedule's reordered `Mul`). -/
def OP_MUL_I64 : Nat := 12
/-- `OP_MUL_TERM` (V2). -/
def OP_MUL_TERM : Nat := 13
/-- `OP_*_I64_WRAP`: wrapping, never-failing I64 arithmetic, the SSA forms without an
overflow exit (`Prim.wrapI64`). Distinct codes, so hash-consing never identifies a wrapping
result with a checked one. -/
def OP_ADD_I64_WRAP : Nat := 19
def OP_SUB_I64_WRAP : Nat := 20
def OP_MUL_I64_WRAP : Nat := 21

deriving instance DecidableEq, Repr for BeamcCore.Opt.ssa_sym.sym.Node

/-- The value layer of `ssa_sym::sym::Node`. -/
inductive Node where
  /-- SSA value `v`. -/
  | val (v : Nat)
  /-- Boxed small integer (`ConstSmall` into a `Term`). -/
  | int (n : Int)
  /-- Raw `I64` constant (proposed). -/
  | i64C (n : Int)
  /-- Raw `Bool` constant (proposed). -/
  | boolC (b : Bool)
  | atomC (a : Nat)
  | nilC
  /-- Boxed float bits (`ConstFloatBits` into a `Term`). -/
  | floatC (bits : Nat)
  /-- Raw `F64` bits (proposed). -/
  | f64C (bits : Nat)
  /-- Literal-pool node. -/
  | litC (n : Nat)
  /-- Value-level operation `op` of up to two operands (`NONE` when absent). -/
  | op (op a b : Nat)
  /-- Failure predicate of the partial operation `op` on its operands. -/
  | fails (op a b : Nat)
  /-- A value nothing is known about (an effect result), distinct per id. -/
  | fresh (k : Nat)
  /-- A machine-word node (the extracted node itself): no value-level meaning. Carrying the node
  keeps `absNode` injective, so a prefix of abstract arenas is a prefix of extracted ones. -/
  | word (n : BeamcCore.Opt.ssa_sym.sym.Node)
  deriving DecidableEq, Repr

/-- `Arena.nodes`. -/
abbrev Arena := List Node

/-- `Arena::intern`: the index of an equal node, or a new one at the end. -/
def Arena.intern (ar : Arena) (n : Node) : Arena × Nat :=
  match ar.idxOf? n with
  | some i => (ar, i)
  | none => (ar ++ [n], ar.length)

/-- Every operation and failure node refers only to earlier nodes (or `NONE` for an
absent second operand). The Rust arena satisfies this because operands are interned
before the node that uses them. -/
def Arena.WF (ar : Arena) : Prop :=
  ∀ j o a b, (ar[j]? = some (.op o a b) ∨ ar[j]? = some (.fails o a b)) →
    a < j ∧ (b = NONE ∨ b < j)

inductive Kind where
  | pure
  | fallible
  | raising
  | effect
  | marker
  | unsupported
  deriving DecidableEq, Repr

/-- `ssa_sym::ssa::InstrSym`. -/
structure InstrSym where
  kind : Kind
  /-- Values defined and their symbols (`NONE` for results of effects). -/
  defs : List (ssa.ValId × Nat)
  /-- Failure predicate (`fallible` / `raising`), `NONE` otherwise. -/
  fails : Nat := NONE
  exit : Option ssa.BlockId := none

def InstrSym.other (kind : Kind) : InstrSym := ⟨kind, [], NONE, none⟩

/-- `arg(args, i)`. -/
def arg (args : List Nat) (i : Nat) : Nat := args[i]?.getD NONE

def valType (f : ssa.SsaFunction) (v : ssa.ValId) : Option ssa.ValType :=
  f.val_types.val[v.val]?

def valTypeCode : ssa.ValType → Nat
  | .Term => 0
  | .I64 => 1
  | .F64 => 2
  | .Bool => 3
  | .RawHeapPtr => 4

/-- `ty(v) == t` (`ssa::ValType` has no `DecidableEq` instance in the extraction). -/
def hasType (f : ssa.SsaFunction) (v : ssa.ValId) (t : ssa.ValType) : Bool :=
  (valType f v).map valTypeCode == some (valTypeCode t)

def pureDef (ar : Arena) (dst : ssa.ValId) (n : Node) : Arena × InstrSym :=
  ((ar.intern n).1, ⟨.pure, [(dst, (ar.intern n).2)], NONE, none⟩)

/-- `instr_sym`, with operand symbols `args` in `instr_uses` order.

I64 `Add`/`Sub`/`Mul` with an overflow exit are checked (`OP_*_I64`, fallible, with a
`Fails` node); without an exit they wrap and are pure (`OP_*_I64_WRAP`, `Prim.wrapI64`). -/
def instrSym (ar : Arena) (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat) :
    Arena × InstrSym :=
  let ty := valType f
  let arith (kind : Nat) (dst lhs rhs : ssa.ValId) (overflow : Option ssa.BlockId) :
      Arena × InstrSym :=
    let a := arg args 0
    let b := arg args 1
    let all (t : ssa.ValType) := hasType f dst t && hasType f lhs t && hasType f rhs t
    if all .I64 then
      match overflow with
      | some _ =>
        let o := if kind = 0 then OP_ADD_I64 else if kind = 1 then OP_SUB_I64 else OP_MUL_I64
        let r₁ := ar.intern (.op o a b)
        let r₂ := r₁.1.intern (.fails o a b)
        (r₂.1, ⟨.fallible, [(dst, r₁.2)], r₂.2, overflow⟩)
      | none =>
        let o := if kind = 0 then OP_ADD_I64_WRAP else if kind = 1 then OP_SUB_I64_WRAP
          else OP_MUL_I64_WRAP
        pureDef ar dst (.op o a b)
    else if all .Term && overflow.isNone then
      let o := if kind = 0 then OP_ADD_TERM else if kind = 1 then OP_SUB_TERM else OP_MUL_TERM
      let r₁ := ar.intern (.op o a b)
      let r₂ := r₁.1.intern (.fails o a b)
      (r₂.1, ⟨.raising, [(dst, r₁.2)], r₂.2, none⟩)
    else (ar, .other .unsupported)
  match ins with
  | .ConstSmall dst n =>
    match ty dst with
    | some .Term => pureDef ar dst (.int n.val)
    | some .I64 => pureDef ar dst (.i64C n.val)
    | some .Bool =>
      if n.val = 0 then pureDef ar dst (.boolC false)
      else if n.val = 1 then pureDef ar dst (.boolC true)
      else (ar, .other .unsupported)
    | _ => (ar, .other .unsupported)
  | .ConstAtom dst atom =>
    if hasType f dst .Term then pureDef ar dst (.atomC atom.val) else (ar, .other .unsupported)
  | .ConstNil dst => if hasType f dst .Term then pureDef ar dst .nilC else (ar, .other .unsupported)
  | .ConstFloatBits dst bits =>
    match ty dst with
    | some .Term => pureDef ar dst (.floatC bits.val)
    | some .F64 => pureDef ar dst (.f64C bits.val)
    | _ => (ar, .other .unsupported)
  | .ConstLiteral dst lit =>
    if hasType f dst .Term then pureDef ar dst (.litC lit.val) else (ar, .other .unsupported)
  | .Add dst lhs rhs overflow => arith 0 dst lhs rhs overflow
  | .Sub dst lhs rhs overflow => arith 1 dst lhs rhs overflow
  | .Mul dst lhs rhs overflow => arith 2 dst lhs rhs overflow
  | .CmpEq dst lhs rhs | .CmpLt dst lhs rhs =>
    if hasType f lhs .I64 && hasType f rhs .I64 && hasType f dst .Bool then
      let o := match ins with
        | .CmpEq .. => OP_EQ_I64
        | _ => OP_LT_I64
      pureDef ar dst (.op o (arg args 0) (arg args 1))
    else (ar, .other .unsupported)
  | .TupleGet dst tuple idx =>
    if hasType f tuple .Term && hasType f dst .Term then
      let rᵢ := ar.intern (.int (idx.val : Int))
      pureDef rᵢ.1 dst (.op OP_TUPLE_GET (arg args 0) rᵢ.2)
    else (ar, .other .unsupported)
  | .ConsHead dst list | .ConsTail dst list =>
    if hasType f list .Term && hasType f dst .Term then
      let o := match ins with
        | .ConsHead .. => OP_CONS_HEAD
        | _ => OP_CONS_TAIL
      pureDef ar dst (.op o (arg args 0) NONE)
    else (ar, .other .unsupported)
  | .Line _ | .RedsCheck _ | .HeapCheck _ => (ar, .other .marker)
  | .CallDirect dsts _ _ exc =>
    if exc.isSome || decide (dsts.val.length > 1) then (ar, .other .unsupported)
    else (ar, ⟨.effect, dsts.val.map (·, NONE), NONE, none⟩)
  | _ => (ar, .other .unsupported)

/-- `ssa_sym::ssa::TermSym`. For `goto`, edge 0 is taken iff `cond` is true; `cond` is
`NONE` for an unconditional jump. -/
inductive TermSym where
  | goto (cond : Nat) (edges : List (ssa.BlockId × List Nat))
  | ret (values : List Nat)
  | tailCall (callee : Nat) (args : List Nat)
  | unreachable
  | unsupported

/-- `take(ops, from, n)`. -/
def take (ops : List Nat) (start n : Nat) : List Nat :=
  (List.range n).map fun i => arg ops (start + i)

/-- `term_sym`, with operand symbols `ops` in `term_uses` order. -/
def termSym (t : ssa.SsaTerm) (ops : List Nat) : TermSym :=
  match t with
  | .Jump target args => .goto NONE [(target, take ops 0 args.val.length)]
  | .Branch _ thenBb thenArgs elseBb elseArgs =>
    .goto (arg ops 0)
      [(thenBb, take ops 1 thenArgs.val.length),
       (elseBb, take ops (1 + thenArgs.val.length) elseArgs.val.length)]
  | .Return vs => .ret (take ops 0 vs.val.length)
  | .TailCallDirect callee args => .tailCall callee.val (take ops 0 args.val.length)
  | .Unreachable => .unreachable
  | _ => .unsupported

/-- `lower_rt::term_uses` on the terminators `termSym` covers. -/
def termOperands : ssa.SsaTerm → List ssa.ValId
  | .Jump _ args => args.val
  | .Branch cond _ thenArgs _ elseArgs => cond :: thenArgs.val ++ elseArgs.val
  | .Return vs => vs.val
  | .TailCallDirect _ args => args.val
  | _ => []

end BeamcProofs.SsaSym
