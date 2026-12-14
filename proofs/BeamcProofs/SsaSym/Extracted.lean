import BeamcProofs.SsaSym.Instr
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcCore.CertCheck.Funs

/-!
# `ssa_sym` on the extracted definitions (CUT-SWITCH rule 8, P2)

The symbolic layer of `SsaSym/` was proved on a Lean mirror (`Mirror.lean`). This file relates the
Aeneas-extracted `ssa_sym` (CertCheck slice) to it, without an `extracted = ok mirror` equation:

* **Abstraction.** `absNode` maps every value node to the mirror node of the same meaning and every
  machine-word node (`Imm` … `Opaque`) to `.word`; `absArena` maps the node vector. The mirror's
  typed constants, `Mul` codes and wrap codes are the Rust ones now, so the value layer is 1:1.
* **Interning is relational.** The extracted `Arena::intern` probes a hash table that `grow`
  rebuilds, and the mirror's `idxOf?` need not pick the same index. Soundness never needs that:
  the checker compares indices, and an index names one node. After a hit the Rust code compares
  the stored node with the interned one (`sym.rs:244`), so `intern_spec` (prefix + the node at the
  index) holds with no invariant on the table.
* **Recipes.** `recipe` says, per instruction, what `instr_sym` returns as a tree of nodes over the
  operand symbols (`STree`), with no arena. `Realized` builds such a tree in an arena by interning
  bottom-up, in the Rust order. `InstrSymR` = the extracted result realizes the recipe.

The three steps of rule 8 on instructions:
1. `instr_sym_realizes`: the extracted `certcheck_mach.path_check.instr_sym` satisfies `InstrSymR`.
2. `realized_denote`: a realized tree denotes what the tree evaluates to.
3. `instrSymR_sound`: `InstrSymR` ⇒ `InstrSound` against the `CoreToFullSsa` row.

`CallBif` (no exception edge) and `Send` are effect rows of the rule 6 barrier: their soundness is
P1's (`sound_effect_barrier`, stub).
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! ## Abstraction -/

/-- The mirror node an extracted node stands for (`.word` for machine-word nodes). -/
def absNode : ssa_sym.sym.Node → Node
  | .Val v => .val v.val
  | .Int n => .int n.val
  | .AtomC a => .atomC a.val
  | .NilC => .nilC
  | .FloatC b => .floatC b.val
  | .LitC n => .litC n.val
  | .I64C n => .i64C n.val
  | .BoolC b => .boolC b
  | .F64C b => .f64C b.val
  | .Op o a b => .op o.val a.val b.val
  | .Fails o a b => .fails o.val a.val b.val
  | .Fresh k => .fresh k.val
  | _ => .word

def absArena (ar : ssa_sym.sym.Arena) : Arena := ar.nodes.val.map absNode

def absKind : ssa_sym.ssa.Kind → Kind
  | .Pure => .pure
  | .Fallible => .fallible
  | .Raising => .raising
  | .Effect => .effect
  | .Marker => .marker
  | .Unsupported => .unsupported

def absInstrSym (r : ssa_sym.ssa.InstrSym) : InstrSym :=
  ⟨absKind r.kind, r.defs.val.map (fun d => (d.1, d.2.val)), r.fails.val, r.exit⟩

/-! ## Interning -/

/-- What one intern call guarantees: the arena only grows, and the returned index holds the node. -/
structure InternR (ar : Arena) (n : Node) (ar' : Arena) (i : Nat) : Prop where
  pre : ar <+: ar'
  get : ar'[i]? = some n

/-- **Intern spec** of the extracted `Arena::intern` (no overflow). -/
theorem intern_spec {ar ar' : ssa_sym.sym.Arena} {n : ssa_sym.sym.Node} {i : U32}
    (h : BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar n = ok (i, ar')) (nov : ar'.overflow = false) :
    InternR (absArena ar) (absNode n) (absArena ar') i.val := by
  sorry

/-- Overflow is sticky: an arena that has overflowed stays so. -/
theorem intern_overflow_mono {ar ar' : ssa_sym.sym.Arena} {n : ssa_sym.sym.Node} {i : U32}
    (h : BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar n = ok (i, ar')) (ov : ar.overflow = true) : ar'.overflow = true := by
  sorry

/-! ## Recipes -/

/-- A node tree over existing symbols, in the shape `instr_sym` interns it. `absent` is `NONE`
(an absent second operand, the end of an `OP_LIST` chain). -/
inductive STree where
  | sym (i : Nat)
  | absent
  /-- A node without children (constants). -/
  | leaf (n : Node)
  | op (o : Nat) (a b : STree)
  | fails (o : Nat) (a b : STree)

/-- `t` interned into `ar` gives `ar'` and index `i`: children first (`b` before `a`, the order
`list` builds a chain in; `a` is always a symbol or a leaf interned before `b` where both are
interned), then the node. -/
inductive Realized : Arena → STree → Arena → Nat → Prop where
  | sym {ar i} : Realized ar (.sym i) ar i
  | absent {ar} : Realized ar .absent ar NONE
  | leaf {ar n ar' i} : InternR ar n ar' i → Realized ar (.leaf n) ar' i
  | op {ar a b o ar₁ ia ar₂ ib ar' i} :
      Realized ar a ar₁ ia → Realized ar₁ b ar₂ ib → InternR ar₂ (.op o ia ib) ar' i →
      Realized ar (.op o a b) ar' i
  | fails {ar a b o ar₁ ia ar₂ ib ar' i} :
      Realized ar a ar₁ ia → Realized ar₁ b ar₂ ib → InternR ar₂ (.fails o ia ib) ar' i →
      Realized ar (.fails o a b) ar' i

/-- What `instr_sym` returns, as trees over the operand symbols. -/
inductive Recipe where
  | pure (dst : ssa.ValId) (t : STree)
  | fallible (dst : ssa.ValId) (t u : STree) (exit : ssa.BlockId)
  | raising (dst : ssa.ValId) (t u : STree)
  | effect (dsts : List ssa.ValId)
  | marker
  | unsupported

/-- `OP_LIST(xs[0], OP_LIST(xs[1], … NONE))` (`ssa_sym::ssa::list`). -/
def listTree : List Nat → STree
  | [] => .absent
  | x :: xs => .op 16 (.sym x) (listTree xs)

/-- `type_test_code`. -/
def typeTestCode : ssa.TypeTest → Nat
  | .Integer => 0 | .Float => 1 | .Number => 2 | .Atom => 3 | .Pid => 4 | .Reference => 5
  | .Port => 6 | .Nil => 7 | .Binary => 8 | .Bitstring => 9 | .List => 10
  | .NonEmptyList => 11 | .Tuple => 12 | .Map => 13 | .Function => 14 | .Boolean => 15
  | .AnyNativeRecord => 16

/-- `cmp_code`. -/
def cmpCode : ssa.CmpOp → Nat
  | .EqExact => 0 | .NeExact => 1 | .Eq => 2 | .Ne => 3 | .Lt => 4 | .Ge => 5

/-- The recipe of `path_check::instr_sym` (`CallBif` without an exception edge and `Send`:
effect), then `instr_sym_ext` (`FloatBox` / `FloatUnbox`), then `instr_sym`. Operand symbols
`args` in `instr_uses` order. -/
def recipe (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat) : Recipe :=
  let is (v : ssa.ValId) (t : ssa.ValType) := hasType f v t
  let a := STree.sym (arg args 0)
  let b := STree.sym (arg args 1)
  let arith (kind : Nat) (dst lhs rhs : ssa.ValId) (overflow : Option ssa.BlockId) : Recipe :=
    if is dst .I64 && is lhs .I64 && is rhs .I64 then
      match overflow with
      | some e =>
        let o := if kind = 0 then OP_ADD_I64 else if kind = 1 then OP_SUB_I64 else OP_MUL_I64
        .fallible dst (.op o a b) (.fails o a b) e
      | none =>
        let o := if kind = 0 then OP_ADD_I64_WRAP else if kind = 1 then OP_SUB_I64_WRAP
          else OP_MUL_I64_WRAP
        .pure dst (.op o a b)
    else if is dst .Term && is lhs .Term && is rhs .Term && overflow.isNone then
      let o := if kind = 0 then OP_ADD_TERM else if kind = 1 then OP_SUB_TERM else OP_MUL_TERM
      .raising dst (.op o a b) (.fails o a b)
    else .unsupported
  match ins with
  | .CallBif dst _ _ _ none => .effect [dst]
  | .Send dst _ _ _ => .effect [dst]
  | .ConstSmall dst n =>
    if is dst .Term then .pure dst (.leaf (.int n.val))
    else if is dst .I64 then .pure dst (.leaf (.i64C n.val))
    else if is dst .Bool && (n.val = 0 || n.val = 1) then .pure dst (.leaf (.boolC (n.val = 1)))
    else .unsupported
  | .ConstAtom dst atom => if is dst .Term then .pure dst (.leaf (.atomC atom.val)) else .unsupported
  | .ConstNil dst => .pure dst (.leaf .nilC)
  | .ConstFloatBits dst bits =>
    if is dst .F64 then .pure dst (.leaf (.f64C bits.val))
    else if is dst .Term then .pure dst (.leaf (.floatC bits.val))
    else .unsupported
  | .ConstLiteral dst lit => .pure dst (.leaf (.litC lit.val))
  | .Add dst lhs rhs overflow => arith 0 dst lhs rhs overflow
  | .Sub dst lhs rhs overflow => arith 1 dst lhs rhs overflow
  | .Mul dst lhs rhs overflow => arith 2 dst lhs rhs overflow
  | .CmpEq dst lhs rhs =>
    if is lhs .I64 && is rhs .I64 && is dst .Bool then .pure dst (.op OP_EQ_I64 a b) else .unsupported
  | .CmpLt dst lhs rhs =>
    if is lhs .I64 && is rhs .I64 && is dst .Bool then .pure dst (.op OP_LT_I64 a b) else .unsupported
  | .TupleGet dst tuple idx =>
    if is tuple .Term && is dst .Term then .pure dst (.op OP_TUPLE_GET a (.leaf (.int idx.val)))
    else .unsupported
  | .ConsHead dst list =>
    if is list .Term && is dst .Term then .pure dst (.op OP_CONS_HEAD a .absent) else .unsupported
  | .ConsTail dst list =>
    if is list .Term && is dst .Term then .pure dst (.op OP_CONS_TAIL a .absent) else .unsupported
  | .Prim dsts op pargs fail =>
    match dsts.val, pargs.val, op, fail with
    | [dst], [p], .FloatBox, none =>
      if is dst .Term && is p .F64 then .pure dst (.op 22 a .absent) else .unsupported
    | [dst], [p], .FloatUnbox, some e =>
      if is dst .F64 && is p .Term then .fallible dst (.op 23 a .absent) (.fails 23 a .absent) e
      else .unsupported
    | [_], [_], .FloatBox, _ | [_], [_], .FloatUnbox, _ => .unsupported
    | [dst], ps, op, none =>
      if (is dst .Bool || is dst .Term) && ps.all (is · .Term) then
        match op, ps with
        | .TypeTest t, [_] => .pure dst (.op (100 + typeTestCode t) a .absent)
        | .TestArity k, [_] => .pure dst (.op 10 a (.leaf (.int k.val)))
        | .IsTaggedTuple arity tag, [_] =>
          .pure dst (.op 11 a (.leaf (.int (Int.ofNat (arity.val * 2 ^ 32 + tag.val)))))
        | .Cmp c, [_, _] => .pure dst (.op (200 + cmpCode c) a b)
        | _, _ => .unsupported
      else .unsupported
    | _, _, _, _ => .unsupported
  | .MakeTuple dst elems stackAlloc =>
    if !stackAlloc && is dst .Term then .pure dst (.op 14 (listTree args) (.leaf (.int elems.val.length)))
    else .unsupported
  | .BoxI64 dst src => if is src .I64 && is dst .Term then .pure dst (.op 17 a .absent) else .unsupported
  | .UnboxI64 dst src e =>
    if is src .Term && is dst .I64 then .fallible dst (.op 18 a .absent) (.fails 18 a .absent) e
    else .unsupported
  | .MakeCons dst _ _ => .pure dst (.op 15 a b)
  | .Line _ | .RedsCheck _ | .HeapCheck _ => .marker
  | .CallDirect dsts _ _ exc =>
    if exc.isSome || decide (dsts.val.length > 1) then .unsupported else .effect dsts.val
  | _ => .unsupported

/-- The extracted result `(ar', r)` realizes the recipe from `ar`. On `.unsupported` the Rust may
have interned operand nodes first: the arena only grows. -/
def InstrSymR (ar : Arena) (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat)
    (ar' : Arena) (r : InstrSym) : Prop :=
  match recipe f ins args with
  | .pure dst t => ∃ i, Realized ar t ar' i ∧ r = ⟨.pure, [(dst, i)], NONE, none⟩
  | .fallible dst t u e => ∃ mid i j, Realized ar t mid i ∧ Realized mid u ar' j ∧
      r = ⟨.fallible, [(dst, i)], j, some e⟩
  | .raising dst t u => ∃ mid i j, Realized ar t mid i ∧ Realized mid u ar' j ∧
      r = ⟨.raising, [(dst, i)], j, none⟩
  | .effect dsts => ar' = ar ∧ r = ⟨.effect, dsts.map (·, NONE), NONE, none⟩
  | .marker => ar' = ar ∧ r = InstrSym.other .marker
  | .unsupported => ar <+: ar' ∧ r.kind = .unsupported

/-! ## Step 1: the bridge -/

/-- **Bridge** (rule 8, instructions): the extracted `path_check::instr_sym` realizes `recipe`. -/
theorem instr_sym_realizes {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f ins args = ok (r, ar'))
    (nov : ar'.overflow = false) :
    InstrSymR (absArena ar) f ins (args.val.map (·.val)) (absArena ar') (absInstrSym r) := by
  sorry

/-! ## Step 2: realized trees denote their evaluation -/

/-- The value of a tree whose symbols denote under `E` in `ar` (`none` where `denote` is). -/
def STree.eval (ar : Arena) (E : Env) : STree → Option FullVal
  | .sym i => denote ar E i
  | .absent => none
  | .leaf n => denote [n] E 0
  | .op o a b =>
    match a.eval ar E with
    | none => none
    | some va =>
      match b with
      | .absent => evalOp o va none
      | b => (b.eval ar E).bind fun vb => evalOp o va (some vb)
  | .fails .. => none

theorem realized_denote {ar ar' : Arena} {t : STree} {i : Nat} (E : Env)
    (wf : ar.WF) (bound : ar'.length < NONE) (h : Realized ar t ar' i) :
    denote ar' E i = t.eval ar E := by
  sorry

/-! ## Step 3: soundness -/

/-- **Rule 8, instructions.** `InstrSymR` is sound against the `CoreToFullSsa` row of the same
instruction, lowered by `instrExt` (the lowering the Route B checker relates, `CertRows.instrExt_row`). -/
theorem instrSymR_sound (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {ins : ssa.SsaInstr} {row : Block} {ar ar' : Arena} {E : Env} {syms : List Nat}
    {r : InstrSym}
    (wf : ar.WF) (bound : ar'.length < NONE) (inArena : ∀ a ∈ syms, a < ar.length)
    (lowered : instrExt names f base entry ins link resume = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands ins) syms)
    (literals : E.literal = link.literal)
    (rel : InstrSymR ar f ins syms ar' r) :
    InstrSound runtime p s f base entry ar' E syms r row := by
  sorry

/-- **Rule 6, source half: the effect rows.** `CallBif` without an exception edge lowers to a
returning `callImport` (`.keep dst`) and `Send` to a `send` primitive with no failure exit; both
read the operand registers the operand symbols denote and write `dst`'s slot (`effectArgs`). What
the call or send does is the machine side's barrier pairing (rule 6), not this lemma. -/
theorem sound_effect_barrier (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {ins : ssa.SsaInstr} {row : Block} {ar : Arena} {E : Env} {syms : List Nat}
    {dst : ssa.ValId}
    (barrier : (∃ m fn xs, ins = .CallBif dst m fn xs none) ∨ ∃ a b c, ins = .Send dst a b c)
    (lowered : instrExt names f base entry ins link resume = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands ins) syms) :
    InstrSound runtime p s f base entry ar E syms
      ⟨.effect, [(dst, NONE)], NONE, none⟩ row := by
  rcases barrier with ⟨m, fn, xs, rfl⟩ | ⟨a, b, c, rfl⟩
  · simp only [instrExt, callEdge, instr, Option.some.injEq] at lowered
    subst lowered
    exact ⟨_, rfl, mapM_read_of_argsDenote operands⟩
  · have h : instrExt names f base entry (.Send dst a b c) link resume =
        some (.prim ⟨.send, [operand entry a, operand entry b], [slot entry dst], none⟩) := rfl
    rw [h, Option.some.injEq] at lowered
    subst lowered
    exact ⟨_, rfl, mapM_read_of_argsDenote operands⟩

end BeamcProofs.SsaSym.Ext
