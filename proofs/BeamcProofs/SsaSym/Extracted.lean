import BeamcProofs.SsaSym.Instr
import BeamcProofs.SsaSym.PureExt
import BeamcProofs.SsaSym.Intern
import BeamcProofs.SsaSym.Arena
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt
import BeamcCore.CertCheck.Funs
import BeamcProofs.CertCheck.LoopSamples
import BeamcProofs.ScalarEval

/-!
# `ssa_sym` on the extracted definitions (CUT-SWITCH rule 8, P2)

The symbolic layer of `SsaSym/` was proved on a Lean mirror (`Mirror.lean`). This file relates the
Aeneas-extracted `ssa_sym` (CertCheck slice) to it, without an `extracted = ok mirror` equation:

* **Abstraction.** `absNode` maps every value node to the mirror node of the same meaning and every
  machine-word node (`Imm` … `Opaque`) to `.word n`; `absArena` maps the node vector. The mirror's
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
P1's (`sound_effect_barrier`, proved).
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa

/-! ## Abstraction -/

/-- The mirror node an extracted node stands for (`.word` for machine-word nodes).

`Op(OP_MAKE_TUPLE, list, Int(n))` is read with its operands swapped, `op 14 (Int n) list`: the
element list of an empty tuple is `NONE`, which the mirror allows as a second operand only
(`Arena.WF`, `denote`). -/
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
  | .Op o a b => if o.val = 14 then .op 14 b.val a.val else .op o.val a.val b.val
  | .Fails o a b => .fails o.val a.val b.val
  | .Fresh k => .fresh k.val
  | n => .word n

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
  shape : ar' = ar ∨ ar' = ar ++ [n]
  get : ar'[i]? = some n

theorem InternR.pre {ar ar' : Arena} {n : Node} {i : Nat} (h : InternR ar n ar' i) : ar <+: ar' := by
  rcases h.shape with rfl | rfl
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem absArena_get (ar : ssa_sym.sym.Arena) (i : Nat) :
    (absArena ar)[i]? = (ar.nodes.val[i]?).map absNode := by
  simp [absArena]

/-- `grow` rebuilds the table only. -/
theorem grow_nodes {ar ar' : ssa_sym.sym.Arena}
    (h : BeamcCore.CertCheck.ssa_sym.sym.Arena.grow ar = ok ar') :
    ar'.nodes = ar.nodes ∧ ar'.overflow = ar.overflow := by
  unfold BeamcCore.CertCheck.ssa_sym.sym.Arena.grow at h
  peel_bind h; peel_bind h; peel_bind h; peel_bind h; peel_bind h
  rw [← Result.ok_injective h]
  exact ⟨rfl, rfl⟩

/-- **Intern spec** of the extracted `Arena::intern` (no overflow). -/
theorem intern_spec {ar ar' : ssa_sym.sym.Arena} {n : ssa_sym.sym.Node} {i : U32}
    (h : BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar n = ok (i, ar')) (nov : ar'.overflow = false)
    (bound : (absArena ar').length < NONE) :
    InternR (absArena ar) (absNode n) (absArena ar') i.val := by
  unfold BeamcCore.CertCheck.ssa_sym.sym.Arena.intern at h
  dsimp only at h
  peel_bind h
  obtain ⟨self1, hself, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have same : self1.nodes = ar.nodes ∧ self1.overflow = ar.overflow := by
    split at hself
    · exact grow_nodes hself
    · rw [← Result.ok_injective hself]; exact ⟨rfl, rfl⟩
  peel_bind h; peel_bind h; peel_bind h; peel_bind h; peel_bind h
  peel_bind h as ⟨slot1, found⟩ with hloop
  have probe := BeamcProofs.CertCheck.Samples.intern_probe hloop
  change (if (found != BeamcCore.CertCheck.ssa_sym.sym.NONE) = true then ok (found, self1) else _) =
    ok (i, ar') at h
  split at h
  · rename_i hfound
    ok_inj h
    obtain ⟨rfl, rfl⟩ := h
    have hget : self1.nodes.val[found.val]? = some n := by
      rcases probe with e | e
      · exact absurd e (by simpa using hfound)
      · exact e
    refine ⟨Or.inl (by simp [absArena, same.1]), ?_⟩
    rw [absArena_get, hget]; rfl
  · peel_bind h
    split at h
    · ok_inj h; obtain ⟨-, rfl⟩ := h; simp at nov
    · peel_bind h as id with hid
      peel_bind h as v with hpush
      peel_bind h as ⟨_, back⟩ with hmut
      change ok (id, ssa_sym.sym.Arena.mk v (back id) self1.fresh self1.overflow) = ok (i, ar') at h
      ok_inj h
      obtain ⟨hi, har⟩ := h
      subst hi har
      have hv : v.val = self1.nodes.val ++ [n] := by
        unfold alloc.vec.Vec.push at hpush
        try dsimp only at hpush
        split at hpush
        · rw [← Result.ok_injective hpush]; simp
        · simp at hpush
      have hb : self1.nodes.val.length + 1 < 4294967296 := by
        have := bound
        simp [absArena, hv, NONE] at this
        omega
      have hidv : id.val = self1.nodes.val.length := by
        have e := Result.ok_injective
          (show lift (UScalar.cast .U32 (alloc.vec.Vec.len self1.nodes)) = ok id from hid)
        rw [← e, UScalar.cast_val_eq]
        simp only [alloc.vec.Vec.len_val]
        exact Nat.mod_eq_of_lt (by
          have e : (2:Nat) ^ UScalarTy.U32.numBits = 4294967296 := by decide
          have e2 : self1.nodes.length = self1.nodes.val.length := rfl
          rw [e, e2]; omega)
      refine ⟨Or.inr (by simp [absArena, hv, same.1]), ?_⟩
      simp [absArena, hv, hidv]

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
  /-- The second operand interned first (`MakeTuple`: the element list, then the arity). -/
  | opSwap {ar a b o ar₁ ia ar₂ ib ar' i} :
      Realized ar b ar₁ ib → Realized ar₁ a ar₂ ia → InternR ar₂ (.op o ia ib) ar' i →
      Realized ar (.op o a b) ar' i

/-- What `instr_sym` returns, as trees over the operand symbols. -/
inductive Recipe where
  | pure (dst : ssa.ValId) (t : STree)
  | fallible (dst : ssa.ValId) (t u : STree) (exit : ssa.BlockId)
  | raising (dst : ssa.ValId) (t u : STree)
  | effect (dsts : List ssa.ValId)
  /-- U1: a `CallBif` with an exception edge `exit` (its raising is the rule 8 barrier-row
  lemma's, not this recipe's). -/
  | effectExit (dst : ssa.ValId) (exit : ssa.BlockId)
  /-- A branch-only admitted primitive (`MapGetElements`) with a miss edge `exit`. -/
  | effectExits (dsts : List ssa.ValId) (exit : ssa.BlockId)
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

/-- `(arity << 32 | tag) as i64` (`IsTaggedTuple`'s parameter node), as the extracted code
computes it. -/
def tagWord (arity tag : U32) : Int :=
  (UScalar.hcast .I64 (((⟨(UScalar.cast .U64 arity).bv <<< 32⟩ : U64)) ||| UScalar.cast .U64 tag)).val

/-- `box_bool_if`: a `Term`-destination test result boxed as the atom (`OP_BOX_BOOL`). -/
def boxT (bx : Bool) (t : STree) : STree := if bx then .op 30 t .absent else t

/-- The recipe of `ssa_sym::ssa::instr_sym`. Operand symbols `args` in `instr_uses` order. -/
def baseRecipe (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat) : Recipe :=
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
  | .ConstSmall dst n =>
    if is dst .Term then .pure dst (.leaf (.int n.val))
    else if is dst .I64 then .pure dst (.leaf (.i64C n.val))
    else if is dst .Bool && (n.val = 0 || n.val = 1) then .pure dst (.leaf (.boolC (n.val = 1)))
    else .unsupported
  | .ConstAtom dst atom => if is dst .Term then .pure dst (.leaf (.atomC atom.val)) else .unsupported
  | .ConstNil dst => if is dst .Term then .pure dst (.leaf .nilC) else .unsupported
  | .ConstFloatBits dst bits =>
    if is dst .F64 then .pure dst (.leaf (.f64C bits.val))
    else if is dst .Term then .pure dst (.leaf (.floatC bits.val))
    else .unsupported
  | .ConstLiteral dst lit => if is dst .Term then .pure dst (.leaf (.litC lit.val)) else .unsupported
  | .Add dst lhs rhs overflow => arith 0 dst lhs rhs overflow
  | .Sub dst lhs rhs overflow => arith 1 dst lhs rhs overflow
  | .Mul dst lhs rhs overflow => arith 2 dst lhs rhs overflow
  | .CmpEq dst lhs rhs =>
    if is lhs .I64 && is rhs .I64 && is dst .Bool then .pure dst (.op OP_EQ_I64 a b) else .unsupported
  | .CmpLt dst lhs rhs =>
    if is lhs .I64 && is rhs .I64 && is dst .Bool then .pure dst (.op OP_LT_I64 a b) else .unsupported
  | .TupleGet dst tuple idx =>
    if is tuple .Term && is dst .Term then .pure dst (.op OP_TUPLE_GET a (.leaf (.int (UScalar.hcast .I64 idx).val)))
    else .unsupported
  | .ConsHead dst list =>
    if is list .Term && is dst .Term then .pure dst (.op OP_CONS_HEAD a .absent) else .unsupported
  | .ConsTail dst list =>
    if is list .Term && is dst .Term then .pure dst (.op OP_CONS_TAIL a .absent) else .unsupported
  | .Prim dsts op pargs fail =>
    match dsts.val, pargs.val, op, fail with
    | [dst], ps, op, none =>
      if (is dst .Bool || is dst .Term) && ps.all (is · .Term) then
        let bx := is dst .Term
        match op, ps with
        | .TypeTest t, [_] => .pure dst (boxT bx (.op (100 + typeTestCode t) a .absent))
        | .TestArity k, [_] => .pure dst (boxT bx (.op 10 a (.leaf (.int (UScalar.hcast .I64 k).val))))
        | .IsTaggedTuple arity tag, [_] =>
          .pure dst (boxT bx (.op 11 a (.leaf (.int (tagWord arity tag)))))
        | .Cmp c, [_, _] => .pure dst (boxT bx (.op (200 + cmpCode c) a b))
        | _, _ => .unsupported
      else .unsupported
    | _, _, _, _ => .unsupported
  | .MakeTuple dst elems stackAlloc =>
    if !stackAlloc && is dst .Term && elems.val.all (is · .Term) then .pure dst (.op 14 (.leaf (.int (UScalar.hcast .I64 (alloc.vec.Vec.len elems)).val)) (listTree args))
    else .unsupported
  | .BoxI64 dst src => if is src .I64 && is dst .Term then .pure dst (.op 17 a .absent) else .unsupported
  | .UnboxI64 dst src e =>
    if is src .Term && is dst .I64 then .fallible dst (.op 18 a .absent) (.fails 18 a .absent) e
    else .unsupported
  | .MakeCons dst hd tl =>
    if is hd .Term && is tl .Term && is dst .Term then .pure dst (.op 15 a b) else .unsupported
  | .Line _ | .RedsCheck _ | .HeapCheck _ => .marker
  | .CallDirect dsts _ _ exc =>
    if exc.isSome || decide (dsts.val.length > 1) then .unsupported else .effect dsts.val
  | _ => .unsupported

/-- `instr_sym_ext`: `Prim FloatBox` / `FloatUnbox` with one destination and one operand, else
`instr_sym`. -/
def extRecipe (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat) : Recipe :=
  let is (v : ssa.ValId) (t : ssa.ValType) := hasType f v t
  let a := STree.sym (arg args 0)
  match ins with
  | .Prim dsts .FloatBox pargs fail =>
    match dsts.val, pargs.val, fail with
    | [dst], [p], none =>
      if is dst .Term && is p .F64 then .pure dst (.op 22 a .absent) else .unsupported
    | _, _, _ => .unsupported
  | .Prim dsts .FloatUnbox pargs fail =>
    match dsts.val, pargs.val, fail with
    | [dst], [p], some e =>
      if is dst .F64 && is p .Term then .fallible dst (.op 23 a .absent) (.fails 23 a .absent) e
      else .unsupported
    | _, _, _ => .unsupported
  | _ => baseRecipe f ins args

/-- `path_check::instr_sym`: `CallBif` and `CallApply` without an exception edge, `Send` and `MakeFun` are
effects (`MakeFun`'s `dst` gets no symbol), and so are the three admitted primitives, with as many results as their
table row says (`prim_defs_ok`); everything else `instr_sym_ext`. -/
def recipe (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat) : Recipe :=
  match ins with
  | .Prim dsts .IsFunctionArity _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .Prim dsts .HasMapFields _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .Prim dsts (.UpdateRecord _ _ _) _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .Prim dsts .MapGetElements pa fl =>
    if decide (2 ≤ pa.val.length ∧ dsts.val.length = pa.val.length - 1) then
      match fl with
      | none => .effect dsts.val
      | some e => .effectExits dsts.val e
    else .unsupported
  | .Prim dsts .MapPutAssoc _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .Prim dsts .MapPutExact _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .Prim dsts .NifStart _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .Prim dsts .GetException _ fl =>
    if fl.isNone && decide (dsts.val.length = 3) then .effect dsts.val else .unsupported
  | .Prim dsts .ReRaise _ fl =>
    if fl.isNone && decide (dsts.val.length = 0) then .effect dsts.val else .unsupported
  | .Prim dsts .FloatFromTerm _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .Prim dsts .FloatUnbox _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else extRecipe f ins args
  | .Prim dsts .FloatBox _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .Prim dsts (.FloatArith _) _ fl =>
    if fl.isNone && decide (dsts.val.length = 1) then .effect dsts.val else .unsupported
  | .CallBif dst _ _ _ none => .effect [dst]
  | .CallBif dst _ _ _ (some e) => .effectExit dst e
  | .CallDirect dsts _ _ (some e) =>
    match dsts.val with
    | [dst] => .effectExit dst e
    | _ => .unsupported
  | .CallApply dst _ _ _ none => .effect [dst]
  | .CallFun dst _ _ none => .effect [dst]
  | .Send dst _ _ _ => .effect [dst]
  | .MakeFun dst _ _ => .effect [dst]
  | _ => extRecipe f ins args

/-- The result `(ar', r)` realizes recipe `rc` from `ar`. On `.unsupported` the Rust may have
interned nodes first: the arena only grows. -/
def RecipeR (ar : Arena) (rc : Recipe) (ar' : Arena) (r : InstrSym) : Prop :=
  match rc with
  | .pure dst t => ∃ i, Realized ar t ar' i ∧ r = ⟨.pure, [(dst, i)], NONE, none⟩
  | .fallible dst t u e => ∃ mid i j, Realized ar t mid i ∧ Realized mid u ar' j ∧
      r = ⟨.fallible, [(dst, i)], j, some e⟩
  | .raising dst t u => ∃ mid i j, Realized ar t mid i ∧ Realized mid u ar' j ∧
      r = ⟨.raising, [(dst, i)], j, none⟩
  | .effect dsts => ar' = ar ∧ r = ⟨.effect, dsts.map (·, NONE), NONE, none⟩
  | .effectExit dst e => ar' = ar ∧ r = ⟨.effect, [(dst, NONE)], NONE, some e⟩
  | .effectExits dsts e => ar' = ar ∧ r = ⟨.effect, dsts.map (·, NONE), NONE, some e⟩
  | .marker => ar' = ar ∧ r = InstrSym.other .marker
  | .unsupported => ar <+: ar' ∧ r.kind = .unsupported

/-- The extracted `path_check::instr_sym` result: the arena only grows, and a supported result
realizes `recipe` (an unsupported one says nothing: the walk rejects it). -/
def InstrSymR (ar : Arena) (f : ssa.SsaFunction) (ins : ssa.SsaInstr) (args : List Nat)
    (ar' : Arena) (r : InstrSym) : Prop :=
  ar <+: ar' ∧ (r.kind = .unsupported ∨ RecipeR ar (recipe f ins args) ar' r)


theorem realized_prefix {ar ar' : Arena} {t : STree} {i : Nat} (h : Realized ar t ar' i) :
    ar <+: ar' := by
  induction h with
  | sym => exact List.prefix_refl _
  | absent => exact List.prefix_refl _
  | leaf r => exact r.pre
  | op _ _ r h1 h2 => exact h1.trans (h2.trans r.pre)
  | fails _ _ r h1 h2 => exact h1.trans (h2.trans r.pre)
  | opSwap _ _ r h1 h2 => exact h1.trans (h2.trans r.pre)

theorem len1 {α : Type _} {l : List α} (h : l.length = 1) : ∃ a, l = [a] := by
  match l, h with
  | [a], _ => exact ⟨a, rfl⟩

theorem len2 {α : Type _} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

/-! ## Step 1: the bridge -/

section Bridge


theorem none_val : (BeamcCore.CertCheck.ssa_sym.sym.NONE : U32).val = NONE := by
  unfold BeamcCore.CertCheck.ssa_sym.sym.NONE; rfl

theorem intern_ov {ar ar' : ssa_sym.sym.Arena} {n : ssa_sym.sym.Node} {i : U32}
    (h : BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar n = ok (i, ar')) (ov : ar.overflow = true) :
    ar'.overflow = true := by
  unfold BeamcCore.CertCheck.ssa_sym.sym.Arena.intern at h
  dsimp only at h
  peel_bind h
  obtain ⟨self1, hself, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have same : self1.overflow = ar.overflow := by
    split at hself
    · exact (grow_nodes hself).2
    · rw [← Result.ok_injective hself]
  peel_bind h; peel_bind h; peel_bind h; peel_bind h; peel_bind h
  peel_bind h as ⟨slot1, found⟩ with hloop
  change (if (found != BeamcCore.CertCheck.ssa_sym.sym.NONE) = true then ok (found, self1) else _) =
    ok (i, ar') at h
  split at h
  · ok_inj h; obtain ⟨-, rfl⟩ := h; rw [same, ov]
  · peel_bind h
    split at h
    · ok_inj h; obtain ⟨-, rfl⟩ := h; rfl
    · peel_bind h as id with hid
      peel_bind h as v with hpush
      peel_bind h as ⟨_, back⟩ with hmut
      change ok (id, ssa_sym.sym.Arena.mk v (back id) self1.fresh self1.overflow) = ok (i, ar') at h
      ok_inj h
      obtain ⟨-, rfl⟩ := h
      simp only [same, ov]

/-- One intern step inside a larger run: no overflow at its end gives none at its start. -/
theorem intern_full {ar ar' : ssa_sym.sym.Arena} {n : ssa_sym.sym.Node} {i : U32}
    (h : BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar n = ok (i, ar')) (nov : ar'.overflow = false)
    (bound : (absArena ar').length < NONE) :
    ar.overflow = false ∧ InternR (absArena ar) (absNode n) (absArena ar') i.val := by
  refine ⟨?_, intern_spec h nov bound⟩
  cases e : ar.overflow
  · rfl
  · rw [intern_ov h e] at nov; exact absurd nov (by simp)

theorem vt_ok {f : ssa.SsaFunction} {v : ssa.ValId} {t : ssa.ValType}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.vt f v = ok t) : valType f v = some t := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.vt at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  have ival : i.val = (show U32 from v).val := by
    have e := Result.ok_injective (show lift (UScalar.cast .Usize (show U32 from v)) = ok i from hi)
    rw [← e, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := (show U32 from v).hBounds; scalar_tac)
  unfold valType
  rw [← ival]
  exact List.getElem?_eq_getElem inside

theorem vteq (a b : ssa.ValType) :
    BeamcCore.CertCheck.ssa.ValType.Insts.CoreCmpPartialEqValType.eq a b = ok (decide (valTypeCode a = valTypeCode b)) := by
  cases a <;> cases b <;> simp [BeamcCore.CertCheck.ssa.ValType.Insts.CoreCmpPartialEqValType.eq, valTypeCode,
      read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant]

theorem vtne (a b : ssa.ValType) :
    core.cmp.PartialEq.ne.trait_default BeamcCore.CertCheck.ssa.ValType.Insts.CoreCmpPartialEqValType a b =
      ok (!decide (valTypeCode a = valTypeCode b)) := by
  cases a <;> cases b <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      BeamcCore.CertCheck.ssa.ValType.Insts.CoreCmpPartialEqValType.eq, valTypeCode, read_discriminant,
      BeamcCore.Opt.ssa.ValType.read_discriminant]

theorem hasType_of {f : ssa.SsaFunction} {v : ssa.ValId} {t0 : ssa.ValType}
    (h : valType f v = some t0) (t : ssa.ValType) :
    hasType f v t = decide (valTypeCode t0 = valTypeCode t) := by
  unfold hasType; rw [h]
  by_cases e : valTypeCode t0 = valTypeCode t <;> simp [e]

theorem arg_ok {args : Slice U32} {i : Usize} {x : U32} (h : BeamcCore.CertCheck.ssa_sym.ssa.arg args i = ok x) :
    x.val = arg (args.val.map (·.val)) i.val := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.arg at h
  dsimp only at h
  split at h
  · rename_i hlt
    obtain ⟨inside, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok h
    simp [arg, List.getElem?_map, List.getElem?_eq_getElem inside]
  · rename_i hge
    rw [← Result.ok_injective h, none_val]
    simp only [arg, List.getElem?_map]
    rw [List.getElem?_eq_none (by simp at hge ⊢; scalar_tac)]
    rfl

theorem pure_ok {dst : ssa.ValId} {s : U32} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.pure dst s = ok r) : absInstrSym r = ⟨.pure, [(dst, s.val)], NONE, none⟩ := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.pure at h
  obtain ⟨defs, hd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hv : defs.val = [(dst, s)] := by
    unfold alloc.vec.Vec.push at hd
    try dsimp only at hd
    split at hd
    · rw [← Result.ok_injective hd]; simp
    · simp at hd
  rw [← Result.ok_injective h]
  simp [absInstrSym, absKind, hv, none_val]

theorem other_ok {k : ssa_sym.ssa.Kind} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.other k = ok r) : r = ⟨k, alloc.vec.Vec.new _, BeamcCore.CertCheck.ssa_sym.sym.NONE, none⟩ := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.other at h
  exact (Result.ok_injective h).symm

/-- An unsupported leaf `let r ← other Unsupported; ok (r, ar)`. -/
theorem unsupported_leaf {ar ar' : ssa_sym.sym.Arena} {r : ssa_sym.ssa.InstrSym}
    (h : (do let r ← BeamcCore.CertCheck.ssa_sym.ssa.other .Unsupported; ok (r, ar)) = ok (r, ar')) :
    ar' = ar ∧ (absInstrSym r).kind = .unsupported := by
  obtain ⟨r0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  rw [other_ok h0]
  exact ⟨rfl, rfl⟩


local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

local macro "unsup " h:ident : tactic =>
  `(tactic| (have hh := unsupported_leaf $h:ident; rw [hh.1]; exact ⟨List.prefix_refl _, Or.inl hh.2⟩))

local macro "vtcmp " h:ident : tactic =>
  `(tactic| (first | rw [vteq] at $h:ident | rw [vtne] at $h:ident
             try simp only [Std.bind_ok] at $h:ident))

theorem all3_ok {f : ssa.SsaFunction} {a b c : ssa.ValId} {t : ssa.ValType} {x : Bool}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.all3 f a b c t = ok x) :
    x = (hasType f a t && hasType f b t && hasType f c t) := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.all3 at h
  bindv h as t0 with h0
  rw [vteq] at h
  simp only [Std.bind_ok] at h
  rw [hasType_of (vt_ok h0)]
  split at h
  · rename_i e0
    bindv h as t1 with h1
    rw [vteq] at h
    simp only [Std.bind_ok] at h
    rw [hasType_of (vt_ok h1)]
    split at h
    · rename_i e1
      bindv h as t2 with h2
      rw [vteq] at h
      rw [hasType_of (vt_ok h2), e0, e1, ← Result.ok_injective h]
      simp
    · rename_i e1
      simp only [Bool.not_eq_true] at e1
      rw [e1, ← Result.ok_injective h]; simp
  · rename_i e0
    simp only [Bool.not_eq_true] at e0
    rw [e0, ← Result.ok_injective h]; simp

/-- A supported pure row: one interned leaf. -/
theorem pure_leaf_ok {ar : ssa_sym.sym.Arena} {dst : ssa.ValId} {nd : ssa_sym.sym.Node}
    {r : ssa_sym.ssa.InstrSym} {ar' : ssa_sym.sym.Arena} {rc : Recipe} (leafNode : Node)
    (h : (do let (n, ar1) ← BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd
             let r ← BeamcCore.CertCheck.ssa_sym.ssa.pure dst n
             ok (r, ar1)) = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (hn : absNode nd = leafNode) (hrc : rc = .pure dst (.leaf leafNode)) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) rc (absArena ar') (absInstrSym r)) := by
  obtain ⟨⟨n, ar1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, ir⟩ := intern_full hi nov bound
  refine ⟨ir.pre, Or.inr ?_⟩
  subst hrc
  exact ⟨n.val, .leaf (hn ▸ ir), pure_ok hp⟩

/-- A supported pure row: one interned operation over operand symbols `x`, `y`. -/
theorem pure_op_ok {ar : ssa_sym.sym.Arena} {dst : ssa.ValId} {nd : ssa_sym.sym.Node}
    {r : ssa_sym.ssa.InstrSym} {ar' : ssa_sym.sym.Arena} {rc : Recipe} (o x y : Nat)
    (h : (do let (n, ar1) ← BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd
             let r ← BeamcCore.CertCheck.ssa_sym.ssa.pure dst n
             ok (r, ar1)) = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (hn : absNode nd = .op o x y) (hrc : rc = .pure dst (.op o (.sym x) (.sym y))) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) rc (absArena ar') (absInstrSym r)) := by
  obtain ⟨⟨n, ar1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, ir⟩ := intern_full hi nov bound
  refine ⟨ir.pre, Or.inr ?_⟩
  subst hrc
  exact ⟨n.val, .op .sym .sym (hn ▸ ir), pure_ok hp⟩

/-- A supported pure row: one interned unary operation (second operand `NONE`). -/
theorem pure_op1_ok {ar : ssa_sym.sym.Arena} {dst : ssa.ValId} {nd : ssa_sym.sym.Node}
    {r : ssa_sym.ssa.InstrSym} {ar' : ssa_sym.sym.Arena} {rc : Recipe} (o x : Nat)
    (h : (do let (n, ar1) ← BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd
             let r ← BeamcCore.CertCheck.ssa_sym.ssa.pure dst n
             ok (r, ar1)) = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (hn : absNode nd = .op o x NONE) (hrc : rc = .pure dst (.op o (.sym x) .absent)) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) rc (absArena ar') (absInstrSym r)) := by
  obtain ⟨⟨n, ar1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, ir⟩ := intern_full hi nov bound
  refine ⟨ir.pre, Or.inr ?_⟩
  subst hrc
  exact ⟨n.val, .op .sym .absent (hn ▸ ir), pure_ok hp⟩


theorem pure_fields {dst : ssa.ValId} {s : U32} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.pure dst s = ok r) :
    r.defs.val = [(dst, s)] ∧ r.kind = .Pure ∧ r.fails = BeamcCore.CertCheck.ssa_sym.sym.NONE ∧
      r.exit = none := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.pure at h
  obtain ⟨defs, hd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hv : defs.val = [(dst, s)] := by
    unfold alloc.vec.Vec.push at hd
    try dsimp only at hd
    split at hd
    · rw [← Result.ok_injective hd]; simp
    · simp at hd
  rw [← Result.ok_injective h]
  exact ⟨hv, rfl, rfl, rfl⟩

/-- A fallible row: the operation, then its failure node. -/
theorem fallible_ok {ar : ssa_sym.sym.Arena} {dst : ssa.ValId} {nd nf : ssa_sym.sym.Node}
    {r : ssa_sym.ssa.InstrSym} {ar' : ssa_sym.sym.Arena} {rc : Recipe} {ex : Option ssa.BlockId}
    (o x y : Nat) (tb : STree) (e : ssa.BlockId)
    (h : (do let (s, ar1) ← BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd
             let r ← BeamcCore.CertCheck.ssa_sym.ssa.pure dst s
             let (i, ar2) ← BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar1 nf
             ok ({ r with kind := .Fallible, fails := i, exit := ex }, ar2)) = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (hn : absNode nd = .op o x y) (hf : absNode nf = .fails o x y)
    (hb : ∀ A, Realized A tb A y) (hex : ex = some e)
    (hrc : rc = .fallible dst (.op o (.sym x) tb) (.fails o (.sym x) tb) e) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) rc (absArena ar') (absInstrSym r)) := by
  obtain ⟨⟨s, ar1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨j, ar2⟩, hj, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨nov1, ir2⟩ := intern_full hj nov bound
  have b1 : (absArena ar1).length < NONE := by have := ir2.pre.length_le; omega
  obtain ⟨-, ir1⟩ := intern_full hi nov1 b1
  refine ⟨ir1.pre.trans ir2.pre, Or.inr ?_⟩
  subst hrc hex
  obtain ⟨d1, -, -, -⟩ := pure_fields hp
  refine ⟨absArena ar1, s.val, j.val, .op .sym (hb _) (hn ▸ ir1), .fails .sym (hb _) (hf ▸ ir2), ?_⟩
  simp [absInstrSym, absKind, d1]

/-- A raising row: the operation, then its failure node; no exit. -/
theorem raising_ok {ar : ssa_sym.sym.Arena} {dst : ssa.ValId} {nd nf : ssa_sym.sym.Node}
    {r : ssa_sym.ssa.InstrSym} {ar' : ssa_sym.sym.Arena} {rc : Recipe}
    (o x y : Nat)
    (h : (do let (s, ar1) ← BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd
             let r ← BeamcCore.CertCheck.ssa_sym.ssa.pure dst s
             let (i, ar2) ← BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar1 nf
             ok ({ r with kind := .Raising, fails := i }, ar2)) = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (hn : absNode nd = .op o x y) (hf : absNode nf = .fails o x y)
    (hrc : rc = .raising dst (.op o (.sym x) (.sym y)) (.fails o (.sym x) (.sym y))) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) rc (absArena ar') (absInstrSym r)) := by
  obtain ⟨⟨s, ar1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨j, ar2⟩, hj, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨nov1, ir2⟩ := intern_full hj nov bound
  have b1 : (absArena ar1).length < NONE := by have := ir2.pre.length_le; omega
  obtain ⟨-, ir1⟩ := intern_full hi nov1 b1
  refine ⟨ir1.pre.trans ir2.pre, Or.inr ?_⟩
  subst hrc
  obtain ⟨d1, -, -, e1⟩ := pure_fields hp
  refine ⟨absArena ar1, s.val, j.val, .op .sym .sym (hn ▸ ir1), .fails .sym .sym (hf ▸ ir2), ?_⟩
  simp [absInstrSym, absKind, d1, e1]


theorem list_ok {ar ar' : ssa_sym.sym.Arena} {xs : Slice U32} {l : U32}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.list ar xs = ok (l, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    Realized (absArena ar) (listTree (xs.val.map (·.val))) (absArena ar') l.val := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.list BeamcCore.CertCheck.ssa_sym.ssa.list_loop at h
  dsimp only at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st => st.2.2.val ≤ xs.val.length ∧ (st.1.overflow = false → (absArena st.1).length < NONE →
      Realized (absArena ar) (listTree ((xs.val.map (·.val)).drop st.2.2.val)) (absArena st.1) st.2.1.val))
    (fun y => y.2.overflow = false → (absArena y.2).length < NONE →
      Realized (absArena ar) (listTree (xs.val.map (·.val))) (absArena y.2) y.1.val)
    ?_ ?_ _ _ ⟨by simp, fun _ _ => by
      rw [show (xs.val.map (·.val)).drop (Slice.len xs).val = [] by simp]
      rw [none_val]; exact .absent⟩ h nov bound
  · rintro ⟨a1, acc, i⟩ ⟨a2, acc2, i2⟩ ⟨ile, inv⟩ step
    simp only at ile inv ⊢
    unfold BeamcCore.CertCheck.ssa_sym.ssa.list_loop.body at step
    dsimp only at step
    split at step
    · rename_i ipos
      obtain ⟨i1, hi1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨acc1, ar1⟩, hin, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
      obtain ⟨rfl, rfl, rfl⟩ := st
      have i1v : i1.val + 1 = i.val := by
        have := UScalar.sub_equiv i 1#usize
        rw [hi1] at this
        simp at this ipos
        scalar_tac
      obtain ⟨inside, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hx
      refine ⟨by omega, fun nov2 b2 => ?_⟩
      obtain ⟨nov1, ir⟩ := intern_full hin nov2 b2
      have b1 : (absArena a1).length < NONE := by have := ir.pre.length_le; omega
      have prev := inv nov1 b1
      have hd : (xs.val.map (·.val)).drop i1.val =
          xs.val[i1.val].val :: (xs.val.map (·.val)).drop i.val := by
        rw [← i1v]
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [hd]
      exact .op .sym prev (by simpa [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_LIST] using ir)
    · simp at step
  · rintro ⟨a1, acc, i⟩ y ⟨ile, inv⟩ step
    simp only at ile inv ⊢
    unfold BeamcCore.CertCheck.ssa_sym.ssa.list_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have := Result.ok_injective step
      simp at this
    · rename_i inz
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      subst st
      have i0 : i.val = 0 := by simp at inz; scalar_tac
      intro n b
      have := inv n b
      rwa [i0, List.drop_zero] at this


theorem all_of_ok {f : ssa.SsaFunction} {vs : Slice ssa.ValId} {t : ssa.ValType}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.all_of f vs t = ok true) :
    vs.val.all (hasType f · t) = true := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.all_of BeamcCore.CertCheck.ssa_sym.ssa.all_of_loop at h
  have key := BeamcProofs.Opt.Escape.loop_success _
    (fun (i : Usize) => ∀ k (hk : k < vs.val.length), k < i.val → hasType f vs.val[k] t = true)
    (fun b => b = true → ∀ k (hk : k < vs.val.length), hasType f vs.val[k] t = true)
    ?_ ?_ _ _ (by intro k _ hk; simp at hk) h rfl
  · simp only [List.all_eq_true]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact key k hk
  · intro i i' inv step
    unfold BeamcCore.CertCheck.ssa_sym.ssa.all_of_loop.body at step
    dsimp only at step
    split at step
    · rename_i ilt
      obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨t0, ht0, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      rw [vtne] at step
      simp only [Std.bind_ok] at step
      split at step
      · simp at step
      · rename_i heq
        obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have st := Result.ok_injective step
        simp only [ControlFlow.cont.injEq] at st
        subst st
        obtain ⟨inside, rfl⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hvi
        have i2v : i2.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize
          rw [hi2] at this
          simp at this
          omega
        intro k hk hki
        rw [i2v] at hki
        rcases Nat.lt_succ_iff_lt_or_eq.mp hki with lt | rfl
        · exact inv k hk lt
        · rw [hasType_of (vt_ok ht0)]
          simpa using heq
    · simp at step
  · intro i b inv step
    unfold BeamcCore.CertCheck.ssa_sym.ssa.all_of_loop.body at step
    dsimp only at step
    split at step
    · rename_i ilt
      obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨t0, ht0, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      rw [vtne] at step
      simp only [Std.bind_ok] at step
      split at step
      · have st := Result.ok_injective step
        simp only [ControlFlow.done.injEq] at st
        subst st
        intro hb; simp at hb
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        have st := Result.ok_injective step
        simp at st
    · rename_i ige
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      subst st
      intro _ k hk
      exact inv k hk (by simp at ige; scalar_tac)

theorem instr_sym_loop_ok {dsts : alloc.vec.Vec ssa.ValId} {r r1 : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_loop dsts r 0#usize = ok r1) :
    r1.kind = r.kind ∧ r1.fails = r.fails ∧ r1.exit = r.exit ∧
      r1.defs.val = r.defs.val ++ dsts.val.map (·, BeamcCore.CertCheck.ssa_sym.sym.NONE) := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : ssa_sym.ssa.InstrSym × Usize) => st.2.val ≤ dsts.val.length ∧ st.1.kind = r.kind ∧
      st.1.fails = r.fails ∧ st.1.exit = r.exit ∧
      st.1.defs.val = r.defs.val ++ (dsts.val.take st.2.val).map (·, BeamcCore.CertCheck.ssa_sym.sym.NONE))
    (fun r1 => r1.kind = r.kind ∧ r1.fails = r.fails ∧ r1.exit = r.exit ∧
      r1.defs.val = r.defs.val ++ dsts.val.map (·, BeamcCore.CertCheck.ssa_sym.sym.NONE))
    ?_ ?_ _ _ (by simp) h
  · rintro ⟨r0, i⟩ ⟨r2, i2⟩ ⟨ile, k0, f0, e0, d0⟩ step
    simp only at ile k0 f0 e0 d0 ⊢
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_loop.body at step
    dsimp only at step
    split at step
    · rename_i ilt
      obtain ⟨vi, hvi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨v, hv, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i3, hi3, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
      obtain ⟨rfl, rfl⟩ := st
      obtain ⟨inside, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
      have hvv : v.val = r0.defs.val ++ [(dsts.val[i.val], BeamcCore.CertCheck.ssa_sym.sym.NONE)] := by
        unfold alloc.vec.Vec.push at hv
        try dsimp only at hv
        split at hv
        · rw [← Result.ok_injective hv]; simp
        · simp at hv
      have i3v : i3.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        rw [hi3] at this
        simp at this
        omega
      refine ⟨by simp at ilt; omega, k0, f0, e0, ?_⟩
      rw [hvv, d0, i3v, List.take_succ_eq_append_getElem inside]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    · simp at step
  · rintro ⟨r0, i⟩ y ⟨ile, k0, f0, e0, d0⟩ step
    simp only at ile k0 f0 e0 d0 ⊢
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have st := Result.ok_injective step
      simp at st
    · rename_i ige
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      subst st
      have : i.val = dsts.val.length := by simp at ige; scalar_tac
      refine ⟨k0, f0, e0, ?_⟩
      rw [d0, this, List.take_length]

/-! ### `box_bool_if` -/

theorem box_pre {ar ar' : ssa_sym.sym.Arena} {t s : U32} {bx : Bool}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.box_bool_if ar t bx = ok (s, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    ar.overflow = false ∧ absArena ar <+: absArena ar' := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.box_bool_if at h
  cases bx
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨nov, List.prefix_refl _⟩
  · obtain ⟨n, ir⟩ := intern_full h nov bound
    exact ⟨n, ir.pre⟩

theorem box_realize {A : Arena} {T : STree} {ar2 ar3 : ssa_sym.sym.Arena} {t s : U32} {bx : Bool}
    (R : Realized A T (absArena ar2) t.val)
    (h : BeamcCore.CertCheck.ssa_sym.ssa.box_bool_if ar2 t bx = ok (s, ar3))
    (nov : ar3.overflow = false) (bound : (absArena ar3).length < NONE) :
    Realized A (boxT bx T) (absArena ar3) s.val := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.box_bool_if at h
  cases bx
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact R
  · have ir := intern_spec h nov bound
    exact .op R .absent (by simpa [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_BOX_BOOL, none_val] using ir)

/-- The tail of a supported test row: the inner node realized, then `box_bool_if` on the
destination's lane, then `pure`. -/
theorem test_tail_gen {ar ar1 ar' : ssa_sym.sym.Arena} {dt : ssa.ValType} {vi : ssa.ValId}
    {t : U32} {r : ssa_sym.ssa.InstrSym} {T : STree} {rc : Recipe}
    (h : (do let b4 ← BeamcCore.CertCheck.ssa.ValType.Insts.CoreCmpPartialEqValType.eq dt ssa.ValType.Term
             let (s1, ar2) ← BeamcCore.CertCheck.ssa_sym.ssa.box_bool_if ar1 t b4
             let r ← BeamcCore.CertCheck.ssa_sym.ssa.pure vi s1
             ok (r, ar2)) = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (inner : ar1.overflow = false → (absArena ar1).length < NONE →
      absArena ar <+: absArena ar1 ∧ Realized (absArena ar) T (absArena ar1) t.val)
    (hrc : rc = .pure vi (boxT (decide (valTypeCode dt = valTypeCode .Term)) T)) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) rc (absArena ar') (absInstrSym r)) := by
  rw [vteq] at h
  simp only [Std.bind_ok] at h
  obtain ⟨⟨s1, ar2⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨nov1, pre1⟩ := box_pre hb nov bound
  obtain ⟨pre0, R⟩ := inner nov1 (Nat.lt_of_le_of_lt pre1.length_le bound)
  refine ⟨pre0.trans pre1, Or.inr ?_⟩
  subst hrc
  exact ⟨s1.val, box_realize R hb nov bound, pure_ok hp⟩

theorem prim_cond {f : ssa.SsaFunction} {dst : ssa.ValId} {dt : ssa.ValType}
    (e0 : ∀ t, hasType f dst t = decide (valTypeCode dt = valTypeCode t))
    (hc : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term) :
    (hasType f dst .Bool || hasType f dst .Term) = true := by
  rw [e0, e0]
  rcases hc with hc | hc <;> simp [hc]

/-- **Bridge, `instr_sym` on `Prim`** (TypeTest / TestArity / IsTaggedTuple / Cmp supported). -/
theorem prim_realizes {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction}
    {dsts pargs : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fl : Option ssa.BlockId}
    {args : Slice U32} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fl) args = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) (baseRecipe f (.Prim dsts op pargs fl) (args.val.map (·.val)))
        (absArena ar') (absInstrSym r)) := by
  cases op with
  | TypeTest t =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    cases fl
    case some e =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
      unsup h
    case none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · unsup h
      · rename_i hlen
        have hl1 : dsts.val.length = 1 := by simp at hlen; scalar_tac
        obtain ⟨dst, hd⟩ := len1 hl1
        bindv h as vi with hvi
        obtain ⟨_, hvi'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        have hvd : vi = dst := by simp [hd] at hvi'; exact hvi'
        subst hvd
        bindv h as dt with hdt
        have e0 := hasType_of (vt_ok hdt)
        rw [vtne] at h
        simp only [Std.bind_ok] at h
        split at h
        · rw [vtne] at h
          simp only [Std.bind_ok] at h
          split at h
          · unsup h
          · rename_i cB cT
            have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
              Or.inr (by simpa using cT)
            bindv h as b3 with hb3
            cases b3
            case false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              unsup h
            case true =>
              have hall := all_of_ok hb3
              simp only [↓reduceIte] at h
              by_cases hp1 : pargs.len = 1#usize
              · rw [if_pos hp1] at h
                obtain ⟨p, hp⟩ := len1 (show pargs.val.length = 1 from (by simpa using congrArg UScalar.val hp1))
                bindv h as c with hc
                bindv h as i3 with hi3
                bindv h as x with hx
                have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
                have hc' : c.val = typeTestCode t := by
                  cases t <;> (unfold BeamcCore.CertCheck.ssa_sym.ssa.type_test_code BeamcCore.CertCheck.ssa.type_test_code at hc; simp [bind_ok] at hc; subst hc; rfl)
                have hi3' : i3.val = 100 + typeTestCode t := by
                  have := UScalar.add_equiv BeamcCore.CertCheck.ssa_sym.ssa.OP_TYPE_TEST c
                  rw [hi3] at this
                  simp [BeamcCore.CertCheck.ssa_sym.ssa.OP_TYPE_TEST] at this
                  omega
                bindv h as ⟨t1, ar1⟩ with hit
                have hn : absNode (BeamcCore.Opt.ssa_sym.sym.Node.Op i3 x BeamcCore.CertCheck.ssa_sym.sym.NONE) = .op (100 + typeTestCode t) x.val NONE := by rw [absNode]; simp only [hi3']; rw [if_neg (by omega)]; simp [none_val]
                exact test_tail_gen h nov bound
                  (fun n b => let ir := (intern_full hit n b).2; ⟨ir.pre, .op .sym .absent (hn ▸ ir)⟩)
                  (by have hall2 : pargs.val.all (hasType f · .Term) = true := (by simpa [alloc.vec.Vec.deref] using hall); rw [hp] at hall2; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall2; simp [baseRecipe, hd, hp, prim_cond e0 hcond, hall2, hx', e0] <;> (try (intro _; omega)))
              · rw [if_neg hp1] at h
                unsup h
        · rename_i cB
          have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
            Or.inl (by simpa using cB)
          bindv h as b3 with hb3
          cases b3
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            unsup h
          case true =>
            have hall := all_of_ok hb3
            simp only [↓reduceIte] at h
            by_cases hp1 : pargs.len = 1#usize
            · rw [if_pos hp1] at h
              obtain ⟨p, hp⟩ := len1 (show pargs.val.length = 1 from (by simpa using congrArg UScalar.val hp1))
              bindv h as c with hc
              bindv h as i3 with hi3
              bindv h as x with hx
              have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
              have hc' : c.val = typeTestCode t := by
                cases t <;> (unfold BeamcCore.CertCheck.ssa_sym.ssa.type_test_code BeamcCore.CertCheck.ssa.type_test_code at hc; simp [bind_ok] at hc; subst hc; rfl)
              have hi3' : i3.val = 100 + typeTestCode t := by
                have := UScalar.add_equiv BeamcCore.CertCheck.ssa_sym.ssa.OP_TYPE_TEST c
                rw [hi3] at this
                simp [BeamcCore.CertCheck.ssa_sym.ssa.OP_TYPE_TEST] at this
                omega
              bindv h as ⟨t1, ar1⟩ with hit
              have hn : absNode (BeamcCore.Opt.ssa_sym.sym.Node.Op i3 x BeamcCore.CertCheck.ssa_sym.sym.NONE) = .op (100 + typeTestCode t) x.val NONE := by rw [absNode]; simp only [hi3']; rw [if_neg (by omega)]; simp [none_val]
              exact test_tail_gen h nov bound
                (fun n b => let ir := (intern_full hit n b).2; ⟨ir.pre, .op .sym .absent (hn ▸ ir)⟩)
                (by have hall2 : pargs.val.all (hasType f · .Term) = true := (by simpa [alloc.vec.Vec.deref] using hall); rw [hp] at hall2; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall2; simp [baseRecipe, hd, hp, prim_cond e0 hcond, hall2, hx', e0] <;> (try (intro _; omega)))
            · rw [if_neg hp1] at h
              unsup h
  | TestArity k =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    cases fl
    case some e =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
      unsup h
    case none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · unsup h
      · rename_i hlen
        have hl1 : dsts.val.length = 1 := by simp at hlen; scalar_tac
        obtain ⟨dst, hd⟩ := len1 hl1
        bindv h as vi with hvi
        obtain ⟨_, hvi'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        have hvd : vi = dst := by simp [hd] at hvi'; exact hvi'
        subst hvd
        bindv h as dt with hdt
        have e0 := hasType_of (vt_ok hdt)
        rw [vtne] at h
        simp only [Std.bind_ok] at h
        split at h
        · rw [vtne] at h
          simp only [Std.bind_ok] at h
          split at h
          · unsup h
          · rename_i cB cT
            have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
              Or.inr (by simpa using cT)
            bindv h as b3 with hb3
            cases b3
            case false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              unsup h
            case true =>
              have hall := all_of_ok hb3
              simp only [↓reduceIte] at h
              by_cases hp1 : pargs.len = 1#usize
              · rw [if_pos hp1] at h
                obtain ⟨p, hp⟩ := len1 (show pargs.val.length = 1 from (by simpa using congrArg UScalar.val hp1))
                bindv h as iv with hiv
                bindv h as ⟨i3, ar1⟩ with hi3
                bindv h as x with hx
                have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
                bindv h as ⟨s0, ar2⟩ with hs
                have hrc : baseRecipe f (.Prim dsts (.TestArity k) pargs none) (args.val.map (·.val)) =
                    .pure vi (boxT (decide (valTypeCode dt = valTypeCode .Term)) (.op 10 (.sym x.val) (.leaf (.int (UScalar.hcast .I64 k).val)))) := by
                  have hall2 : pargs.val.all (hasType f · .Term) = true := (by simpa [alloc.vec.Vec.deref] using hall); rw [hp] at hall2; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall2; simp [baseRecipe, hd, hp, prim_cond e0 hcond, hall2, hx', e0] <;> (try (intro _; omega))
                exact test_tail_gen h nov bound
                  (fun n2 b2 => by
                    have hiv' : iv = UScalar.hcast .I64 k := (Result.ok_injective hiv).symm
                    subst hiv'
                    obtain ⟨nov1, ir2⟩ := intern_full hs n2 b2
                    have b1 : (absArena ar1).length < NONE := by have := ir2.pre.length_le; omega
                    obtain ⟨-, ir1⟩ := intern_full hi3 nov1 b1
                    exact ⟨ir1.pre.trans ir2.pre, .op .sym (.leaf (by simpa [absNode] using ir1)) (by simpa [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_TEST_ARITY] using ir2)⟩)
                  hrc
              · rw [if_neg hp1] at h
                unsup h
        · rename_i cB
          have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
            Or.inl (by simpa using cB)
          bindv h as b3 with hb3
          cases b3
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            unsup h
          case true =>
            have hall := all_of_ok hb3
            simp only [↓reduceIte] at h
            by_cases hp1 : pargs.len = 1#usize
            · rw [if_pos hp1] at h
              obtain ⟨p, hp⟩ := len1 (show pargs.val.length = 1 from (by simpa using congrArg UScalar.val hp1))
              bindv h as iv with hiv
              bindv h as ⟨i3, ar1⟩ with hi3
              bindv h as x with hx
              have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
              bindv h as ⟨s0, ar2⟩ with hs
              have hrc : baseRecipe f (.Prim dsts (.TestArity k) pargs none) (args.val.map (·.val)) =
                  .pure vi (boxT (decide (valTypeCode dt = valTypeCode .Term)) (.op 10 (.sym x.val) (.leaf (.int (UScalar.hcast .I64 k).val)))) := by
                have hall2 : pargs.val.all (hasType f · .Term) = true := (by simpa [alloc.vec.Vec.deref] using hall); rw [hp] at hall2; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall2; simp [baseRecipe, hd, hp, prim_cond e0 hcond, hall2, hx', e0] <;> (try (intro _; omega))
              exact test_tail_gen h nov bound
                (fun n2 b2 => by
                  have hiv' : iv = UScalar.hcast .I64 k := (Result.ok_injective hiv).symm
                  subst hiv'
                  obtain ⟨nov1, ir2⟩ := intern_full hs n2 b2
                  have b1 : (absArena ar1).length < NONE := by have := ir2.pre.length_le; omega
                  obtain ⟨-, ir1⟩ := intern_full hi3 nov1 b1
                  exact ⟨ir1.pre.trans ir2.pre, .op .sym (.leaf (by simpa [absNode] using ir1)) (by simpa [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_TEST_ARITY] using ir2)⟩)
                hrc
            · rw [if_neg hp1] at h
              unsup h
  | IsTaggedTuple arity tag =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    cases fl
    case some e =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
      unsup h
    case none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · unsup h
      · rename_i hlen
        have hl1 : dsts.val.length = 1 := by simp at hlen; scalar_tac
        obtain ⟨dst, hd⟩ := len1 hl1
        bindv h as vi with hvi
        obtain ⟨_, hvi'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        have hvd : vi = dst := by simp [hd] at hvi'; exact hvi'
        subst hvd
        bindv h as dt with hdt
        have e0 := hasType_of (vt_ok hdt)
        rw [vtne] at h
        simp only [Std.bind_ok] at h
        split at h
        · rw [vtne] at h
          simp only [Std.bind_ok] at h
          split at h
          · unsup h
          · rename_i cB cT
            have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
              Or.inr (by simpa using cT)
            bindv h as b3 with hb3
            cases b3
            case false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              unsup h
            case true =>
              have hall := all_of_ok hb3
              simp only [↓reduceIte] at h
              by_cases hp1 : pargs.len = 1#usize
              · rw [if_pos hp1] at h
                obtain ⟨p, hp⟩ := len1 (show pargs.val.length = 1 from (by simpa using congrArg UScalar.val hp1))
                bindv h as i2 with hi2
                bindv h as i3 with hi3
                bindv h as i4 with hi4
                bindv h as i5 with hi5
                bindv h as i6 with hi6
                bindv h as ⟨i7, ar1⟩ with hi7
                bindv h as x with hx
                have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
                bindv h as ⟨s0, ar2⟩ with hs
                have hrc : baseRecipe f (.Prim dsts (.IsTaggedTuple arity tag) pargs none)
                    (args.val.map (·.val)) =
                    .pure vi (boxT (decide (valTypeCode dt = valTypeCode .Term)) (.op 11 (.sym x.val) (.leaf (.int (tagWord arity tag))))) := by
                  have hall2 : pargs.val.all (hasType f · .Term) = true := (by simpa [alloc.vec.Vec.deref] using hall); rw [hp] at hall2; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall2; simp [baseRecipe, hd, hp, prim_cond e0 hcond, hall2, hx', e0] <;> (try (intro _; omega))
                exact test_tail_gen h nov bound
                  (fun n2 b2 => by
                    have e2 : i2 = UScalar.cast .U64 arity := (Result.ok_injective hi2).symm
                    have e4 : i4 = UScalar.cast .U64 tag := (Result.ok_injective hi4).symm
                    have e3 : i3 = ⟨i2.bv <<< 32⟩ := by
                      rw [BeamcProofs.ushl_ok i2 (32#i32) (by decide) (by decide)] at hi3
                      exact (Result.ok_injective hi3).symm
                    have e5 : i5 = i3 ||| i4 := (Result.ok_injective hi5).symm
                    have e6 : i6 = UScalar.hcast .I64 i5 := (Result.ok_injective hi6).symm
                    subst e2 e4 e3 e5 e6
                    obtain ⟨nov1, ir2⟩ := intern_full hs n2 b2
                    have b1 : (absArena ar1).length < NONE := by have := ir2.pre.length_le; omega
                    obtain ⟨-, ir1⟩ := intern_full hi7 nov1 b1
                    exact ⟨ir1.pre.trans ir2.pre, .op .sym (.leaf (by simpa [absNode, tagWord] using ir1)) (by simpa [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_IS_TAGGED_TUPLE] using ir2)⟩)
                  hrc
              · rw [if_neg hp1] at h
                unsup h
        · rename_i cB
          have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
            Or.inl (by simpa using cB)
          bindv h as b3 with hb3
          cases b3
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            unsup h
          case true =>
            have hall := all_of_ok hb3
            simp only [↓reduceIte] at h
            by_cases hp1 : pargs.len = 1#usize
            · rw [if_pos hp1] at h
              obtain ⟨p, hp⟩ := len1 (show pargs.val.length = 1 from (by simpa using congrArg UScalar.val hp1))
              bindv h as i2 with hi2
              bindv h as i3 with hi3
              bindv h as i4 with hi4
              bindv h as i5 with hi5
              bindv h as i6 with hi6
              bindv h as ⟨i7, ar1⟩ with hi7
              bindv h as x with hx
              have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
              bindv h as ⟨s0, ar2⟩ with hs
              have hrc : baseRecipe f (.Prim dsts (.IsTaggedTuple arity tag) pargs none)
                  (args.val.map (·.val)) =
                  .pure vi (boxT (decide (valTypeCode dt = valTypeCode .Term)) (.op 11 (.sym x.val) (.leaf (.int (tagWord arity tag))))) := by
                have hall2 : pargs.val.all (hasType f · .Term) = true := (by simpa [alloc.vec.Vec.deref] using hall); rw [hp] at hall2; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall2; simp [baseRecipe, hd, hp, prim_cond e0 hcond, hall2, hx', e0] <;> (try (intro _; omega))
              exact test_tail_gen h nov bound
                (fun n2 b2 => by
                  have e2 : i2 = UScalar.cast .U64 arity := (Result.ok_injective hi2).symm
                  have e4 : i4 = UScalar.cast .U64 tag := (Result.ok_injective hi4).symm
                  have e3 : i3 = ⟨i2.bv <<< 32⟩ := by
                    rw [BeamcProofs.ushl_ok i2 (32#i32) (by decide) (by decide)] at hi3
                    exact (Result.ok_injective hi3).symm
                  have e5 : i5 = i3 ||| i4 := (Result.ok_injective hi5).symm
                  have e6 : i6 = UScalar.hcast .I64 i5 := (Result.ok_injective hi6).symm
                  subst e2 e4 e3 e5 e6
                  obtain ⟨nov1, ir2⟩ := intern_full hs n2 b2
                  have b1 : (absArena ar1).length < NONE := by have := ir2.pre.length_le; omega
                  obtain ⟨-, ir1⟩ := intern_full hi7 nov1 b1
                  exact ⟨ir1.pre.trans ir2.pre, .op .sym (.leaf (by simpa [absNode, tagWord] using ir1)) (by simpa [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_IS_TAGGED_TUPLE] using ir2)⟩)
                hrc
            · rw [if_neg hp1] at h
              unsup h
  | Cmp c =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    cases fl
    case some e =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
      unsup h
    case none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · unsup h
      · rename_i hlen
        have hl1 : dsts.val.length = 1 := by simp at hlen; scalar_tac
        obtain ⟨dst, hd⟩ := len1 hl1
        bindv h as vi with hvi
        obtain ⟨_, hvi'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        have hvd : vi = dst := by simp [hd] at hvi'; exact hvi'
        subst hvd
        bindv h as dt with hdt
        have e0 := hasType_of (vt_ok hdt)
        rw [vtne] at h
        simp only [Std.bind_ok] at h
        split at h
        · rw [vtne] at h
          simp only [Std.bind_ok] at h
          split at h
          · unsup h
          · rename_i cB cT
            have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
              Or.inr (by simpa using cT)
            bindv h as b3 with hb3
            cases b3
            case false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              unsup h
            case true =>
              have hall := all_of_ok hb3
              simp only [↓reduceIte] at h
              by_cases hp2 : pargs.len = 2#usize
              · rw [if_pos hp2] at h
                obtain ⟨p, q, hp⟩ := len2 (show pargs.val.length = 2 from (by simpa using congrArg UScalar.val hp2))
                bindv h as cc with hcc
                bindv h as i3 with hi3
                bindv h as x with hx
                bindv h as y with hy
                have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
                have hy' : y.val = arg (args.val.map (·.val)) 1 := by simpa using arg_ok hy
                have hc' : cc.val = cmpCode c := by
                  cases c <;> (unfold BeamcCore.CertCheck.ssa_sym.ssa.cmp_code BeamcCore.CertCheck.ssa.cmp_op_code at hcc; simp [bind_ok] at hcc; subst hcc; rfl)
                have hi3' : i3.val = 200 + cmpCode c := by
                  have := UScalar.add_equiv BeamcCore.CertCheck.ssa_sym.ssa.OP_CMP cc
                  rw [hi3] at this
                  simp [BeamcCore.CertCheck.ssa_sym.ssa.OP_CMP] at this
                  omega
                bindv h as ⟨t1, ar1⟩ with hit
                have hn : absNode (BeamcCore.Opt.ssa_sym.sym.Node.Op i3 x y) = .op (200 + cmpCode c) x.val y.val := by rw [absNode]; simp only [hi3']; rw [if_neg (by omega)]
                exact test_tail_gen h nov bound
                  (fun n b => let ir := (intern_full hit n b).2; ⟨ir.pre, .op .sym .sym (hn ▸ ir)⟩)
                  (by have hall2 : pargs.val.all (hasType f · .Term) = true := (by simpa [alloc.vec.Vec.deref] using hall); rw [hp] at hall2; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall2; simp [baseRecipe, hd, hp, prim_cond e0 hcond, hall2, hx', hy', e0] <;> (try (intro _; omega)))
              · rw [if_neg hp2] at h
                unsup h
        · rename_i cB
          have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
            Or.inl (by simpa using cB)
          bindv h as b3 with hb3
          cases b3
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            unsup h
          case true =>
            have hall := all_of_ok hb3
            simp only [↓reduceIte] at h
            by_cases hp2 : pargs.len = 2#usize
            · rw [if_pos hp2] at h
              obtain ⟨p, q, hp⟩ := len2 (show pargs.val.length = 2 from (by simpa using congrArg UScalar.val hp2))
              bindv h as cc with hcc
              bindv h as i3 with hi3
              bindv h as x with hx
              bindv h as y with hy
              have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
              have hy' : y.val = arg (args.val.map (·.val)) 1 := by simpa using arg_ok hy
              have hc' : cc.val = cmpCode c := by
                cases c <;> (unfold BeamcCore.CertCheck.ssa_sym.ssa.cmp_code BeamcCore.CertCheck.ssa.cmp_op_code at hcc; simp [bind_ok] at hcc; subst hcc; rfl)
              have hi3' : i3.val = 200 + cmpCode c := by
                have := UScalar.add_equiv BeamcCore.CertCheck.ssa_sym.ssa.OP_CMP cc
                rw [hi3] at this
                simp [BeamcCore.CertCheck.ssa_sym.ssa.OP_CMP] at this
                omega
              bindv h as ⟨t1, ar1⟩ with hit
              have hn : absNode (BeamcCore.Opt.ssa_sym.sym.Node.Op i3 x y) = .op (200 + cmpCode c) x.val y.val := by rw [absNode]; simp only [hi3']; rw [if_neg (by omega)]
              exact test_tail_gen h nov bound
                (fun n b => let ir := (intern_full hit n b).2; ⟨ir.pre, .op .sym .sym (hn ▸ ir)⟩)
                (by have hall2 : pargs.val.all (hasType f · .Term) = true := (by simpa [alloc.vec.Vec.deref] using hall); rw [hp] at hall2; simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall2; simp [baseRecipe, hd, hp, prim_cond e0 hcond, hall2, hx', hy', e0] <;> (try (intro _; omega)))
            · rw [if_neg hp2] at h
              unsup h
  | _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    cases fl
    case some e =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
      unsup h
    case none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · unsup h
      · rename_i hlen
        have hl1 : dsts.val.length = 1 := by simp at hlen; scalar_tac
        obtain ⟨dst, hd⟩ := len1 hl1
        bindv h as vi with hvi
        obtain ⟨_, hvi'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
        have hvd : vi = dst := by simp [hd] at hvi'; exact hvi'
        subst hvd
        bindv h as dt with hdt
        have e0 := hasType_of (vt_ok hdt)
        rw [vtne] at h
        simp only [Std.bind_ok] at h
        split at h
        · rw [vtne] at h
          simp only [Std.bind_ok] at h
          split at h
          · unsup h
          · rename_i cB cT
            have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
              Or.inr (by simpa using cT)
            bindv h as b3 with hb3
            cases b3
            case false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              unsup h
            case true =>
              have hall := all_of_ok hb3
              simp only [↓reduceIte] at h
              unsup h
        · rename_i cB
          have hcond : valTypeCode dt = valTypeCode .Bool ∨ valTypeCode dt = valTypeCode .Term :=
            Or.inl (by simpa using cB)
          bindv h as b3 with hb3
          cases b3
          case false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            unsup h
          case true =>
            have hall := all_of_ok hb3
            simp only [↓reduceIte] at h
            unsup h

/-- **Bridge, `instr_sym`**. -/
theorem base_realizes {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) (baseRecipe f ins (args.val.map (·.val))) (absArena ar') (absInstrSym r)) := by
  cases ins with
  | ConstNil dst =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · unsup h
    · exact pure_leaf_ok .nilC h nov bound (by simp [absNode]) (by simp_all [baseRecipe])
  | BoxI64 dst src =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    obtain ⟨t0, ht0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [vtne] at h
    simp only [Std.bind_ok] at h
    split at h
    · obtain ⟨rfl, k⟩ := unsupported_leaf h
      exact ⟨List.prefix_refl _, Or.inl k⟩
    · rename_i hsrc
      obtain ⟨t1, ht1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rw [vtne] at h
      simp only [Std.bind_ok] at h
      split at h
      · obtain ⟨rfl, k⟩ := unsupported_leaf h
        exact ⟨List.prefix_refl _, Or.inl k⟩
      · rename_i hdst
        obtain ⟨x, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨⟨n, ar1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨r0, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        ok_inj h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨-, ir⟩ := intern_full hi nov bound
        refine ⟨ir.pre, Or.inr ?_⟩
        have e0 := hasType_of (vt_ok ht0)
        have e1 := hasType_of (vt_ok ht1)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hsrc hdst
        simp only [baseRecipe, RecipeR, e0, e1, hsrc, hdst, decide_true, Bool.and_self, if_true]
        refine ⟨n.val, .op .sym .absent ?_, pure_ok hp⟩
        have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
        rw [← hx']
        simpa [absNode, none_val, BeamcCore.CertCheck.ssa_sym.ssa.OP_BOX_I64] using ir
  | ConstSmall dst val =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · rename_i c0
      exact pure_leaf_ok (.int val.val) h nov bound (by simp [absNode]) (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
    · rename_i c0
      vtcmp h
      split at h
      · rename_i c1
        exact pure_leaf_ok (.i64C val.val) h nov bound (by simp [absNode]) (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
      · rename_i c1
        vtcmp h
        split at h
        · rename_i c2
          split at h
          · rename_i c3
            exact pure_leaf_ok (.boolC false) h nov bound (by subst c3; simp [absNode]) (by
              subst c3; simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
          · rename_i c3
            split at h
            · rename_i c4
              exact pure_leaf_ok (.boolC true) h nov bound (by subst c4; simp [absNode]) (by
                subst c4; simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
            · unsup h
        · unsup h
  | ConstAtom dst atom =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · exact pure_leaf_ok (.atomC atom.val) h nov bound (by simp [absNode]) (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
    · unsup h
  | ConstFloatBits dst bits =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · exact pure_leaf_ok (.f64C bits.val) h nov bound (by simp [absNode]) (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
    · vtcmp h
      split at h
      · exact pure_leaf_ok (.floatC bits.val) h nov bound (by simp [absNode]) (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
      · unsup h
  | ConstLiteral dst lit =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · unsup h
    · exact pure_leaf_ok (.litC lit.val) h nov bound (by simp [absNode]) (by simp_all [baseRecipe])
  | MakeCons dst hd tl =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e0 := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · unsup h
    · rename_i c0
      bindv h as t1 with ht1
      have e1 := hasType_of (vt_ok ht1)
      vtcmp h
      split at h
      · unsup h
      · rename_i c1
        bindv h as t2 with ht2
        have e2 := hasType_of (vt_ok ht2)
        vtcmp h
        split at h
        · unsup h
        · rename_i c2
          bindv h as x with hx
          bindv h as y with hy
          have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
          have hy' : y.val = arg (args.val.map (·.val)) 1 := by simpa using arg_ok hy
          exact pure_op_ok 15 x.val y.val h nov bound
            (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_MAKE_CONS])
            (by simp_all [baseRecipe])
  | Line _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as r0 with h0
    ok_inj h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨List.prefix_refl _, Or.inr ?_⟩
    simp only [baseRecipe, RecipeR]
    refine ⟨by first | rfl | trivial, ?_⟩
    rw [other_ok h0]; simp [absInstrSym, absKind, InstrSym.other, none_val]
  | RedsCheck _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as r0 with h0
    ok_inj h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨List.prefix_refl _, Or.inr ?_⟩
    simp only [baseRecipe, RecipeR]
    refine ⟨by first | rfl | trivial, ?_⟩
    rw [other_ok h0]; simp [absInstrSym, absKind, InstrSym.other, none_val]
  | HeapCheck _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as r0 with h0
    ok_inj h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨List.prefix_refl _, Or.inr ?_⟩
    simp only [baseRecipe, RecipeR]
    refine ⟨by first | rfl | trivial, ?_⟩
    rw [other_ok h0]; simp [absInstrSym, absKind, InstrSym.other, none_val]
  | IntDiv _ _ _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | IntRem _ _ _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | CallBif _ _ _ _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | CallApply _ _ _ _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | Send _ _ _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | RecvPeek _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | RecvWait _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | RecvRemove =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | MakeFun _ _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | CallFun _ _ _ _ =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    unsup h
  | Add dst lhs rhs overflow =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as a with ha
    bindv h as b with hb
    have ha' : a.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok ha
    have hb' : b.val = arg (args.val.map (·.val)) 1 := by simpa using arg_ok hb
    bindv h as c1 with hc1
    have e1 := all3_ok hc1
    cases c1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      bindv h as c2 with hc2
      have e2 := all3_ok hc2
      cases c2
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        unsup h
      · cases overflow with
        | some e =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte] at h
          unsup h
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
          exact raising_ok 1 a.val b.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_ADD_TERM])
            (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_ADD_TERM]) (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
    · simp only [↓reduceIte] at h
      cases overflow with
      | some e =>
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
        exact fallible_ok 3 a.val b.val (.sym b.val) e h nov bound
          (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_ADD_I64]) (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_ADD_I64]) (fun _ => .sym) rfl
          (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at h
        exact pure_op_ok 19 a.val b.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_ADD_I64_WRAP])
          (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
  | Sub dst lhs rhs overflow =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as a with ha
    bindv h as b with hb
    have ha' : a.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok ha
    have hb' : b.val = arg (args.val.map (·.val)) 1 := by simpa using arg_ok hb
    bindv h as c1 with hc1
    have e1 := all3_ok hc1
    cases c1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      bindv h as c2 with hc2
      have e2 := all3_ok hc2
      cases c2
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        unsup h
      · cases overflow with
        | some e =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte] at h
          unsup h
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
          exact raising_ok 2 a.val b.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_SUB_TERM])
            (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_SUB_TERM]) (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
    · simp only [↓reduceIte] at h
      cases overflow with
      | some e =>
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
        exact fallible_ok 4 a.val b.val (.sym b.val) e h nov bound
          (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_SUB_I64]) (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_SUB_I64]) (fun _ => .sym) rfl
          (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at h
        exact pure_op_ok 20 a.val b.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_SUB_I64_WRAP])
          (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
  | Mul dst lhs rhs overflow =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as a with ha
    bindv h as b with hb
    have ha' : a.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok ha
    have hb' : b.val = arg (args.val.map (·.val)) 1 := by simpa using arg_ok hb
    bindv h as c1 with hc1
    have e1 := all3_ok hc1
    cases c1
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      bindv h as c2 with hc2
      have e2 := all3_ok hc2
      cases c2
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        unsup h
      · cases overflow with
        | some e =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte] at h
          unsup h
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
          exact raising_ok 13 a.val b.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_MUL_TERM])
            (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_MUL_TERM]) (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
    · simp only [↓reduceIte] at h
      cases overflow with
      | some e =>
        simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
        exact fallible_ok 12 a.val b.val (.sym b.val) e h nov bound
          (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_MUL_I64]) (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_MUL_I64]) (fun _ => .sym) rfl
          (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at h
        exact pure_op_ok 21 a.val b.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_MUL_I64_WRAP])
          (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
  | CmpEq dst lhs rhs =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e0 := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · bindv h as t1 with ht1
      have e1 := hasType_of (vt_ok ht1)
      vtcmp h
      split at h
      · bindv h as t2 with ht2
        have e2 := hasType_of (vt_ok ht2)
        vtcmp h
        split at h
        · bindv h as a with ha
          bindv h as b with hb
          have ha' : a.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok ha
          have hb' : b.val = arg (args.val.map (·.val)) 1 := by simpa using arg_ok hb
          exact pure_op_ok 5 a.val b.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_EQ_I64])
            (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
        · unsup h
      · unsup h
    · unsup h
  | CmpLt dst lhs rhs =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e0 := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · bindv h as t1 with ht1
      have e1 := hasType_of (vt_ok ht1)
      vtcmp h
      split at h
      · bindv h as t2 with ht2
        have e2 := hasType_of (vt_ok ht2)
        vtcmp h
        split at h
        · bindv h as a with ha
          bindv h as b with hb
          have ha' : a.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok ha
          have hb' : b.val = arg (args.val.map (·.val)) 1 := by simpa using arg_ok hb
          exact pure_op_ok 6 a.val b.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_LT_I64])
            (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
        · unsup h
      · unsup h
    · unsup h
  | ConsHead dst list =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e0 := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · bindv h as t1 with ht1
      have e1 := hasType_of (vt_ok ht1)
      vtcmp h
      split at h
      · bindv h as a with ha
        have ha' : a.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok ha
        exact pure_op1_ok 8 a.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_CONS_HEAD, none_val])
          (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
      · unsup h
    · unsup h
  | ConsTail dst list =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e0 := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · bindv h as t1 with ht1
      have e1 := hasType_of (vt_ok ht1)
      vtcmp h
      split at h
      · bindv h as a with ha
        have ha' : a.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok ha
        exact pure_op1_ok 9 a.val h nov bound (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_CONS_TAIL, none_val])
          (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
      · unsup h
    · unsup h
  | UnboxI64 dst src fl =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e0 := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · unsup h
    · bindv h as t1 with ht1
      have e1 := hasType_of (vt_ok ht1)
      vtcmp h
      split at h
      · unsup h
      · bindv h as a with ha
        have ha' : a.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok ha
        exact fallible_ok 18 a.val NONE .absent fl h nov bound
          (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_UNBOX_I64, none_val]) (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_UNBOX_I64, none_val])
          (fun _ => .absent) rfl (by simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP])
  | TupleGet dst tuple idx =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e0 := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · bindv h as t1 with ht1
      have e1 := hasType_of (vt_ok ht1)
      vtcmp h
      split at h
      · bindv h as iv with hiv
        bindv h as ⟨i1, ar1⟩ with hi1
        bindv h as x with hx
        have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
        bindv h as ⟨s0, ar2⟩ with hs
        bindv h as r0 with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨nov1, ir2⟩ := intern_full hs nov bound
        have b1 : (absArena ar1).length < NONE := by have := ir2.pre.length_le; omega
        obtain ⟨-, ir1⟩ := intern_full hi1 nov1 b1
        have hiv' : iv = UScalar.hcast .I64 idx := (Result.ok_injective hiv).symm
        subst hiv'
        refine ⟨ir1.pre.trans ir2.pre, Or.inr ?_⟩
        have hrc : baseRecipe f (.TupleGet dst tuple idx) (args.val.map (·.val)) =
            .pure dst (.op 7 (.sym x.val) (.leaf (.int (UScalar.hcast .I64 idx).val))) := by
          simp_all [baseRecipe, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP]
        rw [hrc]
        exact ⟨s0.val, .op .sym (.leaf (by simpa [absNode] using ir1))
          (by simpa [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_TUPLE_GET] using ir2), pure_ok hp⟩
      · unsup h
    · unsup h
  | MakeTuple dst elems stackAlloc =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    cases stackAlloc
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      bindv h as t0 with ht0
      have e0 := hasType_of (vt_ok ht0)
      vtcmp h
      split at h
      · unsup h
      · rename_i c0
        bindv h as b1 with hb1
        cases b1
        case false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          unsup h
        case true =>
          have hall := all_of_ok hb1
          have hall2 : elems.val.all (hasType f · .Term) = true := by simpa [alloc.vec.Vec.deref] using hall
          simp only [↓reduceIte] at h
          bindv h as ⟨l, ar1⟩ with hl
          bindv h as iv with hiv
          bindv h as ⟨n, ar2⟩ with hn
          bindv h as ⟨s0, ar3⟩ with hs
          bindv h as r0 with hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨nov2, ir3⟩ := intern_full hs nov bound
          have b2 : (absArena ar2).length < NONE := by have := ir3.pre.length_le; omega
          obtain ⟨nov1, ir2⟩ := intern_full hn nov2 b2
          have b1 : (absArena ar1).length < NONE := by have := ir2.pre.length_le; omega
          have rl := list_ok hl nov1 b1
          have hiv' : iv = UScalar.hcast .I64 (alloc.vec.Vec.len elems) := (Result.ok_injective hiv).symm
          subst hiv'
          refine ⟨(realized_prefix rl).trans (ir2.pre.trans ir3.pre), Or.inr ?_⟩
          have hrc : baseRecipe f (.MakeTuple dst elems false) (args.val.map (·.val)) =
              .pure dst (.op 14 (.leaf (.int (UScalar.hcast .I64 (alloc.vec.Vec.len elems)).val))
                (listTree (args.val.map (·.val)))) := by
            simp_all [baseRecipe, hall2, OP_ADD_TERM, OP_SUB_TERM, OP_ADD_I64, OP_SUB_I64, OP_EQ_I64, OP_LT_I64, OP_TUPLE_GET, OP_CONS_HEAD, OP_CONS_TAIL, OP_MUL_I64, OP_MUL_TERM, OP_ADD_I64_WRAP, OP_SUB_I64_WRAP, OP_MUL_I64_WRAP]
          rw [hrc]
          exact ⟨s0.val, .opSwap rl (.leaf (by simpa [absNode] using ir2))
            (by simpa [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_MAKE_TUPLE] using ir3), pure_ok hp⟩
    · simp only [↓reduceIte] at h
      unsup h
  | CallDirect dsts fn cargs exc =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    cases exc with
    | some e =>
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
      unsup h
    | none =>
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · unsup h
      · rename_i hle
        bindv h as r0 with h0
        bindv h as r1 with h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨k1, f1, e1, d1⟩ := instr_sym_loop_ok h1
        rw [other_ok h0] at k1 f1 e1 d1
        refine ⟨List.prefix_refl _, Or.inr ?_⟩
        have hle' : ¬ dsts.val.length > 1 := by
          simp at hle; scalar_tac
        have hrc : baseRecipe f (.CallDirect dsts fn cargs none) (args.val.map (·.val)) =
            .effect dsts.val := by
          simp [baseRecipe, hle']
        rw [hrc]
        refine ⟨rfl, ?_⟩
        simp [absInstrSym, absKind, k1, f1, e1, d1, none_val]
  | Prim dsts op pargs fl =>
    exact prim_realizes h nov bound

theorem base_float_unsupported {f : ssa.SsaFunction} {dsts pargs : alloc.vec.Vec ssa.ValId}
    {op : ssa.PrimOp} {fl : Option ssa.BlockId} {A : List Nat}
    (hop : op = .FloatBox ∨ op = .FloatUnbox) :
    baseRecipe f (.Prim dsts op pargs fl) A = .unsupported := by
  rcases hop with rfl | rfl <;>
  · unfold baseRecipe
    dsimp only
    split <;> simp

/-- **Bridge, `instr_sym_ext`**. -/
theorem ext_realizes {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) (extRecipe f ins (args.val.map (·.val))) (absArena ar') (absInstrSym r)) := by
  have viaBase : ∀ {dsts pargs : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp} {fl : Option ssa.BlockId},
      (op = .FloatBox ∨ op = .FloatUnbox) →
      BeamcCore.CertCheck.ssa_sym.ssa.instr_sym ar f (.Prim dsts op pargs fl) args = ok (r, ar') →
      absArena ar <+: absArena ar' ∧ (absInstrSym r).kind = .unsupported := by
    intro dsts pargs op fl hop hb
    obtain ⟨pre, k⟩ := base_realizes hb nov bound
    refine ⟨pre, ?_⟩
    rcases k with k | k
    · exact k
    · rw [base_float_unsupported hop] at k
      exact k.2
  cases ins
  all_goals first
    | (unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext at h; exact base_realizes h nov bound)
    | skip
  case Prim dsts op pargs fl =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext at h
    dsimp only at h
    split at h
    · rename_i hl1
      split at h
      · rename_i hl2
        obtain ⟨dst, hd⟩ := len1 (show dsts.val.length = 1 from (by simp at hl1; scalar_tac))
        obtain ⟨p, hp⟩ := len1 (show pargs.val.length = 1 from (by simp at hl2; scalar_tac))
        cases op
        all_goals first | exact base_realizes h nov bound | skip
        case FloatUnbox =>
          cases fl with
          | none =>
            simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            unsup h
          | some e =>
            simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at h
            bindv h as vi with hvi
            obtain ⟨_, hvi'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
            have hvd : vi = dst := by simp [hd] at hvi'; exact hvi'
            subst hvd
            bindv h as t0 with ht0
            have e0 := hasType_of (vt_ok ht0)
            vtcmp h
            split at h
            · rename_i c0
              bindv h as vj with hvj
              obtain ⟨_, hvj'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvj
              have hvq : vj = p := by simp [hp] at hvj'; exact hvj'
              subst hvq
              bindv h as t1 with ht1
              have e1 := hasType_of (vt_ok ht1)
              vtcmp h
              split at h
              · rename_i c1
                bindv h as x with hx
                have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
                exact fallible_ok 23 x.val NONE .absent e h nov bound
                  (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_FLOAT_UNBOX, none_val])
                  (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_FLOAT_UNBOX, none_val])
                  (fun _ => .absent) rfl (by simp [extRecipe, hd, hp, e0, e1, c0, c1, hx'])
              · unsup h
            · unsup h
        case FloatBox =>
          cases fl with
          | some e =>
            simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
            unsup h
          | none =>
            simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
            bindv h as vi with hvi
            obtain ⟨_, hvi'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvi
            have hvd : vi = dst := by simp [hd] at hvi'; exact hvi'
            subst hvd
            bindv h as t0 with ht0
            have e0 := hasType_of (vt_ok ht0)
            vtcmp h
            split at h
            · rename_i c0
              bindv h as vj with hvj
              obtain ⟨_, hvj'⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvj
              have hvq : vj = p := by simp [hp] at hvj'; exact hvj'
              subst hvq
              bindv h as t1 with ht1
              have e1 := hasType_of (vt_ok ht1)
              vtcmp h
              split at h
              · rename_i c1
                bindv h as x with hx
                have hx' : x.val = arg (args.val.map (·.val)) 0 := by simpa using arg_ok hx
                exact pure_op1_ok 22 x.val h nov bound
                  (by simp [absNode, BeamcCore.CertCheck.ssa_sym.ssa.OP_FLOAT_BOX, none_val])
                  (by simp [extRecipe, hd, hp, e0, e1, c0, c1, hx'])
              · unsup h
            · unsup h
      · cases op
        all_goals first
          | exact base_realizes h nov bound
          | (have v := viaBase (by simp) h; exact ⟨v.1, Or.inl v.2⟩)
    · cases op
      all_goals first
        | exact base_realizes h nov bound
        | (have v := viaBase (by simp) h; exact ⟨v.1, Or.inl v.2⟩)

/-- The effect row of a rule 6 barrier (`CallBif` without an exception edge, `Send`). -/
theorem effect_ok {ar ar' : ssa_sym.sym.Arena} {dst : ssa.ValId} {r : ssa_sym.ssa.InstrSym}
    (he : (do
        let defs ← alloc.vec.Vec.push (alloc.vec.Vec.new (ssa.ValId × U32))
          (dst, BeamcCore.CertCheck.ssa_sym.sym.NONE)
        ok (ssa_sym.ssa.InstrSym.mk .Effect defs BeamcCore.CertCheck.ssa_sym.sym.NONE none, ar)) =
          ok (r, ar')) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) (.effect [dst]) (absArena ar') (absInstrSym r)) := by
  obtain ⟨defs, hd, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he)
  have hv : defs.val = [(dst, BeamcCore.CertCheck.ssa_sym.sym.NONE)] := by
    unfold alloc.vec.Vec.push at hd
    try dsimp only at hd
    split at hd
    · rw [← Result.ok_injective hd]; simp
    · simp at hd
  refine ⟨List.prefix_refl _, Or.inr ⟨rfl, ?_⟩⟩
  simp [absInstrSym, absKind, hv, none_val]

/-- A list goes through `ListN` and back. -/
theorem listN_id {α : Type} (xs : List α) : (Data.ListN.ListN.fromList xs).toList = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]

/-- **The admitted primitives** (`ADMITTED_PRIMS`): `IsFunctionArity` (2), `HasMapFields` (8), `UpdateRecord` (10),
`MapGetElements` (11), `MapPutAssoc` (12), `MapPutExact` (13), `GetException` (18), `ReRaise` (22),
`FloatFromTerm` (24), `FloatUnbox` (25), `FloatBox` (26), `FloatArith` (27) and `NifStart` (49), each a
`BAR_PRIM` barrier. -/
theorem prim_row_ok {code : Std.U32} {o : Option BeamcCore.CertCheck.mach_verify.linear.table.AdmittedPrim}
    (h : BeamcCore.CertCheck.mach_verify.linear.table.prim_row code = ok o) :
    ∀ r, o = some r → r.code = code ∧ r.barrier = 7#u32 ∧
      ((code = 2#u32 ∧ r.result = .Query ∧ r.branch_only = false) ∨
        (code = 8#u32 ∧ r.result = .Query ∧ r.branch_only = false) ∨
        (code = 10#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 11#u32 ∧ r.result = .XRegsTail ∧ r.branch_only = true) ∨
        (code = 12#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 13#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 18#u32 ∧ r.result = .XRegs 3#u32 ∧ r.branch_only = false) ∨
        (code = 22#u32 ∧ r.result = .XRegs 0#u32 ∧ r.branch_only = false) ∨
        (code = 24#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 25#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 26#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 27#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 49#u32 ∧ r.result = .Query ∧ r.branch_only = false)) := by
  unfold BeamcCore.CertCheck.mach_verify.linear.table.prim_row
    BeamcCore.CertCheck.mach_verify.linear.table.prim_row_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True) (fun o => ∀ r, o = some r → r.code = code ∧
    r.barrier = 7#u32 ∧
      ((code = 2#u32 ∧ r.result = .Query ∧ r.branch_only = false) ∨
        (code = 8#u32 ∧ r.result = .Query ∧ r.branch_only = false) ∨
        (code = 10#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 11#u32 ∧ r.result = .XRegsTail ∧ r.branch_only = true) ∨
        (code = 12#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 13#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 18#u32 ∧ r.result = .XRegs 3#u32 ∧ r.branch_only = false) ∨
        (code = 22#u32 ∧ r.result = .XRegs 0#u32 ∧ r.branch_only = false) ∨
        (code = 24#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 25#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 26#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 27#u32 ∧ r.result = .XRegs 1#u32 ∧ r.branch_only = false) ∨
        (code = 49#u32 ∧ r.result = .Query ∧ r.branch_only = false)))
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h
  intro i y _ step
  unfold BeamcCore.CertCheck.mach_verify.linear.table.prim_row_loop.body at step
  simp only [lift, Std.bind_ok] at step
  split at step
  · have e := Result.ok_injective step
    simp only [ControlFlow.done.injEq] at e
    subst e
    intro r hr
    cases hr
  · obtain ⟨e, he, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    split at step
    · rename_i hcode
      have e' := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e'
      subst e'
      intro r hr
      cases hr
      have mem : e ∈ BeamcCore.CertCheck.mach_verify.linear.table.ADMITTED_PRIMS.val := by
        unfold BeamcCore.CertCheck.mach_verify.linear.table.admitted_prim_at Std.Array.index_usize at he
        generalize BeamcCore.CertCheck.mach_verify.linear.table.ADMITTED_PRIMS = a at he ⊢
        have ea : a[i]? = a.val[i.val]? := rfl
        rw [ea] at he
        cases hx : a.val[i.val]? with
        | none => rw [hx] at he; simp at he
        | some x =>
          rw [hx] at he
          cases Result.ok_injective he
          exact List.mem_of_getElem? hx
      unfold BeamcCore.CertCheck.mach_verify.linear.table.ADMITTED_PRIMS
        BeamcCore.CertCheck.mach_verify.linear.table.BAR_PRIM at mem
      first
        | change e ∈ [_, _, _, _, _, _, _, _, _, _, _, _, _] at mem
        | (simp only [Std.Array.make] at mem; change e ∈ [_, _, _, _, _, _, _, _, _, _, _, _, _] at mem)
        | (simp only [Std.Array.make] at mem; erw [listN_id] at mem)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hcode, rfl, .inl ⟨hcode.symm, rfl, rfl⟩⟩
      · exact ⟨hcode, rfl, .inr (.inl ⟨hcode.symm, rfl, rfl⟩)⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩)))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩))))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩)))))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩))))))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩)))))))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩))))))))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩)))))))))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩))))))))))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hcode.symm, rfl, rfl⟩)))))))))))⟩
      · exact ⟨hcode, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hcode.symm, rfl, rfl⟩)))))))))))⟩
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e' := Result.ok_injective step
      cases e'

/-- An admitted primitive's result shape. -/
theorem prim_row_result {code : Std.U32} {r : BeamcCore.CertCheck.mach_verify.linear.table.AdmittedPrim}
    (h : BeamcCore.CertCheck.mach_verify.linear.table.prim_row code = ok (some r)) :
    r.result = .Query ∨ r.result = .XRegsTail ∨ ∃ nr, r.result = .XRegs nr := by
  obtain ⟨-, -, ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ :=
    prim_row_ok h r rfl
  · exact .inl e
  · exact .inl e
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inr (.inl e)
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inr (.inr ⟨_, e⟩)
  · exact .inl e

/-- An admitted primitive's barrier is `BAR_PRIM`. -/
theorem prim_row_bar {code : Std.U32} {r : BeamcCore.CertCheck.mach_verify.linear.table.AdmittedPrim}
    (h : BeamcCore.CertCheck.mach_verify.linear.table.prim_row code = ok (some r)) : r.barrier = 7#u32 :=
  (prim_row_ok h r rfl).2.1

/-- A serialised primitive whose code is none of the 13 admitted ones (2, 8, 10, 11, 12, 13, 18, 22, 24, 25, 26, 27, 49). -/
def NotAdmittedPrim (m : Result (Std.U32 × alloc.vec.Vec Std.U8)) : Prop :=
  ∀ c o, m = ok (c, o) →
    c.val ≠ 2 ∧ c.val ≠ 8 ∧ c.val ≠ 10 ∧ c.val ≠ 11 ∧ c.val ≠ 12 ∧ c.val ≠ 13 ∧ c.val ≠ 18 ∧ c.val ≠ 22 ∧
    c.val ≠ 24 ∧ c.val ≠ 25 ∧ c.val ≠ 26 ∧ c.val ≠ 27 ∧ c.val ≠ 49

theorem notAdm_ok {c : Std.U32} {o : alloc.vec.Vec Std.U8}
    (h2 : c.val ≠ 2) (h8 : c.val ≠ 8) (h10 : c.val ≠ 10) (h11 : c.val ≠ 11) (h12 : c.val ≠ 12) (h13 : c.val ≠ 13)
    (h18 : c.val ≠ 18) (h22 : c.val ≠ 22) (h24 : c.val ≠ 24) (h25 : c.val ≠ 25) (h26 : c.val ≠ 26)
    (h27 : c.val ≠ 27) (h49 : c.val ≠ 49) :
    NotAdmittedPrim (ok (c, o)) := by
  intro c' o' h
  rw [← (Prod.mk.inj (Result.ok_injective h)).1]
  exact ⟨h2, h8, h10, h11, h12, h13, h18, h22, h24, h25, h26, h27, h49⟩

theorem notAdm_bind {α : Type} {g : Result α} {f : α → Result (Std.U32 × alloc.vec.Vec Std.U8)}
    (h : ∀ a, NotAdmittedPrim (f a)) : NotAdmittedPrim (do let a ← g; f a) := by
  intro c o e
  obtain ⟨a, -, e⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp e
  exact h a c o e

/-- `serialize_prim` gives every other primitive another code. -/
theorem serialize_prim_notAdm {op : ssa.PrimOp} (out : alloc.vec.Vec Std.U8)
    (h2 : op ≠ .IsFunctionArity) (h8 : op ≠ .HasMapFields) (h10 : ∀ sz idxs ip, op ≠ .UpdateRecord sz idxs ip)
    (h11 : op ≠ .MapGetElements) (h12 : op ≠ .MapPutAssoc) (h13 : op ≠ .MapPutExact)
    (h18 : op ≠ .GetException) (h22 : op ≠ .ReRaise) (h24 : op ≠ .FloatFromTerm)
    (h25 : op ≠ .FloatUnbox) (h26 : op ≠ .FloatBox) (h27 : ∀ fop, fop ≠ .Sqrt → op ≠ .FloatArith fop)
    (h49 : op ≠ .NifStart) :
    NotAdmittedPrim (BeamcCore.CertCheck.encode.serialize_prim op out) := by
  unfold BeamcCore.CertCheck.encode.serialize_prim
  cases op
  case IsFunctionArity => exact absurd rfl h2
  case HasMapFields => exact absurd rfl h8
  case UpdateRecord sz idxs ip => exact absurd rfl (h10 sz idxs ip)
  case MapGetElements => exact absurd rfl h11
  case MapPutAssoc => exact absurd rfl h12
  case MapPutExact => exact absurd rfl h13
  case GetException => exact absurd rfl h18
  case ReRaise => exact absurd rfl h22
  case FloatFromTerm => exact absurd rfl h24
  case FloatUnbox => exact absurd rfl h25
  case FloatBox => exact absurd rfl h26
  case NifStart => exact absurd rfl h49
  case FloatArith fo =>
    cases fo with
    | Sqrt =>
      clear h2 h8 h10 h11 h12 h13 h18 h22 h24 h25 h26 h27 h49
      simp only [BeamcCore.CertCheck.ssa.prim_opcode, bind_ok]
      repeat' first
        | with_reducible refine notAdm_ok ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        | with_reducible refine notAdm_bind fun _ => ?_
        | dsimp only
        | split
      all_goals simp [global_simps]
    | Add => exact absurd rfl (h27 .Add (by intro h; cases h))
    | Sub => exact absurd rfl (h27 .Sub (by intro h; cases h))
    | Mul => exact absurd rfl (h27 .Mul (by intro h; cases h))
    | Div => exact absurd rfl (h27 .Div (by intro h; cases h))
    | Neg => exact absurd rfl (h27 .Neg (by intro h; cases h))
  all_goals
    clear h2 h8 h10 h11 h12 h13 h18 h22 h24 h25 h26 h27 h49
    simp only [BeamcCore.CertCheck.ssa.prim_opcode, bind_ok]
    repeat' first
      | with_reducible refine notAdm_ok ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      | with_reducible refine notAdm_bind fun _ => ?_
      | dsimp only
      | split
    all_goals simp [global_simps]

/-- `serialize_prim`'s admitted codes (2, 8, 10, 11, 12, 13, 18, 22, 49, 24, 25, 26, 27) name their exact `PrimOp`s. -/
theorem serialize_prim_admitted {op : ssa.PrimOp} {out out' : alloc.vec.Vec Std.U8} {code : Std.U32}
    (h : BeamcCore.CertCheck.encode.serialize_prim op out = ok (code, out')) :
    (code = 2#u32 → op = .IsFunctionArity) ∧
    (code = 8#u32 → op = .HasMapFields) ∧
    (code = 10#u32 → ∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∧
    (code = 11#u32 → op = .MapGetElements) ∧
    (code = 12#u32 → op = .MapPutAssoc) ∧
    (code = 13#u32 → op = .MapPutExact) ∧
    (code = 18#u32 → op = .GetException) ∧
    (code = 22#u32 → op = .ReRaise) ∧
    (code = 49#u32 → op = .NifStart) ∧
    (code = 24#u32 → op = .FloatFromTerm) ∧
    (code = 25#u32 → op = .FloatUnbox) ∧
    (code = 26#u32 → op = .FloatBox) ∧
    (code = 27#u32 → ∃ fop, fop ≠ .Sqrt ∧ op = .FloatArith fop) := by
  by_cases h2 : op = .IsFunctionArity
  · subst h2; unfold BeamcCore.CertCheck.encode.serialize_prim BeamcCore.CertCheck.ssa.prim_opcode at h
    simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_IS_FUNCTION_ARITY] at h
    have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
    exact ⟨fun _ => rfl,
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide),
      fun k => absurd (congrArg UScalar.val k) (by decide)⟩
  · by_cases h8 : op = .HasMapFields
    · subst h8; unfold BeamcCore.CertCheck.encode.serialize_prim BeamcCore.CertCheck.ssa.prim_opcode at h
      simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_HAS_MAP_FIELDS] at h
      have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
      exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
        fun _ => rfl,
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide),
        fun k => absurd (congrArg UScalar.val k) (by decide)⟩
    · by_cases h10 : ∃ sz idxs ip, op = .UpdateRecord sz idxs ip
      · obtain ⟨sz, idxs, ip, rfl⟩ := h10
        unfold BeamcCore.CertCheck.encode.serialize_prim at h
        obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        split at h <;> (
          obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          unfold BeamcCore.CertCheck.ssa.prim_opcode at h
          simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_UPDATE_RECORD] at h
          have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
          exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun _ => ⟨sz, idxs, ip, rfl⟩,
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide)⟩)
      · push Not at h10
        by_cases h11 : op = .MapGetElements
        · subst h11; unfold BeamcCore.CertCheck.encode.serialize_prim BeamcCore.CertCheck.ssa.prim_opcode at h
          simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_MAP_GET_ELEMENTS] at h
          have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
          exact ⟨fun k => absurd (congrArg UScalar.val k) (by simp [BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_ASSOC]),
            fun k => absurd (congrArg UScalar.val k) (by simp [BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_ASSOC]),
            fun k => absurd (congrArg UScalar.val k) (by simp [BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_ASSOC]),
            fun _ => rfl,
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide),
            fun k => absurd (congrArg UScalar.val k) (by decide)⟩
        · by_cases h12 : op = .MapPutAssoc
          · subst h12; unfold BeamcCore.CertCheck.encode.serialize_prim BeamcCore.CertCheck.ssa.prim_opcode at h
            simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_ASSOC] at h
            have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
            exact ⟨fun k => absurd (congrArg UScalar.val k) (by simp [BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT]),
              fun k => absurd (congrArg UScalar.val k) (by simp [BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT]),
              fun k => absurd (congrArg UScalar.val k) (by simp [BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT]),
              fun k => absurd (congrArg UScalar.val k) (by simp [BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT]),
              fun _ => rfl,
              fun k => absurd (congrArg UScalar.val k) (by decide),
              fun k => absurd (congrArg UScalar.val k) (by decide),
              fun k => absurd (congrArg UScalar.val k) (by decide),
              fun k => absurd (congrArg UScalar.val k) (by decide),
              fun k => absurd (congrArg UScalar.val k) (by decide),
              fun k => absurd (congrArg UScalar.val k) (by decide),
              fun k => absurd (congrArg UScalar.val k) (by decide),
              fun k => absurd (congrArg UScalar.val k) (by decide)⟩
          · by_cases h13 : op = .MapPutExact
            · subst h13; unfold BeamcCore.CertCheck.encode.serialize_prim BeamcCore.CertCheck.ssa.prim_opcode at h
              simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_MAP_PUT_EXACT] at h
              have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
              exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun _ => rfl,
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide),
                fun k => absurd (congrArg UScalar.val k) (by decide)⟩
            · by_cases h18 : op = .GetException
              · subst h18; unfold BeamcCore.CertCheck.encode.serialize_prim BeamcCore.CertCheck.ssa.prim_opcode at h
                simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_GET_EXCEPTION] at h
                have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
                exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun _ => rfl,
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide),
                  fun k => absurd (congrArg UScalar.val k) (by decide)⟩
              · by_cases h22 : op = .ReRaise
                · subst h22; unfold BeamcCore.CertCheck.encode.serialize_prim at h
                  simp only [BeamcCore.CertCheck.ssa.prim_opcode, Std.bind_ok, BeamcCore.CertCheck.ssa.PRIM_RE_RAISE] at h
                  have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
                  exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun _ => rfl,
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide),
                    fun k => absurd (congrArg UScalar.val k) (by decide)⟩
                · by_cases h49 : op = .NifStart
                  · subst h49; unfold BeamcCore.CertCheck.encode.serialize_prim at h
                    simp only [BeamcCore.CertCheck.ssa.prim_opcode, Std.bind_ok, BeamcCore.CertCheck.ssa.PRIM_NIF_START] at h
                    have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
                    exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun _ => rfl,
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide),
                      fun k => absurd (congrArg UScalar.val k) (by decide)⟩
                  · by_cases h24 : op = .FloatFromTerm
                    · subst h24; unfold BeamcCore.CertCheck.encode.serialize_prim at h
                      simp only [BeamcCore.CertCheck.ssa.prim_opcode, Std.bind_ok, BeamcCore.CertCheck.ssa.PRIM_FLOAT_FROM_TERM] at h
                      have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
                      exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun _ => rfl,
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide),
                        fun k => absurd (congrArg UScalar.val k) (by decide)⟩
                    · by_cases h25 : op = .FloatUnbox
                      · subst h25; unfold BeamcCore.CertCheck.encode.serialize_prim at h
                        simp only [BeamcCore.CertCheck.ssa.prim_opcode, Std.bind_ok, BeamcCore.CertCheck.ssa.PRIM_FLOAT_UNBOX] at h
                        have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
                        exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun _ => rfl,
                          fun k => absurd (congrArg UScalar.val k) (by decide),
                          fun k => absurd (congrArg UScalar.val k) (by decide)⟩
                      · by_cases h26 : op = .FloatBox
                        · subst h26; unfold BeamcCore.CertCheck.encode.serialize_prim at h
                          simp only [BeamcCore.CertCheck.ssa.prim_opcode, Std.bind_ok, BeamcCore.CertCheck.ssa.PRIM_FLOAT_BOX] at h
                          have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
                          exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun k => absurd (congrArg UScalar.val k) (by decide),
                            fun _ => rfl,
                            fun k => absurd (congrArg UScalar.val k) (by decide)⟩
                        · by_cases h27 : ∃ fop, fop ≠ .Sqrt ∧ op = .FloatArith fop
                          · obtain ⟨fop, hns, rfl⟩ := h27
                            unfold BeamcCore.CertCheck.encode.serialize_prim at h
                            cases fop with
                            | Sqrt => exact absurd rfl hns
                            | _ =>
                              obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                              unfold BeamcCore.CertCheck.ssa.prim_opcode at h
                              simp only [Std.bind_ok, BeamcCore.CertCheck.ssa.PRIM_FLOAT_ARITH] at h
                              have e := (Prod.mk.inj (Result.ok_injective h)).1; subst e
                              exact ⟨fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun k => absurd (congrArg UScalar.val k) (by decide),
                                fun _ => ⟨_, hns, rfl⟩⟩
                          · push Not at h27
                            obtain ⟨n2, n8, n10, n11, n12, n13, n18, n22, n24, n25, n26, n27, n49⟩ :=
                              serialize_prim_notAdm out h2 h8 h10 h11 h12 h13 h18 h22 h24 h25 h26 h27 h49 code out' h
                            exact ⟨fun k => absurd (by rw [k]; rfl) n2,
                              fun k => absurd (by rw [k]; rfl) n8,
                              fun k => absurd (by rw [k]; rfl) n10,
                              fun k => absurd (by rw [k]; rfl) n11,
                              fun k => absurd (by rw [k]; rfl) n12,
                              fun k => absurd (by rw [k]; rfl) n13,
                              fun k => absurd (by rw [k]; rfl) n18,
                              fun k => absurd (by rw [k]; rfl) n22,
                              fun k => absurd (by rw [k]; rfl) n49,
                              fun k => absurd (by rw [k]; rfl) n24,
                              fun k => absurd (by rw [k]; rfl) n25,
                              fun k => absurd (by rw [k]; rfl) n26,
                              fun k => absurd (by rw [k]; rfl) n27⟩

/-- `prim_key`'s code of a primitive with an admitted row names one of the 13. -/
theorem prim_key_admitted {op : ssa.PrimOp} {code : Std.U32} {key : alloc.vec.Vec Std.U64}
    (h : BeamcCore.CertCheck.encode.prim_key op = ok (code, key)) :
    (code = 2#u32 → op = .IsFunctionArity) ∧
    (code = 8#u32 → op = .HasMapFields) ∧
    (code = 10#u32 → ∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∧
    (code = 11#u32 → op = .MapGetElements) ∧
    (code = 12#u32 → op = .MapPutAssoc) ∧
    (code = 13#u32 → op = .MapPutExact) ∧
    (code = 18#u32 → op = .GetException) ∧
    (code = 22#u32 → op = .ReRaise) ∧
    (code = 49#u32 → op = .NifStart) ∧
    (code = 24#u32 → op = .FloatFromTerm) ∧
    (code = 25#u32 → op = .FloatUnbox) ∧
    (code = 26#u32 → op = .FloatBox) ∧
    (code = 27#u32 → ∃ fop, fop ≠ .Sqrt ∧ op = .FloatArith fop) := by
  unfold BeamcCore.CertCheck.encode.prim_key at h
  obtain ⟨⟨c, payload⟩, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := (Prod.mk.inj (Result.ok_injective h)).1
  subst e
  exact serialize_prim_admitted hs

/-- `prim_key`'s codes 10, 18 and 22 are `UpdateRecord`, `GetException` and `ReRaise`. -/
theorem prim_key_exc {op : ssa.PrimOp} {code : Std.U32} {key : alloc.vec.Vec Std.U64}
    (h : BeamcCore.CertCheck.encode.prim_key op = ok (code, key)) :
    (code = 10#u32 → ∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∧
    (code = 18#u32 → op = .GetException) ∧ (code = 22#u32 → op = .ReRaise) := by
  have a := prim_key_admitted h
  exact ⟨a.2.2.1, a.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1⟩

set_option maxHeartbeats 800000 in
private theorem prim_defs_ok_unwrap {dsts : Slice ssa.ValId} {op : ssa.PrimOp} {args : Slice ssa.ValId}
    {has_fail : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok dsts op args has_fail = ok true) :
    ∃ (code : Std.U32) (key : alloc.vec.Vec Std.U64)
      (r : BeamcCore.CertCheck.mach_verify.linear.table.AdmittedPrim),
      BeamcCore.CertCheck.encode.prim_key op = ok (code, key) ∧
      BeamcCore.CertCheck.mach_verify.linear.table.prim_row code = ok (some r) ∧
      (has_fail = true → r.branch_only = true) ∧
      (match r.result with
       | .Query =>
         Slice.len dsts = 1#usize ∧
         (op = .HasMapFields → ∃ b1, core.slice.Slice.is_empty args = ok b1 ∧ b1 = false)
       | .XRegs n =>
         ∃ i1, lift (UScalar.cast .Usize n) = ok i1 ∧ Slice.len dsts = i1 ∧
         ((op = .MapPutAssoc ∨ op = .MapPutExact) → ∃ i3, Slice.len args % 2#usize = ok i3 ∧ i3 = 1#usize)
       | .XRegsTail =>
         2 ≤ (Slice.len args).val ∧
         ∃ i3, Slice.len args - 1#usize = ok i3 ∧ Slice.len dsts = i3) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok at h
  obtain ⟨⟨code, key⟩, hkey, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try dsimp only at h
  obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o with
  | none => exact absurd (show false = true from Result.ok_injective h) (by decide)
  | some r =>
    have hbo_and : (has_fail = true → r.branch_only = true) ∧
        (match r.result with
         | .Query =>
           if Slice.len dsts = 1#usize
           then (match op with
                 | .HasMapFields => do let b1 ← core.slice.Slice.is_empty args; ok (!b1)
                 | _ => ok true)
           else ok false
         | .XRegs n => do
           let i1 ← lift (UScalar.cast .Usize n)
           if Slice.len dsts = i1
           then (match op with
                 | .MapPutAssoc | .MapPutExact => do let i3 ← Slice.len args % 2#usize; ok (i3 = 1#usize)
                 | _ => ok true)
           else ok false
         | .XRegsTail =>
           if Slice.len args >= 2#usize
           then do let i3 ← Slice.len args - 1#usize; ok (Slice.len dsts = i3)
           else ok false) = ok true := by
      cases has_fail with
      | false =>
        refine ⟨(fun hf => by cases hf), ?_⟩
        cases hres : r.result with
        | Query => cases op <;> simpa [hres] using h
        | XRegs n => cases op <;> simpa [hres] using h
        | XRegsTail => simpa [hres] using h
      | true =>
        cases hb : r.branch_only with
        | false =>
          simp only [↓reduceIte, hb, Std.bind_ok, Bool.false_eq_true] at h
          exact absurd (show false = true from Result.ok_injective h) (by decide)
        | true =>
          refine ⟨fun _ => rfl, ?_⟩
          cases hres : r.result with
          | Query => cases op <;> simpa [hb, hres] using h
          | XRegs n => cases op <;> simpa [hb, hres] using h
          | XRegsTail => simpa [hb, hres] using h
    refine ⟨code, key, r, hkey, ho, hbo_and.1, ?_⟩
    have hm := hbo_and.2
    cases hres : r.result with
    | Query =>
      rw [hres] at hm
      by_cases hlen : Slice.len dsts = 1#usize
      · simp only [hlen, ↓reduceIte] at hm
        refine ⟨hlen, fun hop => ?_⟩
        subst hop
        obtain ⟨b1, hb1, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        exact ⟨b1, hb1, by cases b1 <;> simp_all⟩
      · simp only [hlen, ↓reduceIte] at hm
        exact absurd (show false = true from Result.ok_injective hm) (by decide)
    | XRegs n =>
      rw [hres] at hm
      obtain ⟨i1, hi1, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
      by_cases hlen : Slice.len dsts = i1
      · simp only [hlen, ↓reduceIte] at hm
        refine ⟨i1, hi1, hlen, fun hop => ?_⟩
        rcases hop with rfl | rfl <;> (
          obtain ⟨i3, hi3, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
          exact ⟨i3, hi3, of_decide_eq_true (Result.ok_injective hm)⟩)
      · simp only [hlen, ↓reduceIte] at hm
        exact absurd (show false = true from Result.ok_injective hm) (by decide)
    | XRegsTail =>
      rw [hres] at hm
      by_cases hge : Slice.len args >= 2#usize
      · simp only [hge, ↓reduceIte] at hm
        obtain ⟨i3, hi3, hm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hm
        exact ⟨hge, i3, hi3, of_decide_eq_true (Result.ok_injective hm)⟩
      · simp only [hge, ↓reduceIte] at hm
        exact absurd (show false = true from Result.ok_injective hm) (by decide)

/-- **What `prim_defs_ok` accepts**: one of the seven admitted primitives with its row's result count
(and `has_fail = true` only for `MapGetElements`). -/
theorem prim_defs_ok_spec {dsts : Slice ssa.ValId} {op : ssa.PrimOp} {args : Slice ssa.ValId} {has_fail : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok dsts op args has_fail = ok true) :
    (has_fail = true → op = .MapGetElements) ∧
      ((op = .IsFunctionArity ∧ dsts.val.length = 1) ∨
       (op = .HasMapFields ∧ dsts.val.length = 1) ∨
       ((∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∧ dsts.val.length = 1) ∨
       (op = .MapGetElements ∧ 2 ≤ args.val.length ∧ dsts.val.length = args.val.length - 1) ∨
       (op = .MapPutAssoc ∧ dsts.val.length = 1) ∨
       (op = .MapPutExact ∧ dsts.val.length = 1) ∨
       (op = .GetException ∧ dsts.val.length = 3) ∨
       (op = .ReRaise ∧ dsts.val.length = 0) ∨
       (op = .FloatFromTerm ∧ dsts.val.length = 1) ∨
       (op = .FloatUnbox ∧ dsts.val.length = 1) ∨
       (op = .FloatBox ∧ dsts.val.length = 1) ∨
       ((∃ fop, fop ≠ .Sqrt ∧ op = .FloatArith fop) ∧ dsts.val.length = 1) ∨
       (op = .NifStart ∧ dsts.val.length = 1)) := by
  obtain ⟨code, key, r, hkey, ho, hbo, hm⟩ := prim_defs_ok_unwrap h
  obtain ⟨-, -, c⟩ := prim_row_ok ho r rfl
  have ak := prim_key_admitted hkey
  rcases c with ⟨c, hr, hbof⟩ | ⟨c, hr, hbof⟩ | ⟨c, hr, hbof⟩ | ⟨c, hr, _⟩ | ⟨c, hr, hbof⟩ |
      ⟨c, hr, hbof⟩ | ⟨c, hr, hbof⟩ | ⟨c, hr, hbof⟩ | ⟨c, hr, hbof⟩ | ⟨c, hr, hbof⟩ |
      ⟨c, hr, hbof⟩ | ⟨c, hr, hbof⟩ | ⟨c, hr, hbof⟩
  · rw [hr] at hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.length]
        _ = 1 := by rw [hm.1]; rfl
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inl ⟨ak.1 c, ev⟩⟩
  · rw [hr] at hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.length]
        _ = 1 := by rw [hm.1]; rfl
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inl ⟨ak.2.1 c, ev⟩)⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 1 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inl ⟨ak.2.2.1 c, ev⟩))⟩
  · rw [hr] at hm
    obtain ⟨hge, i3, hi3, he⟩ := hm
    have hsub : i3.val = (Slice.len args).val - 1 := by
      have sp := UScalar.sub_spec (x := Slice.len args) (y := 1#usize) (by scalar_tac)
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
      have eq : z = i3 := Result.ok_injective (hz.symm.trans hi3)
      subst eq; exact hzv.1
    have ha : (Slice.len args).val = args.val.length := by simp [Slice.length]
    have hd : (Slice.len dsts).val = dsts.val.length := by simp [Slice.length]
    exact ⟨(fun _ => ak.2.2.2.1 c), .inr (.inr (.inr (.inl ⟨ak.2.2.2.1 c, by omega, by rw [← hd, he, hsub, ha]⟩)))⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 1 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inl ⟨ak.2.2.2.2.1 c, ev⟩))))⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 1 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inr (.inl ⟨ak.2.2.2.2.2.1 c, ev⟩)))))⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 3 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 3 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ak.2.2.2.2.2.2.1 c, ev⟩))))))⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 0 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 0 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ak.2.2.2.2.2.2.2.1 c, ev⟩)))))))⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 1 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ak.2.2.2.2.2.2.2.2.2.1 c, ev⟩))))))))⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 1 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ak.2.2.2.2.2.2.2.2.2.2.1 c, ev⟩)))))))))⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 1 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ak.2.2.2.2.2.2.2.2.2.2.2.1 c, ev⟩))))))))))⟩
  · rw [hr] at hm
    obtain ⟨i1, hi1, he, -⟩ := hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.len_val, Slice.length]
        _ = i1.val := by rw [he]
        _ = 1 := by rw [← Result.ok_injective hi1]; scalar_tac
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ak.2.2.2.2.2.2.2.2.2.2.2.2 c, ev⟩)))))))))))⟩
  · rw [hr] at hm
    have ev : dsts.val.length = 1 := by
      calc dsts.val.length = (Slice.len dsts).val := by simp [Slice.length]
        _ = 1 := by rw [hm.1]; rfl
    exact ⟨(fun hf => by have := hbo hf; rw [hbof] at this; cases this), .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ak.2.2.2.2.2.2.2.2.1 c, ev⟩)))))))))))⟩

/-- **Map-primitive arity enforced by `prim_defs_ok`**: `HasMapFields` takes at least one operand, and
`MapPutAssoc`/`MapPutExact` take an odd number of operands. -/
theorem prim_defs_ok_map_arity {dsts : Slice ssa.ValId} {op : ssa.PrimOp} {args : Slice ssa.ValId} {has_fail : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok dsts op args has_fail = ok true) :
    (op = .HasMapFields → args.val ≠ []) ∧
    ((op = .MapPutAssoc ∨ op = .MapPutExact) → args.val.length % 2 = 1) := by
  obtain ⟨code, key, r, hkey, ho, -, hm⟩ := prim_defs_ok_unwrap h
  obtain ⟨-, -, c⟩ := prim_row_ok ho r rfl
  have ak := prim_key_admitted hkey
  rcases c with ⟨c, hr, _⟩ | ⟨c, hr, _⟩ | ⟨c, hr, _⟩ | ⟨c, hr, _⟩ | ⟨c, hr, _⟩ |
      ⟨c, hr, _⟩ | ⟨c, hr, _⟩ | ⟨c, hr, _⟩ | ⟨c, hr, _⟩ | ⟨c, hr, _⟩ |
      ⟨c, hr, _⟩ | ⟨c, hr, _⟩ | ⟨c, hr, _⟩
  · have hop : op = .IsFunctionArity := ak.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · have hop : op = .HasMapFields := ak.2.1 c; subst hop; rw [hr] at hm
    obtain ⟨b1, hb1, hb1f⟩ := hm.2 rfl
    refine ⟨(fun _ he => ?_), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
    subst hb1f
    unfold core.slice.Slice.is_empty at hb1
    simp only [Result.ok.injEq, decide_eq_false_iff_not] at hb1
    exact absurd (show args.length = 0 by simpa [Slice.length] using congrArg List.length he) hb1
  · obtain ⟨sz, idxs, ip, hop⟩ := ak.2.2.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · have hop : op = .MapGetElements := ak.2.2.2.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · have hop : op = .MapPutAssoc := ak.2.2.2.2.1 c; subst hop; rw [hr] at hm
    obtain ⟨-, -, -, hodd⟩ := hm
    obtain ⟨i3, hi3, heq⟩ := hodd (.inl rfl)
    have hval : i3.val = (Slice.len args).val % 2 := by
      have sp := UScalar.rem_spec (x := Slice.len args) (y := 2#usize) (by decide)
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
      have eq : z = i3 := Result.ok_injective (hz.symm.trans hi3)
      subst eq; exact hzv
    refine ⟨(fun h' => by cases h'), (fun _ => ?_)⟩
    calc args.val.length % 2 = (Slice.len args).val % 2 := by simp [Slice.length]
      _ = i3.val := hval.symm
      _ = 1 := by rw [heq]; rfl
  · have hop : op = .MapPutExact := ak.2.2.2.2.2.1 c; subst hop; rw [hr] at hm
    obtain ⟨-, -, -, hodd⟩ := hm
    obtain ⟨i3, hi3, heq⟩ := hodd (.inr rfl)
    have hval : i3.val = (Slice.len args).val % 2 := by
      have sp := UScalar.rem_spec (x := Slice.len args) (y := 2#usize) (by decide)
      obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
      have eq : z = i3 := Result.ok_injective (hz.symm.trans hi3)
      subst eq; exact hzv
    refine ⟨(fun h' => by cases h'), (fun _ => ?_)⟩
    calc args.val.length % 2 = (Slice.len args).val % 2 := by simp [Slice.length]
      _ = i3.val := hval.symm
      _ = 1 := by rw [heq]; rfl
  · have hop : op = .GetException := ak.2.2.2.2.2.2.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · have hop : op = .ReRaise := ak.2.2.2.2.2.2.2.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · have hop : op = .FloatFromTerm := ak.2.2.2.2.2.2.2.2.2.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · have hop : op = .FloatUnbox := ak.2.2.2.2.2.2.2.2.2.2.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · have hop : op = .FloatBox := ak.2.2.2.2.2.2.2.2.2.2.2.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · obtain ⟨fop, -, hop⟩ := ak.2.2.2.2.2.2.2.2.2.2.2.2 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩
  · have hop : op = .NifStart := ak.2.2.2.2.2.2.2.2.1 c; subst hop
    exact ⟨(fun h' => by cases h'), (fun h' => by rcases h' with h' | h' <;> cases h')⟩

/-- **Loop invariant of `map_prim_args_ok_loop`**: returning `(f1, true)` implies `f1 = f` and every operand is `.Term`. -/
theorem map_prim_args_ok_loop_sound (f f1 : ssa.SsaFunction) (args : Slice ssa.ValId) (ok1 : Bool) (i : Std.Usize)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok_loop f args ok1 i = ok (f1, true))
    (hprev : ok1 = true → ∀ j, j < i.val → ∀ hj : j < args.val.length,
      f.val_types.val[(args.val[j]'hj).val]? = some .Term) :
    f1 = f ∧ ∀ j, ∀ hj : j < args.val.length, f.val_types.val[(args.val[j]'hj).val]? = some .Term := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok_loop at h
  refine BeamcProofs.Ssa.loop_ind
    (fun (s : Bool × Std.Usize) => BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok_loop.body f args s.1 s.2)
    (fun s => args.val.length - s.2.val)
    (fun s => s.1 = true → ∀ j, j < s.2.val → ∀ hj : j < args.val.length,
      f.val_types.val[(args.val[j]'hj).val]? = some .Term)
    (fun r => r.2 = true → r.1 = f ∧ ∀ j, ∀ hj : j < args.val.length,
      f.val_types.val[(args.val[j]'hj).val]? = some .Term)
    ?_ (ok1, i) (f1, true) hprev h rfl
  rintro ⟨ok0, i0⟩ hI
  constructor
  · rintro ⟨f', b'⟩ hbody hy
    dsimp only at hy
    subst hy
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok_loop.body at hbody
    cases ok0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hbody
      cases hbody
    | true =>
      try simp only [↓reduceIte] at hbody
      split at hbody
      · rename_i hlt
        obtain ⟨_, -, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        obtain ⟨_, -, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        obtain ⟨_, -, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        obtain ⟨_, -, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        cases Result.ok_injective hbody
      · rename_i hge
        have hy := Result.ok_injective hbody
        injection hy with hp
        obtain ⟨rfl, -⟩ := Prod.mk.inj hp
        refine ⟨rfl, fun j hjl => ?_⟩
        have hge' : args.val.length ≤ i0.val := by
          have : ¬ (i0.val < (Slice.len args).val) := hge
          have hl : (Slice.len args).val = args.val.length := Slice.len_val args
          omega
        exact hI rfl j (Nat.lt_of_lt_of_le hjl hge') hjl
  · rintro ⟨ok2, i3⟩ hbody
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok_loop.body at hbody
    cases ok0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hbody
      cases hbody
    | true =>
      try simp only [↓reduceIte] at hbody
      split at hbody
      · rename_i hlt
        have hlt' : i0.val < args.val.length := by simpa [Slice.length] using hlt
        obtain ⟨vi, hvi, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        obtain ⟨idx, hidx, hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        obtain ⟨ok2', hok2', hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        obtain ⟨i3', hi3', hbody⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbody
        have hcf := Result.ok_injective hbody
        injection hcf with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        have hidxv : idx.val = vi.val := by
          have := Result.ok_injective hidx; subst this; scalar_tac
        have hi3v : i3'.val = i0.val + 1 := by
          have sp := UScalar.add_spec (x := i0) (y := 1#usize) (by scalar_tac)
          obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
          have eq : z = i3' := Result.ok_injective (hz.symm.trans hi3')
          subst eq; exact hzv
        refine ⟨fun hokt j hjl hjlen => ?_, by dsimp only; omega⟩
        subst hokt
        by_cases hje : j = i0.val
        · subst hje
          have hvi_eq : args.val[i0.val]'hjlen = vi := by
            have sp := Slice.index_usize_spec args i0 hlt
            obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
            have eq : z = vi := Result.ok_injective (hz.symm.trans hvi)
            subst eq; exact hzv.symm
          rw [hvi_eq]
          split at hok2'
          · rename_i hltf
            obtain ⟨vt, hvt, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok2'
            rw [vteq] at heq
            have hvtt : vt = .Term := by
              have hcode : valTypeCode vt = valTypeCode .Term := of_decide_eq_true (Result.ok_injective heq)
              cases vt <;> simp [valTypeCode] at hcode ⊢
            subst hvtt
            have hsp := alloc.vec.Vec.index_usize_spec f.val_types idx hltf
            obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hsp
            have eq : z = .Term := Result.ok_injective (hz.symm.trans hvt)
            rw [← hidxv, List.getElem?_eq_getElem (by simpa using hltf), hzv.symm, eq]
          · exact absurd (Result.ok_injective hok2') (by decide)
        · change j < i3'.val at hjl
          rw [hi3v] at hjl
          exact hI rfl j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjl) hje) hjlen
      · simp only [Result.ok.injEq] at hbody
        cases hbody

/-- **What `map_prim_args_ok` guarantees**: at any of the 4 map primitives, every operand has type `.Term`,
and at `HasMapFields` the single destination has type `.Bool`. -/
theorem map_prim_args_ok_sound {f : ssa.SsaFunction} {dsts : Slice ssa.ValId} {op : ssa.PrimOp} {args : Slice ssa.ValId}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok f dsts op args = ok true)
    (hmap : op = .HasMapFields ∨ op = .MapGetElements ∨ op = .MapPutAssoc ∨ op = .MapPutExact) :
    (∀ j, ∀ hj : j < args.val.length, f.val_types.val[(args.val[j]'hj).val]? = some .Term) ∧
    (op = .HasMapFields → ∀ d ∈ dsts.val, f.val_types.val[d.val]? = some .Bool) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok at h
  rcases hmap with rfl | rfl | rfl | rfl
  · simp only [Std.bind_ok, ↓reduceIte] at h
    cases hloop : BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok_loop f args true 0#usize with
    | ret p =>
      rcases p with ⟨f1, ok1⟩
      rw [hloop] at h
      simp only [Std.bind_ok, Function.uncurry] at h
      cases ok1 with
      | false =>
        simp at h
      | true =>
        obtain ⟨hf1, hargs⟩ := map_prim_args_ok_loop_sound f f1 args true 0#usize hloop (fun _ j hj => by simp at hj)
        subst hf1
        refine ⟨hargs, fun _ d hd => ?_⟩
        by_cases hlen : Slice.len dsts = 1#usize
        · simp only [hlen, ↓reduceIte] at h
          have hlen1 : dsts.val.length = 1 := by
            have := Slice.len_val dsts
            simpa [hlen] using this
          obtain ⟨vi, hvi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨didx, hdidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have hvi_eq : dsts.val[0]'(by omega) = vi := by
            have sp := Slice.index_usize_spec dsts 0#usize (by simp [Slice.length]; omega)
            obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
            have eq : z = vi := Result.ok_injective (hz.symm.trans hvi)
            subst eq; exact hzv.symm
          have hdidxv : didx.val = vi.val := by
            have := Result.ok_injective hdidx; subst this; scalar_tac
          have hd_eq : d = vi := by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
            have hj0 : j = 0 := by omega
            subst hj0; exact hvi_eq
          subst hd_eq
          obtain ⟨didx', hdidx', h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have hdidx'v : didx'.val = d.val := by
            have := Result.ok_injective hdidx'; subst this; scalar_tac
          split at h
          · rename_i hltf
            obtain ⟨vt, hvt, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            rw [vteq] at heq
            have hvtb : vt = .Bool := by
              have hcode : valTypeCode vt = valTypeCode .Bool := of_decide_eq_true (Result.ok_injective heq)
              cases vt <;> simp [valTypeCode] at hcode ⊢
            subst hvtb
            have hsp := alloc.vec.Vec.index_usize_spec f1.val_types didx' hltf
            obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hsp
            have eq : z = .Bool := Result.ok_injective (hz.symm.trans hvt)
            rw [← hdidx'v, List.getElem?_eq_getElem (by simpa using hltf), hzv.symm, eq]
          · exact absurd (Result.ok_injective h) (by decide)
        · simp only [hlen, ↓reduceIte] at h
          exact absurd (Result.ok_injective h) (by decide)
    | vis e k => rw [hloop] at h; simp at h
    | div => rw [hloop] at h; simp at h
  all_goals
    simp only [Std.bind_ok, ↓reduceIte] at h
    cases hloop : BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok_loop f args true 0#usize with
    | ret p =>
      rcases p with ⟨f1, ok1⟩
      rw [hloop] at h
      simp only [Std.bind_ok, Function.uncurry] at h
      cases ok1 with
      | false =>
        simp at h
      | true =>
        exact ⟨(map_prim_args_ok_loop_sound f f1 args true 0#usize hloop (fun _ j hj => by simp at hj)).2,
          fun hc => by cases hc⟩
    | vis e k => rw [hloop] at h; simp at h
    | div => rw [hloop] at h; simp at h

/-- The results of an effect row, none with a symbol. -/
theorem unnamed_defs_ok {dsts : Slice ssa.ValId} {out : alloc.vec.Vec (ssa.ValId × U32)}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs dsts = ok out) :
    out.val = dsts.val.map (·, BeamcCore.CertCheck.ssa_sym.sym.NONE) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs
    BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec (ssa.ValId × U32) × Usize => x.2.val ≤ dsts.val.length ∧
      x.1.val = (dsts.val.take x.2.val).map (·, BeamcCore.CertCheck.ssa_sym.sym.NONE))
    (fun o => o.val = dsts.val.map (·, BeamcCore.CertCheck.ssa_sym.sym.NONE)) ?_ ?_ _ _
    ⟨by simp, by simp⟩ h
  · rintro ⟨o, i⟩ ⟨o', i'⟩ ⟨le, e⟩ step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs_loop.body at step
    dsimp only at step le e ⊢
    split at step
    · obtain ⟨v, hv, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨o1, ho, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e' := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      obtain ⟨hlt, ev⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hv
      have i1 := BeamcProofs.Ssa.add1_ok _ _ hi
      rw [i1]
      refine ⟨hlt, ?_⟩
      rw [BeamcProofs.Ssa.push_ok _ _ _ ho, e, List.take_succ, List.getElem?_eq_getElem hlt, ← ev]
      simp
    · cases Result.ok_injective step
  · rintro ⟨o, i⟩ y ⟨le, e⟩ step
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs_loop.body at step
    dsimp only at step le e ⊢
    split at step
    · obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i hge
      have e' := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e'
      subst e'
      have hge : ¬ i.val < (Slice.len dsts).val := hge
      simp only [Slice.len_val, Slice.length] at hge
      rw [e, List.take_of_length_le (by omega)]

/-- U1: the effect row of a `CallBif` with an exception edge `e`. -/
theorem effect_exit_ok {ar ar' : ssa_sym.sym.Arena} {dst : ssa.ValId} {e : ssa.BlockId}
    {r : ssa_sym.ssa.InstrSym}
    (he : (do
        let defs ← alloc.vec.Vec.push (alloc.vec.Vec.new (ssa.ValId × U32))
          (dst, BeamcCore.CertCheck.ssa_sym.sym.NONE)
        ok (ssa_sym.ssa.InstrSym.mk .Effect defs BeamcCore.CertCheck.ssa_sym.sym.NONE (some e), ar)) =
          ok (r, ar')) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) (.effectExit dst e) (absArena ar') (absInstrSym r)) := by
  obtain ⟨defs, hd, he⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he)
  have hv : defs.val = [(dst, BeamcCore.CertCheck.ssa_sym.sym.NONE)] := by
    unfold alloc.vec.Vec.push at hd
    try dsimp only at hd
    split at hd
    · rw [← Result.ok_injective hd]; simp
    · simp at hd
  refine ⟨List.prefix_refl _, Or.inr ⟨rfl, ?_⟩⟩
  simp [absInstrSym, absKind, hv, none_val]

set_option maxHeartbeats 1000000 in
theorem wrap_ext {ar : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {args : Slice U32} (ins : ssa.SsaInstr)
    (h1 : ∀ d m fn xs o, ins ≠ .CallBif d m fn xs o) (h2 : ∀ d a b c, ins ≠ .Send d a b c)
    (h3 : ∀ d i fr, ins ≠ .MakeFun d i fr) (h4 : ∀ d o a fl, ins ≠ .Prim d o a fl)
    (h5 : ∀ d m fn xs, ins ≠ .CallApply d m fn xs none)
    (h6 : ∀ d fn xs, ins ≠ .CallFun d fn xs none)
    (h7 : ∀ d fn xs e, ins ≠ .CallDirect d fn xs (some e)) :
    BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f ins args =
      BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f ins args := by
  cases ins
  case CallBif d m fn xs o => exact absurd rfl (h1 d m fn xs o)
  case Send d a b c => exact absurd rfl (h2 d a b c)
  case MakeFun d i fr => exact absurd rfl (h3 d i fr)
  case CallDirect d fn xs o =>
    cases o with
    | none =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym
      simp only [Std.bind_ok]
      rfl
    | some e => exact absurd rfl (h7 d fn xs e)
  case CallApply d m fn xs o =>
    cases o with
    | none => exact absurd rfl (h5 d m fn xs)
    | some e =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym
      simp only [Std.bind_ok]
      rfl
  case CallFun d fn xs o =>
    cases o with
    | none => exact absurd rfl (h6 d fn xs)
    | some e =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym
      simp only [Std.bind_ok]
      rfl
  case Prim d o a fl => exact absurd rfl (h4 d o a fl)
  all_goals
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym
    simp only [Std.bind_ok]
    rfl

/-- Strengthened `wrap_ext_prim` keeping the negation when falling through to `instr_sym_ext`. -/
private theorem wrap_ext_prim' {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {args : Slice U32}
    {d a : alloc.vec.Vec ssa.ValId} {o : ssa.PrimOp} {fl : Option ssa.BlockId} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f (.Prim d o a fl) args =
      ok (r, ar')) :
    (BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok d.deref o a.deref (core.option.Option.is_some fl) = ok true ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok f d.deref o a.deref = ok true ∧ ar' = ar ∧
      ∃ v, BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs d.deref = ok v ∧
        r = ssa_sym.ssa.InstrSym.mk .Effect v BeamcCore.CertCheck.ssa_sym.sym.NONE fl) ∨
    ((BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok d.deref o a.deref (core.option.Option.is_some fl) = ok false ∨
      BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok f d.deref o a.deref = ok false) ∧
      BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f (.Prim d o a fl) args = ok (r, ar')) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
  simp only [Std.bind_ok] at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inr ⟨.inl hb, h⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .inr ⟨.inr hb1, h⟩
    | true =>
      try simp only [↓reduceIte] at h
      obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl ⟨hb, hb1, rfl, v, hv, rfl⟩

/-- `path_check::instr_sym` at a `Prim`: an admitted primitive (with no failure edge) is an effect that names none of its
results; any other is `instr_sym_ext`'s row. -/
theorem wrap_ext_prim {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {args : Slice U32}
    {d a : alloc.vec.Vec ssa.ValId} {o : ssa.PrimOp} {fl : Option ssa.BlockId} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f (.Prim d o a fl) args =
      ok (r, ar')) :
    (BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok d.deref o a.deref (core.option.Option.is_some fl) = ok true ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok f d.deref o a.deref = ok true ∧ ar' = ar ∧
      ∃ v, BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs d.deref = ok v ∧
        r = ssa_sym.ssa.InstrSym.mk .Effect v BeamcCore.CertCheck.ssa_sym.sym.NONE fl) ∨
    BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f (.Prim d o a fl) args = ok (r, ar') := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
  simp only [Std.bind_ok] at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact .inr h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact .inr h
    | true =>
      try simp only [↓reduceIte] at h
      obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .inl ⟨hb, hb1, rfl, v, hv, rfl⟩

/-- `path_check::instr_sym` at a `MapGetElements` with a miss edge `e`. -/
theorem wrap_ext_map_get_some {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {args : Slice U32}
    {d a : alloc.vec.Vec ssa.ValId} {e : ssa.BlockId} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f (.Prim d .MapGetElements a (some e)) args =
      ok (r, ar')) :
    (BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok d.deref .MapGetElements a.deref true = ok true ∧
      BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok f d.deref .MapGetElements a.deref = ok true ∧ ar' = ar ∧
      ∃ v, BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs d.deref = ok v ∧
        r = ssa_sym.ssa.InstrSym.mk .Effect v BeamcCore.CertCheck.ssa_sym.sym.NONE (some e)) ∨
    BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f (.Prim d .MapGetElements a (some e)) args = ok (r, ar') := by
  rcases wrap_ext_prim h with ⟨hd, ha, rfl, v, hv, rfl⟩ | h
  · exact .inl ⟨by simpa [core.option.Option.is_some] using hd, ha, rfl, v, hv, rfl⟩
  · exact .inr h

/-- `instr_sym_ext`'s recipe at any non-FloatBox/FloatUnbox admitted primitive is unsupported. -/
theorem extRecipe_exc {f : ssa.SsaFunction} {d a : alloc.vec.Vec ssa.ValId} {op : ssa.PrimOp}
    {x : Option ssa.BlockId} {args : List Nat}
    (h : op = .IsFunctionArity ∨ op = .HasMapFields ∨ (∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∨
      op = .MapGetElements ∨ op = .MapPutAssoc ∨ op = .MapPutExact ∨ op = .GetException ∨ op = .ReRaise ∨
      op = .FloatFromTerm ∨ (∃ fop, op = .FloatArith fop) ∨ op = .NifStart) :
    extRecipe f (.Prim d op a x) args = .unsupported := by
  rcases h with rfl | rfl | ⟨sz, idxs, ip, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | ⟨fop, rfl⟩ | rfl <;>
    simp only [extRecipe, baseRecipe] <;> (repeat' split) <;>
    first | rfl | simp_all

/-- `instr_sym_ext`'s row of a `Prim` realizes `recipe`: at the non-FloatBox/FloatUnbox admitted
primitives it is unsupported; for `FloatUnbox` with `some e` `recipe` delegates to `extRecipe`;
for `FloatBox`/`FloatUnbox` with `none` and `d.len = 1`, `prim_defs_ok` already handled it. -/
theorem prim_ext_realizes {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {args : Slice U32}
    {d a : alloc.vec.Vec ssa.ValId} {o : ssa.PrimOp} {x : Option ssa.BlockId} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f (.Prim d o a x) args = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE)
    (hnot_box : ¬(o = .FloatBox ∧ x = none ∧ d.val.length = 1))
    (hnot_unbox : ¬(o = .FloatUnbox ∧ x = none ∧ d.val.length = 1)) :
    absArena ar <+: absArena ar' ∧ ((absInstrSym r).kind = .unsupported ∨
      RecipeR (absArena ar) (recipe f (.Prim d o a x) (args.val.map (·.val))) (absArena ar') (absInstrSym r)) := by
  have e := ext_realizes h nov bound
  by_cases hop : o = .IsFunctionArity ∨ o = .HasMapFields ∨ (∃ sz idxs ip, o = .UpdateRecord sz idxs ip) ∨
      o = .MapGetElements ∨ o = .MapPutAssoc ∨ o = .MapPutExact ∨ o = .GetException ∨ o = .ReRaise ∨
      o = .FloatFromTerm ∨ (∃ fop, o = .FloatArith fop) ∨ o = .NifStart
  · refine ⟨e.1, .inl ?_⟩
    rcases e.2 with k | rr
    · exact k
    · rw [extRecipe_exc hop] at rr
      exact rr.2
  · by_cases hb : o = .FloatBox
    · subst hb
      cases x with
      | some _ =>
        refine ⟨e.1, .inl ?_⟩
        rcases e.2 with k | rr
        · exact k
        · simp [extRecipe] at rr; exact rr.2
      | none =>
        have hl : d.val.length ≠ 1 := fun h1 => hnot_box ⟨rfl, rfl, h1⟩
        refine ⟨e.1, .inl ?_⟩
        rcases e.2 with k | rr
        · exact k
        · cases hd : d.val with
          | nil => simp [extRecipe, hd] at rr; exact rr.2
          | cons hd0 hdt =>
            cases hdt with
            | nil => simp [hd] at hl
            | cons _ _ => simp [extRecipe, hd] at rr; exact rr.2
    · by_cases hu : o = .FloatUnbox
      · subst hu
        cases x with
        | some _ => simpa [recipe] using e
        | none =>
          have hl : d.val.length ≠ 1 := fun h1 => hnot_unbox ⟨rfl, rfl, h1⟩
          simpa [recipe, hl] using e
      · have er : recipe f (.Prim d o a x) (args.val.map (·.val)) =
            extRecipe f (.Prim d o a x) (args.val.map (·.val)) := by
          cases o <;> first
            | rfl
            | exact absurd (.inl rfl) hop
            | exact absurd (.inr (.inl rfl)) hop
            | exact absurd (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) hop
            | exact absurd (.inr (.inr (.inr (.inl rfl)))) hop
            | exact absurd (.inr (.inr (.inr (.inr (.inl rfl))))) hop
            | exact absurd (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) hop
            | exact absurd (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) hop
            | exact absurd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) hop
            | exact absurd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) hop
            | exact absurd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))))) hop
            | exact absurd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))) hop
            | exact absurd rfl hb
            | exact absurd rfl hu
        rw [er]
        exact e

/-- **Bridge** (rule 8, instructions): the extracted `path_check::instr_sym` realizes `recipe`. -/
theorem instr_sym_realizes {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {r : ssa_sym.ssa.InstrSym}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f ins args = ok (r, ar'))
    (nov : ar'.overflow = false) (bound : (absArena ar').length < NONE) :
    InstrSymR (absArena ar) f ins (args.val.map (·.val)) (absArena ar') (absInstrSym r) := by
  unfold InstrSymR
  cases ins
  case CallBif dst m fn xs o =>
    cases o with
    | none =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
      simp only [Std.bind_ok] at h
      exact effect_ok h
    | some e =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
      simp only [Std.bind_ok] at h
      exact effect_exit_ok h
  case CallDirect dsts fn xs o =>
    cases o with
    | none =>
      exact ext_realizes ((wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).symm.trans h) nov bound
    | some e =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
      simp only [Std.bind_ok] at h
      change (if alloc.vec.Vec.len dsts = 1#usize
        then (do
          let v ← BeamcCore.CertCheck.certcheck_mach.path_check.unnamed_defs (alloc.vec.Vec.deref dsts)
          ok ({ kind := BeamcCore.Opt.ssa_sym.ssa.Kind.Effect, defs := v,
                fails := BeamcCore.CertCheck.ssa_sym.sym.NONE, exit := some e }, ar))
        else BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f (.CallDirect dsts fn xs (some e)) args) = ok (r, ar') at h
      split at h
      · rename_i hl
        obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have ev := unnamed_defs_ok hv
        rw [BeamcProofs.Ssa.deref_val] at ev
        have hlen1 : dsts.val.length = 1 := by
          have := congrArg (·.val) hl
          simpa [alloc.vec.Vec.len] using this
        obtain ⟨dst, hdst⟩ := List.length_eq_one_iff.mp hlen1
        refine ⟨List.prefix_refl _, .inr ?_⟩
        simp only [recipe, hdst]
        refine ⟨rfl, ?_⟩
        simp [absInstrSym, absKind, ev, hdst, none_val]
      · have e' := ext_realizes h nov bound
        refine ⟨e'.1, .inl ?_⟩
        rcases e'.2 with hu | hr
        · exact hu
        · have hrec : extRecipe f (.CallDirect dsts fn xs (some e)) (args.val.map (·.val)) = .unsupported := by
            simp [extRecipe, baseRecipe]
          rw [hrec] at hr
          exact hr.2
  case CallApply dst m fn xs o =>
    cases o with
    | none =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
      simp only [Std.bind_ok] at h
      exact effect_ok h
    | some e => exact ext_realizes ((wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).symm.trans h) nov bound
  case CallFun dst fn xs o =>
    cases o with
    | none =>
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
      simp only [Std.bind_ok] at h
      exact effect_ok h
    | some e => exact ext_realizes ((wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).symm.trans h) nov bound
  case Send dst a b c =>
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
    simp only [Std.bind_ok] at h
    exact effect_ok h
  case MakeFun dst i fr =>
    unfold BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym at h
    simp only [Std.bind_ok] at h
    exact effect_ok h
  case Prim dsts op pa fl =>
    cases fl with
    | none =>
      rcases wrap_ext_prim' h with ⟨hd, -, rfl, v, hv, rfl⟩ | ⟨hneg, h⟩
      · refine ⟨List.prefix_refl _, .inr ?_⟩
        have ev := unnamed_defs_ok hv
        rw [BeamcProofs.Ssa.deref_val] at ev
        have done_ : RecipeR (absArena ar') (.effect dsts.val) (absArena ar')
            (absInstrSym (ssa_sym.ssa.InstrSym.mk .Effect v BeamcCore.CertCheck.ssa_sym.sym.NONE none)) := by
          refine ⟨rfl, ?_⟩
          simp [absInstrSym, absKind, ev, none_val]
        rcases (prim_defs_ok_spec hd).2 with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨⟨sz, idxs, ip, rfl⟩, hl⟩ | ⟨rfl, hge, hl⟩ |
            ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ |
            ⟨⟨fop, -, rfl⟩, hl⟩ | ⟨rfl, hl⟩
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl hge
          simpa [recipe, hl, hge] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
        · rw [BeamcProofs.Ssa.deref_val] at hl
          simpa [recipe, hl] using done_
      · have step_i (i j : Std.Usize) (hij : i.val + 1 = j.val) : (i + 1#usize) = ok j := by
          have sp := UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)
          obtain ⟨z, hz, hzv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp sp
          have eq : z = j := UScalar.eq_of_val_eq (by rw [hzv]; exact hij)
          rwa [eq] at hz
        have h0 := step_i 0#usize 1#usize rfl
        have h1 := step_i 1#usize 2#usize rfl
        have h2 := step_i 2#usize 3#usize rfl
        have h3 := step_i 3#usize 4#usize rfl
        have h4 := step_i 4#usize 5#usize rfl
        have h5 := step_i 5#usize 6#usize rfl
        have h6 := step_i 6#usize 7#usize rfl
        have h7 := step_i 7#usize 8#usize rfl
        have h8 := step_i 8#usize 9#usize rfl
        have h9 := step_i 9#usize 10#usize rfl
        have prim_row_25 :
            BeamcCore.CertCheck.mach_verify.linear.table.prim_row 25#u32 =
              ok (some { code := 25#u32, result := .XRegs 1#u32, collects := false,
                         barrier := BeamcCore.CertCheck.mach_verify.linear.table.BAR_PRIM,
                         branch_only := false }) := by
          unfold BeamcCore.CertCheck.mach_verify.linear.table.prim_row
            BeamcCore.CertCheck.mach_verify.linear.table.prim_row_loop
          repeat (rw [loop.eq_1]; simp [BeamcCore.CertCheck.mach_verify.linear.table.prim_row_loop.body,
            BeamcCore.CertCheck.mach_verify.linear.table.admitted_prim_at,
            BeamcCore.CertCheck.mach_verify.linear.table.ADMITTED_PRIMS,
            BeamcCore.CertCheck.mach_verify.linear.table.BAR_PRIM,
            Array.index_usize, Array.make, listN_id,
            lift, bind_ok, global_simps, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9])
        have prim_row_26 :
            BeamcCore.CertCheck.mach_verify.linear.table.prim_row 26#u32 =
              ok (some { code := 26#u32, result := .XRegs 1#u32, collects := true,
                         barrier := BeamcCore.CertCheck.mach_verify.linear.table.BAR_PRIM,
                         branch_only := false }) := by
          unfold BeamcCore.CertCheck.mach_verify.linear.table.prim_row
            BeamcCore.CertCheck.mach_verify.linear.table.prim_row_loop
          repeat (rw [loop.eq_1]; simp [BeamcCore.CertCheck.mach_verify.linear.table.prim_row_loop.body,
            BeamcCore.CertCheck.mach_verify.linear.table.admitted_prim_at,
            BeamcCore.CertCheck.mach_verify.linear.table.ADMITTED_PRIMS,
            BeamcCore.CertCheck.mach_verify.linear.table.BAR_PRIM,
            Array.index_usize, Array.make, listN_id,
            lift, bind_ok, global_simps, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9])
        have float_neg (ho : op = .FloatBox ∨ op = .FloatUnbox) (hl : dsts.val.length = 1) : False := by
          have hl1 : dsts.deref.len = 1#usize :=
            UScalar.eq_of_val_eq (by simpa [Slice.len_val, BeamcProofs.Ssa.deref_val] using hl)
          rcases hneg with hf | hf
          · unfold BeamcCore.CertCheck.certcheck_mach.path_check.prim_defs_ok at hf
            obtain ⟨⟨code, key⟩, hk, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
            dsimp only at hf
            obtain ⟨o, ho_row, hf⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hf
            rcases ho with rfl | rfl
            · unfold BeamcCore.CertCheck.encode.prim_key BeamcCore.CertCheck.encode.serialize_prim
                BeamcCore.CertCheck.ssa.prim_opcode at hk
              simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_FLOAT_BOX] at hk
              have hc : code = 26#u32 := by
                obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
                obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
                obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
                exact (Prod.mk.inj (Result.ok_injective hk)).1.symm
              subst hc; rw [prim_row_26] at ho_row; cases Result.ok_injective ho_row
              have hcast : (1#usize : Std.Usize) = UScalar.cast UScalarTy.Usize 1#u32 :=
                UScalar.eq_of_val_eq (by scalar_tac)
              simp [core.option.Option.is_some, Option.isSome_none, bind_ok, lift, hl1, ← hcast] at hf
            · unfold BeamcCore.CertCheck.encode.prim_key BeamcCore.CertCheck.encode.serialize_prim
                BeamcCore.CertCheck.ssa.prim_opcode at hk
              simp only [bind_ok, BeamcCore.CertCheck.ssa.PRIM_FLOAT_UNBOX] at hk
              have hc : code = 25#u32 := by
                obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
                obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
                obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
                exact (Prod.mk.inj (Result.ok_injective hk)).1.symm
              subst hc; rw [prim_row_25] at ho_row; cases Result.ok_injective ho_row
              have hcast : (1#usize : Std.Usize) = UScalar.cast UScalarTy.Usize 1#u32 :=
                UScalar.eq_of_val_eq (by scalar_tac)
              simp [core.option.Option.is_some, Option.isSome_none, bind_ok, lift, hl1, ← hcast] at hf
          · rcases ho with rfl | rfl <;>
              simp [BeamcCore.CertCheck.certcheck_mach.path_check.map_prim_args_ok] at hf
        exact prim_ext_realizes h nov bound
          (fun hx => float_neg (.inl hx.1) hx.2.2)
          (fun hx => float_neg (.inr hx.1) hx.2.2)
    | some e =>
      rcases wrap_ext_prim h with ⟨hd, -, rfl, v, hv, rfl⟩ | h
      · have hop : op = .MapGetElements := (prim_defs_ok_spec hd).1 rfl
        subst hop
        refine ⟨List.prefix_refl _, .inr ?_⟩
        have ev := unnamed_defs_ok hv
        rw [BeamcProofs.Ssa.deref_val] at ev
        have done_ : RecipeR (absArena ar') (.effectExits dsts.val e) (absArena ar')
            (absInstrSym (ssa_sym.ssa.InstrSym.mk .Effect v BeamcCore.CertCheck.ssa_sym.sym.NONE (some e))) := by
          refine ⟨rfl, ?_⟩
          simp [absInstrSym, absKind, ev, none_val]
        rcases (prim_defs_ok_spec hd).2 with h' | h' | h' | ⟨-, hge, hl⟩ | h' | h' | h' | h' | h' | h' | h' | h' | h'
        · cases h'.1
        · cases h'.1
        · obtain ⟨_, _, _, hc⟩ := h'.1; cases hc
        · simp only [BeamcProofs.Ssa.deref_val] at hl hge
          simpa [recipe, hl, hge] using done_
        · cases h'.1
        · cases h'.1
        · cases h'.1
        · cases h'.1
        · cases h'.1
        · cases h'.1
        · cases h'.1
        · obtain ⟨_, _, hc⟩ := h'.1; cases hc
        · cases h'.1
      · exact prim_ext_realizes h nov bound (fun h => by cases h.2.1) (fun h => by cases h.2.1)
  all_goals exact ext_realizes ((wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).symm.trans h) nov bound

/-! ### Constant rows (`const_node`) -/

/-- The rows `const_node` reads (`defines_const`). -/
def IsConstInstr : ssa.SsaInstr → Prop
  | .ConstSmall .. | .ConstAtom .. | .ConstNil _ | .ConstFloatBits .. | .ConstLiteral .. => True
  | _ => False

theorem leaf_shape {ar ar' : ssa_sym.sym.Arena} {dst : ssa.ValId} {nd : ssa_sym.sym.Node}
    {r : ssa_sym.ssa.InstrSym}
    (h : (do let (n, ar1) ← BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd
             let r ← BeamcCore.CertCheck.ssa_sym.ssa.pure dst n
             ok (r, ar1)) = ok (r, ar')) :
    ∃ n, BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd = ok (n, ar') ∧ r.defs.val = [(dst, n)] := by
  obtain ⟨⟨n, ar1⟩, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨r0, hp, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨n, hi, (pure_fields hp).1⟩

theorem unsup_shape {ar ar' : ssa_sym.sym.Arena} {r : ssa_sym.ssa.InstrSym}
    (h : (do let r ← BeamcCore.CertCheck.ssa_sym.ssa.other .Unsupported; ok (r, ar)) = ok (r, ar')) :
    ar' = ar ∧ r.defs.val = [] := by
  obtain ⟨r0, h0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  ok_inj h
  obtain ⟨rfl, rfl⟩ := h
  rw [other_ok h0]
  exact ⟨rfl, rfl⟩

/-- A constant row's `instr_sym`: no definition, or one leaf interned. -/
theorem const_sym {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {r : ssa_sym.ssa.InstrSym} (hc : IsConstInstr ins)
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym ar f ins args = ok (r, ar')) :
    (ar' = ar ∧ r.defs.val = []) ∨ ∃ (dst : ssa.ValId) (nd : ssa_sym.sym.Node) (n : U32),
      BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd = ok (n, ar') ∧ r.defs.val = [(dst, n)] ∧
      baseRecipe f ins [] = .pure dst (.leaf (absNode nd)) := by
  cases ins
  all_goals first | (simp [IsConstInstr] at hc; done) | skip
  case ConstNil dst =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · exact Or.inl (unsup_shape h)
    · obtain ⟨n, hi, hd⟩ := leaf_shape h
      exact Or.inr ⟨dst, _, n, hi, hd, by simp_all [baseRecipe, absNode]⟩
  case ConstLiteral dst lit =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · exact Or.inl (unsup_shape h)
    · obtain ⟨n, hi, hd⟩ := leaf_shape h
      exact Or.inr ⟨dst, _, n, hi, hd, by simp_all [baseRecipe, absNode]⟩
  case ConstAtom dst atom =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · obtain ⟨n, hi, hd⟩ := leaf_shape h
      exact Or.inr ⟨dst, _, n, hi, hd, by simp_all [baseRecipe, absNode]⟩
    · exact Or.inl (unsup_shape h)
  case ConstFloatBits dst bits =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · obtain ⟨n, hi, hd⟩ := leaf_shape h
      exact Or.inr ⟨dst, _, n, hi, hd, by simp_all [baseRecipe, absNode]⟩
    · vtcmp h
      split at h
      · obtain ⟨n, hi, hd⟩ := leaf_shape h
        exact Or.inr ⟨dst, _, n, hi, hd, by simp_all [baseRecipe, absNode]⟩
      · exact Or.inl (unsup_shape h)
  case ConstSmall dst val =>
    unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
    dsimp only at h
    bindv h as t0 with ht0
    have e := hasType_of (vt_ok ht0)
    vtcmp h
    split at h
    · obtain ⟨n, hi, hd⟩ := leaf_shape h
      exact Or.inr ⟨dst, _, n, hi, hd, by simp_all [baseRecipe, absNode]⟩
    · vtcmp h
      split at h
      · obtain ⟨n, hi, hd⟩ := leaf_shape h
        exact Or.inr ⟨dst, _, n, hi, hd, by simp_all [baseRecipe, absNode]⟩
      · vtcmp h
        split at h
        · split at h
          · rename_i c3
            obtain ⟨n, hi, hd⟩ := leaf_shape h
            exact Or.inr ⟨dst, _, n, hi, hd, by subst c3; simp_all [baseRecipe, absNode]⟩
          · split at h
            · rename_i c4
              obtain ⟨n, hi, hd⟩ := leaf_shape h
              exact Or.inr ⟨dst, _, n, hi, hd, by subst c4; simp_all [baseRecipe, absNode]⟩
            · exact Or.inl (unsup_shape h)
        · exact Or.inl (unsup_shape h)

theorem const_sym_ext {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {r : ssa_sym.ssa.InstrSym} (hc : IsConstInstr ins)
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f ins args = ok (r, ar')) :
    (ar' = ar ∧ r.defs.val = []) ∨ ∃ (dst : ssa.ValId) (nd : ssa_sym.sym.Node) (n : U32),
      BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd = ok (n, ar') ∧ r.defs.val = [(dst, n)] ∧
      baseRecipe f ins [] = .pure dst (.leaf (absNode nd)) := by
  cases ins
  all_goals first | (simp [IsConstInstr] at hc; done) | skip
  all_goals (unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext at h; exact const_sym hc h)

/-- `const_sym` through the `path_check` wrapper. -/
theorem const_sym_pc {ar ar' : ssa_sym.sym.Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {args : Slice U32} {r : ssa_sym.ssa.InstrSym} (hc : IsConstInstr ins)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.instr_sym ar f ins args = ok (r, ar')) :
    (ar' = ar ∧ r.defs.val = []) ∨ ∃ (dst : ssa.ValId) (nd : ssa_sym.sym.Node) (n : U32),
      BeamcCore.CertCheck.ssa_sym.sym.Arena.intern ar nd = ok (n, ar') ∧ r.defs.val = [(dst, n)] ∧
      baseRecipe f ins [] = .pure dst (.leaf (absNode nd)) := by
  cases ins
  all_goals first | (simp [IsConstInstr] at hc; done) | skip
  all_goals exact const_sym_ext hc ((wrap_ext _ (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)).symm.trans h)

/-! ### Terminators -/

def absTermSym : BeamcCore.CertCheck.ssa_sym.ssa.TermSym → TermSym
  | .Goto c es => .goto c.val (es.val.map fun e => (e.1, e.2.val.map (·.val)))
  | .Return vs => .ret (vs.val.map (·.val))
  | .TailCall callee vs => .tailCall callee.val (vs.val.map (·.val))
  | .Unreachable => .unreachable
  | .Unsupported => .unsupported

theorem take_ok {ops : Slice U32} {fr n : Usize} {v : alloc.vec.Vec U32}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.take ops fr n = ok v) :
    v.val.map (·.val) = take (ops.val.map (·.val)) fr.val n.val := by
  unfold BeamcCore.CertCheck.ssa_sym.ssa.take BeamcCore.CertCheck.ssa_sym.ssa.take_loop at h
  dsimp only at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : alloc.vec.Vec U32 × Usize) => st.2.val ≤ n.val ∧
      st.1.val.map (·.val) = (List.range st.2.val).map fun j => arg (ops.val.map (·.val)) (fr.val + j))
    (fun v => v.val.map (·.val) = take (ops.val.map (·.val)) fr.val n.val)
    ?_ ?_ _ _ ⟨by simp, by simp [alloc.vec.Vec.with_capacity]⟩ h
  · rintro ⟨v0, i⟩ ⟨v1, i1⟩ ⟨ile, inv⟩ step
    simp only at ile inv ⊢
    unfold BeamcCore.CertCheck.ssa_sym.ssa.take_loop.body at step
    dsimp only at step
    split at step
    · rename_i ilt
      obtain ⟨j, hj, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨w, hw, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨i2, hi2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have st := Result.ok_injective step
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
      obtain ⟨rfl, rfl⟩ := st
      have jv : j.val = fr.val + i.val := by
        have := UScalar.add_equiv fr i
        rw [hj] at this
        simp at this
        omega
      have i2v : i2.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize
        rw [hi2] at this
        simp at this
        omega
      have hwv : w.val = v0.val ++ [x] := by
        unfold alloc.vec.Vec.push at hw
        try dsimp only at hw
        split at hw
        · rw [← Result.ok_injective hw]; simp
        · simp at hw
      refine ⟨by simp at ilt; omega, ?_⟩
      rw [hwv, i2v, List.map_append, inv, List.range_succ, List.map_append]
      simp [arg_ok hx, jv]
    · simp at step
  · rintro ⟨v0, i⟩ y ⟨ile, inv⟩ step
    simp only at ile inv
    unfold BeamcCore.CertCheck.ssa_sym.ssa.take_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have st := Result.ok_injective step
      simp at st
    · rename_i ige
      have st := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at st
      subst st
      have : i.val = n.val := by simp at ige; omega
      rw [inv, this]
      rfl

/-- **Bridge** (rule 8, terminators): the extracted `term_sym` is the mirror's `termSym`. -/
theorem term_sym_eq {t : ssa.SsaTerm} {ops : Slice U32} {ts : BeamcCore.CertCheck.ssa_sym.ssa.TermSym}
    (h : BeamcCore.CertCheck.ssa_sym.ssa.term_sym t ops = ok ts) :
    absTermSym ts = termSym t (ops.val.map (·.val)) := by
  cases t
  all_goals unfold BeamcCore.CertCheck.ssa_sym.ssa.term_sym at h
  case Return vs =>
    obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [← Result.ok_injective h]
    simp [absTermSym, termSym, take_ok hv]
  case Jump target jargs =>
    obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨e, he, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hev : e.val = [(target, v)] := by
      unfold alloc.vec.Vec.push at he
      try dsimp only at he
      split at he
      · rw [← Result.ok_injective he]; simp
      · simp at he
    rw [← Result.ok_injective h]
    simp [absTermSym, termSym, hev, take_ok hv, none_val]
  case Branch c tb targs eb eargs =>
    obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨e, he, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨v1, hv1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨e1, he1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨x, hx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hev : e.val = [(tb, v)] := by
      unfold alloc.vec.Vec.push at he
      try dsimp only at he
      split at he
      · rw [← Result.ok_injective he]; simp
      · simp at he
    have he1v : e1.val = [(tb, v), (eb, v1)] := by
      unfold alloc.vec.Vec.push at he1
      try dsimp only at he1
      split at he1
      · rw [← Result.ok_injective he1]; simp [hev]
      · simp at he1
    have i2v : i2.val = 1 + targs.val.length := by
      have := UScalar.add_equiv 1#usize (alloc.vec.Vec.len targs)
      rw [hi2] at this
      simp at this
      omega
    rw [← Result.ok_injective h]
    simp [absTermSym, termSym, he1v, take_ok hv, take_ok hv1, i2v, arg_ok hx]
  case TailCallDirect callee targs =>
    obtain ⟨v, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    rw [← Result.ok_injective h]
    simp [absTermSym, termSym, take_ok hv]
  all_goals (rw [← Result.ok_injective h]; rfl)

end Bridge

/-! ## Step 2: realized trees denote their evaluation -/

def STree.isAbsent : STree → Bool
  | .absent => true
  | _ => false

/-- A node `instr_sym` interns as a leaf: no operands. -/
def IsLeafNode : Node → Prop
  | .op .. | .fails .. => False
  | _ => True

/-- The tree's symbols lie in the first `k` arena entries, leaves have no operands, and every
operation has a first operand. -/
def STree.Ok (k : Nat) : STree → Prop
  | .sym i => i < k
  | .absent => True
  | .leaf n => IsLeafNode n
  | .op _ a b | .fails _ a b => a.isAbsent = false ∧ a.Ok k ∧ b.Ok k

theorem STree.Ok.mono {k k' : Nat} (le : k ≤ k') : ∀ {t : STree}, t.Ok k → t.Ok k'
  | .sym _, h => Nat.lt_of_lt_of_le h le
  | .absent, _ => trivial
  | .leaf _, h => h
  | .op _ _ _, ⟨h₀, h₁, h₂⟩ => ⟨h₀, h₁.mono le, h₂.mono le⟩
  | .fails _ _ _, ⟨h₀, h₁, h₂⟩ => ⟨h₀, h₁.mono le, h₂.mono le⟩

/-- The value of a tree over the symbols of `ar` (`denote`'s shape for `Op`). -/
def STree.eval (ar : Arena) (E : Env) : STree → Option FullVal
  | .sym i => denote ar E i
  | .absent => none
  | .leaf n => denote [n] E 0
  | .op o a b =>
    match a.eval ar E with
    | none => none
    | some va =>
      if b.isAbsent then evalOpX E.names o va none
      else match b.eval ar E with
        | none => none
        | some vb => evalOpX E.names o va (some vb)
  | .fails .. => none

/-- `denoteFails` of a `fails` tree. -/
def STree.evalFails (ar : Arena) (E : Env) : STree → Option Bool
  | .fails o a b =>
    match a.eval ar E with
    | none => none
    | some va =>
      if b.isAbsent then failsOpX E.names o va none
      else match b.eval ar E with
        | none => none
        | some vb => failsOpX E.names o va (some vb)
  | _ => none

/-- `denoteFailExc` of a `fails` tree. -/
def STree.evalFailExc (ar : Arena) (E : Env) : STree → Exception
  | .fails o a b =>
    match a.eval ar E with
    | none => badarithExc
    | some va =>
      if b.isAbsent then failExc o va none
      else match b.eval ar E with
        | none => badarithExc
        | some vb => failExc o va (some vb)
  | _ => badarithExc

theorem eval_prefix {ar ar₁ : Arena} (E : Env) (pre : ar <+: ar₁) :
    ∀ {t : STree}, t.Ok ar.length → t.eval ar₁ E = t.eval ar E
  | .sym i, h => denote_prefix E pre i h
  | .absent, _ => rfl
  | .leaf _, _ => rfl
  | .op o a b, ⟨_, ha, hb⟩ => by
    simp only [STree.eval, eval_prefix E pre ha, eval_prefix E pre hb]
  | .fails .., _ => rfl

theorem wf_append {ar : Arena} {n : Node} (wf : ar.WF) (below : n.Below ar.length) :
    (ar ++ [n]).WF := by
  intro j o a b node
  by_cases inside : j < ar.length
  · simp only [List.getElem?_append_left inside] at node
    exact wf j o a b node
  · have hj : j = ar.length := by
      rcases node with node | node <;>
      · have := (List.getElem?_eq_some_iff.mp node).1
        simp at this
        omega
    subst hj
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at node
    rcases node with rfl | rfl <;> exact below

theorem InternR.wf {ar ar' : Arena} {n : Node} {i : Nat} (h : InternR ar n ar' i) (wf : ar.WF)
    (below : n.Below ar.length) : ar'.WF := by
  rcases h.shape with rfl | rfl
  · exact wf
  · exact wf_append wf below

/-- What realizing a tree keeps: the arena grows and stays well formed; an absent tree is
`NONE`, any other tree an index of the result. -/
theorem realized_basic {ar ar' : Arena} {t : STree} {i : Nat} (h : Realized ar t ar' i) :
    ar.WF → t.Ok ar.length →
      ar <+: ar' ∧ ar'.WF ∧ (t.isAbsent = true → i = NONE) ∧ (t.isAbsent = false → i < ar'.length) := by
  induction h with
  | sym => intro wf ok; exact ⟨List.prefix_refl _, wf, by simp [STree.isAbsent], fun _ => ok⟩
  | absent => intro wf _; exact ⟨List.prefix_refl _, wf, fun _ => rfl, by simp [STree.isAbsent]⟩
  | leaf r =>
    intro wf ok
    refine ⟨r.pre, r.wf wf (by revert ok; rename_i n _ _; cases n <;> simp [STree.Ok, IsLeafNode, Node.Below]),
      by simp [STree.isAbsent], fun _ => (List.getElem?_eq_some_iff.mp r.get).1⟩
  | @op _ a b o _ _ _ _ _ _ _ _ r iha ihb =>
    intro wf ⟨a0, oka, okb⟩
    obtain ⟨p1, wf1, -, ia⟩ := iha wf oka
    obtain ⟨p2, wf2, ibn, ib⟩ := ihb wf1 (okb.mono p1.length_le)
    have hia := ia a0
    refine ⟨p1.trans (p2.trans r.pre), r.wf wf2 ⟨by have := p2.length_le; omega, ?_⟩,
      by simp [STree.isAbsent], fun _ => (List.getElem?_eq_some_iff.mp r.get).1⟩
    cases hb : b.isAbsent
    · exact Or.inr (ib hb)
    · exact Or.inl (ibn hb)
  | @fails _ a b o _ _ _ _ _ _ _ _ r iha ihb =>
    intro wf ⟨a0, oka, okb⟩
    obtain ⟨p1, wf1, -, ia⟩ := iha wf oka
    obtain ⟨p2, wf2, ibn, ib⟩ := ihb wf1 (okb.mono p1.length_le)
    have hia := ia a0
    refine ⟨p1.trans (p2.trans r.pre), r.wf wf2 ⟨by have := p2.length_le; omega, ?_⟩,
      by simp [STree.isAbsent], fun _ => (List.getElem?_eq_some_iff.mp r.get).1⟩
    cases hb : b.isAbsent
    · exact Or.inr (ib hb)
    · exact Or.inl (ibn hb)

  | @opSwap _ a b o _ _ _ _ _ _ _ _ r ihb iha =>
    intro wf ⟨a0, oka, okb⟩
    obtain ⟨p1, wf1, ibn, ib⟩ := ihb wf okb
    obtain ⟨p2, wf2, -, ia⟩ := iha wf1 (oka.mono p1.length_le)
    have hia := ia a0
    refine ⟨p1.trans (p2.trans r.pre), r.wf wf2 ⟨hia, ?_⟩,
      by simp [STree.isAbsent], fun _ => (List.getElem?_eq_some_iff.mp r.get).1⟩
    cases hb : b.isAbsent
    · exact Or.inr (by have := ib hb; have := p2.length_le; omega)
    · exact Or.inl (ibn hb)

theorem denote_leaf {ar : Arena} {i : Nat} {n : Node} (E : Env) (leaf : IsLeafNode n)
    (get : ar[i]? = some n) : denote ar E i = denote [n] E 0 := by
  rw [denote.eq_def ar E i, denote.eq_def [n] E 0, get]
  cases n <;> simp_all [IsLeafNode]

/-- **Step 2.** A realized tree denotes its value. -/
theorem realized_denote {ar ar' : Arena} {t : STree} {i : Nat} (E : Env)
    (h : Realized ar t ar' i) (wf : ar.WF) (ok : t.Ok ar.length) (bound : ar'.length < NONE) :
    denote ar' E i = t.eval ar E := by
  induction h with
  | sym => rfl
  | absent =>
    rename_i ar₀
    rw [denote.eq_def]
    have : ar₀[NONE]? = none := List.getElem?_eq_none (by omega)
    rw [this]; rfl
  | leaf r => exact denote_leaf E ok r.get
  | @op _ a b o _ ixa _ ixb _ _ ra rb r iha ihb =>
    obtain ⟨a0, oka, okb⟩ := ok
    obtain ⟨p1, wf1, -, ia⟩ := realized_basic ra wf oka
    obtain ⟨p2, wf2, ibn, ib⟩ := realized_basic rb wf1 (okb.mono p1.length_le)
    have hia := ia a0
    have wf' := r.wf wf2 ⟨by have := p2.length_le; omega, by
      cases hb : b.isAbsent
      · exact Or.inr (ib hb)
      · exact Or.inl (ibn hb)⟩
    have l2 := r.pre.length_le
    have l1 := p2.length_le
    have ha := iha wf oka (by omega)
    have hb := ihb wf1 (okb.mono p1.length_le) (by omega)
    rw [denote_op E wf' r.get, denote_prefix E r.pre _ (by omega), denote_prefix E p2 _ hia, ha]
    simp only [STree.eval]
    cases a_eval : STree.eval _ E _ with
    | none => rfl
    | some va =>
      dsimp only
      cases hab : b.isAbsent
      · have ibl := ib hab
        have hne : ixb ≠ NONE := by unfold NONE at *; omega
        rw [denote_prefix E r.pre _ ibl, hb, eval_prefix E p1 okb]
        try simp only [hne, hab, if_false, Bool.false_eq_true, ite_false]
        first
          | rfl
          | (cases STree.eval _ E b <;> rfl)
          | exact ⟨by cases STree.eval _ E b <;> rfl, by cases STree.eval _ E b <;> rfl⟩
          | (constructor <;> (cases STree.eval _ E b <;> rfl))
      · simp [ibn hab, hab]
  | @opSwap _ a b o _ ixa _ ixb _ _ rb ra r ihb iha =>
    obtain ⟨a0, oka, okb⟩ := ok
    obtain ⟨p1, wf1, ibn, ib⟩ := realized_basic rb wf okb
    obtain ⟨p2, wf2, -, ia⟩ := realized_basic ra wf1 (oka.mono p1.length_le)
    have hia := ia a0
    have l2 := r.pre.length_le
    have l1 := p2.length_le
    have wf' := r.wf wf2 ⟨hia, by
      cases hb : b.isAbsent
      · exact Or.inr (by have := ib hb; omega)
      · exact Or.inl (ibn hb)⟩
    have ha := iha wf1 (oka.mono p1.length_le) (by omega)
    have hb := ihb wf okb (by omega)
    rw [denote_op E wf' r.get, denote_prefix E r.pre _ hia, ha, eval_prefix E p1 oka]
    simp only [STree.eval]
    cases a_eval : STree.eval _ E _ with
    | none => rfl
    | some va =>
      dsimp only
      cases hab : b.isAbsent
      · have ibl := ib hab
        have hne : ixb ≠ NONE := by unfold NONE at *; omega
        rw [denote_prefix E (p2.trans r.pre) _ ibl, hb]
        try simp only [hne, hab, if_false, Bool.false_eq_true, ite_false]
        first
          | rfl
          | (cases STree.eval _ E b <;> rfl)
      · simp [ibn hab, hab]
  | fails _ _ r =>
    rw [denote.eq_def, r.get]
    rfl

theorem realized_fails {ar ar' : Arena} {o : Nat} {a b : STree} {i : Nat} (E : Env)
    (h : Realized ar (.fails o a b) ar' i) (wf : ar.WF) (ok : (STree.fails o a b).Ok ar.length)
    (bound : ar'.length < NONE) :
    denoteFails ar' E i = (STree.fails o a b).evalFails ar E ∧
      denoteFailExc ar' E i = (STree.fails o a b).evalFailExc ar E := by
  cases h with
  | @fails _ _ _ _ _ ixa _ ixb _ _ ra rb r =>
    obtain ⟨a0, oka, okb⟩ := ok
    obtain ⟨p1, wf1, -, ia⟩ := realized_basic ra wf oka
    obtain ⟨p2, wf2, ibn, ib⟩ := realized_basic rb wf1 (okb.mono p1.length_le)
    have hia := ia a0
    have wf' := r.wf wf2 ⟨by have := p2.length_le; omega, by
      cases hb : b.isAbsent
      · exact Or.inr (ib hb)
      · exact Or.inl (ibn hb)⟩
    have l2 := r.pre.length_le
    have l1 := p2.length_le
    have ha := realized_denote E ra wf oka (by omega)
    have hb := realized_denote E rb wf1 (okb.mono p1.length_le) (by omega)
    rw [denoteFails_fails E wf' r.get, denoteFailExc_fails E wf' r.get,
      denote_prefix E r.pre _ (by omega), denote_prefix E p2 _ hia, ha]
    simp only [STree.evalFails, STree.evalFailExc]
    cases a_eval : STree.eval _ E _ with
    | none => exact ⟨rfl, rfl⟩
    | some va =>
      dsimp only
      cases hab : b.isAbsent
      · have ibl := ib hab
        have hne : ixb ≠ NONE := by unfold NONE at *; omega
        rw [denote_prefix E r.pre _ ibl, hb, eval_prefix E p1 okb]
        try simp only [hne, hab, if_false, Bool.false_eq_true, ite_false]
        first
          | rfl
          | (cases STree.eval _ E b <;> rfl)
          | exact ⟨by cases STree.eval _ E b <;> rfl, by cases STree.eval _ E b <;> rfl⟩
          | (constructor <;> (cases STree.eval _ E b <;> rfl))
      · simp [ibn hab, hab]

/-! ## Step 3: soundness -/

/-- The trees of a recipe are well formed over the first `k` arena entries. -/
def RecipeOk (k : Nat) : Recipe → Prop
  | .pure _ t => t.Ok k ∧ t.isAbsent = false
  | .fallible _ t u _ | .raising _ t u =>
    t.Ok k ∧ t.isAbsent = false ∧ ∃ o a b, u = .fails o a b ∧ (STree.fails o a b).Ok k
  | _ => True

/-- A realized non-absent tree denotes its value in every later arena. -/
theorem realized_denote_after {ar mid ar' : Arena} {t : STree} {i : Nat} (E : Env)
    (h : Realized ar t mid i) (pre : mid <+: ar') (wf : ar.WF) (ok : t.Ok ar.length)
    (na : t.isAbsent = false) (bound : ar'.length < NONE) :
    denote ar' E i = t.eval ar E := by
  obtain ⟨-, -, -, inside⟩ := realized_basic h wf ok
  rw [denote_prefix E pre i (inside na)]
  exact realized_denote E h wf ok (by have := pre.length_le; omega)

/-- **Transfer.** Two results that realize the same recipe from the same arena say the same
thing about a row: `InstrSound` reads them only through the denotations of their symbols. -/
theorem instrSound_transfer (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {row : Block}
    {ar ar1 ar2 : Arena} {E : Env} {syms : List Nat} {rc : Recipe} {r1 r2 : InstrSym}
    (h1 : RecipeR ar rc ar1 r1) (h2 : RecipeR ar rc ar2 r2) (wf : ar.WF) (ok : RecipeOk ar.length rc)
    (b1 : ar1.length < NONE) (b2 : ar2.length < NONE)
    (sound : InstrSound runtime p s f base entry ar1 E syms r1 row) :
    InstrSound runtime p s f base entry ar2 E syms r2 row := by
  cases rc with
  | pure dst t =>
    obtain ⟨i1, R1, rfl⟩ := h1
    obtain ⟨i2, R2, rfl⟩ := h2
    obtain ⟨okt, na⟩ := ok
    have e1 := realized_denote_after E R1 (List.prefix_refl _) wf okt na b1
    have e2 := realized_denote_after E R2 (List.prefix_refl _) wf okt na b2
    unfold InstrSound at sound ⊢
    simp only at sound ⊢
    rw [e1] at sound
    rw [e2]
    exact sound
  | fallible dst t u e =>
    obtain ⟨mid1, i1, j1, T1, U1, rfl⟩ := h1
    obtain ⟨mid2, i2, j2, T2, U2, rfl⟩ := h2
    obtain ⟨okt, na, o, a, b, rfl, oku⟩ := ok
    have wf1 := (realized_basic T1 wf okt).2.1
    have wf2 := (realized_basic T2 wf okt).2.1
    have p1 := (realized_basic T1 wf okt).1
    have p2 := (realized_basic T2 wf okt).1
    have e1 := realized_denote_after E T1 (realized_prefix U1) wf okt na b1
    have e2 := realized_denote_after E T2 (realized_prefix U2) wf okt na b2
    obtain ⟨f1, x1⟩ := realized_fails E U1 wf1 (oku.mono p1.length_le) b1
    obtain ⟨f2, x2⟩ := realized_fails E U2 wf2 (oku.mono p2.length_le) b2
    have q1 : (STree.fails o a b).evalFails mid1 E = (STree.fails o a b).evalFails ar E := by
      obtain ⟨-, oa, ob⟩ := oku
      simp only [STree.evalFails, eval_prefix E p1 oa, eval_prefix E p1 ob]
    have q2 : (STree.fails o a b).evalFails mid2 E = (STree.fails o a b).evalFails ar E := by
      obtain ⟨-, oa, ob⟩ := oku
      simp only [STree.evalFails, eval_prefix E p2 oa, eval_prefix E p2 ob]
    unfold InstrSound at sound ⊢
    simp only at sound ⊢
    rw [e1, f1, q1] at sound
    rw [e2, f2, q2]
    exact sound
  | raising dst t u =>
    obtain ⟨mid1, i1, j1, T1, U1, rfl⟩ := h1
    obtain ⟨mid2, i2, j2, T2, U2, rfl⟩ := h2
    obtain ⟨okt, na, o, a, b, rfl, oku⟩ := ok
    have wf1 := (realized_basic T1 wf okt).2.1
    have wf2 := (realized_basic T2 wf okt).2.1
    have p1 := (realized_basic T1 wf okt).1
    have p2 := (realized_basic T2 wf okt).1
    have e1 := realized_denote_after E T1 (realized_prefix U1) wf okt na b1
    have e2 := realized_denote_after E T2 (realized_prefix U2) wf okt na b2
    obtain ⟨f1, x1⟩ := realized_fails E U1 wf1 (oku.mono p1.length_le) b1
    obtain ⟨f2, x2⟩ := realized_fails E U2 wf2 (oku.mono p2.length_le) b2
    obtain ⟨-, oa, ob⟩ := oku
    have q1 : (STree.fails o a b).evalFails mid1 E = (STree.fails o a b).evalFails ar E := by
      simp only [STree.evalFails, eval_prefix E p1 oa, eval_prefix E p1 ob]
    have q2 : (STree.fails o a b).evalFails mid2 E = (STree.fails o a b).evalFails ar E := by
      simp only [STree.evalFails, eval_prefix E p2 oa, eval_prefix E p2 ob]
    have y1 : (STree.fails o a b).evalFailExc mid1 E = (STree.fails o a b).evalFailExc ar E := by
      simp only [STree.evalFailExc, eval_prefix E p1 oa, eval_prefix E p1 ob]
    have y2 : (STree.fails o a b).evalFailExc mid2 E = (STree.fails o a b).evalFailExc ar E := by
      simp only [STree.evalFailExc, eval_prefix E p2 oa, eval_prefix E p2 ob]
    unfold InstrSound at sound ⊢
    simp only at sound ⊢
    rw [e1, f1, q1, x1, y1] at sound
    rw [e2, f2, q2, x2, y2]
    exact sound
  | effect dsts =>
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact sound
  | effectExit dst e =>
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact sound
  | effectExits dsts e =>
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact sound
  | marker =>
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact sound
  | unsupported =>
    obtain ⟨-, k2⟩ := h2
    unfold InstrSound
    rw [k2]
    trivial

/-! ### The mirror realizes the same recipes -/

theorem m_internR (ar : Arena) (n : Node) : InternR ar n (ar.intern n).1 (ar.intern n).2 := by
  refine ⟨?_, intern_get ar n⟩
  unfold Arena.intern
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem m_pure_leaf (ar : Arena) (dst : ssa.ValId) (n : Node) :
    RecipeR ar (.pure dst (.leaf n)) (pureDef ar dst n).1 (pureDef ar dst n).2 :=
  ⟨_, .leaf (m_internR ar n), rfl⟩

theorem m_pure_op (ar : Arena) (dst : ssa.ValId) (o a b : Nat) :
    RecipeR ar (.pure dst (.op o (.sym a) (.sym b))) (pureDef ar dst (.op o a b)).1
      (pureDef ar dst (.op o a b)).2 :=
  ⟨_, .op .sym .sym (m_internR ar _), rfl⟩

theorem m_pure_op1 (ar : Arena) (dst : ssa.ValId) (o a : Nat) :
    RecipeR ar (.pure dst (.op o (.sym a) .absent)) (pureDef ar dst (.op o a NONE)).1
      (pureDef ar dst (.op o a NONE)).2 :=
  ⟨_, .op .sym .absent (m_internR ar _), rfl⟩

theorem m_fallible (ar : Arena) (dst : ssa.ValId) (o a b : Nat) (e : ssa.BlockId) :
    RecipeR ar (.fallible dst (.op o (.sym a) (.sym b)) (.fails o (.sym a) (.sym b)) e)
      ((ar.intern (.op o a b)).1.intern (.fails o a b)).1
      ⟨.fallible, [(dst, (ar.intern (.op o a b)).2)], ((ar.intern (.op o a b)).1.intern (.fails o a b)).2,
        some e⟩ :=
  ⟨_, _, _, .op .sym .sym (m_internR ar _), .fails .sym .sym (m_internR _ _), rfl⟩

theorem m_raising (ar : Arena) (dst : ssa.ValId) (o a b : Nat) :
    RecipeR ar (.raising dst (.op o (.sym a) (.sym b)) (.fails o (.sym a) (.sym b)))
      ((ar.intern (.op o a b)).1.intern (.fails o a b)).1
      ⟨.raising, [(dst, (ar.intern (.op o a b)).2)], ((ar.intern (.op o a b)).1.intern (.fails o a b)).2,
        none⟩ :=
  ⟨_, _, _, .op .sym .sym (m_internR ar _), .fails .sym .sym (m_internR _ _), rfl⟩

theorem hcast_u32 (x : U32) : (UScalar.hcast .I64 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  have hb : x.val < 2 ^ 32 := by have := x.hBounds; simpa using this
  simp only [IScalarTy.I64_numBits_eq]
  have h0 : (0:Int) ≤ ((x.val : Nat) : Int) := by omega
  unfold Int.bmod
  rw [Int.emod_eq_of_lt h0 (by omega)]
  dsimp only
  rw [if_pos (by omega)]

local macro "mclose" : tactic =>
  `(tactic| first
    | exact m_pure_leaf _ _ _
    | exact m_pure_op _ _ _ _ _
    | exact m_pure_op1 _ _ _ _
    | exact m_fallible _ _ _ _ _ _
    | exact m_raising _ _ _ _ _)

/-- On the instructions the mirror covers, its `instrSym` realizes the same recipe. -/
theorem mirror_realizes {ar : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {A : List Nat}
    (hk : (instrSym ar f ins A).2.kind ≠ .unsupported) :
    RecipeR ar (baseRecipe f ins A) (instrSym ar f ins A).1 (instrSym ar f ins A).2 := by
  cases ins
  case ConstNil dst =>
    by_cases h : hasType f dst .Term
    · simp only [instrSym, baseRecipe, h, if_true]; mclose
    · simp [instrSym, h, InstrSym.other] at hk
  case ConstLiteral dst lit =>
    by_cases h : hasType f dst .Term
    · simp only [instrSym, baseRecipe, h, if_true]; mclose
    · simp [instrSym, h, InstrSym.other] at hk
  case ConstAtom dst atom =>
    by_cases h : hasType f dst .Term
    · simp only [instrSym, baseRecipe, h, if_true]; mclose
    · simp [instrSym, h, InstrSym.other] at hk
  case ConstSmall dst n =>
    rcases hty : valType f dst with _ | t
    · simp [instrSym, hty, InstrSym.other] at hk
    · cases t <;> simp [instrSym, hty, InstrSym.other] at hk
      · simp only [instrSym, baseRecipe, hty, hasType, valTypeCode, Option.map_some]
        simp; mclose
      · simp only [instrSym, baseRecipe, hty, hasType, valTypeCode, Option.map_some]
        simp; mclose
      · by_cases h0 : n.val = 0
        · simp only [instrSym, baseRecipe, hty, hasType, valTypeCode, Option.map_some, h0]
          simp; mclose
        · by_cases h1 : n.val = 1
          · simp only [instrSym, baseRecipe, hty, hasType, valTypeCode, Option.map_some, h0, h1]
            simp; mclose
          · simp [instrSym, hty, h0, h1, InstrSym.other] at hk
  case ConstFloatBits dst bits =>
    rcases hty : valType f dst with _ | t
    · simp [instrSym, hty, InstrSym.other] at hk
    · cases t <;> simp [instrSym, hty, InstrSym.other] at hk
      · simp only [instrSym, baseRecipe, hty, hasType, valTypeCode, Option.map_some]
        simp; mclose
      · simp only [instrSym, baseRecipe, hty, hasType, valTypeCode, Option.map_some]
        simp; mclose
  case Add dst lhs rhs ov =>
    by_cases hI : (hasType f dst .I64 && hasType f lhs .I64 && hasType f rhs .I64) = true
    · cases ov with
      | some e => simp only [instrSym, baseRecipe, hI, if_true]; mclose
      | none => simp only [instrSym, baseRecipe, hI, if_true]; mclose
    · by_cases hT : (hasType f dst .Term && hasType f lhs .Term && hasType f rhs .Term && ov.isNone) = true
      · simp only [Bool.and_eq_true] at hT
        obtain ⟨hT, hn⟩ := hT
        cases ov with
        | some e => simp at hn
        | none =>
          simp only [Bool.not_eq_true] at hI
          simp only [instrSym, baseRecipe, hI, hT, Bool.false_eq_true, if_false, Option.isNone_none,
            Bool.and_true, if_true]
          mclose
      · simp only [Bool.not_eq_true] at hI hT
        simp [instrSym, hI, hT, InstrSym.other] at hk
  case Sub dst lhs rhs ov =>
    by_cases hI : (hasType f dst .I64 && hasType f lhs .I64 && hasType f rhs .I64) = true
    · cases ov with
      | some e => simp only [instrSym, baseRecipe, hI, if_true]; mclose
      | none => simp only [instrSym, baseRecipe, hI, if_true]; mclose
    · by_cases hT : (hasType f dst .Term && hasType f lhs .Term && hasType f rhs .Term && ov.isNone) = true
      · simp only [Bool.and_eq_true] at hT
        obtain ⟨hT, hn⟩ := hT
        cases ov with
        | some e => simp at hn
        | none =>
          simp only [Bool.not_eq_true] at hI
          simp only [instrSym, baseRecipe, hI, hT, Bool.false_eq_true, if_false, Option.isNone_none,
            Bool.and_true, if_true]
          mclose
      · simp only [Bool.not_eq_true] at hI hT
        simp [instrSym, hI, hT, InstrSym.other] at hk
  case Mul dst lhs rhs ov =>
    by_cases hI : (hasType f dst .I64 && hasType f lhs .I64 && hasType f rhs .I64) = true
    · cases ov with
      | some e => simp only [instrSym, baseRecipe, hI, if_true]; mclose
      | none => simp only [instrSym, baseRecipe, hI, if_true]; mclose
    · by_cases hT : (hasType f dst .Term && hasType f lhs .Term && hasType f rhs .Term && ov.isNone) = true
      · simp only [Bool.and_eq_true] at hT
        obtain ⟨hT, hn⟩ := hT
        cases ov with
        | some e => simp at hn
        | none =>
          simp only [Bool.not_eq_true] at hI
          simp only [instrSym, baseRecipe, hI, hT, Bool.false_eq_true, if_false, Option.isNone_none,
            Bool.and_true, if_true]
          mclose
      · simp only [Bool.not_eq_true] at hI hT
        simp [instrSym, hI, hT, InstrSym.other] at hk
  case CmpEq dst lhs rhs =>
    by_cases h : (hasType f lhs .I64 && hasType f rhs .I64 && hasType f dst .Bool) = true
    · simp only [instrSym, baseRecipe, h, if_true]; mclose
    · simp only [Bool.not_eq_true] at h; simp [instrSym, h, InstrSym.other] at hk
  case CmpLt dst lhs rhs =>
    by_cases h : (hasType f lhs .I64 && hasType f rhs .I64 && hasType f dst .Bool) = true
    · simp only [instrSym, baseRecipe, h, if_true]; mclose
    · simp only [Bool.not_eq_true] at h; simp [instrSym, h, InstrSym.other] at hk
  case TupleGet dst tuple idx =>
    by_cases h : (hasType f tuple .Term && hasType f dst .Term) = true
    · simp only [instrSym, baseRecipe, h, if_true, hcast_u32]
      exact ⟨_, .op .sym (.leaf (m_internR _ _)) (m_internR _ _), rfl⟩
    · simp only [Bool.not_eq_true] at h; simp [instrSym, h, InstrSym.other] at hk
  case ConsHead dst l =>
    by_cases h : (hasType f l .Term && hasType f dst .Term) = true
    · simp only [instrSym, baseRecipe, h, if_true]; mclose
    · simp only [Bool.not_eq_true] at h; simp [instrSym, h, InstrSym.other] at hk
  case ConsTail dst l =>
    by_cases h : (hasType f l .Term && hasType f dst .Term) = true
    · simp only [instrSym, baseRecipe, h, if_true]; mclose
    · simp only [Bool.not_eq_true] at h; simp [instrSym, h, InstrSym.other] at hk
  case Line _ => exact ⟨rfl, rfl⟩
  case RedsCheck _ => exact ⟨rfl, rfl⟩
  case HeapCheck _ => exact ⟨rfl, rfl⟩
  case CallDirect dsts fn cargs exc =>
    by_cases h : (exc.isSome || decide (dsts.val.length > 1)) = true
    · simp [instrSym, h, InstrSym.other] at hk
    · simp only [Bool.not_eq_true] at h
      simp only [instrSym, baseRecipe, h, Bool.false_eq_true, if_false]
      exact ⟨rfl, rfl⟩
  all_goals simp [instrSym, InstrSym.other] at hk


/-- The row's failure edge, if any, does not land in a handler block (P1, 12-14): the walk
rejects a `Fallible` row whose failure edge is a handler landing (Rust, V1b), and accepts no
`Raising` row. Under it `instrExt` is `instr` on the rows `instr` lowers. -/
def NoCaughtEdge (f : ssa.SsaFunction) (base : Nat) (ins : ssa.SsaInstr) : Prop :=
  (rawFailure ins).bind (exceptionTarget f base) = none

/-- The instructions `instrExt` lowers beyond `instr`. -/
def extOnly : ssa.SsaInstr → Bool
  | .Prim .. | .MakeCons .. | .RecvPeek .. | .RecvWait .. => true
  | _ => false

theorem instr_of_instrExt {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {ins : ssa.SsaInstr} {row : Block}
    (nc : NoCaughtEdge f base ins) (hce : callEdge ins = none) (nx : extOnly ins = false)
    (h : instrExt names f base entry ins link resume = some row) :
    instr f base entry ins link = some row := by
  unfold instrExt at h
  rw [hce] at h
  dsimp only at h
  cases hi : instr f base entry ins link with
  | none =>
    rw [hi] at h
    cases ins <;> simp [extOnly] at nx <;> simp at h
  | some b =>
    rw [hi] at h
    cases b with
    | prim body =>
      simp only [primitiveBlock, NoCaughtEdge] at h nc
      rw [nc] at h
      cases body
      simpa [lowerPrimitive] using h
    | control t => simpa using h
    | ext e => simpa using h

theorem arg_mem {syms : List Nat} {i : Nat} (h : i < syms.length) : arg syms i ∈ syms := by
  simp [arg, List.getElem?_eq_getElem h]


/-- The mirror covers an instruction only if it is not a `Prim`, not a barrier, and has no
call edge. -/
theorem mirror_shape {ar : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {A : List Nat}
    (hm : (instrSym ar f ins A).2.kind ≠ .unsupported) :
    (∀ d o a e, ins ≠ .Prim d o a e) ∧ callEdge ins = none ∧ extOnly ins = false ∧
      (∀ d m fn xs o, ins ≠ .CallBif d m fn xs o) ∧ (∀ d a b c, ins ≠ .Send d a b c) ∧
      (∀ d i fr, ins ≠ .MakeFun d i fr) ∧ (∀ d m fn xs o, ins ≠ .CallApply d m fn xs o) ∧
      (∀ d fn xs o, ins ≠ .CallFun d fn xs o) ∧ (∀ d fn xs e, ins ≠ .CallDirect d fn xs (some e)) := by
  cases ins
  case CallDirect dsts fn cargs exc =>
    cases exc with
    | none => exact ⟨by simp, rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp⟩
    | some e => simp [instrSym, InstrSym.other] at hm
  all_goals first
    | (simp [instrSym, InstrSym.other] at hm; done)
    | exact ⟨by simp, rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem recipe_base {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {A : List Nat}
    (np : ∀ d o a e, ins ≠ .Prim d o a e) (nb : ∀ d m fn xs o, ins ≠ .CallBif d m fn xs o)
    (ns : ∀ d a b c, ins ≠ .Send d a b c) (nm : ∀ d i fr, ins ≠ .MakeFun d i fr)
    (na : ∀ d m fn xs o, ins ≠ .CallApply d m fn xs o)
    (nf : ∀ d fn xs o, ins ≠ .CallFun d fn xs o)
    (nd : ∀ d fn xs e, ins ≠ .CallDirect d fn xs (some e)) :
    recipe f ins A = baseRecipe f ins A := by
  cases ins
  case Prim d o a e => exact absurd rfl (np d o a e)
  case Send d a b c => exact absurd rfl (ns d a b c)
  case MakeFun d i fr => exact absurd rfl (nm d i fr)
  case CallBif d m fn xs o => exact absurd rfl (nb d m fn xs o)
  case CallApply d m fn xs o => exact absurd rfl (na d m fn xs o)
  case CallFun d fn xs o => exact absurd rfl (nf d fn xs o)
  case CallDirect d fn xs o =>
    cases o with
    | none => rfl
    | some e => exact absurd rfl (nd d fn xs e)
  all_goals rfl

theorem intern_length_le (ar : Arena) (n : Node) : (ar.intern n).1.length ≤ ar.length + 1 := by
  unfold Arena.intern; split <;> simp

theorem intern_le2 (ar : Arena) (n : Node) : (ar.intern n).1.length ≤ ar.length + 2 := by
  have := intern_length_le ar n; omega

theorem intern2_le (ar : Arena) (n m : Node) : ((ar.intern n).1.intern m).1.length ≤ ar.length + 2 := by
  have := intern_length_le ar n; have := intern_length_le (ar.intern n).1 m; omega

/-- The mirror interns at most two nodes per instruction. -/
theorem mirror_length {ar : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {A : List Nat} :
    (instrSym ar f ins A).1.length ≤ ar.length + 2 := by
  cases ins <;> simp only [instrSym, pureDef] <;> (repeat' split) <;>
    first
      | omega
      | exact intern_le2 _ _
      | exact intern2_le _ _ _
      | (dsimp only; omega)
      | (dsimp only; exact intern_le2 _ _)
      | (dsimp only; exact intern2_le _ _ _)

/-- The trees of a mirror-covered recipe are well formed: their symbols are operand symbols. -/
theorem mirror_ok {ar : Arena} {E : Env} {entry : List ssa.ValId} {regs : RegFile}
    {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {syms : List Nat}
    (hm : (instrSym ar f ins syms).2.kind ≠ .unsupported)
    (operands : ArgsDenote ar E entry regs (instrOperands ins) syms)
    (inArena : ∀ a ∈ syms, a < ar.length) :
    RecipeOk ar.length (baseRecipe f ins syms) := by
  cases ins
  all_goals first
    | (simp [instrSym, InstrSym.other] at hm; done)
    | (obtain ⟨sa, sb, rfl, -, -⟩ := two_syms operands
       have ha := inArena sa (by simp)
       have hb := inArena sb (by simp)
       simp only [baseRecipe]
       repeat' split
       all_goals simp_all [RecipeOk, STree.Ok, STree.isAbsent, arg, IsLeafNode])
    | (obtain ⟨sa, rfl, -⟩ := one_sym operands
       have ha := inArena sa (by simp)
       simp only [baseRecipe]
       repeat' split
       all_goals simp_all [RecipeOk, STree.Ok, STree.isAbsent, arg, IsLeafNode])
    | (simp only [baseRecipe]
       repeat' split
       all_goals simp_all [RecipeOk, STree.Ok, STree.isAbsent, arg, IsLeafNode])

/-- **Rule 6, source half: the effect rows.** `CallBif` without an exception edge lowers to a
returning `callImport` (`.keep dst`), `CallApply` without one to a returning `callApply`, and `Send` to a `send` primitive with no failure exit; all
read the operand registers the operand symbols denote and write `dst`'s slot (`effectArgs`). What
the call or send does is the machine side's barrier pairing (rule 6), not this lemma. -/
theorem sound_effect_barrier (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {ins : ssa.SsaInstr} {row : Block} {ar : Arena} {E : Env} {syms : List Nat}
    {dst : ssa.ValId}
    (barrier : (∃ m fn xs, ins = .CallBif dst m fn xs none) ∨ (∃ a b c, ins = .Send dst a b c) ∨
      (∃ i fr, ins = .MakeFun dst i fr) ∨ (∃ m fn xs, ins = .CallApply dst m fn xs none) ∨
      (∃ fn xs, ins = .CallFun dst fn xs none) ∨
      ∃ dsts sz idxs ip pargs, ins = .Prim dsts (.UpdateRecord sz idxs ip) pargs none ∧ dsts.val = [dst])
    (lowered : instrExt names f base entry ins link resume = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands ins) syms) :
    InstrSound runtime p s f base entry ar E syms
      ⟨.effect, [(dst, NONE)], NONE, none⟩ row := by
  rcases barrier with ⟨m, fn, xs, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨i, fr, rfl⟩ | ⟨m, fn, xs, rfl⟩ | ⟨fn, xs, rfl⟩ |
    ⟨dsts, sz, idxs, ip, pargs, rfl, hd⟩
  · simp only [instrExt, callEdge, instr, Option.some.injEq] at lowered
    subst lowered
    exact ⟨_, rfl, mapM_read_of_argsDenote operands⟩
  · have h : instrExt names f base entry (.Send dst a b c) link resume =
        some (.prim ⟨.send, [operand entry a, operand entry b], [slot entry dst], none⟩) := rfl
    rw [h, Option.some.injEq] at lowered
    subst lowered
    exact ⟨_, rfl, mapM_read_of_argsDenote operands⟩
  · -- `MakeFun`: a `makeFun` primitive with no failure exit reading `free` and writing `dst`
    have h := instr_of_instrExt (ins := .MakeFun dst i fr) rfl rfl rfl lowered
    simp only [instr, Bind.bind, Option.bind] at h
    cases h1 : link.callee i with
    | none => rw [h1] at h; cases h
    | some q =>
      rcases q with ⟨callee, _⟩
      rw [h1] at h; dsimp only at h
      cases h2 : link.funs callee.mod_atom.val (link.closureKey callee.mod_atom.val i.val) with
      | none => rw [h2] at h; cases h
      | some fe =>
        rw [h2] at h; dsimp only at h
        split at h
        · cases h
          exact ⟨_, rfl, mapM_read_of_argsDenote operands⟩
        · cases h
  · have h : instrExt names f base entry (.CallApply dst m fn xs none) link resume =
        some (.control (.callApply (operand entry m) (operand entry fn) (xs.val.map (operand entry))
          (.keep (slot entry dst)))) := rfl
    rw [h, Option.some.injEq] at lowered
    subst lowered
    exact ⟨_, rfl, mapM_read_of_argsDenote operands⟩
  · have h : instrExt names f base entry (.CallFun dst fn xs none) link resume =
        some (.control (.callClosure (operand entry fn) (xs.val.map (operand entry))
          (.keep (slot entry dst)))) := rfl
    rw [h, Option.some.injEq] at lowered
    subst lowered
    exact ⟨_, rfl, mapM_read_of_argsDenote operands⟩
  · have h : instrExt names f base entry
        (.Prim dsts (.UpdateRecord sz idxs ip) pargs none) link resume =
        some (.prim ⟨.updateRecord sz.val (idxs.val.map (·.val)),
          pargs.val.map (operand entry), [slot entry dst], none⟩) := by
      simp [instrExt, callEdge, instr, prim,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.resultRep,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal.continuation,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.primitiveBlock,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.lowerPrimitive,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.rawFailure, hd]
    rw [h, Option.some.injEq] at lowered
    subst lowered
    exact ⟨_, by simp [effectArgs, instrOperands], mapM_read_of_argsDenote operands⟩

/-! ### Rule 8: rows the mirror does not cover -/

/-- Unfold a private definition of `Opt/Extracted/CoreToFullSsa.lean` in a hypothesis. -/
local elab "unfold_c2f " helper:ident " at " h:ident : tactic => do
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Opt.Extracted.CoreToFullSsa
    (Lean.Name.append `BeamcProofs.Opt.Extracted.CoreToFullSsa helper.getId.eraseMacroScopes)
  Lean.Elab.Tactic.unfoldLocalDecl declaration (← Lean.Elab.Tactic.getFVarId h)

/-- A realized pure recipe: its symbol denotes the tree's value. -/
theorem recipe_pure_denote {ar ar' : Arena} (E : Env) {dst : ssa.ValId} {t : STree} {r : InstrSym}
    (rr : RecipeR ar (.pure dst t) ar' r) (wf : ar.WF) (ok : RecipeOk ar.length (.pure dst t))
    (bound : ar'.length < NONE) :
    ∃ i, r = ⟨.pure, [(dst, i)], NONE, none⟩ ∧ denote ar' E i = t.eval ar E := by
  obtain ⟨i, R, rfl⟩ := rr
  exact ⟨i, rfl, realized_denote_after E R (List.prefix_refl _) wf ok.1 ok.2 bound⟩

/-- A realized fallible recipe: its symbols denote the tree's value and failure. -/
theorem recipe_fallible_denote {ar ar' : Arena} (E : Env) {dst : ssa.ValId} {t : STree}
    {o : Nat} {a b : STree} {e : ssa.BlockId} {r : InstrSym}
    (rr : RecipeR ar (.fallible dst t (.fails o a b) e) ar' r) (wf : ar.WF)
    (ok : RecipeOk ar.length (.fallible dst t (.fails o a b) e)) (bound : ar'.length < NONE) :
    ∃ i j, r = ⟨.fallible, [(dst, i)], j, some e⟩ ∧ denote ar' E i = t.eval ar E ∧
      denoteFails ar' E j = (STree.fails o a b).evalFails ar E := by
  obtain ⟨mid, i, j, T, U, rfl⟩ := rr
  obtain ⟨okt, na, o', a', b', heq, oku⟩ := ok
  simp only [STree.fails.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have wf1 := (realized_basic T wf okt).2.1
  have p1 := (realized_basic T wf okt).1
  refine ⟨i, j, rfl, realized_denote_after E T (realized_prefix U) wf okt na bound, ?_⟩
  obtain ⟨f1, -⟩ := realized_fails E U wf1 (oku.mono p1.length_le) bound
  rw [f1]
  obtain ⟨-, oa, ob⟩ := oku
  simp only [STree.evalFails, eval_prefix E p1 oa, eval_prefix E p1 ob]

/-- An unsupported result is vacuously sound. -/
theorem sound_unsupported (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar' : Arena} {E : Env}
    {syms : List Nat} {r : InstrSym} {row : Block} (k : r.kind = .unsupported) :
    InstrSound runtime p s f base entry ar' E syms r row := by
  unfold InstrSound
  rw [k]
  trivial

/-- `OP_BOX_I64` on one value. -/
theorem evalOpX_17 (names : List String) (a : FullVal) :
    evalOpX names 17 a none = (match a with | .i64 v => some (.int v.toInt) | _ => none) := by
  cases a <;> rfl

/-- `OP_UNBOX_I64` on one value. -/
theorem evalOpX_18 (names : List String) (a : FullVal) :
    evalOpX names 18 a none = (match a with
      | .int v => if fixMin ≤ v ∧ v ≤ fixMax then some (.i64 (Int64.ofInt v)) else none
      | _ => none) := by
  cases a <;> rfl

theorem failsOpX_18 (names : List String) (a : FullVal) :
    failsOpX names 18 a none = (match a with
      | .int v => if fixMin ≤ v ∧ v ≤ fixMax then some false else some true
      | _ => some true) := by
  have e : failsOpX names 18 a none = extFails names 18 a none := by cases a <;> rfl
  have x : extEval names 18 a none = evalOpX names 18 a none := by cases a <;> rfl
  rw [e]
  unfold extFails
  rw [x, evalOpX_18]
  cases a
  case int v =>
    by_cases h : fixMin ≤ v ∧ v ≤ fixMax <;> simp [h]
  all_goals simp

/-- `BoxI64`: `Op(OP_BOX_I64, a)` against `boxI64`. -/
theorem sound_boxI64 (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {i sa : Nat} {dst src : ssa.ValId}
    (da : denote ar E sa = s.frame.regs (slot entry src))
    (dsym : denote ar' E i = (STree.op 17 (.sym sa) .absent).eval ar E) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩
      (.prim ⟨.boxI64, [operand entry src], [slot entry dst], none⟩) := by
  unfold InstrSound
  dsimp only
  rw [exec, execPrim_of_eval runtime s _ (extPureEval .boxI64)
    (fun args => eval_boxI64 runtime s.currentModule s.process args) rfl, dsym]
  simp only [STree.eval, STree.isAbsent, if_true, da]
  cases hx : s.frame.regs (slot entry src) with
  | none => simp [operand, Operand.read, hx]
  | some va =>
    simp only [evalOpX_17]
    cases va <;> simp [operand, Operand.read, hx, extPureEval]

/-- `UnboxI64`: `Op(OP_UNBOX_I64, a)` / `Fails(OP_UNBOX_I64, a)` against `unboxI64` with its
failure exit. -/
theorem sound_unboxI64 (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {i j sa : Nat} {dst src : ssa.ValId} {e : ssa.BlockId}
    (da : denote ar E sa = s.frame.regs (slot entry src))
    (dsym : denote ar' E i = (STree.op 18 (.sym sa) .absent).eval ar E)
    (dfl : denoteFails ar' E j = (STree.fails 18 (.sym sa) .absent).evalFails ar E) :
    InstrSound runtime p s f base entry ar' E syms ⟨.fallible, [(dst, i)], j, some e⟩
      (.prim ⟨.unboxI64, [operand entry src], [slot entry dst], some (blockPc f base e.val)⟩) := by
  unfold InstrSound
  dsimp only
  refine ⟨e, rfl, ?_⟩
  rw [exec, execPrim_pure runtime s _ rfl rfl, dsym, dfl]
  simp only [STree.eval, STree.evalFails, STree.isAbsent, if_true, da]
  cases hx : s.frame.regs (slot entry src) with
  | none => simp [operand, Operand.read, hx]
  | some va =>
    simp only [evalOpX_18, failsOpX_18]
    cases va
    case int v =>
      by_cases hr : fixMin ≤ v ∧ v ≤ fixMax
      · simp [operand, Operand.read, hx, pureEval, hr]
      · simp [operand, Operand.read, hx, pureEval, hr]
    all_goals simp [operand, Operand.read, hx, pureEval]

/-- The operands `ssa_sym` reads, in `verify::instr_uses` order: `instrOperands` plus the ones
`CoreToFullSsa.instrOperands` leaves out (`MakeCons`'s head and tail, a `RecvWait` timeout). -/
def symOperands : ssa.SsaInstr → List ssa.ValId
  | .MakeCons _ head tail => [head, tail]
  | .RecvWait (some t) _ => [t]
  | i => instrOperands i

/-- On the instructions the mirror covers, `symOperands` is `instrOperands`. -/
theorem mirror_operands {ar : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {A : List Nat}
    (hm : (instrSym ar f ins A).2.kind ≠ .unsupported) : symOperands ins = instrOperands ins := by
  cases ins
  case MakeCons => simp [instrSym, InstrSym.other] at hm
  case RecvWait t e =>
    cases t with
    | none => rfl
    | some t => simp [instrSym, InstrSym.other] at hm
  all_goals rfl

theorem evalOpX_15 (names : List String) (a b : FullVal) :
    evalOpX names 15 a (some b) = some (.cons a b) := by
  cases a <;> rfl

theorem evalOpX_22 (names : List String) (a : FullVal) :
    evalOpX names 22 a none = (match a with | .f64 v => some (.floatBits v) | _ => none) := by
  cases a <;> rfl

theorem evalOpX_23 (names : List String) (a : FullVal) :
    evalOpX names 23 a none = (match a with | .floatBits v => some (.f64 v) | _ => none) := by
  cases a <;> rfl

theorem failsOpX_23 (names : List String) (a : FullVal) :
    failsOpX names 23 a none = (match a with | .floatBits _ => some false | _ => some true) := by
  cases a <;> rfl

/-- `MakeCons`: `Op(OP_MAKE_CONS, a, b)` against the extended `makeCons` row. -/
theorem sound_makeCons (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {i sa sb : Nat} {dst hd tl : ssa.ValId}
    (da : denote ar E sa = s.frame.regs (slot entry hd))
    (db : denote ar E sb = s.frame.regs (slot entry tl))
    (dsym : denote ar' E i = (STree.op 15 (.sym sa) (.sym sb)).eval ar E) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩
      (.ext (.primitive .makeCons [operand entry hd, operand entry tl] [slot entry dst] none)) := by
  unfold InstrSound
  dsimp only
  rw [dsym]
  simp only [STree.eval, STree.isAbsent, da, db, Bool.false_eq_true, if_false]
  cases hx : s.frame.regs (slot entry hd) <;> cases hy : s.frame.regs (slot entry tl)
  all_goals simp [exec, execExt, execExtPrimitive, operand, Operand.read, hx, hy, ExtPrim.eval,
    bindResults, evalOpX_15]
  all_goals rfl

/-- `FloatBox`: `Op(OP_FLOAT_BOX, a)` against `floatBox`. -/
theorem sound_floatBox (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {i sa : Nat} {dst src : ssa.ValId}
    (da : denote ar E sa = s.frame.regs (slot entry src))
    (dsym : denote ar' E i = (STree.op 22 (.sym sa) .absent).eval ar E) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩
      (.prim ⟨.floatBox, [operand entry src], [slot entry dst], none⟩) := by
  unfold InstrSound
  dsimp only
  rw [exec, execPrim_of_eval runtime s _ (extPureEval .floatBox)
    (fun args => eval_floatBox runtime s.currentModule s.process args) rfl, dsym]
  simp only [STree.eval, STree.isAbsent, if_true, da]
  cases hx : s.frame.regs (slot entry src) with
  | none => simp [operand, Operand.read, hx]
  | some va =>
    simp only [evalOpX_22]
    cases va <;> simp [operand, Operand.read, hx, extPureEval]

/-- `FloatUnbox`: `Op(OP_FLOAT_UNBOX, a)` / `Fails(OP_FLOAT_UNBOX, a)` against `floatUnbox`. -/
theorem sound_floatUnbox (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {i j sa : Nat} {dst src : ssa.ValId} {e : ssa.BlockId}
    (da : denote ar E sa = s.frame.regs (slot entry src))
    (dsym : denote ar' E i = (STree.op 23 (.sym sa) .absent).eval ar E)
    (dfl : denoteFails ar' E j = (STree.fails 23 (.sym sa) .absent).evalFails ar E) :
    InstrSound runtime p s f base entry ar' E syms ⟨.fallible, [(dst, i)], j, some e⟩
      (.prim ⟨.floatUnbox, [operand entry src], [slot entry dst], some (blockPc f base e.val)⟩) := by
  unfold InstrSound
  dsimp only
  refine ⟨e, rfl, ?_⟩
  rw [exec, execPrim_of_eval runtime s _ (extPureEval .floatUnbox)
    (fun args => eval_floatUnbox runtime s.currentModule s.process args) rfl, dsym, dfl]
  simp only [STree.eval, STree.evalFails, STree.isAbsent, if_true, da]
  cases hx : s.frame.regs (slot entry src) with
  | none => simp [operand, Operand.read, hx]
  | some va =>
    simp only [evalOpX_23, failsOpX_23]
    cases va <;> simp [operand, Operand.read, hx, extPureEval]

/-! #### `MakeTuple` -/

/-- The `OP_LIST` chain's value: a proper list of the element values. -/
def listOfVals : List FullVal → FullVal
  | [] => .nil
  | v :: vs => .cons v (listOfVals vs)

theorem listVals_listOfVals : ∀ vs : List FullVal, listVals (listOfVals vs) = some vs
  | [] => rfl
  | v :: vs => by simp [listOfVals, listVals, listVals_listOfVals vs]

theorem evalOpX_16_none (names : List String) (a : FullVal) :
    evalOpX names 16 a none = some (.cons a .nil) := by
  cases a <;> rfl

theorem evalOpX_16_some (names : List String) (a b : FullVal) :
    evalOpX names 16 a (some b) = some (.cons a b) := by
  cases a <;> rfl

theorem evalOpX_14_none (names : List String) (n : Int) :
    evalOpX names 14 (.int n) none = if n = 0 then some (.tuple []) else none := rfl

theorem evalOpX_14_some (names : List String) (n : Int) (l : FullVal) :
    evalOpX names 14 (.int n) (some l) =
      (listVals l).bind fun xs => if (xs.length : Int) = n then some (.tuple xs) else none := by
  cases l <;> rfl

theorem denote_int_leaf (E : Env) (n : Int) : denote [Node.int n] E 0 = some (.int n) := by
  rw [denote.eq_def]
  rfl

theorem denoteAll_length {ar : Arena} {E : Env} :
    ∀ {xs : List Nat} {vs : List FullVal}, denoteAll ar E xs = some vs → vs.length = xs.length
  | [], vs, h => by simp [denoteAll] at h; subst h; rfl
  | x :: xs, vs, h => by
    simp only [denoteAll, List.mapM_cons] at h
    cases hx : denote ar E x <;> simp only [hx, Option.bind_eq_bind, Option.bind_none,
      Option.bind_some, reduceCtorEq] at h
    · cases hr : xs.mapM (denote ar E) <;> simp only [hr, Option.bind_none, Option.bind_some,
        Option.pure_def, Option.some.injEq, reduceCtorEq] at h
      subst h
      simp [denoteAll_length (xs := xs) (show denoteAll ar E xs = _ from hr)]

theorem listTree_isAbsent : ∀ {xs : List Nat}, xs ≠ [] → (listTree xs).isAbsent = false
  | _ :: _, _ => rfl

theorem listTree_ok {k : Nat} : ∀ {xs : List Nat}, (∀ a ∈ xs, a < k) → (listTree xs).Ok k
  | [], _ => trivial
  | x :: xs, h => ⟨rfl, h x (by simp), listTree_ok (fun a ha => h a (by simp [ha]))⟩

theorem STree.eval_op (ar : Arena) (E : Env) (o : Nat) (a b : STree) :
    (STree.op o a b).eval ar E =
      match a.eval ar E with
      | none => none
      | some va =>
        if b.isAbsent then evalOpX E.names o va none
        else match b.eval ar E with
          | none => none
          | some vb => evalOpX E.names o va (some vb) := rfl

theorem STree.eval_sym (ar : Arena) (E : Env) (i : Nat) : (STree.sym i).eval ar E = denote ar E i := rfl

/-- The `OP_LIST` chain of a non-empty element list evaluates to the list of the elements. -/
theorem listTree_eval (ar : Arena) (E : Env) :
    ∀ {xs : List Nat}, xs ≠ [] → (listTree xs).eval ar E = (denoteAll ar E xs).map listOfVals
  | [x], _ => by
    cases hx : denote ar E x <;>
      simp [listTree, STree.eval, STree.isAbsent, denoteAll, hx, evalOpX_16_none, listOfVals]
  | x :: y :: ys, _ => by
    have ih := listTree_eval ar E (xs := y :: ys) (by simp)
    have na := listTree_isAbsent (xs := y :: ys) (by simp)
    have e : listTree (x :: y :: ys) = .op 16 (.sym x) (listTree (y :: ys)) := rfl
    rw [e, STree.eval_op, na, ih]
    simp only [Bool.false_eq_true, if_false, STree.eval_sym]
    simp only [denoteAll]
    cases hx : denote ar E x <;> cases hr : (y :: ys).mapM (denote ar E) <;>
      simp [hx, hr, evalOpX_16_some, listOfVals]

/-- The two ways an `Op` tree is realized (`op`, `opSwap`). -/
theorem realized_op_inv {ar ar' : Arena} {o : Nat} {a b : STree} {i : Nat}
    (R : Realized ar (.op o a b) ar' i) :
    ∃ ia ib arA arB, ((Realized ar a arA ia ∧ Realized arA b arB ib) ∨
      (Realized ar b arA ib ∧ Realized arA a arB ia)) ∧ InternR arB (.op o ia ib) ar' i := by
  cases R with
  | op ra rb r => exact ⟨_, _, _, _, Or.inl ⟨ra, rb⟩, r⟩
  | opSwap rb ra r => exact ⟨_, _, _, _, Or.inr ⟨rb, ra⟩, r⟩

/-- A realized `OP_LIST` chain has at most as many elements as its head index plus one: each
link's tail lies strictly below it (`WF`). -/
theorem realized_listTree_len : ∀ {xs : List Nat} {ar ar' : Arena} {i : Nat},
    Realized ar (listTree xs) ar' i → ar.WF → (listTree xs).Ok ar.length → xs ≠ [] →
      ar'.length < NONE → xs.length ≤ i + 1 ∧ i < ar'.length
  | [], _, _, _, _, _, _, ne, _ => absurd rfl ne
  | x :: xs, ar, ar', i, R, wf, ok, _, bd => by
    obtain ⟨-, wf', -, inside⟩ := realized_basic R wf ok
    have hi := inside rfl
    refine ⟨?_, hi⟩
    cases xs with
    | nil => simp
    | cons y ys =>
      have tailNe : (y :: ys) ≠ [] := by simp
      obtain ⟨-, oks, okt⟩ := ok
      simp only [listTree] at R
      obtain ⟨ia, ib, arA, arB, parts, r⟩ := realized_op_inv R
      have get : ar'[i]? = some (.op 16 ia ib) := r.get
      have below := (wf' i 16 ia ib (Or.inl get)).2
      have hr := r.pre.length_le
      rcases parts with ⟨ra, rb⟩ | ⟨rb, ra⟩
      · obtain ⟨p1, wf1, -, -⟩ := realized_basic ra wf oks
        obtain ⟨len, ibl⟩ := realized_listTree_len rb wf1 (okt.mono p1.length_le) tailNe (by omega)
        have nb : ib ≠ NONE := by unfold NONE at *; omega
        simp only [List.length_cons] at len ⊢
        omega
      · have p2 := (realized_prefix ra).length_le
        obtain ⟨len, ibl⟩ := realized_listTree_len rb wf okt tailNe (by omega)
        have nb : ib ≠ NONE := by unfold NONE at *; omega
        simp only [List.length_cons] at len ⊢
        omega

theorem hcast_usize {x : Usize} (h : x.val < 2 ^ 63) : (UScalar.hcast .I64 x).val = (x.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.I64_numBits_eq]
  have h0 : (0:Int) ≤ ((x.val : Nat) : Int) := by omega
  unfold Int.bmod
  rw [Int.emod_eq_of_lt h0 (by omega)]
  dsimp only
  rw [if_pos (by omega)]

/-- `MakeTuple`: `Op(OP_MAKE_TUPLE, Int n, OP_LIST chain)` against `makeTuple`. -/
theorem sound_makeTuple (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {i : Nat} {n : Int} {dst : ssa.ValId} {elems : List ssa.ValId}
    (reads : (elems.map (operand entry)).mapM (Operand.read s.frame.regs) = denoteAll ar E syms)
    (len : (syms.length : Int) = n)
    (dsym : denote ar' E i = (STree.op 14 (.leaf (.int n)) (listTree syms)).eval ar E) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩
      (.prim ⟨.makeTuple, elems.map (operand entry), [slot entry dst], none⟩) := by
  unfold InstrSound
  dsimp only
  rw [exec, execPrim_of_eval runtime s _ (extPureEval .makeTuple)
    (fun args => eval_makeTuple runtime s.currentModule s.process args) rfl, dsym]
  dsimp only
  rw [reads]
  simp only [STree.eval, denote_int_leaf]
  by_cases hs : syms = []
  · subst hs
    simp only [List.length_nil, Nat.cast_zero] at len
    subst len
    simp [listTree, STree.isAbsent, evalOpX_14_none, denoteAll, extPureEval]
  · rw [listTree_isAbsent hs, listTree_eval ar E hs]
    simp only [Bool.false_eq_true, if_false]
    cases hd : denoteAll ar E syms with
    | none => rfl
    | some vs =>
      have hl := denoteAll_length hd
      simp [evalOpX_14_some, listVals_listOfVals, hl, len, extPureEval]

/-! ### Prim tests (rows of `testPrim` / the extended Boolean producers) -/

/-- A one-operand extended primitive that is a total function `g` of its operand where defined
(no event, process kept, malformed elsewhere) is sound against `Op` nodes denoting `g`. -/
theorem sound_ext1 (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar' : Arena} {E : Env}
    {syms : List Nat} {i : Nat} {dst a : ssa.ValId} {op : ExtPrim} {g : FullVal → Option FullVal}
    (hev : ∀ va, op.eval runtime s.currentModule s.process [va] =
      match g va with | some w => .values [w] s.process [] | none => .malformed)
    (dsym : denote ar' E i = match s.frame.regs (slot entry a) with | some va => g va | none => none) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩
      (.ext (.primitive op [operand entry a] [slot entry dst] none)) := by
  unfold InstrSound
  dsimp only
  rw [dsym]
  cases hx : s.frame.regs (slot entry a) with
  | none => simp [exec, execExt, execExtPrimitive, operand, Operand.read, hx]
  | some va =>
    have e := hev va
    cases hg : g va with
    | none => simp [exec, execExt, execExtPrimitive, operand, Operand.read, hx, e, hg]
    | some w =>
      simp [exec, execExt, execExtPrimitive, operand, Operand.read, hx, e, hg, bindResults]
      rfl

/-- Unfold a private definition of `Spec/FullPrim.lean` in the goal. -/
local elab "unfold_full_prim " helper:ident : tactic => do
  let declaration := Lean.mkPrivateNameCore `BeamcProofs.Spec.FullPrim
    (Lean.Name.append `BeamcProofs.Spec helper.getId.eraseMacroScopes)
  Lean.Elab.Tactic.unfoldTarget declaration

theorem test_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (t : TypeTest) (boxed : Bool) (va : FullVal) :
    (ExtPrim.test (.typeTest t) boxed).eval runtime caller process [va] =
      match (t.check [va]).map (FullVal.ofBool boxed) with
      | some w => .values [w] process []
      | none => .malformed := by
  simp only [ExtPrim.eval, Prim.eval]
  unfold_full_prim evalIndependent
  cases h : t.check [va] with
  | none => simp [h]
  | some b => cases b <;> cases boxed <;> simp [h, FullVal.ofBool]

/-- The extended Boolean type tests (`isAtom` / `isNil` / `isCons` / `isTuple` / `isMap`), boxed
for a `Term` destination (`boxResult`): `typeTestVal` of their code, in the destination's
representation. -/
theorem boolTest_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (boxed : Bool) (va : FullVal) :
    ∀ (p : ExtPrim) (code : Nat), (p, code) ∈ [(ExtPrim.isAtom, 3), (.isNil, 7), (.isCons, 11),
        (.isTuple, 12), (.isMap, 13)] →
      (if boxed then ExtPrim.boxBool p else p).eval runtime caller process [va] =
        match (typeTestVal code va).map (FullVal.ofBool boxed) with
        | some w => .values [w] process []
        | none => .malformed := by
  intro p code mem
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases boxed <;> cases va <;> rfl

theorem isFloat_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (boxed : Bool) (va : FullVal) :
    Prim.eval runtime caller process (.isFloat boxed) [va] =
      .values [FullVal.ofBool boxed (match va with | .floatBits _ => true | _ => false)] process := by
  simp only [Prim.eval]
  unfold_full_prim evalIndependent
  cases va <;> rfl

/-- A `Prim` reference row that is a total function `g` of its one operand (no event, process
kept) is sound against `Op` nodes denoting `g`. -/
theorem sound_prim1 (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar' : Arena} {E : Env}
    {syms : List Nat} {i : Nat} {dst a : ssa.ValId} {P : Prim} {g : FullVal → FullVal}
    (hev : ∀ va, P.eval runtime s.currentModule s.process [va] = .values [g va] s.process)
    (dsym : denote ar' E i = match s.frame.regs (slot entry a) with | some va => some (g va) | none => none) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩
      (.prim ⟨P, [operand entry a], [slot entry dst], none⟩) := by
  unfold InstrSound
  dsimp only
  rw [dsym]
  cases hx : s.frame.regs (slot entry a) with
  | none => simp [exec, execPrim, operand, Operand.read, hx]
  | some va =>
    simp [exec, execPrim, operand, Operand.read, hx, hev va, bindResults]

/-- **`Prim TypeTest t`** (one destination, `Bool` or `Term`): the row of its lowering computes
`typeTestVal` in the destination's representation. -/
theorem typeTest_sound (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {dsts pargs : alloc.vec.Vec ssa.ValId} {dst q : ssa.ValId}
    {t : ssa.TypeTest} {row : Block} {ar' : Arena} {E : Env} {syms : List Nat} {i : Nat}
    (hd : dsts.val = [dst]) (hq : pargs.val = [q])
    (lane : f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term)
    (lowered : instrExt names f base entry (.Prim dsts (.TypeTest t) pargs none) link resume = some row)
    (dsym : denote ar' E i = match s.frame.regs (slot entry q) with
      | some va => (typeTestVal (typeTestCode t) va).map (FullVal.ofBool (hasType f dst .Term))
      | none => none) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩ row := by
  have hbx : ∀ b : Bool, (f.val_types.val[dst.val]? = some .Term ↔ b = true) → hasType f dst .Term = b := by
    intro b hb
    cases b
    · cases h : hasType f dst .Term
      · rfl
      · exact absurd (hb.mp ((hasType_iff f dst .Term).mp h)) (by simp)
    · exact (hasType_iff f dst .Term).mpr (hb.mpr rfl)
  obtain ⟨b, hb⟩ : ∃ b : Bool, (f.val_types.val[dst.val]? = some .Term ↔ b = true) :=
    ⟨hasType f dst .Term, (hasType_iff f dst .Term).symm⟩
  rw [hbx b hb] at dsym
  rcases lane with hl | hl <;> cases b <;> simp [hl] at hb
  all_goals
    cases t
    all_goals
      simp [instrExt, callEdge, instr, testPrim, prim, primExt, primitiveWithOperands,
        Internal.continuation, primitiveBlock, lowerPrimitive, boolRep, boxResult, boxedFor, hd, hq,
        hl, rawFailure] at lowered
      subst lowered
  all_goals first
    | (refine sound_ext1 runtime p s ?_ dsym; intro va
       first
         | exact test_eval runtime _ _ _ _ va
         | (simp only [typeTestCode, typeTestVal]; exact test_eval runtime _ _ _ _ va))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ false va .isAtom 3 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ false va .isNil 7 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ false va .isCons 11 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ false va .isTuple 12 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ false va .isMap 13 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ true va .isAtom 3 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ true va .isNil 7 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ true va .isCons 11 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ true va .isTuple 12 (by simp))
    | (refine sound_ext1 runtime p s ?_ dsym; intro va; exact boolTest_eval runtime _ _ true va .isMap 13 (by simp))
    | (refine sound_prim1 runtime p s
          (g := fun va => FullVal.ofBool _ (match va with | .floatBits _ => true | _ => false))
          (fun va => isFloat_eval runtime _ _ _ va) ?_
       rw [dsym]; cases s.frame.regs (slot entry q) <;> rfl)

theorem evalOpX_test (names : List String) (t : ssa.TypeTest) (a : FullVal) :
    evalOpX names (100 + typeTestCode t) a none = (typeTestVal (typeTestCode t) a).map .bool := by
  cases t <;> rfl

theorem evalOpX_30 (names : List String) (a : FullVal) :
    evalOpX names 30 a none = ext30 a none := by
  cases a <;> rfl

/-- The tree of a `Prim TypeTest t` row, in the destination's representation `bx`. -/
theorem eval_typeTestTree {ar : Arena} (E : Env) (t : ssa.TypeTest) (bx : Bool) (sa : Nat) :
    (boxT bx (.op (100 + typeTestCode t) (.sym sa) .absent)).eval ar E =
      match denote ar E sa with
      | some va => (typeTestVal (typeTestCode t) va).map (FullVal.ofBool bx)
      | none => none := by
  cases hd : denote ar E sa with
  | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd]
  | some va =>
    cases hv : typeTestVal (typeTestCode t) va with
    | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd, evalOpX_test, hv]
    | some b =>
      cases bx
      · simp [boxT, STree.eval, STree.isAbsent, hd, evalOpX_test, hv]
      · simp [boxT, STree.eval, STree.isAbsent, hd, evalOpX_test, hv, evalOpX_30, ext30]

/-- `test_arity k` on one value (`ExtPrim.tupleArity`, `OP_TEST_ARITY`): defined on tuples. -/
def arityTest (k : Nat) : FullVal → Option Bool
  | .tuple fs => some (fs.length == k)
  | _ => none

theorem tupleArity_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (bx : Bool) (k : Nat) (va : FullVal) :
    (if bx then ExtPrim.boxBool (.tupleArity k) else ExtPrim.tupleArity k).eval runtime caller
        process [va] =
      match (arityTest k va).map (FullVal.ofBool bx) with
      | some w => .values [w] process []
      | none => .malformed := by
  cases bx <;> cases va <;> rfl

theorem denote_leaf_int (E : Env) (n : Int) : denote [.int n] E 0 = some (.int n) := by
  rw [denote]; rfl

theorem eval_arityTree {ar : Arena} (E : Env) (k : U32) (bx : Bool) (sa : Nat) :
    (boxT bx (.op 10 (.sym sa) (.leaf (.int (UScalar.hcast .I64 k).val)))).eval ar E =
      match denote ar E sa with
      | some va => (arityTest k.val va).map (FullVal.ofBool bx)
      | none => none := by
  rw [hcast_u32]
  cases hd : denote ar E sa with
  | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd]
  | some va =>
    have h10 : evalOpX E.names 10 va (some (.int (k.val : Int))) = (arityTest k.val va).map .bool := by
      cases va <;> simp [evalOpX, opRow, extEval, ext10, arityTest]
    cases hv : arityTest k.val va with
    | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd, denote_leaf_int, h10, hv]
    | some b =>
      cases bx <;>
        simp [boxT, STree.eval, STree.isAbsent, hd, denote_leaf_int, h10, hv, evalOpX_30, ext30]

theorem hasType_term_eq {f : ssa.SsaFunction} {dst : ssa.ValId} (b : Bool)
    (hb : f.val_types.val[dst.val]? = some .Term ↔ b = true) : hasType f dst .Term = b := by
  cases b
  · cases h : hasType f dst .Term
    · rfl
    · exact absurd (hb.mp ((hasType_iff f dst .Term).mp h)) (by simp)
  · exact (hasType_iff f dst .Term).mpr (hb.mpr rfl)

/-- **`Prim TestArity k`** (one destination, `Bool` or `Term`). -/
theorem testArity_sound (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {dsts pargs : alloc.vec.Vec ssa.ValId} {dst q : ssa.ValId}
    {k : U32} {row : Block} {ar' : Arena} {E : Env} {syms : List Nat} {i : Nat}
    (hd : dsts.val = [dst]) (hq : pargs.val = [q])
    (lane : f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term)
    (lowered : instrExt names f base entry (.Prim dsts (.TestArity k) pargs none) link resume = some row)
    (dsym : denote ar' E i = match s.frame.regs (slot entry q) with
      | some va => (arityTest k.val va).map (FullVal.ofBool (hasType f dst .Term))
      | none => none) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩ row := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, (f.val_types.val[dst.val]? = some .Term ↔ b = true) :=
    ⟨hasType f dst .Term, (hasType_iff f dst .Term).symm⟩
  rw [hasType_term_eq b hb] at dsym
  rcases lane with hl | hl <;> cases b <;> simp [hl] at hb
  all_goals
    simp [instrExt, callEdge, instr, testPrim, prim, primExt, primitiveWithOperands,
      Internal.continuation, primitiveBlock, lowerPrimitive, boolRep, boxResult, boxedFor, hd, hq,
      hl, rawFailure] at lowered
    subst lowered
  · refine sound_ext1 runtime p s ?_ dsym
    intro va; exact tupleArity_eval runtime _ _ false _ va
  · refine sound_ext1 runtime p s ?_ dsym
    intro va; exact tupleArity_eval runtime _ _ true _ va

theorem hcast_u64_unpack (x : U64) : ((UScalar.hcast .I64 x).val % 2 ^ 64).toNat = x.val := by
  have hx : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.I64_numBits_eq]
  have h0 : (0:Int) ≤ ((x.val : Nat) : Int) := by omega
  unfold Int.bmod
  rw [Int.emod_eq_of_lt h0 (by omega)]
  dsimp only
  split <;> omega

theorem tagWord_u64 (arity tag : U32) :
    ((⟨(UScalar.cast .U64 arity).bv <<< 32⟩ : U64) ||| UScalar.cast .U64 tag).val =
      arity.val * 2 ^ 32 + tag.val := by
  have ha : arity.val < 2 ^ 32 := by have := arity.hBounds; simpa using this
  have ht : tag.val < 2 ^ 32 := by have := tag.hBounds; simpa using this
  have e1 : (UScalar.cast .U64 arity).bv.toNat = arity.val := by
    have : (UScalar.cast .U64 arity).val = arity.val := by
      simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; omega
    exact this
  have e2 : (UScalar.cast .U64 tag).val = tag.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]; omega
  rw [UScalar.val_or, e2]
  show ((UScalar.cast .U64 arity).bv <<< 32).toNat ||| tag.val = _
  rw [BitVec.toNat_shiftLeft, e1, Nat.shiftLeft_eq]
  simp only [UScalarTy.U64_numBits_eq]
  rw [Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ht,
    Nat.shiftLeft_eq]

theorem unpack_tagWord (arity tag : U32) : unpackTag (tagWord arity tag) = (arity.val, tag.val) := by
  have ht : tag.val < 2 ^ 32 := by have := tag.hBounds; simpa using this
  unfold unpackTag tagWord
  simp only [hcast_u64_unpack, tagWord_u64]
  ext <;> dsimp only <;> omega

theorem eval_taggedTree {ar : Arena} (E : Env) (arity tag : U32) (bx : Bool) (sa : Nat) :
    (boxT bx (.op 11 (.sym sa) (.leaf (.int (tagWord arity tag))))).eval ar E =
      match denote ar E sa with
      | some va => (TypeTest.check (.taggedTuple arity.val tag.val) [va]).map (FullVal.ofBool bx)
      | none => none := by
  cases hd : denote ar E sa with
  | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd]
  | some va =>
    have h11 : evalOpX E.names 11 va (some (.int (tagWord arity tag))) =
        (TypeTest.check (.taggedTuple arity.val tag.val) [va]).map .bool := by
      rw [show evalOpX E.names 11 va (some (.int (tagWord arity tag))) =
        ext11 va (some (.int (tagWord arity tag))) from rfl]
      simp only [ext11, unpack_tagWord]
    cases hv : TypeTest.check (.taggedTuple arity.val tag.val) [va] with
    | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd, denote_leaf_int, h11, hv]
    | some b =>
      cases bx <;>
        simp [boxT, STree.eval, STree.isAbsent, hd, denote_leaf_int, h11, hv, evalOpX_30, ext30]

/-- **`Prim IsTaggedTuple arity tag`** (one destination, `Bool` or `Term`). -/
theorem taggedTuple_sound (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {dsts pargs : alloc.vec.Vec ssa.ValId} {dst q : ssa.ValId}
    {arity tag : U32} {row : Block} {ar' : Arena} {E : Env} {syms : List Nat} {i : Nat}
    (hd : dsts.val = [dst]) (hq : pargs.val = [q])
    (lane : f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term)
    (lowered : instrExt names f base entry (.Prim dsts (.IsTaggedTuple arity tag) pargs none) link
      resume = some row)
    (dsym : denote ar' E i = match s.frame.regs (slot entry q) with
      | some va => (TypeTest.check (.taggedTuple arity.val tag.val) [va]).map
          (FullVal.ofBool (hasType f dst .Term))
      | none => none) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩ row := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, (f.val_types.val[dst.val]? = some .Term ↔ b = true) :=
    ⟨hasType f dst .Term, (hasType_iff f dst .Term).symm⟩
  rw [hasType_term_eq b hb] at dsym
  rcases lane with hl | hl <;> cases b <;> simp [hl] at hb
  all_goals
    simp [instrExt, callEdge, instr, testPrim, prim, primExt, primitiveWithOperands,
      Internal.continuation, primitiveBlock, lowerPrimitive, boolRep, boxResult, boxedFor, hd, hq,
      hl, rawFailure] at lowered
    subst lowered
    refine sound_ext1 runtime p s ?_ dsym
    intro va; exact test_eval runtime _ _ _ _ va

/-- `sound_ext1` for a two-operand extended primitive. -/
theorem sound_ext2 (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar' : Arena} {E : Env}
    {syms : List Nat} {i : Nat} {dst a b : ssa.ValId} {op : ExtPrim}
    {g : FullVal → FullVal → Option FullVal}
    (hev : ∀ va vb, op.eval runtime s.currentModule s.process [va, vb] =
      match g va vb with | some w => .values [w] s.process [] | none => .malformed)
    (dsym : denote ar' E i = match s.frame.regs (slot entry a) with
      | some va => (match s.frame.regs (slot entry b) with | some vb => g va vb | none => none)
      | none => none) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩
      (.ext (.primitive op [operand entry a, operand entry b] [slot entry dst] none)) := by
  unfold InstrSound
  dsimp only
  rw [dsym]
  cases hx : s.frame.regs (slot entry a) with
  | none => simp [exec, execExt, execExtPrimitive, operand, Operand.read, hx]
  | some va =>
    cases hy : s.frame.regs (slot entry b) with
    | none => simp [exec, execExt, execExtPrimitive, operand, Operand.read, hx, hy]
    | some vb =>
      have e := hev va vb
      cases hg : g va vb with
      | none => simp [exec, execExt, execExtPrimitive, operand, Operand.read, hx, hy, e, hg]
      | some w =>
        simp [exec, execExt, execExtPrimitive, operand, Operand.read, hx, hy, e, hg, bindResults]
        all_goals rfl

theorem cmp_eval (runtime : Runtime World) (caller : Nat) (process : Process World)
    (bx : Bool) (names : List String) (c : ExtCmp) (va vb : FullVal) :
    (if bx then ExtPrim.boxBool (.comparison names c) else ExtPrim.comparison names c).eval runtime
        caller process [va, vb] =
      match (c.result names va vb).map (FullVal.ofBool bx) with
      | some w => .values [w] process []
      | none => .malformed := by
  cases bx <;> cases h : c.result names va vb <;> simp [ExtPrim.eval, h]
  all_goals (try rfl)

theorem eval_cmpTree {ar : Arena} (E : Env) (c : ssa.CmpOp) (bx : Bool) (sa sb : Nat) :
    (boxT bx (.op (200 + cmpCode c) (.sym sa) (.sym sb))).eval ar E =
      match denote ar E sa with
      | some va => (match denote ar E sb with
        | some vb => ((extCmp c).result E.names va vb).map (FullVal.ofBool bx)
        | none => none)
      | none => none := by
  cases hd : denote ar E sa with
  | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd]
  | some va =>
    cases he : denote ar E sb with
    | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd, he]
    | some vb =>
      have h2 : evalOpX E.names (200 + cmpCode c) va (some vb) =
          ((extCmp c).result E.names va vb).map .bool := by
        cases c <;> rfl
      cases hv : (extCmp c).result E.names va vb with
      | none => cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd, he, h2, hv]
      | some b =>
        cases bx <;> simp [boxT, STree.eval, STree.isAbsent, hd, he, h2, hv, evalOpX_30, ext30]

/-- **`Prim Cmp c`** (one destination, `Bool` or `Term`). -/
theorem cmp_sound (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {dsts pargs : alloc.vec.Vec ssa.ValId} {dst l r : ssa.ValId}
    {c : ssa.CmpOp} {row : Block} {ar' : Arena} {E : Env} {syms : List Nat} {i : Nat}
    (hnames : E.names = names.names)
    (hd : dsts.val = [dst]) (hq : pargs.val = [l, r])
    (lane : f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term)
    (lowered : instrExt names f base entry (.Prim dsts (.Cmp c) pargs none) link resume = some row)
    (dsym : denote ar' E i = match s.frame.regs (slot entry l) with
      | some va => (match s.frame.regs (slot entry r) with
        | some vb => ((extCmp c).result E.names va vb).map (FullVal.ofBool (hasType f dst .Term))
        | none => none)
      | none => none) :
    InstrSound runtime p s f base entry ar' E syms ⟨.pure, [(dst, i)], NONE, none⟩ row := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, (f.val_types.val[dst.val]? = some .Term ↔ b = true) :=
    ⟨hasType f dst .Term, (hasType_iff f dst .Term).symm⟩
  rw [hasType_term_eq b hb, hnames] at dsym
  rcases lane with hl | hl <;> cases b <;> simp [hl] at hb
  all_goals
    simp [instrExt, callEdge, instr, testPrim, prim, primExt, primitiveWithOperands,
      Internal.continuation, primitiveBlock, lowerPrimitive, boolRep, boxResult, boxedFor, hd, hq,
      hl, rawFailure] at lowered
    subst lowered
  · refine sound_ext2 runtime p s ?_ dsym
    intro va vb; exact cmp_eval runtime _ _ false _ _ va vb
  · refine sound_ext2 runtime p s ?_ dsym
    intro va vb; exact cmp_eval runtime _ _ true _ _ va vb

private theorem float_effect_ok {World : Type} (runtime : Runtime World) (p : Program) (s : State World)
    {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {ar : Arena} {E : Env}
    {syms : List Nat} {dsts pargs : alloc.vec.Vec ssa.ValId} {row : Block}
    {dst : ssa.ValId}
    (hd : dsts.val = [dst])
    (heff : effectArgs row = some (pargs.val.map (operand entry), [slot entry dst]))
    (ops : ArgsDenote ar E entry s.frame.regs pargs.val syms) :
    InstrSound runtime p s f base entry ar E syms
      ⟨.effect, dsts.val.map (·, NONE), NONE, none⟩ row := by
  exact ⟨pargs.val.map (operand entry), by simpa [hd] using heff, mapM_read_of_argsDenote ops⟩

private theorem floatUnbox_none_sound {World : Type} (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {row : Block} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {r : InstrSym} {dsts pargs : alloc.vec.Vec ssa.ValId}
    (lowered : instrExt names f base entry (.Prim dsts .FloatUnbox pargs none) link resume = some row)
    (operands : ArgsDenote ar E entry s.frame.regs pargs.val syms)
    (rr : RecipeR ar (recipe f (.Prim dsts .FloatUnbox pargs none) syms) ar' r) :
    InstrSound runtime p s f base entry ar' E syms r row := by
  simp only [recipe] at rr
  by_cases hlen : dsts.val.length = 1
  · simp only [Option.isNone_none, hlen, decide_true, Bool.and_self, ↓reduceIte] at rr
    obtain ⟨rfl, rfl⟩ := rr
    obtain ⟨dst, hd⟩ := List.length_eq_one_iff.mp hlen
    simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
      Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
    subst lowered
    exact float_effect_ok runtime p s hd rfl operands
  · simp only [Option.isNone_none, hlen, decide_false, Bool.and_false, ↓reduceIte,
      extRecipe] at rr
    cases hd : dsts.val with
    | nil =>
      simp only [hd] at rr
      exact sound_unsupported runtime p s rr.2
    | cons d dt =>
      cases dt with
      | nil => exact absurd (by simp [hd]) hlen
      | cons d2 dt2 =>
        simp only [hd] at rr
        exact sound_unsupported runtime p s rr.2

private theorem floatUnbox_some_sound {World : Type} (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {row : Block} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {r : InstrSym} {dsts pargs : alloc.vec.Vec ssa.ValId} {e : ssa.BlockId}
    (wf : ar.WF) (bound : ar'.length < NONE)
    (inArena : ∀ a ∈ syms, a < ar.length)
    (nc : NoCaughtEdge f base (.Prim dsts .FloatUnbox pargs (some e)))
    (lowered : instrExt names f base entry (.Prim dsts .FloatUnbox pargs (some e)) link resume = some row)
    (operands : ArgsDenote ar E entry s.frame.regs pargs.val syms)
    (rr : RecipeR ar (recipe f (.Prim dsts .FloatUnbox pargs (some e)) syms) ar' r) :
    InstrSound runtime p s f base entry ar' E syms r row := by
  simp only [recipe, Option.isNone_some, Bool.false_and, ↓reduceIte, extRecipe] at rr
  cases hdl : dsts.val with
  | nil => simp only [hdl] at rr; exact sound_unsupported runtime p s rr.2
  | cons dst dt =>
    cases dt with
    | cons d2 dt2 => simp only [hdl] at rr; exact sound_unsupported runtime p s rr.2
    | nil =>
      cases hpl : pargs.val with
      | nil => simp only [hdl, hpl] at rr; exact sound_unsupported runtime p s rr.2
      | cons q pt =>
        cases pt with
        | cons q2 pt2 => simp only [hdl, hpl] at rr; exact sound_unsupported runtime p s rr.2
        | nil =>
          simp only [hdl, hpl] at rr
          by_cases hc : (hasType f dst .F64 && hasType f q .Term) = true
          · simp only [hc, ↓reduceIte] at rr
            rw [hpl] at operands
            obtain ⟨sa, rfl, da⟩ := one_sym operands
            have ord : exceptionTarget f base e = none := nc
            cases hblk : f.blocks.val[e.val]? with
            | none =>
              simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
                Internal.continuation, hblk, hdl, hpl] at lowered
            | some blk =>
              by_cases hp : blk.params.val = []
              · have hl : instrExt names f base entry (.Prim dsts .FloatUnbox pargs (some e))
                    link resume = some (.prim ⟨.floatUnbox, [operand entry q], [slot entry dst],
                      some (blockPc f base e.val)⟩) := by
                  have ordH : handlerAt f e = none := by
                    unfold exceptionTarget at ord
                    cases hh : handlerAt f e <;> simp_all
                  simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
                    Internal.continuation, hblk, hp, primitiveBlock, lowerPrimitive, ord, hdl, hpl]
                  all_goals (try (split <;> simp_all [exceptionTarget, rawFailure]))
                rw [hl, Option.some.injEq] at lowered
                subst lowered
                have sa_lt := inArena sa (by simp)
                obtain ⟨i, j, rfl, dsym, dfl⟩ := recipe_fallible_denote E rr wf
                  ⟨⟨rfl, sa_lt, trivial⟩, rfl, _, _, _, rfl, ⟨rfl, sa_lt, trivial⟩⟩ bound
                exact sound_floatUnbox runtime p s da (by simpa [arg] using dsym)
                  (by simpa [arg] using dfl)
              · simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
                  Internal.continuation, hblk, hp, hdl, hpl] at lowered
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at rr
            exact sound_unsupported runtime p s rr.2

/-- The rows `instrSym` (the mirror) leaves unsupported, against `instrExt`. -/
theorem sound_new_rows (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {ins : ssa.SsaInstr} {row : Block} {ar ar' : Arena} {E : Env}
    {syms : List Nat} {r : InstrSym}
    (wf : ar.WF) (bound : ar'.length < NONE)
    (inArena : ∀ a ∈ syms, a < ar.length)
    (nc : NoCaughtEdge f base ins)
    (np : (∀ d a x, ins ≠ .Prim d .ReRaise a x) ∧ ∀ d a x, ins ≠ .Prim d .GetException a x)
    (hnames : E.names = names.names)
    (lowered : instrExt names f base entry ins link resume = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (symOperands ins) syms)
    (hm : (instrSym ar f ins syms).2.kind = .unsupported)
    (rr : RecipeR ar (recipe f ins syms) ar' r) :
    InstrSound runtime p s f base entry ar' E syms r row := by
  cases ins
  case BoxI64 dst src =>
    have ops : ArgsDenote ar E entry s.frame.regs [src] syms := operands
    obtain ⟨sa, rfl, da⟩ := one_sym ops
    have hl := instr_of_instrExt nc rfl rfl lowered
    have hrow : instr f base entry (.BoxI64 dst src) link =
        some (.prim ⟨.boxI64, [operand entry src], [slot entry dst], none⟩) := rfl
    rw [hrow, Option.some.injEq] at hl
    subst hl
    simp only [recipe, extRecipe, baseRecipe] at rr
    split at rr
    · obtain ⟨i, rfl, dsym⟩ := recipe_pure_denote E rr wf
        ⟨⟨rfl, inArena sa (by simp), trivial⟩, rfl⟩ bound
      exact sound_boxI64 runtime p s da (by simpa [arg] using dsym)
    · exact sound_unsupported runtime p s rr.2
  case UnboxI64 dst src e =>
    have ops : ArgsDenote ar E entry s.frame.regs [src] syms := operands
    obtain ⟨sa, rfl, da⟩ := one_sym ops
    have hl := instr_of_instrExt nc rfl rfl lowered
    unfold instr at hl
    unfold_c2f continuation at hl
    unfold_c2f operation at hl
    cases hblk : f.blocks.val[e.val]? with
    | none => simp [hblk] at hl
    | some blk =>
      by_cases hp : blk.params.val = []
      · simp only [hblk, hp, List.isEmpty_nil, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, if_true, Option.some.injEq] at hl
        subst hl
        simp only [recipe, extRecipe, baseRecipe] at rr
        split at rr
        · have sa_lt := inArena sa (by simp)
          obtain ⟨i, j, rfl, dsym, dfl⟩ := recipe_fallible_denote E rr wf
            ⟨⟨rfl, sa_lt, trivial⟩, rfl, _, _, _, rfl, ⟨rfl, sa_lt, trivial⟩⟩ bound
          exact sound_unboxI64 runtime p s da (by simpa [arg] using dsym) (by simpa [arg] using dfl)
        · exact sound_unsupported runtime p s rr.2
      · simp [hblk, hp] at hl
  case ConstSmall dst n =>
    simp only [recipe, extRecipe, baseRecipe] at rr
    split at rr
    · exfalso; simp_all [instrSym, pureDef, InstrSym.other, arg, hasType_iff, valType]
    · split at rr
      · exfalso; simp_all [instrSym, pureDef, InstrSym.other, arg, hasType_iff, valType]
      · split at rr
        · rename_i hb
          exfalso
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
          obtain ⟨ht, h01⟩ := hb
          have hty := (hasType_iff f dst .Bool).mp ht
          rcases h01 with h0 | h1
          · simp [instrSym, pureDef, valType, hty, h0] at hm
          · have h0 : n.val ≠ 0 := by omega
            simp [instrSym, pureDef, valType, hty, h0, h1] at hm
        · exact sound_unsupported runtime p s rr.2
  case Send d a b c =>
    simp only [recipe] at rr
    obtain ⟨rfl, rfl⟩ := rr
    exact sound_effect_barrier runtime p s (Or.inr (Or.inl ⟨a, b, c, rfl⟩)) lowered operands
  case MakeFun d i fr =>
    simp only [recipe] at rr
    obtain ⟨rfl, rfl⟩ := rr
    exact sound_effect_barrier runtime p s (Or.inr (Or.inr (Or.inl ⟨i, fr, rfl⟩))) lowered operands
  case CallApply d m fn xs exc =>
    cases exc with
    | none =>
      simp only [recipe] at rr
      obtain ⟨rfl, rfl⟩ := rr
      exact sound_effect_barrier runtime p s (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, fn, xs, rfl⟩)))) lowered operands
    | some e =>
      simp only [recipe, extRecipe, baseRecipe] at rr
      exact sound_unsupported runtime p s rr.2
  case CallFun d fn xs exc =>
    cases exc with
    | none =>
      simp only [recipe] at rr
      obtain ⟨rfl, rfl⟩ := rr
      exact sound_effect_barrier runtime p s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fn, xs, rfl⟩))))) lowered operands
    | some e =>
      simp only [recipe, extRecipe, baseRecipe] at rr
      exact sound_unsupported runtime p s rr.2
  case CallBif d m fn xs exc =>
    cases exc with
    | none =>
      simp only [recipe] at rr
      obtain ⟨rfl, rfl⟩ := rr
      exact sound_effect_barrier runtime p s (Or.inl ⟨m, fn, xs, rfl⟩) lowered operands
    | some e =>
      simp only [recipe] at rr
      obtain ⟨rfl, rfl⟩ := rr
      unfold InstrSound
      trivial
  case MakeTuple dst elems stackAlloc =>
    have ops : ArgsDenote ar E entry s.frame.regs elems.val syms := operands
    have hl := instr_of_instrExt nc rfl rfl lowered
    have hrow : instr f base entry (.MakeTuple dst elems stackAlloc) link =
        some (.prim ⟨.makeTuple, elems.val.map (operand entry), [slot entry dst], none⟩) := rfl
    rw [hrow, Option.some.injEq] at hl
    subst hl
    simp only [recipe, extRecipe, baseRecipe] at rr
    split at rr
    · obtain ⟨i, R, rfl⟩ := rr
      have lenEq : syms.length = elems.val.length := ops.length_eq.symm
      have okl : (listTree syms).Ok ar.length := listTree_ok inArena
      have ok : (STree.op 14 (.leaf (.int (UScalar.hcast .I64 (alloc.vec.Vec.len elems)).val))
          (listTree syms)).Ok ar.length := ⟨rfl, trivial, okl⟩
      -- the element count fits: the chain's links are distinct arena entries
      have small : syms.length < 2 ^ 63 := by
        by_cases hs : syms = []
        · simp [hs]
        · have lt : syms.length ≤ ar'.length := by
            obtain ⟨ia, ib, arA, arB, parts, r⟩ := realized_op_inv R
            have := r.pre.length_le
            rcases parts with ⟨ra, rb⟩ | ⟨rb, ra⟩
            · obtain ⟨p1, wf1, -, -⟩ := realized_basic ra wf trivial
              have := (realized_prefix rb).length_le
              obtain ⟨l1, l2⟩ := realized_listTree_len rb wf1 (okl.mono p1.length_le) hs (by omega)
              omega
            · have := (realized_prefix ra).length_le
              obtain ⟨l1, l2⟩ := realized_listTree_len rb wf okl hs (by omega)
              omega
          unfold NONE at bound
          omega
      have hn : (UScalar.hcast .I64 (alloc.vec.Vec.len elems)).val = (syms.length : Int) := by
        rw [hcast_usize (by simp [alloc.vec.Vec.len_val]; omega)]
        simp [alloc.vec.Vec.len_val, lenEq]
      have dsym := realized_denote_after E R (List.prefix_refl _) wf ok rfl bound
      exact sound_makeTuple runtime p s (mapM_read_of_argsDenote ops) hn.symm dsym
    · exact sound_unsupported runtime p s rr.2
  case MakeCons dst hd tl =>
    have ops : ArgsDenote ar E entry s.frame.regs [hd, tl] syms := operands
    obtain ⟨sa, sb, rfl, da, db⟩ := two_syms ops
    have hl : instrExt names f base entry (.MakeCons dst hd tl) link resume =
        some (.ext (.primitive .makeCons [operand entry hd, operand entry tl] [slot entry dst] none)) := by
      simp [instrExt, callEdge, instr]
    rw [hl, Option.some.injEq] at lowered
    subst lowered
    simp only [recipe, extRecipe, baseRecipe] at rr
    split at rr
    · obtain ⟨i, rfl, dsym⟩ := recipe_pure_denote E rr wf
        ⟨⟨rfl, inArena sa (by simp), inArena sb (by simp)⟩, rfl⟩ bound
      exact sound_makeCons runtime p s da db (by simpa [arg] using dsym)
    · exact sound_unsupported runtime p s rr.2
  case Prim dsts op pargs fl =>
    obtain ⟨dl, hdl⟩ : ∃ l, dsts.val = l := ⟨_, rfl⟩
    obtain ⟨pl, hpl⟩ : ∃ l, pargs.val = l := ⟨_, rfl⟩
    have ops : ArgsDenote ar E entry s.frame.regs pl syms := by rw [← hpl]; exact operands
    cases op
    case FloatBox =>
      simp only [recipe] at rr
      cases fl with
      | some _ => simp at rr; exact sound_unsupported runtime p s rr.2
      | none =>
        by_cases hlen : dsts.val.length = 1
        · simp only [Option.isNone_none, hlen, decide_true, Bool.and_self, ↓reduceIte] at rr
          obtain ⟨rfl, rfl⟩ := rr
          obtain ⟨dst, hd⟩ := List.length_eq_one_iff.mp hlen
          simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
            Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
          subst lowered
          exact float_effect_ok runtime p s hd rfl operands
        · simp [hlen] at rr; exact sound_unsupported runtime p s rr.2
    case TypeTest t =>
      simp only [recipe, extRecipe, baseRecipe, hdl, hpl] at rr
      cases fl <;> rcases dl with _ | ⟨dst, _ | ⟨d2, dl⟩⟩ <;>
        rcases pl with _ | ⟨q, _ | ⟨q2, pl⟩⟩ <;> simp only at rr
      all_goals first | exact sound_unsupported runtime p s rr.2 | skip
      all_goals (split at rr <;> (try simp only at rr) <;>
        (try exact sound_unsupported runtime p s rr.2))
      rename_i hc
      obtain ⟨sa, rfl, da⟩ := one_sym ops
      have ha := inArena sa (by simp)
      have ok : RecipeOk ar.length (.pure dst (boxT (hasType f dst .Term)
          (.op (100 + typeTestCode t) (.sym sa) .absent))) := by
        cases hasType f dst .Term <;> simp [RecipeOk, boxT, STree.Ok, STree.isAbsent, ha]
      obtain ⟨i, rfl, dsym⟩ := recipe_pure_denote E (by simpa [arg] using rr) wf ok bound
      rw [eval_typeTestTree, da] at dsym
      have lane : f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term := by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rcases hc.1 with h | h
        · exact Or.inl ((hasType_iff _ _ _).mp h)
        · exact Or.inr ((hasType_iff _ _ _).mp h)
      exact typeTest_sound runtime p s hdl hpl lane lowered dsym
    case TestArity k =>
      simp only [recipe, extRecipe, baseRecipe, hdl, hpl] at rr
      cases fl <;> rcases dl with _ | ⟨dst, _ | ⟨d2, dl⟩⟩ <;>
        rcases pl with _ | ⟨q, _ | ⟨q2, pl⟩⟩ <;> simp only at rr
      all_goals first | exact sound_unsupported runtime p s rr.2 | skip
      all_goals (split at rr <;> (try simp only at rr) <;>
        (try exact sound_unsupported runtime p s rr.2))
      rename_i hc
      obtain ⟨sa, rfl, da⟩ := one_sym ops
      have ha := inArena sa (by simp)
      have ok : RecipeOk ar.length (.pure dst (boxT (hasType f dst .Term)
          (.op 10 (.sym sa) (.leaf (.int (UScalar.hcast .I64 k).val))))) := by
        cases hasType f dst .Term <;> simp [RecipeOk, boxT, STree.Ok, STree.isAbsent, ha, IsLeafNode]
      obtain ⟨i, rfl, dsym⟩ := recipe_pure_denote E (by simpa [arg] using rr) wf ok bound
      rw [eval_arityTree, da] at dsym
      have lane : f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term := by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rcases hc.1 with h | h
        · exact Or.inl ((hasType_iff _ _ _).mp h)
        · exact Or.inr ((hasType_iff _ _ _).mp h)
      exact testArity_sound runtime p s hdl hpl lane lowered dsym
    case IsTaggedTuple arity tag =>
      simp only [recipe, extRecipe, baseRecipe, hdl, hpl] at rr
      cases fl <;> rcases dl with _ | ⟨dst, _ | ⟨d2, dl⟩⟩ <;>
        rcases pl with _ | ⟨q, _ | ⟨q2, pl⟩⟩ <;> simp only at rr
      all_goals first | exact sound_unsupported runtime p s rr.2 | skip
      all_goals (split at rr <;> (try simp only at rr) <;>
        (try exact sound_unsupported runtime p s rr.2))
      rename_i hc
      obtain ⟨sa, rfl, da⟩ := one_sym ops
      have ha := inArena sa (by simp)
      have ok : RecipeOk ar.length (.pure dst (boxT (hasType f dst .Term)
          (.op 11 (.sym sa) (.leaf (.int (tagWord arity tag)))))) := by
        cases hasType f dst .Term <;> simp [RecipeOk, boxT, STree.Ok, STree.isAbsent, ha, IsLeafNode]
      obtain ⟨i, rfl, dsym⟩ := recipe_pure_denote E (by simpa [arg] using rr) wf ok bound
      rw [eval_taggedTree, da] at dsym
      have lane : f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term := by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rcases hc.1 with h | h
        · exact Or.inl ((hasType_iff _ _ _).mp h)
        · exact Or.inr ((hasType_iff _ _ _).mp h)
      exact taggedTuple_sound runtime p s hdl hpl lane lowered dsym
    case Cmp c =>
      simp only [recipe, extRecipe, baseRecipe, hdl, hpl] at rr
      cases fl <;> rcases dl with _ | ⟨dst, _ | ⟨d2, dl⟩⟩ <;>
        rcases pl with _ | ⟨q, _ | ⟨q2, _ | ⟨q3, pl⟩⟩⟩ <;> simp only at rr
      all_goals first | exact sound_unsupported runtime p s rr.2 | skip
      all_goals (split at rr <;> (try simp only at rr) <;>
        (try exact sound_unsupported runtime p s rr.2))
      rename_i hc
      obtain ⟨sa, sb, rfl, da, db⟩ := two_syms ops
      have ha := inArena sa (by simp)
      have hb := inArena sb (by simp)
      have ok : RecipeOk ar.length (.pure dst (boxT (hasType f dst .Term)
          (.op (200 + cmpCode c) (.sym sa) (.sym sb)))) := by
        cases hasType f dst .Term <;> simp [RecipeOk, boxT, STree.Ok, STree.isAbsent, ha, hb]
      obtain ⟨i, rfl, dsym⟩ := recipe_pure_denote E (by simpa [arg] using rr) wf ok bound
      rw [eval_cmpTree, da, db] at dsym
      have lane : f.val_types.val[dst.val]? = some .Bool ∨ f.val_types.val[dst.val]? = some .Term := by
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
        rcases hc.1 with h | h
        · exact Or.inl ((hasType_iff _ _ _).mp h)
        · exact Or.inr ((hasType_iff _ _ _).mp h)
      exact cmp_sound runtime p s hnames hdl hpl lane lowered dsym
    case FloatUnbox =>
      cases fl with
      | none => exact floatUnbox_none_sound runtime p s lowered operands rr
      | some e => exact floatUnbox_some_sound runtime p s wf bound inArena nc lowered operands rr
    case UpdateRecord sz idxs ip =>
      simp only [recipe] at rr
      split at rr
      · rename_i hcond
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hcond
        obtain ⟨rfl, hlen⟩ := hcond
        obtain ⟨d, hd⟩ := len1 hlen
        obtain ⟨rfl, rfl⟩ := rr
        simpa [hd] using sound_effect_barrier runtime p s
          (.inr (.inr (.inr (.inr (.inr ⟨dsts, sz, idxs, ip, pargs, rfl, hd⟩))))) lowered
          (by simpa [instrOperands, hpl] using ops)
      · exact sound_unsupported runtime p s rr.2
    case IsFunctionArity =>
      simp only [recipe] at rr
      split at rr
      · rename_i h
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
        obtain ⟨rfl, hlen⟩ := h
        rw [hdl] at hlen
        obtain ⟨dst, hd⟩ := List.length_eq_one_iff.mp hlen
        obtain ⟨rfl, rfl⟩ := rr
        cases hbx : boolRep f [dst] with
        | none =>
          simp [instrExt, callEdge, instr, prim, primExt, testPrim, hbx,
            Internal.continuation, hdl, hd] at lowered
        | some boxed =>
          have hl : instrExt names f base entry (.Prim dsts .IsFunctionArity pargs none)
              link resume = some (.ext (.primitive (.test (.typeTest .functionArity) boxed)
                (pl.map (operand entry)) [slot entry dst] none)) := by
            simp [instrExt, callEdge, instr, prim, primExt, testPrim, hbx,
              primitiveBlock, lowerPrimitive, Internal.continuation, hdl, hpl, hd]
          rw [hl, Option.some.injEq] at lowered
          subst lowered
          exact ⟨pl.map (operand entry), by simp [effectArgs, hdl, hd],
            mapM_read_of_argsDenote ops⟩
      · exact sound_unsupported runtime p s rr.2
    case GetException => exact absurd rfl (np.2 dsts pargs fl)
    case ReRaise => exact absurd rfl (np.1 dsts pargs fl)
    case HasMapFields =>
      simp only [recipe] at rr
      cases fl with
      | some _ => simp at rr; exact sound_unsupported runtime p s rr.2
      | none =>
        by_cases hlen : dsts.val.length = 1
        · simp only [Option.isNone_none, hlen, decide_true, Bool.and_self, ↓reduceIte] at rr
          obtain ⟨rfl, rfl⟩ := rr
          obtain ⟨dst, hdl⟩ := List.length_eq_one_iff.mp hlen
          simp [instrExt, callEdge, instr, testPrim, prim, primExt, primitiveWithOperands,
            Internal.continuation, primitiveBlock, lowerPrimitive, boolRep, boxResult, boxedFor,
            rawFailure, hdl] at lowered
          cases hty : f.val_types.val[dst.val]? with
          | none => simp [hty] at lowered
          | some vt =>
            cases vt <;> simp [hty] at lowered
            all_goals (subst lowered; exact ⟨pargs.val.map (operand entry), by simp [effectArgs, hdl],
              mapM_read_of_argsDenote operands⟩)
        · simp [hlen] at rr; exact sound_unsupported runtime p s rr.2
    case MapGetElements =>
      simp only [recipe] at rr
      by_cases hlen : 2 ≤ pargs.val.length ∧ dsts.val.length = pargs.val.length - 1
      · simp only [hlen, decide_true, ↓reduceIte] at rr
        cases fl with
        | some e =>
          obtain ⟨rfl, rfl⟩ := rr
          unfold InstrSound; trivial
        | none =>
          obtain ⟨rfl, rfl⟩ := rr
          simp [instrExt, callEdge, instr, testPrim, prim, primExt, primitiveWithOperands,
            Internal.continuation, primitiveBlock, lowerPrimitive, boolRep, boxResult, boxedFor,
            rawFailure] at lowered
          subst lowered
          exact ⟨pargs.val.map (operand entry), by simp [effectArgs, Function.comp_def],
            mapM_read_of_argsDenote operands⟩
      · simp [hlen] at rr; exact sound_unsupported runtime p s rr.2
    case MapPutAssoc =>
      simp only [recipe] at rr
      cases fl with
      | some _ => simp at rr; exact sound_unsupported runtime p s rr.2
      | none =>
        by_cases hlen : dsts.val.length = 1
        · simp only [Option.isNone_none, hlen, decide_true, Bool.and_self, ↓reduceIte] at rr
          obtain ⟨rfl, rfl⟩ := rr
          obtain ⟨dst, hdl⟩ := List.length_eq_one_iff.mp hlen
          simp [instrExt, callEdge, instr, testPrim, prim, primExt, primitiveWithOperands,
            Internal.continuation, primitiveBlock, lowerPrimitive, boolRep, boxResult, boxedFor,
            rawFailure, hdl] at lowered
          subst lowered
          exact ⟨pargs.val.map (operand entry), by simp [effectArgs, hdl],
            mapM_read_of_argsDenote operands⟩
        · simp [hlen] at rr; exact sound_unsupported runtime p s rr.2
    case MapPutExact =>
      simp only [recipe] at rr
      cases fl with
      | some _ => simp at rr; exact sound_unsupported runtime p s rr.2
      | none =>
        by_cases hlen : dsts.val.length = 1
        · simp only [Option.isNone_none, hlen, decide_true, Bool.and_self, ↓reduceIte] at rr
          obtain ⟨rfl, rfl⟩ := rr
          obtain ⟨dst, hdl⟩ := List.length_eq_one_iff.mp hlen
          simp [instrExt, callEdge, instr, testPrim, prim, primExt, primitiveWithOperands,
            Internal.continuation, primitiveBlock, lowerPrimitive, boolRep, boxResult, boxedFor,
            rawFailure, hdl] at lowered
          subst lowered
          exact ⟨pargs.val.map (operand entry), by simp [effectArgs, hdl],
            mapM_read_of_argsDenote operands⟩
        · simp [hlen] at rr; exact sound_unsupported runtime p s rr.2
    case FloatFromTerm =>
      simp only [recipe] at rr
      cases fl with
      | some _ => simp at rr; exact sound_unsupported runtime p s rr.2
      | none =>
        by_cases hlen : dsts.val.length = 1
        · simp only [Option.isNone_none, hlen, decide_true, Bool.and_self, ↓reduceIte] at rr
          obtain ⟨rfl, rfl⟩ := rr
          obtain ⟨dst, hd⟩ := List.length_eq_one_iff.mp hlen
          simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
            Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
          subst lowered
          exact float_effect_ok runtime p s hd rfl operands
        · simp [hlen] at rr; exact sound_unsupported runtime p s rr.2
    case FloatArith fop =>
      simp only [recipe] at rr
      cases fl with
      | some _ => simp at rr; exact sound_unsupported runtime p s rr.2
      | none =>
        by_cases hlen : dsts.val.length = 1
        · simp only [Option.isNone_none, hlen, decide_true, Bool.and_self, ↓reduceIte] at rr
          obtain ⟨rfl, rfl⟩ := rr
          obtain ⟨dst, hd⟩ := List.length_eq_one_iff.mp hlen
          cases fop with
          | Add =>
            simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
            subst lowered
            exact float_effect_ok runtime p s hd rfl operands
          | Sub =>
            simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
            subst lowered
            exact float_effect_ok runtime p s hd rfl operands
          | Mul =>
            simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
            subst lowered
            exact float_effect_ok runtime p s hd rfl operands
          | Div =>
            simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
            subst lowered
            exact float_effect_ok runtime p s hd rfl operands
          | Neg =>
            simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
            subst lowered
            exact float_effect_ok runtime p s hd rfl operands
          | Sqrt =>
            simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, primitiveBlock, lowerPrimitive, rawFailure, hd] at lowered
        · simp [hlen] at rr; exact sound_unsupported runtime p s rr.2
    case NifStart =>
      simp only [recipe] at rr
      cases fl with
      | some _ => simp at rr; exact sound_unsupported runtime p s rr.2
      | none =>
        by_cases hlen : dsts.val.length = 1
        · simp only [Option.isNone_none, hlen, decide_true, Bool.and_self, ↓reduceIte] at rr
          obtain ⟨rfl, rfl⟩ := rr
          obtain ⟨dst, hd⟩ := List.length_eq_one_iff.mp hlen
          rcases hpl : pargs.val with _ | ⟨modId, _ | ⟨funId, _ | ⟨arityId, _ | ⟨_, _⟩⟩⟩⟩
          · simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, hpl, hd] at lowered
          · simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, hpl, hd] at lowered
          · simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, hpl, hd] at lowered
          · cases hbx : boolRep f [dst] with
            | none =>
              simp [instrExt, callEdge, instr, prim, primExt, hbx,
                Internal.continuation, hpl, hd] at lowered
            | some boxed =>
              have hl : instrExt names f base entry (.Prim dsts .NifStart pargs none)
                  link resume = some (.ext (.nifStart (operand entry modId) (operand entry funId)
                    (operand entry arityId) (((nifArgs f [dst]).getD entry).map (operand entry))
                    [slot entry dst] boxed)) := by
                simp [instrExt, callEdge, instr, prim, primExt, hbx,
                  Internal.continuation, hpl, hd]
              rw [hl, Option.some.injEq] at lowered
              subst lowered
              exact ⟨[operand entry modId, operand entry funId, operand entry arityId],
                by simp [effectArgs, hd],
                by simpa [symOperands, instrOperands, hpl] using mapM_read_of_argsDenote operands⟩
          · simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands,
              Internal.continuation, hpl, hd] at lowered
        · simp [hlen] at rr; exact sound_unsupported runtime p s rr.2
    all_goals first
      | (
          simp only [recipe, extRecipe, baseRecipe] at rr
          first
          | exact sound_unsupported runtime p s rr.2
          | ((repeat' split at rr) <;> first
              | exact sound_unsupported runtime p s rr.2
              | (exfalso; simp_all [instrSym, pureDef, InstrSym.other, arg, hasType_iff, valType]; done)))
  all_goals first
    | (
      simp only [recipe, extRecipe, baseRecipe] at rr
      first
      | exact sound_unsupported runtime p s rr.2
      | ((repeat' split at rr) <;> first
          | exact sound_unsupported runtime p s rr.2
          | (obtain ⟨rfl, rfl⟩ := rr; unfold InstrSound; trivial)
          | (exfalso; simp_all [instrSym, pureDef, InstrSym.other, arg, hasType_iff, valType]; done)))

/-- **Rule 8, instructions.** `InstrSymR` is sound against the `CoreToFullSsa` row of the same
instruction, lowered by `instrExt` (the lowering the Route B checker relates, `CertRows.instrExt_row`). `np`: the two
exception primitives are effects whose operands and results are no terms; their rows are the barrier's (rule 6). -/
theorem instrSymR_sound (runtime : Runtime World) (p : Program) (s : State World)
    {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId} {link : Link}
    {resume : Option Edge} {ins : ssa.SsaInstr} {row : Block} {ar ar' : Arena} {E : Env} {syms : List Nat}
    {r : InstrSym}
    (wf : ar.WF) (bound : ar'.length < NONE) (room : ar.length + 4 < NONE)
    (inArena : ∀ a ∈ syms, a < ar.length)
    (nc : NoCaughtEdge f base ins)
    (np : (∀ d a x, ins ≠ .Prim d .ReRaise a x) ∧ ∀ d a x, ins ≠ .Prim d .GetException a x)
    (lowered : instrExt names f base entry ins link resume = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (symOperands ins) syms)
    (literals : E.literal = link.literal)
    (hnames : E.names = names.names)
    (rel : InstrSymR ar f ins syms ar' r) :
    InstrSound runtime p s f base entry ar' E syms r row := by
  obtain ⟨pre, k | rr⟩ := rel
  · unfold InstrSound
    rw [k]
    trivial
  · by_cases hb : (∃ d m fn xs, ins = .CallBif d m fn xs none) ∨ (∃ d a b c, ins = .Send d a b c) ∨
        (∃ d i fr, ins = .MakeFun d i fr) ∨ (∃ d m fn xs, ins = .CallApply d m fn xs none) ∨
        ∃ d fn xs, ins = .CallFun d fn xs none
    · rcases hb with ⟨d, m, fn, xs, rfl⟩ | ⟨d, a, b, c, rfl⟩ | ⟨d, i, fr, rfl⟩ | ⟨d, m, fn, xs, rfl⟩ |
        ⟨d, fn, xs, rfl⟩
      · obtain ⟨rfl, rfl⟩ := rr
        exact sound_effect_barrier runtime p s (Or.inl ⟨m, fn, xs, rfl⟩) lowered operands
      · obtain ⟨rfl, rfl⟩ := rr
        exact sound_effect_barrier runtime p s (Or.inr (Or.inl ⟨a, b, c, rfl⟩)) lowered operands
      · obtain ⟨rfl, rfl⟩ := rr
        exact sound_effect_barrier runtime p s (Or.inr (Or.inr (Or.inl ⟨i, fr, rfl⟩))) lowered operands
      · obtain ⟨rfl, rfl⟩ := rr
        exact sound_effect_barrier runtime p s (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, fn, xs, rfl⟩)))) lowered operands
      · obtain ⟨rfl, rfl⟩ := rr
        exact sound_effect_barrier runtime p s (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fn, xs, rfl⟩))))) lowered operands
    · by_cases hx : ∃ d m fn xs e, ins = .CallBif d m fn xs (some e)
      · obtain ⟨d, m, fn, xs, e, rfl⟩ := hx
        obtain ⟨rfl, rfl⟩ := rr
        unfold InstrSound
        trivial
      by_cases hm : (instrSym ar f ins syms).2.kind = .unsupported
      · -- rows the mirror does not cover: `Prim` tests / floats, tuples, cons, boxing
        exact sound_new_rows runtime p s wf bound inArena nc np hnames lowered operands hm rr
      · obtain ⟨np, hce, nx, nb, ns, nm, na, nf, nd⟩ := mirror_shape hm
        rw [mirror_operands hm] at operands
        rw [recipe_base np nb ns nm na nf nd] at rr
        have room' : ar.length < NONE := by omega
        have sound := instrSym_sound runtime p s wf room' inArena
          (instr_of_instrExt nc hce nx lowered) operands literals
        exact instrSound_transfer runtime p s (mirror_realizes hm) rr wf
          (mirror_ok hm operands inArena) (by have := @mirror_length ar f ins syms; omega) bound sound

end BeamcProofs.SsaSym.Ext
