import BeamcProofs.Opt.FullPassSound.Fold.ReferenceFacts
import BeamcProofs.Opt.FullPassSound.Fold.FactMaterialization
import BeamcProofs.SsaSym.Denote
import BeamcProofs.SsaSym.Typed
/-!
# Route B, N4: rewriting by facts

The normalizer's only fact-dependent rule (`norm::by_fact`) reads the fact table `fx` that
passed `facts::check`. This file states what a checked table gives about the values an
environment `E` assigns to SSA values (`FactsHold`), and the three consequences the rule uses:

* **constant materialization** — a `Term` or `I64` value whose fact is a singleton equals that
  constant (`by_fact_const`, from `Fold.singleton_from_fact`); it needs the value to have the
  representation of its type (`TypedEnv`, an explicit premise until the Route B
  register-typing invariant discharges it);
* **branch folding** — a value whose fact is one atom is that atom (`by_fact_atom`); a raw
  boolean condition is decided by it (`by_fact_bool`), and `condBr` then takes the selected edge
  (`condBr_decided`);
* **exit removal** — a checked `I64` operation whose operand facts bound the result inside
  `Int64` does not fail (`by_fact_no_overflow`) and gives the wrapping row's value
  (`by_fact_wrap_eq`), and a `Term` operation on two integers does
  not fail (`term_arith_no_fail`).

`FactsHold` comes from the semantic certificate of the checked table (`Fold.ValueFacts` over
`ReferenceSlotValues`, which `CheckedFactTable` / `checked_activation_value_facts` provide)
at a reachable reference state, for an environment reading SSA values from the state's
registers where they are in scope (`factsHold_of_reference`).
-/

namespace BeamcProofs.RouteB

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.SsaSym
open BeamcProofs.Opt.FullPassSound.Fold (ValueFacts ReferenceSlotValues factValue MaterializationRep
  singleton_from_fact)
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceFunctionCode ReachableReferenceRun
  ReferenceValueInScope)
open BeamcProofs.Opt.FullPassSound (ProgramReachable)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand)
open FactsProofs (gamma)

/-- The facts of `table` hold of the values `E` gives SSA values. -/
def FactsHold (table : List witness.ValFact) (E : Env) : Prop :=
  ∀ v fact x, table[v]? = some fact → E.val v = some x → gamma fact (factValue x)

/-- **Where `FactsHold` comes from.** At a reachable reference state, an environment that reads
every SSA value it defines from the state's registers, where that value is in scope, satisfies
the facts of the checked table. -/
theorem factsHold_of_reference {program : Program} {f : ssa.SsaFunction} {base : Nat}
    {code : ReferenceFunctionCode program f base} {runtime : Runtime World} {fi : Usize}
    {facts : opt.facts.Facts} {table : alloc.vec.Vec witness.ValFact}
    (known : ValueFacts (ReferenceSlotValues code runtime fi) facts.vals)
    (stored : facts.vals.val[fi.val]? = some table)
    {state : State World} {initial : Process World} {args : List FullVal}
    {callers : List Continuation}
    (reachable : ProgramReachable runtime program state)
    (history : ReachableReferenceRun code.cfg runtime program initial args callers state)
    {E : Env}
    (env : ∀ v x, E.val v = some x → ∃ id : ssa.ValId, id.val = v ∧
      ReferenceValueInScope code id state.frame.point.pc ∧
      (operand code.entry.params.val id).read state.frame.regs = some x) :
    FactsHold table.val E := by
  intro v fact x at_v read
  obtain ⟨id, rfl, scope, regs⟩ := env v x read
  exact known stored at_v ⟨rfl, id, initial, args, callers, state, rfl, reachable, history, scope, regs⟩

/-- Every value `E` gives an SSA value of `f` has the representation of its `val_types` type.
A premise of `by_fact_const`. It is discharged by the shared register-typing invariant
`SsaSym.RegsTyped` (`typedEnv_of_regsTyped`), which the core typing theorem establishes at
reachable states. -/
def TypedEnv (f : ssa.SsaFunction) (E : Env) : Prop :=
  ∀ (v : ssa.ValId) x, E.val v.val = some x → TypedVal f v x

/-- `TypedEnv` from the shared register-typing predicate (`SsaSym.RegsTyped`), for an
environment that reads its values from the registers. -/
theorem typedEnv_of_regsTyped {f : ssa.SsaFunction} {entry : List ssa.ValId}
    {regs : RegFile} {E : Env} (typed : RegsTyped f entry regs)
    (env : ∀ (v : ssa.ValId) x, E.val v.val = some x →
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.operand entry v).read regs = some x) :
    TypedEnv f E :=
  fun v x read => typed v x (env v x read)

section Rules

variable {table : List witness.ValFact} {E : Env}

/-- **Constant materialization.** An `I64` value, or a `Term` value with a `SmallInt` fact, whose
fact the materializer reads as the singleton `c` (`singletonValue`) is `c`. A `Term` value with an
`Atom` fact may be the raw boolean of that atom (`ReprOf .Term` admits `.bool`); see
`by_fact_atom`. -/
theorem by_fact_const (hold : FactsHold table E) {f : ssa.SsaFunction} (typed : TypedEnv f E)
    {v : ssa.ValId} {fact : witness.ValFact} {c x : FullVal} (at_v : table[v.val]? = some fact)
    (single : BeamcProofs.Opt.Extracted.CoreToFullSsa.singletonValue f v fact = some c)
    (kind : (f.val_types.val[v.val]? = some .Term ∧ ∃ lo hi, fact = .SmallInt lo hi) ∨
      f.val_types.val[v.val]? = some .I64)
    (read : E.val v.val = some x) : x = c := by
  have realized := hold _ _ _ at_v read
  obtain ⟨t, ht, rep⟩ := typed v x read
  have hx : (∃ n, x = .int n) ∨ (∃ a, x = .atom a) ∨ (∃ n, x = .i64 n) ∨ (∃ b, x = .bool b) := by
    cases x
    case int n => exact .inl ⟨n, rfl⟩
    case atom a => exact .inr (.inl ⟨a, rfl⟩)
    case i64 n => exact .inr (.inr (.inl ⟨n, rfl⟩))
    case bool b => exact .inr (.inr (.inr ⟨b, rfl⟩))
    all_goals (cases fact <;> simp [factValue, gamma] at realized <;>
      simp [BeamcProofs.Opt.Extracted.CoreToFullSsa.singletonValue] at single)
  have rep' : MaterializationRep f v x := by
    rcases kind with ⟨k, lo, hi, rfl⟩ | k <;> unfold TyIs at ht <;> rw [k] at ht <;>
      cases Option.some.inj ht <;>
      rcases hx with ⟨n, rfl⟩ | ⟨a, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ <;>
      simp_all [ReprOf, MaterializationRep, factValue, gamma]
    cases b <;> simp_all
  exact singleton_from_fact single rep' realized

/-- **Branch folding.** A value whose fact is the atom `id` is that atom, or the raw boolean
of the same truth value. -/
theorem by_fact_atom (hold : FactsHold table E) {v : Nat} {id : Std.U32} {x : FullVal}
    (at_v : table[v]? = some (.Atom id)) (read : E.val v = some x) :
    x = .atom id.val ∨ (x = .bool false ∧ id.val = 0) ∨ (x = .bool true ∧ id.val = 1) := by
  have h := hold _ _ _ at_v read
  cases x with
  | atom a => left; simpa [factValue, gamma] using congrArg FullVal.atom (show a = id.val from h)
  | bool b =>
    cases b
    · right; left; exact ⟨rfl, by simpa [factValue, gamma] using h.symm⟩
    · right; right; exact ⟨rfl, by simpa [factValue, gamma] using h.symm⟩
  | _ => simp [factValue, gamma] at h

/-- A value whose fact is `SmallInt lo hi` lies in `[lo, hi]`, in either integer
representation. -/
theorem by_fact_range (hold : FactsHold table E) {v : Nat} {lo hi : Std.I64} {x : FullVal}
    (at_v : table[v]? = some (.SmallInt lo hi)) (read : E.val v = some x) :
    (∃ n, x = .int n ∧ lo.val ≤ n ∧ n ≤ hi.val) ∨
      (∃ n : Int64, x = .i64 n ∧ lo.val ≤ n.toInt ∧ n.toInt ≤ hi.val) := by
  have h := hold _ _ _ at_v read
  cases x with
  | int n => exact .inl ⟨n, rfl, h⟩
  | i64 n => exact .inr ⟨n, rfl, h⟩
  | bool b => cases b <;> simp [factValue, gamma] at h
  | _ => simp [factValue, gamma] at h

/-- **Exit removal, `I64`.** A checked `I64` operation (`OP_ADD_I64` / `OP_SUB_I64` /
`OP_MUL_I64`) on raw integers whose result stays inside `Int64` for every pair of operands
allowed by their facts does not fail. -/
theorem by_fact_no_overflow (hold : FactsHold table E) {o : Nat} {op : I64Op}
    (code : (o = 3 ∧ op = .add) ∨ (o = 4 ∧ op = .sub) ∨ (o = 12 ∧ op = .mul))
    {va vb : Nat} {la ha lb hb : Std.I64} {a b : Int64}
    (fa : table[va]? = some (.SmallInt la ha)) (fb : table[vb]? = some (.SmallInt lb hb))
    (ra : E.val va = some (.i64 a)) (rb : E.val vb = some (.i64 b))
    (bounded : ∀ x y : Int, la.val ≤ x → x ≤ ha.val → lb.val ≤ y → y ≤ hb.val →
      Int64.minValue.toInt ≤ op.eval x y ∧ op.eval x y ≤ Int64.maxValue.toInt) :
    failsOp o (.i64 a) (some (.i64 b)) = some false := by
  have ha' : la.val ≤ a.toInt ∧ a.toInt ≤ ha.val := hold _ _ _ fa ra
  have hb' : lb.val ≤ b.toInt ∧ b.toInt ≤ hb.val := hold _ _ _ fb rb
  have hin := bounded a.toInt b.toInt ha'.1 ha'.2 hb'.1 hb'.2
  rcases code with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [failsOp, opRow, pureEval, hin, and_self, ↓reduceIte]

/-- **Exit removal, the result.** Removing the exit turns a checked `I64` row into the wrapping one
(`OP_ADD_I64` → `OP_ADD_WRAP`, …; Front C's #996). Where the operand facts keep the result
inside `Int64`, both give the same value. -/
theorem by_fact_wrap_eq (hold : FactsHold table E) {o w : Nat} {op : I64Op}
    (code : (o = 3 ∧ w = 19 ∧ op = .add) ∨ (o = 4 ∧ w = 20 ∧ op = .sub) ∨
      (o = 12 ∧ w = 21 ∧ op = .mul))
    {va vb : Nat} {la ha lb hb : Std.I64} {a b : Int64}
    (fa : table[va]? = some (.SmallInt la ha)) (fb : table[vb]? = some (.SmallInt lb hb))
    (ra : E.val va = some (.i64 a)) (rb : E.val vb = some (.i64 b))
    (bounded : ∀ x y : Int, la.val ≤ x → x ≤ ha.val → lb.val ≤ y → y ≤ hb.val →
      Int64.minValue.toInt ≤ op.eval x y ∧ op.eval x y ≤ Int64.maxValue.toInt) :
    evalOp o (.i64 a) (some (.i64 b)) = evalOp w (.i64 a) (some (.i64 b)) := by
  have ha' : la.val ≤ a.toInt ∧ a.toInt ≤ ha.val := hold _ _ _ fa ra
  have hb' : lb.val ≤ b.toInt ∧ b.toInt ≤ hb.val := hold _ _ _ fb rb
  have hin := bounded a.toInt b.toInt ha'.1 ha'.2 hb'.1 hb'.2
  rcases code with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [evalOp, opRow, pureEval, hin, and_self, ↓reduceIte]

/-- **Exit removal, `Term`.** `Term` addition, subtraction and multiplication
(`OP_ADD_TERM` / `OP_SUB_TERM` / `OP_MUL_TERM`) of two boxed integers in the 64-bit range
do not fail (the result is a term, so no `system_limit`); with a `SmallInt` fact on a
`Term`-typed value, the value is a boxed integer in that range. R10: the 64-bit range premises
`ha` / `hb` are not instantiated: this theorem has no callers. -/
theorem term_arith_no_fail {o : Nat} (code : o = 1 ∨ o = 2 ∨ o = 13) (a b : Int)
    (ha : a.natAbs ≤ 2 ^ 63) (hb : b.natAbs ≤ 2 ^ 63) :
    failsOp o (.int a) (some (.int b)) = some false := by
  have fa : Spec.intFits (a + b) = true := Spec.intFits_op_of_bounded .add ha hb
  have fs : Spec.intFits (a - b) = true := Spec.intFits_op_of_bounded .sub ha hb
  have fm : Spec.intFits (a * b) = true := Spec.intFits_op_of_bounded .mul ha hb
  rcases code with rfl | rfl | rfl <;>
    simp [failsOp, opRow, pureEval, SsaSym.pureArith, mixedArithmetic, pureArithOutcome, fa, fs, fm]

/-- **Branch folding, raw condition.** A raw boolean whose fact is the atom `id` is
`id = 1` (`ATOM_TRUE = 1`). -/
theorem by_fact_bool (hold : FactsHold table E) {v : Nat} {id : Std.U32} {b : Bool}
    (at_v : table[v]? = some (.Atom id)) (read : E.val v = some (.bool b)) :
    b = decide (id.val = 1) := by
  have h := hold _ _ _ at_v read
  cases b <;> simp only [factValue, gamma] at h <;> simp [← h]

/-- A conditional branch on a condition that reads `b` takes the edge `b` selects. -/
theorem condBr_decided (runtime : Runtime World) (p : Program) (s : State World)
    (c : Operand) (yes no : Edge) {b : Bool} (read : c.read s.frame.regs = some (.bool b)) :
    execTerm runtime p s (.condBr c yes no) = execEdge runtime s (if b then yes else no) := by
  simp only [execTerm, read]

/-- A `Term` value whose fact is `SmallInt lo hi` is a boxed integer in `[lo, hi]`
(`by_fact_range` with `TypedEnv`); `term_arith_no_fail` then applies. -/
theorem by_fact_term_int (hold : FactsHold table E) {f : ssa.SsaFunction} (typed : TypedEnv f E)
    {v : ssa.ValId} {lo hi : Std.I64} {x : FullVal}
    (at_v : table[v.val]? = some (.SmallInt lo hi))
    (ty : f.val_types.val[v.val]? = some .Term) (read : E.val v.val = some x) :
    ∃ n, x = .int n ∧ lo.val ≤ n ∧ n ≤ hi.val := by
  rcases by_fact_range hold at_v read with h | ⟨n, rfl, _⟩
  · exact h
  · obtain ⟨t, ht, rep⟩ := typed v _ read
    unfold TyIs at ht
    rw [ty] at ht
    cases Option.some.inj ht
    simp [ReprOf] at rep

end Rules

end BeamcProofs.RouteB
