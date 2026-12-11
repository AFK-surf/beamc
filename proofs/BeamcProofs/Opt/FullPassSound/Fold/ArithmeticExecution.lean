import BeamcProofs.Opt.FullPassSound.Fold.ArithmeticTransfer
import BeamcProofs.Opt.FullPassSound.Fold.ReferenceRules

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec
open FactsProofs (gamma opInt)

/-- A successful reference integer operation computes the mathematical
expression represented by the fact transfer's real operands. -/
theorem factValue_arithmetic_result {op : I64Op} {primitive : Prim}
    {args : List FullVal} {value : FullVal}
    {runtime : Runtime World} {caller : Nat} {process : Process World}
    (shape : ArithmeticValues op primitive args value)
    (notWrap : primitive ≠ .wrapI64 op)
    (notMixed : ¬ (primitive = boxedArithmetic op ∧ ¬ ∃ x y, args = [.int x, .int y]))
    (actual : primitive.eval runtime caller process args = .values [value] process []) :
    ∃ left right,
      args.map factValue = [.int left, .int right] ∧
      factValue value = .int (opInt (i64ArithmeticCode op) left right) := by
  have select (left right : Int) : opInt (i64ArithmeticCode op) left right = op.eval left right := by
    cases op <;> rfl
  cases shape with
  | boxed left right _ =>
    exact ⟨left, right, rfl, by rw [select]; rfl⟩
  | mixed a b result notInts _ =>
    exact absurd ⟨rfl, fun ⟨x, y, same⟩ => notInts ⟨x, y, by simp_all⟩⟩ notMixed
  | fixnum left right _ =>
    exact ⟨left, right, rfl, by rw [select]; rfl⟩
  | raw left right =>
    let result := op.eval left.toInt right.toInt
    change (if Int64.minValue.toInt ≤ result ∧ result ≤ Int64.maxValue.toInt then
      PrimOutcome.values [.i64 (Int64.ofInt result)] process []
      else .failed ⟨.error, .atom atomBadarith, .nil⟩ process []) = _ at actual
    split at actual
    · rename_i fits
      have bounds : -(2 ^ 63 : Int) ≤ result ∧ result < 2 ^ 63 := by
        rw [Int64.toInt_minValue, Int64.toInt_maxValue] at fits
        change -(2 ^ 63 : Int) ≤ result ∧ result ≤ 2 ^ 63 - 1 at fits
        omega
      exact ⟨left.toInt, right.toInt, rfl, by
        change FactsProofs.V.int (Int64.ofInt result).toInt = _
        rw [Int64.toInt_ofInt_of_le bounds.1 bounds.2, select]⟩
    · cases actual
  | wrap => exact absurd rfl notWrap

/-- Arithmetic transfer applies the extracted fact rule to the actual
values consumed, including its checked-Term success range. -/
theorem reference_arithmetic_fact {op : I64Op} {primitive : Prim}
    {a b value : FullVal} {left right learned : witness.ValFact} {checkedTerm : Bool}
    {runtime : Runtime World} {caller : Nat} {process : Process World}
    (shape : ArithmeticValues op primitive [a, b] value)
    (actual : primitive.eval runtime caller process [a, b] = .values [value] process [])
    (holdsLeft : gamma left (factValue a)) (holdsRight : gamma right (factValue b))
    (checked : checkedTerm = true → ∃ z, factValue value = .int z ∧ fixMin ≤ z ∧ z ≤ fixMax)
    (computed : opt.facts.arith_fact (i64ArithmeticCode op) left right checkedTerm = ok learned)
    (rawWrap : primitive = .wrapI64 op → checkedTerm = false) :
    gamma learned (factValue value) := by
  have core : (∃ x y, [a, b].map factValue = [.int x, .int y] ∧
      factValue value = .int (opInt (i64ArithmeticCode op) x y)) → gamma learned (factValue value) := by
    rintro ⟨x, y, args, result⟩
    have coordinates : factValue a = .int x ∧ factValue b = .int y := by simpa only
      [List.map_cons, List.map_nil, List.cons.injEq, and_true] using args
    rw [coordinates.1] at holdsLeft
    rw [coordinates.2] at holdsRight
    rw [result]
    refine arith_fact_sound holdsLeft holdsRight ?_ computed
    intro tagged
    obtain ⟨z, writes, fits⟩ := checked tagged
    have equal := FactsProofs.V.int.inj (writes.symm.trans result)
    exact equal ▸ fits
  cases shape with
  | boxed l r fits =>
    exact core (factValue_arithmetic_result (.boxed l r fits) (by cases op <;> simp [boxedArithmetic])
      (fun ⟨_, no⟩ => no ⟨l, r, rfl⟩) actual)
  | fixnum l r fits =>
    exact core (factValue_arithmetic_result (.fixnum l r fits) (by simp)
      (fun ⟨same, _⟩ => by cases op <;> cases same) actual)
  | raw l r =>
    exact core (factValue_arithmetic_result (.raw l r) (by simp)
      (fun ⟨same, _⟩ => by cases op <;> cases same) actual)
  | mixed x y result notInts mixed =>
    -- Exit-free mixed arithmetic writes a float, and an informative fact
    -- needs integer ranges for both operands.
    obtain ⟨⟨bits, rfl⟩, numberLeft, numberRight⟩ := mixedFloat_some mixed
    have split := computed
    unfold opt.facts.arith_fact at split
    rw [BeamcProofs.Ssa.bind_eq_ok] at split
    obtain ⟨fact, tested, emitted⟩ := split
    cases fact with
    | some fact =>
      have operands := FactsProofs.arith_proven_small_operands (i64ArithmeticCode op) left right
      rw [tested, WP.spec_ok] at operands
      obtain ⟨⟨lo₁, hi₁, rfl⟩, ⟨lo₂, hi₂, rfl⟩⟩ := operands fact rfl
      exfalso
      cases a <;> simp only [numberDouble, Option.isSome_none, Bool.false_eq_true] at numberLeft <;>
        cases b <;> simp only [numberDouble, Option.isSome_none, Bool.false_eq_true] at numberRight <;>
        first
          | exact notInts ⟨_, _, rfl, rfl⟩
          | exact holdsLeft
          | exact holdsRight
    | none =>
      cases checkedTerm
      · cases Result.ok_injective emitted
        first | trivial | simp [gamma] | exact True.intro
      · obtain ⟨z, isInt, -⟩ := checked rfl
        simp [factValue] at isInt
  | wrap x y =>
    -- Exit-free arithmetic: the production rule learns a range only when the
    -- result is proven small, in which case wrapping does not change it.
    have unchecked := rawWrap rfl
    subst unchecked
    have split := computed
    unfold opt.facts.arith_fact at split
    rw [BeamcProofs.Ssa.bind_eq_ok] at split
    obtain ⟨fact, tested, emitted⟩ := split
    cases fact with
    | none =>
      cases Result.ok_injective emitted
      first | trivial | simp [gamma] | exact True.intro
    | some fact =>
      have eval := checked_i64_eval_of_facts op x y tested holdsLeft holdsRight runtime caller process
      exact core (factValue_arithmetic_result (.raw x y) (by simp)
        (fun ⟨same, _⟩ => by cases op <;> cases same) eval)

end BeamcProofs.Opt.FullPassSound.Fold
