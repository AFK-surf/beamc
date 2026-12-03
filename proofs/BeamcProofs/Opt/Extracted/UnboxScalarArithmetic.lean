import BeamcProofs.Opt.Extracted.SpecLoopSimulation
import BeamcProofs.Opt.FactsSound

namespace BeamcProofs.Opt.Extracted.UnboxScalar

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcCore.Opt.FactsProofs (opInt arith_interval_sound)

structure ArithmeticFacts (facts : opt.facts.Facts) (fi : Usize) (op : U8)
    (left right : ssa.ValId) where
  leftFact : witness.ValFact
  rightFact : witness.ValFact
  leftRange : I64 × I64
  rightRange : I64 × I64
  resultRange : I64 × I64
  leftValue : opt.facts.Facts.val facts fi left = ok leftFact
  rightValue : opt.facts.Facts.val facts fi right = ok rightFact
  leftInterval : opt.facts.int_range leftFact = ok (some leftRange)
  rightInterval : opt.facts.int_range rightFact = ok (some rightRange)
  resultInterval : opt.facts.arith_interval op leftRange rightRange = ok (some resultRange)

/-- Selection of arithmetic requires successful reads of both integer
ranges and a bounded result interval from the extracted facts code. -/
theorem arithmetic_facts {facts : opt.facts.Facts} {fi : Usize} {op : U8} {left right : ssa.ValId}
    (run : opt.unbox.arith facts fi op left right = ok (.Arith op left right)) :
    Nonempty (ArithmeticFacts facts fi op left right) := by
  unfold opt.unbox.arith at run
  obtain ⟨lf, leftValue, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rf, rightValue, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨lr, leftInterval, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rr, rightInterval, run⟩ := (bind_eq_ok _ _ _).mp run
  cases lr with
  | none => cases Result.ok_injective run
  | some lr =>
    cases rr with
    | none => cases Result.ok_injective run
    | some rr =>
      obtain ⟨lb, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases lb
      · cases Result.ok_injective run
      obtain ⟨rb, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases rb
      · cases Result.ok_injective run
      obtain ⟨result, computed, run⟩ := (bind_eq_ok _ _ _).mp run
      cases result with
      | none => cases Result.ok_injective run
      | some result =>
        exact ⟨⟨lf, rf, lr, rr, result, leftValue, rightValue, leftInterval, rightInterval, computed⟩⟩

theorem int_operation (op : U8) (x y : Int) : (SpecLoop.arithmeticOp op).eval x y = opInt op x y := by
  by_cases add : op = 0#u8
  · subst op
    rfl
  · by_cases sub : op = 1#u8
    · subst op
      rfl
    · have notZero : op.val ≠ 0 := fun h => add (UScalar.eq_of_val_eq h)
      have notOne : op.val ≠ 1 := fun h => sub (UScalar.eq_of_val_eq h)
      simp [SpecLoop.arithmeticOp, opInt, add, sub, notZero, notOne, I64Op.eval]

/-- The range computation bounds the arithmetic on reference operands
whenever the reachable source values satisfy the recorded ranges. -/
theorem ArithmeticFacts.bounds {facts : opt.facts.Facts} {fi : Usize} {op : U8} {left right : ssa.ValId}
    (checked : ArithmeticFacts facts fi op left right) {a b : Int64}
    (leftLower : checked.leftRange.1.val ≤ a.toInt) (leftUpper : a.toInt ≤ checked.leftRange.2.val)
    (rightLower : checked.rightRange.1.val ≤ b.toInt) (rightUpper : b.toInt ≤ checked.rightRange.2.val) :
    Int64.minValue.toInt ≤ (SpecLoop.arithmeticOp op).eval a.toInt b.toInt ∧
      (SpecLoop.arithmeticOp op).eval a.toInt b.toInt ≤ Int64.maxValue.toInt := by
  have bounded := arith_interval_sound op checked.leftRange.1 checked.leftRange.2
    checked.rightRange.1 checked.rightRange.2
  rw [Prod.eta, Prod.eta, checked.resultInterval] at bounded
  have result := (WP.spec_ok _).mp bounded checked.resultRange.1 checked.resultRange.2 rfl
    a.toInt b.toInt leftLower leftUpper rightLower rightUpper
  rw [int_operation]
  refine ⟨le_trans checked.resultRange.1.hBounds.1 result.1, le_trans result.2 ?_⟩
  have upper := checked.resultRange.2.hBounds.2
  change checked.resultRange.2.val < 9223372036854775808 at upper
  change checked.resultRange.2.val ≤ 9223372036854775807
  omega

end BeamcProofs.Opt.Extracted.UnboxScalar
