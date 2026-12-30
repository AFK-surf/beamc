import BeamcProofs.Opt.FullPassSound.Shared.ArithmeticFacts

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec

/-- The actual production interval test for arithmetic specialization
implies that the inserted raw I64 operation cannot overflow and that
its boxed result equals the original mathematical integer. -/
theorem specialized_arithmetic_value (op : I64Op) (left right : Int64)
    {al ah bl bh low high : I64}
    (certified : opt.facts.arith_interval (i64ArithmeticCode op) (al, ah) (bl, bh) =
      ok (some (low, high)))
    (leftRange : al.val ≤ left.toInt ∧ left.toInt ≤ ah.val)
    (rightRange : bl.val ≤ right.toInt ∧ right.toInt ≤ bh.val)
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    ∃ result : Int64,
      Prim.eval runtime caller process (.checkedI64 op) [.i64 left, .i64 right] =
        .values [.i64 result] process [] ∧
      Prim.eval runtime caller process .boxI64 [.i64 result] =
        .values [.int (op.eval left.toInt right.toInt)] process [] ∧
      result.toInt = op.eval left.toInt right.toInt := by
  have checked := FactsProofs.arith_interval_sound (i64ArithmeticCode op) al ah bl bh
  rw [certified, WP.spec_ok] at checked
  have agrees : FactsProofs.opInt (i64ArithmeticCode op) left.toInt right.toInt =
      op.eval left.toInt right.toInt := by
    cases op <;> simp [FactsProofs.opInt, i64ArithmeticCode, I64Op.eval]
  obtain ⟨lower, upper⟩ :=
    checked low high rfl left.toInt right.toInt leftRange.1 leftRange.2 rightRange.1 rightRange.2
  rw [agrees] at lower upper
  let value := op.eval left.toInt right.toInt
  have signed : -(2 ^ 63) ≤ value ∧ value < 2 ^ 63 := by
    change low.val ≤ value at lower
    change value ≤ high.val at upper
    scalar_tac
  have fits : Int64.minValue.toInt ≤ value ∧ value ≤ Int64.maxValue.toInt := by
    rw [Int64.toInt_minValue, Int64.toInt_maxValue]
    omega
  have represented := Int64.toInt_ofInt_of_le signed.1 signed.2
  refine ⟨Int64.ofInt value, ?_, ?_, represented⟩
  · change (if Int64.minValue.toInt ≤ value ∧ value ≤ Int64.maxValue.toInt
      then PrimOutcome.values [.i64 (Int64.ofInt value)] process []
      else .failed ⟨.error, .atom atomBadarith, .nil⟩ process []) = _
    rw [ite_eq_left fits]
  · change PrimOutcome.values [.int (Int64.ofInt value).toInt] process [] = _
    rw [represented]

end BeamcProofs.Opt.FullPassSound.Fold
