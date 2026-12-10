import BeamcProofs.Opt.FactsSound
import BeamcProofs.Spec.FullPrim

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec

def i64ArithmeticCode : I64Op → Std.U8
  | .add => 0#u8
  | .sub => 1#u8
  | .mul => 2#u8

/-- Checked FullSSA arithmetic succeeds without events or process changes
when its two raw operands realize an accepted production range proof. -/
theorem checked_i64_eval_of_facts (op : I64Op) (left right : Int64)
    {leftFact rightFact resultFact : witness.ValFact}
    (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) leftFact rightFact =
      ok (some resultFact))
    (leftValid : FactsProofs.gamma leftFact (.int left.toInt))
    (rightValid : FactsProofs.gamma rightFact (.int right.toInt))
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim.eval runtime caller process (.checkedI64 op) [.i64 left, .i64 right] =
      .values [.i64 (Int64.ofInt (op.eval left.toInt right.toInt))] process [] := by
  have sound := FactsProofs.arith_proven_small_sound (i64ArithmeticCode op) leftFact rightFact
  rw [certified, WP.spec_ok] at sound
  obtain ⟨lo, hi, _, minBound, _, maxBound, bounds⟩ := sound resultFact rfl
  have same : FactsProofs.opInt (i64ArithmeticCode op) left.toInt right.toInt =
      op.eval left.toInt right.toInt := by
    cases op <;> simp [FactsProofs.opInt, i64ArithmeticCode, I64Op.eval]
  obtain ⟨lower, upper⟩ := bounds left.toInt right.toInt leftValid rightValid
  rw [same] at lower upper
  let value := op.eval left.toInt right.toInt
  have fits : Int64.minValue.toInt ≤ value ∧ value ≤ Int64.maxValue.toInt := by
    rw [Int64.toInt_minValue, Int64.toInt_maxValue]
    change lo.val ≤ value at lower
    change value ≤ hi.val at upper
    omega
  change (if Int64.minValue.toInt ≤ value ∧ value ≤ Int64.maxValue.toInt
    then PrimOutcome.values [.i64 (Int64.ofInt value)] process []
    else .failed ⟨.error, .atom atomBadarith, .nil⟩ process []) = _
  rw [ite_eq_left fits]


/-- Exit-free FullSSA arithmetic is the machine's wrapping operation: it
always returns the two's-complement result, without events or process change. -/
theorem wrap_i64_eval (op : I64Op) (left right : Int64)
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim.eval runtime caller process (.wrapI64 op) [.i64 left, .i64 right] =
      .values [.i64 (Int64.ofInt (op.eval left.toInt right.toInt))] process [] := rfl

/-- Where an accepted production range proof holds, the checked and the
wrapping operation agree: this is the obligation of every pass that drops an
overflow exit (fold, unbox, the unroll counter step). -/
theorem checked_eq_wrap_of_facts (op : I64Op) (left right : Int64)
    {leftFact rightFact resultFact : witness.ValFact}
    (certified : opt.facts.arith_proven_small (i64ArithmeticCode op) leftFact rightFact =
      ok (some resultFact))
    (leftValid : FactsProofs.gamma leftFact (.int left.toInt))
    (rightValid : FactsProofs.gamma rightFact (.int right.toInt))
    (runtime : Runtime World) (caller : Nat) (process : Process World) :
    Prim.eval runtime caller process (.checkedI64 op) [.i64 left, .i64 right] =
      Prim.eval runtime caller process (.wrapI64 op) [.i64 left, .i64 right] :=
  (checked_i64_eval_of_facts op left right certified leftValid rightValid runtime caller process).trans
    (wrap_i64_eval op left right runtime caller process).symm


end BeamcProofs.Opt.FullPassSound
