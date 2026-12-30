import BeamcProofs.Opt.FullPassSound.ReachingDefs

namespace BeamcProofs.Opt.FullPassSound.LoopVersioning

open Spec FullMachine FullSsa

def boxedArithmetic : I64Op → Prim
  | .add => .add
  | .sub => .sub
  | .mul => .mul

/-- The fast loop computes the same integer as the generic loop whenever
the operation succeeds. The result can be boxed without wrapping. -/
theorem checked_boxed_result (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : I64Op) (lhs rhs : Int64)
    (fits : Int64.minValue.toInt ≤ op.eval lhs.toInt rhs.toInt ∧
      op.eval lhs.toInt rhs.toInt ≤ Int64.maxValue.toInt) :
    ∃ raw,
      Prim.eval runtime caller process (.checkedI64 op) [.i64 lhs, .i64 rhs] =
        .values [.i64 raw] process [] ∧
      Prim.eval runtime caller process .boxI64 [.i64 raw] =
        Prim.eval runtime caller process (boxedArithmetic op) [.int lhs.toInt, .int rhs.toInt] := by
  let result := op.eval lhs.toInt rhs.toInt
  refine ⟨Int64.ofInt result, ?_, ?_⟩
  · change (if Int64.minValue.toInt ≤ result ∧ result ≤ Int64.maxValue.toInt then
        PrimOutcome.values [.i64 (Int64.ofInt result)] process []
      else .failed ⟨.error, .atom atomBadarith, .nil⟩ process []) = _
    rw [ite_eq_left fits]
  · have bounds : -(2 ^ 63 : Int) ≤ result ∧ result < 2 ^ 63 := by
      rw [Int64.toInt_minValue, Int64.toInt_maxValue] at fits
      change -(2 ^ 63 : Int) ≤ result ∧ result ≤ 2 ^ 63 - 1 at fits
      omega
    have exactValue := Int64.toInt_ofInt_of_le bounds.1 bounds.2
    have sameBoxed :
        Prim.eval runtime caller process (boxedArithmetic op) [.int lhs.toInt, .int rhs.toInt] =
          .values [.int result] process [] := by
      have same : boxedArithmetic op = op.boxedPrim := by cases op <;> rfl
      rw [same]
      exact Prim.eval_boxedPrim_int runtime caller process op _ _ (intFits_int64_op op lhs rhs)
    rw [sameBoxed]
    change PrimOutcome.values [.int (Int64.ofInt result).toInt] process [] = _
    rw [exactValue]

/-- Overflow takes the explicit slow-path edge before writing any fast
result. The generic loop can still read the pre-operation registers. -/
theorem checked_overflow_fallback (runtime : Runtime World) (state : State World)
    (op : I64Op) (args : List Operand) (dst fallback : Nat) (lhs rhs : Int64)
    (reads : args.mapM (Operand.read state.frame.regs) = some [.i64 lhs, .i64 rhs])
    (overflow : ¬(Int64.minValue.toInt ≤ op.eval lhs.toInt rhs.toInt ∧
      op.eval lhs.toInt rhs.toInt ≤ Int64.maxValue.toInt)) :
    execPrim runtime state ⟨.checkedI64 op, args, [dst], some fallback⟩ =
      jump runtime state fallback := by
  have fails : Prim.eval runtime state.currentModule state.process (.checkedI64 op)
      [.i64 lhs, .i64 rhs] = .failed ⟨.error, .atom atomBadarith, .nil⟩ state.process [] := by
    let result := op.eval lhs.toInt rhs.toInt
    change (if Int64.minValue.toInt ≤ result ∧ result ≤ Int64.maxValue.toInt then
        PrimOutcome.values [.i64 (Int64.ofInt result)] state.process []
      else .failed ⟨.error, .atom atomBadarith, .nil⟩ state.process []) = _
    rw [ite_eq_right overflow]
  simp only [execPrim, reads, fails]
  change TracedStep.prepend [] (jump runtime state fallback) = _
  cases jump runtime state fallback <;> rfl

end BeamcProofs.Opt.FullPassSound.LoopVersioning
