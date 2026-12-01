/- The IEEE binary64 comparison results consumed by the Mach selector. -/
import BeamcProofs.Sim.MachToIsa.FloatArithmetic

namespace BeamcProofs.Sim.F64

open beamc_core

inductive Comparison where
  | less
  | equal
  | greater
  | unordered
  deriving DecidableEq

def isNaN (w : BitVec 64) : Prop := exponent w = 2047 ∧ fraction w ≠ 0

instance (w : BitVec 64) : Decidable (isNaN w) := by
  unfold isNaN
  infer_instance

instance (w : BitVec 64) : Decidable (finite w) := by
  unfold finite
  infer_instance

/-- Signed zero compares equal. Away from zero, the unsigned magnitude bits
are ordered by exponent and then by fraction, including infinities. -/
def compareWords (a b : BitVec 64) : Comparison :=
  if isNaN a ∨ isNaN b then .unordered
  else
    let x := a.setWidth 63
    let y := b.setWidth 63
    if a = b ∨ (x = 0 ∧ y = 0) then .equal
    else if a.msb != b.msb then (if a.msb then .less else .greater)
    else if (if a.msb then decide (y.toNat < x.toNat) else decide (x.toNat < y.toNat)) then .less
    else .greater

/-- The compiler uses unsigned conditions for ordered float comparisons,
and the architecture-specific unordered flag for the finiteness check. -/
def Comparison.condition (order : Comparison) : mach.Cond → Option Bool
  | .Unord => some (decide (order = .unordered))
  | .Ord => some (decide (order ≠ .unordered))
  | .Ult => if order = .unordered then none else some (decide (order = .less))
  | .Uge => if order = .unordered then none else some (decide (order ≠ .less))
  | _ => none

theorem compare_self_nan (w : BitVec 64) (h : isNaN w) :
    compareWords w w = .unordered := by simp [compareWords, h]

theorem compare_self_ordered (w : BitVec 64) (h : ¬ isNaN w) :
    compareWords w w = .equal := by simp [compareWords, h]

theorem binWord_sub_self (w : BitVec 64) : binWord .Sub w w = 0 := by
  simp only [binWord, sub_self]
  cases w.msb <;> simp [rounded]

/-- When the result of subtracting a value from itself is used only for an
unordered comparison, IEEE permits any NaN payload on the nonfinite case. -/
def SelfDifference (input result : BitVec 64) : Prop :=
  if finite input then result = 0 else isNaN result

theorem self_difference_finiteness {input result : BitVec 64} (h : SelfDifference input result) :
    (compareWords result result).condition .Unord = some (decide (¬ finite input)) := by
  by_cases hf : finite input
  · simp only [SelfDifference, ite_eq_left hf] at h
    subst result
    rw [compare_self_ordered 0 (by decide)]
    simp [Comparison.condition, hf]
  · simp only [SelfDifference, ite_eq_right hf] at h
    rw [compare_self_nan result h]
    simp [Comparison.condition, hf]

end BeamcProofs.Sim.F64
