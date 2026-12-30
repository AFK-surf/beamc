/-
Representation and allocation accounting for moving BoxI64 and FloatBox to a
unique-use successor. The intervening execution cannot read the destination,
overwrite the operand, or observe the time at which the nonfailing box happens.
-/
import BeamcProofs.Spec.SsaSpec

namespace BeamcProofs.Opt.PassSound.Sink

open BeamcProofs.Spec

inductive Input where
  | i64 (n : Int)
  | f64 (bits : UInt64)

def Input.boxedValue : Input → Val
  | .i64 n => .int n
  | .f64 bits => .floatBits bits

/-- A fixnum box is an immediate tag. Other I64 boxes and all F64 boxes allocate. -/
def Input.allocation : Input → Nat
  | .i64 n => if Ssa.fixnum? n then 0 else 1
  | .f64 _ => 1

structure PathResult where
  value : Option Val
  allocated : Nat

def beforeBranch (x : Input) (usesBox : Bool) : PathResult :=
  ⟨if usesBox then some x.boxedValue else none, x.allocation⟩

def inSuccessor (x : Input) (usesBox : Bool) : PathResult :=
  if usesBox then ⟨some x.boxedValue, x.allocation⟩ else ⟨none, 0⟩

theorem successor_same_value (x : Input) (usesBox : Bool) :
    (inSuccessor x usesBox).value = (beforeBranch x usesBox).value := by
  cases usesBox <;> rfl

theorem successor_allocation_le (x : Input) (usesBox : Bool) :
    (inSuccessor x usesBox).allocated ≤ (beforeBranch x usesBox).allocated := by
  cases usesBox
  · exact Nat.zero_le x.allocation
  · exact Nat.le_refl x.allocation

theorem successor_allocation_on_use (x : Input) :
    (inSuccessor x true).allocated = (beforeBranch x true).allocated :=
  rfl

/-- When a box has an allocation, skipping the unique-use edge saves exactly one
allocation. The contents and size of the live box on the other edge are unchanged. -/
theorem successor_allocation_on_skip (x : Input) :
    (beforeBranch x false).allocated - (inSuccessor x false).allocated = x.allocation :=
  Nat.sub_zero x.allocation

end BeamcProofs.Opt.PassSound.Sink
