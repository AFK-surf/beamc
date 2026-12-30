import BeamcProofs.Sim.BeamToSsa.LiftFrame
import BeamcProofs.Top.LiftHopShared

/-! # Destination operands and the registers they name

A destination operand is an X or Y register, plain or typed (`{tr, x0, Type}`). The lifter looks at it
only through `FnLift.rid`, which ignores the type, so a site proved for the plain operand holds for the
typed one: `Names.write`.
-/

namespace BeamcProofs.Top.LiftDstNames

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register)
open BeamcProofs.Top.LiftHopGeneric
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- The operand names this register, with or without a type. -/
inductive Names : beam.BeamArg → Register → Prop
  | x (r : U32) : Names (.XReg r) (.x r)
  | y (r : U32) : Names (.YReg r) (.y r)
  | typedX (r ty : U32) : Names (.TypedReg r false ty) (.x r)
  | typedY (r ty : U32) : Names (.TypedReg r true ty) (.y r)

/-- The plain operand names its register. -/
theorem Names.operand (r : Register) : Names r.operand r := by
  cases r with
  | x r => exact .x r
  | y r => exact .y r

/-- The lifter writes through a typed operand as through the plain one. -/
theorem Names.write {b : beam.BeamArg} {r : Register} (names : Names b r) (state : FnLift)
    (input : LiftInput) (v : ssa.ValId) (index : Usize) :
    FnLift.write state input b v index = FnLift.write state input r.operand v index := by
  cases names <;> simp [FnLift.write, FnLift.rid, Register.operand]

/-- An item inside the layout names a register inside it. -/
theorem Names.inRange {b : beam.BeamArg} {r : Register} (names : Names b r) {state : FnLift}
    (below : RegisterItemBelow state.lay b) : r.inRange state := by
  cases names <;> simpa [RegisterItemBelow, Register.inRange] using below

/-- The same for an operand of the instruction itself. -/
theorem Names.inRange_of_below {b : beam.BeamArg} {r : Register} (names : Names b r) {state : FnLift}
    (below : RegisterBelow state.lay b) : r.inRange state := by
  cases names <;> simpa [RegisterBelow, Register.inRange] using below

end BeamcProofs.Top.LiftDstNames
