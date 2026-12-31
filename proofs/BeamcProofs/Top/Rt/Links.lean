import BeamcProofs.Sim.BeamToSsa.LiftSsaExt
import BeamcProofs.Top.FunIndexDef
import BeamcProofs.Top.Rt.Data

/-!
# The lift hop's witness: the lifted program links

`LiftSsaExt.program` and `CoreToFullSsa.programExt` are defined on the lift of `rt.beam`, for every set of imports.
`CoreToFullSsa.program` is not: the lift has a `receive` and a protected call, which have no standard form.
-/

namespace BeamcProofs.Top.Rt.Links

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted
open BeamcProofs.Top.Rt.Data (core plan)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- The FunT index table of the plan. -/
def funTable : Option CoreToFullSsa.FunIndexTable := some (LiftFunIndex.funIndexOf plan)

theorem linked_isSome (external : Exports) : (LiftSsaExt.program core external funTable).isSome = true := by
  with_unfolding_all rfl

theorem full_isSome (external : Exports) : (CoreToFullSsa.programExt core external funTable).isSome = true := by
  with_unfolding_all rfl

/-- The linked lifted program. -/
def lifted (external : Exports) : LiftSsaExt.Program :=
  (LiftSsaExt.program core external funTable).get (linked_isSome external)

/-- Its full-form translation. -/
def full (external : Exports) : FullSsa.Program :=
  (CoreToFullSsa.programExt core external funTable).get (full_isSome external)

theorem lifted_eq (external : Exports) : LiftSsaExt.program core external funTable = some (lifted external) :=
  (Option.some_get (linked_isSome external)).symm

theorem full_eq (external : Exports) : CoreToFullSsa.programExt core external funTable = some (full external) :=
  (Option.some_get (full_isSome external)).symm

/-- The standard form alone does not cover the program. -/
theorem not_standard : (CoreToFullSsa.program core (fun _ _ _ => .undefined) funTable).isSome = false := by
  with_unfolding_all rfl

end BeamcProofs.Top.Rt.Links
