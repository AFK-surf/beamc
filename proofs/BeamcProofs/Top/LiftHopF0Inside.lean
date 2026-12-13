import BeamcProofs.Top.LiftHopF0JumpPlaced
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftHopF0Layout

/-! **`PLACEMENT-INSIDE-F0` (Front C, G3b).** Under `F0NoFallthrough` every placement stands strictly
inside its block (`FramePlacement.before_stop`), whatever instruction it fetches. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- **`PLACEMENT-INSIDE-F0`.** -/
theorem placementInsideF0 : LiftF0Sites.PlacementInsideF0 := by
  intro World runtime core _ real lifted folded s t instruction setting noFall site _ _
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  exact ⟨stop, stopAt, site.before_stop stopAt (noFall _ (placement_module_mem setting site))⟩

end BeamcProofs.Top.LiftHopGeneric
