import BeamcProofs.Top.LiftHopF0JumpPlaced
import BeamcProofs.Top.LiftF0Sites
import BeamcProofs.Top.LiftHopF0Layout

/-! **G3b on F0 (Front C).** `PLACEMENT-INSIDE-F0`: under `F0NoFallthrough` every placement stands
strictly inside its block (`FramePlacement.before_stop`), whatever instruction it fetches.
`IN-BLOCK-F0`: every F0 instruction is one source step wide. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa

/-- **`PLACEMENT-INSIDE-F0`.** -/
theorem placementInsideF0 : LiftF0Sites.PlacementInsideF0 := by
  intro World runtime core _ real lifted folded s t instruction setting noFall site _ _
  obtain ⟨stop, stopAt⟩ := site.stop_exists
  exact ⟨stop, stopAt, site.before_stop stopAt (noFall _ (placement_module_mem setting site))⟩

/-- **`IN-BLOCK-F0`.** Every F0 instruction is one source step wide (`f0_offsets`), so the next
bytecode index is one source PC on. -/
theorem inBlockF0 : LiftF0Sites.InBlockF0 := by
  intro World runtime core _ real lifted folded s t ins first setting allowed site code _
  have member := placement_module_mem setting site
  have codeF0 : ∀ ins ∈ site.lifted.input.m.code.val, LiftF0Rows.F0Instr ins := allowed _ member
  obtain ⟨i, modAt, ctxRun⟩ := site.contextOrigin _ setting.prog
  have offsets := moduleContext_offsets ctxRun
  have inside : site.bytecode.val < site.lifted.input.m.code.val.length :=
    (List.getElem?_eq_some_iff.mp code).1
  have pcEq : s.frame.point.pc = site.bytecode.val := by
    have pc := site.sourcePc
    rw [offsets, f0_offsets codeF0 (by omega)] at pc
    exact (Option.some.inj pc).symm
  rw [offsets, f0_offsets codeF0 (by omega), pcEq]

end BeamcProofs.Top.LiftHopGeneric
