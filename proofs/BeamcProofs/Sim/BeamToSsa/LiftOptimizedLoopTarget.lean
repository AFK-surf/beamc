import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopLanding

/-! The installed program of the loop example and its rows. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop

open Spec FullMachine
open BeamcProofs.Opt.Extracted
open Aeneas Aeneas.Std beamc_core BeamcCore.Opt
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Loop

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedLoopTarget (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

def external : Exports := fun _ _ _ => .undefined

theorem targetExists (atoms : alloc.vec.Vec String) :
    (LiftSsaExt.program (funIndex := none) (core atoms) external).isSome = true := by
  with_unfolding_all rfl

def target (atoms : alloc.vec.Vec String) : LiftSsaExt.Program :=
  (LiftSsaExt.program (funIndex := none) (core atoms) external).get (targetExists atoms)

/-- The entry check and jump, the forward jump, the loop header's inserted
check and fall-through, and the back jump. -/
def targetRows : Array LiftSsaExt.Block :=
  #[.reference (.control (.checkReductions 1)),
    .reference (.control (.condBr (.constant (.bool true)) ⟨2, []⟩ ⟨2, []⟩)),
    .reference (.control (.condBr (.constant (.bool true)) ⟨3, []⟩ ⟨3, []⟩)),
    .reference (.control (.checkReductions 1)),
    .reference (.control (.condBr (.constant (.bool true)) ⟨5, []⟩ ⟨5, []⟩)),
    .reference (.control (.condBr (.constant (.bool true)) ⟨3, []⟩ ⟨3, []⟩))]

theorem targetFetch (atoms : alloc.vec.Vec String) (pc : Nat) :
    (target atoms).fetch ⟨31, pc⟩ = targetRows[pc]? := by
  rcases pc with _ | _ | _ | _ | _ | _ | _ | pc
  all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop
