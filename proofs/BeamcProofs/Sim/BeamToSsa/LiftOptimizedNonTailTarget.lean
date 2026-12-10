import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailSource
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailSteps

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound
open ProgramSimulation (Reachable)
open LiftGuard LiftMixed LiftOptimized LiftReverse
open LiftOptimizedEcho.Fixture (vec)
open LiftOptimizedEcho.Fixture.NonTailSum
open LiftOptimizedNonTailNative (value argument result)
open LiftOptimizedNonTailStages (before pathState)
open BeamcCore.Lift.ssa.lift (FnLift)

def target (atoms : alloc.vec.Vec String) : LiftSsaExt.Program := .reference (before atoms)

def ssaState : Nat → State Unit :=
  pathState false runtime process value

theorem target_steps (atoms : alloc.vec.Vec String) :
    ∀ i < 8, LiftSsaExt.step runtime (target atoms) (ssaState i) = .next [] (ssaState (i + 1)) := by
  intro i inside
  simp only [target, LiftSsaExt.step_reference, ssaState, value]
  rw [(LiftOptimizedNonTailStages.before_steps atoms runtime process 42).1 i inside]
  interval_cases i <;> with_unfolding_all rfl

theorem target_finished (atoms : alloc.vec.Vec String) :
    LiftSsaExt.step runtime (target atoms) (ssaState 8) = .done [.evReturn result] (.returned result) :=
  (LiftSsaExt.step_reference _ _ _).trans (LiftOptimizedNonTailStages.before_steps atoms runtime process 42).2

theorem target_runtime_linked (prep : Prepared) : (before prep.plan.ctx.atoms.names).RuntimeLinked runtime := by
  right
  change (prep.plan.ctx.atoms.names.val[25]? = some "erlang" ∨ _) ∧
    (prep.plan.ctx.atoms.names.val[34]? = some "load_nif" ∨ _)
  rw [prep.atomNames]
  exact ⟨.inl rfl, .inl rfl⟩

theorem exported_entry (atoms : alloc.vec.Vec String) :
    exported.entry (before atoms) = some ⟨31, 0⟩ := by with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTail
