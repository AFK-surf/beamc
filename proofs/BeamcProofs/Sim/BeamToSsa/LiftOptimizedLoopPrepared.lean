import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPrepared32
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopPrepared64
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopCoverage

/-! The loop example's production `lift_prepare` on both platforms, and the
loop's alignment for the source the frontend projects from its plan. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop

open Spec FullMachine LiftGuard
open BeamcProofs.Opt.Extracted
open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt BeamcCore.Lift
open BeamcCore.Lift.ssa.program
open LiftOptimizedEcho.Fixture
open LiftOptimizedEcho.Fixture.Loop

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftOptimizedLoopPrepared (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

/-- `lift_prepare` succeeds on the loop module with a single module context
named 31 and an empty literal pool. -/
theorem prepared : ∃ (plan : LiftPlan) (mc : ssa.program.ModCtx), lift_prepare beamProgram = ok (.Ok plan) ∧
    plan.prog.modules.val = [beamModule] ∧ plan.ctx.mods.val = [mc] ∧ mc.mod_atom.val = 31 ∧
    plan.literals.val = [] := by
  rcases System.Platform.numBits_eq with bits | bits
  · exact ⟨(prepared32 bits).1, _, (prepared32 bits).2, rfl, rfl, rfl, rfl⟩
  · exact ⟨(prepared64 bits).1, _, (prepared64 bits).2, rfl, rfl, rfl, rfl⟩

/-- The loop's entry alignment for the source the production frontend
projects from the production plan. -/
theorem prepared_alignment {World : Type} (runtime : Runtime World) (process : Process World)
    (args : List FullVal) :
    ∃ plan raw ids, lift_prepare beamProgram = ok (.Ok plan) ∧
      LiftSourceNames.projectModules link plan (fun _ => []) = some (raw, ids) ∧
      LiftOptimized.EntryAlignment (core plan.ctx.atoms.names) runtime (folded raw ids)
        (target plan.ctx.atoms.names) (State.initial ⟨31, 2⟩ process args) (State.initial ⟨31, 0⟩ process args) := by
  obtain ⟨plan, mc, run, modules, ctx, named, literals⟩ := prepared
  obtain ⟨raw, ids, projected, _, aligned⟩ :=
    production_alignment plan mc literals modules ctx named runtime process args
  exact ⟨plan, raw, ids, run, projected, aligned⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoop
