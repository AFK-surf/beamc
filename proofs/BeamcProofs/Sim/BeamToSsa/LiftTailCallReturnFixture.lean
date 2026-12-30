import BeamcProofs.Sim.BeamToSsa.LiftFixtureSchedule
import BeamcProofs.Sim.BeamToSsa.LiftTailCallReturnAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftTailCallReturnBlocks
import BeamcProofs.Sim.BeamToSsa.LiftTailCallReturnEmit
import BeamcProofs.Sim.BeamToSsa.LiftTailCallReturnCursor
import BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace TailCall

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTailCallReturnFixture (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

/-- The real callee's return cursor, with its label skipped by the production
block scheduler and its return row numbered by the production compactor. -/
theorem returnEmitted (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    ∃ linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) callee,
      linked.input.m = beamModule ∧ linked.emitted.blocks = echoRawBlocks ∧
      linked.emitsIn 1#usize 7#usize (returnCursor plan mc) := by
  let l := calleeInput plan mc
  have first := calleeFirstBlock plan mc
  have last := calleeReturnBlock plan mc
  have schedule : LiftCfgSim.FunctionEmissionSteps l (calleeScheduled l, 0#usize)
      (calleeAfterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) callee :=
    ⟨l, calleeAnalyzed l, calleeEmitted plan mc, by simp [core, vec], ⟨calleeInfo, calleeAnalysis plan mc, fun _ h => nomatch h⟩,
      calleeEmitAll plan mc, echoCompact, calleeScheduled l, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl, echoScheduledRowsNamed,
      slotsDistinct _ rfl twoRowsDistinct, rfl,
      by dsimp only [LiftMixed.NumbersFit, calleeScheduled]; with_unfolding_all decide,
      by first | rfl | with_unfolding_all decide,
      by refine ⟨?_, ?_⟩ <;> first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (simp; done),
      by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (rw [LiftMixed.verify_none_val]; simp; done),
      by first | rfl | with_unfolding_all decide,
      by exact ⟨rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩,
      by first | rfl | with_unfolding_all decide | with_unfolding_all rfl,
      by intro k node pushedAt; exfalso; have inside := (List.getElem?_eq_some_iff.mp pushedAt).1
         exact absurd (Nat.lt_of_lt_of_le inside (Nat.le_of_eq (by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | rfl | (simp; done)))) (Nat.not_lt_zero k),
      fun _ named => nomatch named⟩
  exact ⟨linked, rfl, rfl, 2#usize, calleeAfterInfo l, calleeEmitted plan mc,
    (returnCursor plan mc, 7#usize), (calleeEmitted plan mc, 8#usize), schedule, last, rfl, .refl,
    calleeStarted plan mc, .refl, calleeReturnSteps plan mc, calleeReturnDone plan mc⟩

end TailCall

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
