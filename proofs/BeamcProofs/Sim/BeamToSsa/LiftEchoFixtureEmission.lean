import BeamcProofs.Sim.BeamToSsa.LiftEchoCursors
import BeamcProofs.Sim.BeamToSsa.LiftFixtureSchedule
import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureRun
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

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftEchoFixtureEmission (n) : LiftMixed.ProgOf (echoCore n) := ⟨none⟩

theorem echoReturnEmission (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (emptyLiterals : plan.literals.val = []) :
    ∃ linked : LiftMixed.LinkedLift (echoCore plan.ctx.atoms.names) echoFn,
      linked.input =
        ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
      linked.emitted.blocks = echoRawBlocks ∧
      linked.emitsIn 1#usize 3#usize (echoReturnCursor (echoLiftInput plan mc)) := by
  let l := echoLiftInput plan mc
  have first := echoFirstBlock plan mc
  have last := echoReturnBlock plan mc
  have schedule : LiftCfgSim.FunctionEmissionSteps l (echoScheduled l, 0#usize)
      (echoAfterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (echoCore plan.ctx.atoms.names) echoFn :=
    ⟨l, echoAnalyzed l, echoEmitted l, by simp [echoCore, vec], ⟨echoInfo, echoAnalysis plan mc, fun _ h => nomatch h⟩,
      echoEmitAll plan mc, echoCompact, echoScheduled l, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl, echoScheduledRowsNamed,
      slotsDistinct _ rfl twoRowsDistinct, rfl,
      by dsimp only [LiftMixed.NumbersFit, echoScheduled]; with_unfolding_all decide,
      by first | rfl | with_unfolding_all decide,
      by refine ⟨?_, ?_⟩ <;> first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (simp; done),
      by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (rw [LiftMixed.verify_none_val]; simp; done),
      by first | rfl | with_unfolding_all decide,
      by exact ⟨rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩,
      by first | rfl | with_unfolding_all decide | with_unfolding_all rfl,
      by intro k node pushedAt; exfalso; have inside := (List.getElem?_eq_some_iff.mp pushedAt).1
         exact absurd (Nat.lt_of_lt_of_le inside (Nat.le_of_eq (by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | rfl | (simp; done)))) (Nat.not_lt_zero k),
      fun _ named => nomatch named⟩
  have literals : plan.literals = vec [] :=
    (alloc.vec.Vec.eq_iff _ _).mpr emptyLiterals
  have inputEq : linked.input =
      ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, fixture, mc,
        alloc.vec.Vec.deref plan.literals⟩ := by rw [literals]; rfl
  exact ⟨linked, inputEq, rfl, 2#usize, echoAfterInfo l, echoEmitted l,
    (echoReturnCursor l, 3#usize), (echoEmitted l, 4#usize), schedule, last, rfl, .refl,
    echoStarted plan mc, .refl, echoReturnSteps plan mc, echoReturnDone plan mc⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
