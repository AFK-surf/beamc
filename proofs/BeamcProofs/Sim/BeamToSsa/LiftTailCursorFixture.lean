import BeamcProofs.Sim.BeamToSsa.LiftFixtureSchedule
import BeamcProofs.Sim.BeamToSsa.LiftTailCursorAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftTailCursorBlocks
import BeamcProofs.Sim.BeamToSsa.LiftTailCursorEmit
import BeamcProofs.Sim.BeamToSsa.LiftTailCursorSteps
import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftTailCallPrepare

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

namespace TailCursor

/-- The fixture's installed value types are the emitted state's. -/
theorem emitted_types (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    f.fn.val_types = (emitted f plan mc).val_types := by
  cases f <;> first | rfl | with_unfolding_all decide

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTailCursorFixture (f : CallFixture) (n) : LiftMixed.ProgOf (f.core n) := ⟨none⟩

/-- The fixture's emitted block count is below the `verify::NONE` sentinel. -/
theorem emitted_rows (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    (emitted f plan mc).blocks.val.length < ssa.verify.NONE.val := by
  cases f <;> first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (rw [LiftMixed.verify_none_val]; simp; done)

/-- The fixture's emitted value and literal counts fit `u32`. -/
theorem emitted_fits (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    (emitted f plan mc).val_types.val.length < 2 ^ 32 ∧ (emitted f plan mc).new_lits.val.length < 2 ^ 32 := by
  cases f <;> refine ⟨?_, ?_⟩ <;> first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (simp; done)

/-- Both the cross-function call and the self call use the actual emitted
terminator, including the production label lookup and compacted row. -/
theorem emitted_call (f : CallFixture) (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (labels : mc.label_func = f.labelMap) :
    ∃ linked : LiftMixed.LinkedLift (f.core plan.ctx.atoms.names) f.fn,
      linked.input.m = f.beam ∧ linked.input.mc = mc ∧ linked.emitted.blocks = rawRows f ∧
      linked.emitsIn 1#usize 3#usize (cursor f plan mc) := by
  let l := input f plan mc
  have first := firstBlock f plan mc
  have last := lastBlock f plan mc
  have member : f.fn ∈ (f.core plan.ctx.atoms.names).functions.val := by
    cases f <;> exact List.mem_cons_self ..
  have schedule : LiftCfgSim.FunctionEmissionSteps l (scheduled f plan mc, 0#usize)
      (afterInfo f plan mc, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ first rfl
  let linked : LiftMixed.LinkedLift (f.core plan.ctx.atoms.names) f.fn :=
    ⟨l, analyzed f plan mc, emitted f plan mc, member, ⟨echoInfo, analysis f plan mc, fun _ h => nomatch h⟩,
      fullEmission f plan mc, compact f, scheduled f plan mc, rfl, 2#usize,
      .emit schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ last rfl, echoScheduledRowsNamed,
      slotsDistinct _ rfl twoRowsDistinct, rfl,
      by dsimp only [LiftMixed.NumbersFit, scheduled, echoScheduled]; with_unfolding_all decide,
      emitted_types f plan mc, emitted_fits f plan mc,
      emitted_rows f plan mc,
      by first | rfl | with_unfolding_all decide,
      by exact ⟨rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩,
      by first | rfl | with_unfolding_all decide | with_unfolding_all rfl,
      by intro k node pushedAt; exfalso; have inside := (List.getElem?_eq_some_iff.mp pushedAt).1
         exact absurd (Nat.lt_of_lt_of_le inside (Nat.le_of_eq (by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | rfl | (simp; done)))) (Nat.not_lt_zero k),
      fun _ named => nomatch named⟩
  have same : l.mc = mc := by
    change { mc with label_func := f.labelMap } = mc
    rw [← labels]
  exact ⟨linked, rfl, same, rfl, 2#usize, afterInfo f plan mc, emitted f plan mc,
    (cursor f plan mc, 3#usize), (emitted f plan mc, 4#usize), schedule, last, rfl, .refl,
    started f plan mc, .refl, tailSteps f plan mc, tailDone f plan mc⟩

theorem transfer_labels (prep : TailCall.Prepared) :
    prep.context.label_func = CallFixture.transfer.labelMap := by
  have fromPrepared (checked : TailCall.Prepared)
      (known : checked.context.label_func = CallFixture.transfer.labelMap) :
      prep.context.label_func = CallFixture.transfer.labelMap := by
    have same := core.result.Result.Ok.inj (Result.ok_injective (prep.ready.symm.trans checked.ready))
    have rows := congrArg (fun p : LiftPlan => p.ctx.mods.val) same
    have ctx := (List.cons.inj (prep.contextAt.symm.trans (rows.trans checked.contextAt))).1
    exact (congrArg ssa.program.ModCtx.label_func ctx).trans known
  rcases System.Platform.numBits_eq with bits | bits
  · exact fromPrepared (TailCall.prepared32 bits) (by with_unfolding_all rfl)
  · exact fromPrepared (TailCall.prepared64 bits) (by with_unfolding_all rfl)

end TailCursor

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
