import BeamcProofs.Sim.BeamToSsa.LiftBranchAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftBranchBlockEmission
import BeamcProofs.Sim.BeamToSsa.LiftBranchFunctionEmission
import BeamcProofs.Sim.BeamToSsa.LiftBranchCompaction
import BeamcProofs.Sim.BeamToSsa.LiftBranchCursor
import BeamcProofs.Sim.BeamToSsa.LiftMixed
import BeamcProofs.Sim.BeamToSsa.LiftFixtureSchedule
import BeamcProofs.Sim.BeamToSsa.LiftEmissionAppend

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

namespace Branch

private theorem scheduledNamed (l : LiftInput) : LiftLiteral.ParamsBelow (scheduled l) := by
  unfold LiftLiteral.ParamsBelow
  change ∀ row ∈ (vec [rawEntry, blank 1#u32, blank 2#u32 (vec [1#u32]), blank 3#u32, blank 4#u32] :
      alloc.vec.Vec ssa.SsaBlock).val, ∀ id ∈ row.params.val,
    id.val < (vec [ssa.ValType.Term, .Term] : alloc.vec.Vec ssa.ValType).val.length
  with_unfolding_all decide

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftBranchFixture (n) : LiftMixed.ProgOf (core n) := ⟨none⟩

theorem emitted_sites (plan : LiftPlan) (mc : ssa.program.ModCtx) (emptyLiterals : plan.literals.val = []) :
    ∃ linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) function,
      linked.input =
        ⟨alloc.vec.Vec.deref plan.ctx.atoms.names, plan.ctx.extra, beamModule, mc,
          alloc.vec.Vec.deref plan.literals⟩ ∧
      linked.emitted.blocks = blocks ∧
      ∀ tag : Site, linked.emitsIn tag.block tag.index (tag.frameState plan mc) := by
  let l := liftInput plan mc
  obtain ⟨info, select, default, hit⟩ := emitBlock plan mc
  obtain ⟨startSelect, startDefault, startHit⟩ := blockStart plan mc
  obtain ⟨selectStep, defaultMove, defaultRet, hitMove, hitRet⟩ := cursorSteps plan mc
  obtain ⟨doneSelect, doneDefault, doneHit⟩ := blockDone plan mc
  have infoSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterInfo l, 1#usize) :=
    .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ info rfl
  have selectSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterSelect l, 2#usize) :=
    .emit infoSchedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ select rfl
  have defaultSchedule : LiftCfgSim.FunctionEmissionSteps l (scheduled l, 0#usize) (afterDefault l, 3#usize) :=
    .emit selectSchedule ⟨3#u32, rfl, by with_unfolding_all decide⟩ default rfl
  let linked : LiftMixed.LinkedLift (core plan.ctx.atoms.names) function :=
    ⟨l, analyzed l, emitted l, by simp [core, vec], ⟨_, analysis plan mc, fun _ h => nomatch h⟩, emitAll plan mc, compact,
      scheduled l, rfl, 4#usize, .emit defaultSchedule ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl,
      scheduledNamed l, slotsDistinct _ rfl fourRowsDistinct, rfl,
      by dsimp only [LiftMixed.NumbersFit, scheduled]; with_unfolding_all decide,
      by first | rfl | with_unfolding_all decide,
      by refine ⟨?_, ?_⟩ <;> first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (simp; done),
      by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | (rw [LiftMixed.verify_none_val]; simp; done),
      by first | rfl | with_unfolding_all decide,
      by exact ⟨rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩,
      by first | rfl | with_unfolding_all decide | with_unfolding_all rfl,
      by intro k node pushedAt; exfalso; have inside := (List.getElem?_eq_some_iff.mp pushedAt).1
         exact absurd (Nat.lt_of_lt_of_le inside (Nat.le_of_eq (by first | with_unfolding_all decide | exact of_decide_eq_true (by with_unfolding_all rfl) | rfl | (simp; done)))) (Nat.not_lt_zero k),
      fun _ named => nomatch named⟩
  have literals : plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr emptyLiterals
  refine ⟨linked, ?_, rfl, ?_⟩
  · rw [literals]
    rfl
  · intro tag
    have hitSchedule : LiftCfgSim.FunctionEmissionSteps l (afterDefault l, 3#usize) (emitted l, 4#usize) :=
      .emit .refl ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl
    have suffixSelect :
        LiftCfgSim.FunctionEmissionSteps l (afterSelect l, 2#usize) (emitted l, 4#usize) :=
      .emit (.emit .refl ⟨3#u32, rfl, by with_unfolding_all decide⟩ default rfl)
        ⟨4#u32, rfl, by with_unfolding_all decide⟩ hit rfl
    cases tag
    · exact ⟨2#usize, afterInfo l, afterSelect l, (beforeSelect l, 3#usize), (afterSelect l, 4#usize),
        infoSchedule, select, rfl, suffixSelect, startSelect, .refl, selectStep, doneSelect⟩
    · exact ⟨3#usize, afterSelect l, afterDefault l, (beforeDefault l, 5#usize), (afterDefault l, 7#usize),
        selectSchedule, default, rfl, hitSchedule, startDefault, .refl, defaultMove.append defaultRet, doneDefault⟩
    · exact ⟨3#usize, afterSelect l, afterDefault l, (beforeDefault l, 5#usize), (afterDefault l, 7#usize),
        selectSchedule, default, rfl, hitSchedule, startDefault, defaultMove, defaultRet, doneDefault⟩
    · exact ⟨4#usize, afterDefault l, emitted l, (beforeHit l, 8#usize), (emitted l, 10#usize),
        defaultSchedule, hit, rfl, .refl, startHit, .refl, hitMove.append hitRet, doneHit⟩
    · exact ⟨4#usize, afterDefault l, emitted l, (beforeHit l, 8#usize), (emitted l, 10#usize),
        defaultSchedule, hit, rfl, .refl, startHit, hitMove, hitRet, doneHit⟩

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
