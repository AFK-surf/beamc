import BeamcProofs.Sim.BeamToSsa.LiftCatchLandingDriver
import BeamcProofs.Sim.BeamToSsa.LiftMixed
import Mathlib.Tactic.IntervalCases

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput Eff)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

theorem landing_started : LiftLiteral.BlockStarts afterBody 2#usize (cursor, 7#usize) := by
  refine ⟨emptyRegs, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem catch_step : LiftCfgSim.blockBody input 2#usize (cursor, 7#usize) = ok (.cont (afterCatch, 8#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem deallocate_step : LiftCfgSim.blockBody input 2#usize (afterCatch, 8#usize) = ok (.cont (afterCatch, 9#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem return_step : LiftCfgSim.blockBody input 2#usize (afterCatch, 9#usize) = ok (.cont (emitted, 10#usize)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals finish_lift_reduction

theorem landing_done : LiftCfgSim.blockBody input 2#usize (emitted, 10#usize) = ok (.done (.Ok (), emitted)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem infoSchedule :
    LiftCfgSim.FunctionEmissionSteps input (scheduled, 0#usize) (afterInfo, 1#usize) :=
  .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ info_emit rfl

private theorem bodySchedule :
    LiftCfgSim.FunctionEmissionSteps input (scheduled, 0#usize) (afterBody, 2#usize) :=
  .emit infoSchedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ protected_emit rfl

/-- A hand-built fixture: it claims no source program, so its lifts carry no origin. -/
local instance progOfLiftCatchLandingFixture : LiftMixed.ProgOf core := ⟨none⟩

def linked : LiftMixed.LinkedLift core fn where
  input := input
  ready := analyzed
  emitted := emitted
  installed := by simp [core, vec]
  prepared := ⟨info, prepared⟩
  liftAll := all_emit
  compaction := compacted
  start := scheduled
  startEffects := rfl
  stop := 3#usize
  schedule := .emit bodySchedule ⟨3#u32, rfl, by with_unfolding_all decide⟩ landing_emit rfl
  startNamed := by
    unfold LiftLiteral.ParamsBelow
    with_unfolding_all decide
  startSlots := by with_unfolding_all decide
  startTables := rfl
  origin := fun _ named => nomatch named

theorem catch_emits : linked.emitsIn 2#usize 7#usize cursor := by
  have run : LiftCfgSim.EmissionSteps input 2#usize (cursor, 7#usize) (emitted, 10#usize) :=
    .next (.next (.next .refl catch_step catch_dispatch rfl) deallocate_step deallocate_dispatch rfl)
      return_step return_dispatch rfl
  exact ⟨3#usize, afterBody, emitted, (cursor, 7#usize), (emitted, 10#usize),
    bodySchedule, landing_emit, rfl, .refl, landing_started, .refl, run, landing_done⟩

open BeamcProofs.Opt.Extracted

private def discoveryStart : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE, ssa.verify.NONE]

def visited : alloc.vec.Vec U32 := vec [0#u32, ssa.verify.NONE, 1#u32, 3#u32, 2#u32]

private theorem discover :
    ssa.verify.compact_and_mark_loops_core_loop0 emitted.blocks (alloc.vec.Vec.len emitted.blocks)
      discoveryStart (vec [0#u32]) 0#usize false = ok (visited, false) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

theorem visited_rows (i : Nat) : BeamcProofs.Ssa.marked visited.val i ↔
    LiftReachability.Reachable emitted.blocks i := by
  have onlyEntry (j : Nat) (marked : BeamcProofs.Ssa.marked discoveryStart.val j) : j = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      have inside := BeamcProofs.Ssa.marked_in_range marked
      change j + 1 < 5 at inside
      have bound : j < 4 := by omega
      interval_cases j <;> exact (marked rfl).elim
  exact (LiftReachability.visit_reachable (by with_unfolding_all decide) rfl rfl onlyEntry rfl discover).2.2 i

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchExample
