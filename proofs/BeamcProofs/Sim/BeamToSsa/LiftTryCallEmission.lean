import BeamcProofs.Sim.BeamToSsa.LiftEmissionAppend
import BeamcProofs.Sim.BeamToSsa.LiftFixtureSchedule
import BeamcProofs.Sim.BeamToSsa.LiftTryCallAnalyze
import BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift lift_function)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

theorem started : LiftLiteral.BlockStarts afterInfo 1#usize (beforeBody, 3#usize) := by
  refine ⟨emptyRegs, ?_, ?_⟩
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem body_done : LiftCfgSim.blockBody input 1#usize (afterBody, 11#usize) =
    ok (.done (.Ok (), afterBody)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem continuing_step {before after : FnLift} {i j : Usize}
    (bound : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) before.bend 1#usize =
      ok 11#usize)
    (inside : i < 11#usize) (active : core.option.Option.is_some before.cur = true)
    (ran : LiftCfgSim.blockBody input 1#usize (before, i) = ok (.cont (after, j))) :
    LiftCfgSim.EmissionSteps input 1#usize (before, i) (after, j) := by
  have dispatch := ran
  simp only [LiftCfgSim.blockBody, FnLift.lift_block_loop2.body, bound, bind_ok, ite_eq_left inside,
    active, ite_true] at dispatch
  obtain ⟨⟨outcome, updated⟩, emittedStep, dispatch⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
  cases outcome with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dispatch
  | Ok consumed =>
    change Aeneas.Std.bind (ok (core.ops.control_flow.ControlFlow.Continue consumed)) _ = _ at dispatch
    rw [bind_ok] at dispatch
    obtain ⟨width, widthRun, dispatch⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
    obtain ⟨index, indexRun, dispatched⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp dispatch
    have pair : (updated, index) = (after, j) := by simpa using dispatched
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have widthEq := UScalar.add_equiv 1#usize consumed
    have indexEq := UScalar.add_equiv i width
    rw [widthRun] at widthEq
    rw [indexRun] at indexEq
    refine .next .refl ran emittedStep ?_
    simp at widthEq indexEq
    change index.val = i.val + 1 + consumed.val
    omega

private theorem body_step (i : Nat) (inside : i < 8) :
    LiftCfgSim.EmissionSteps input 1#usize (bodyCursor i, bodyIndex i)
      (bodyCursor (i + 1), bodyIndex (i + 1)) := by
  have block := body_block i inside
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals try omega
  all_goals exact continuing_step (by with_unfolding_all rfl) (by with_unfolding_all decide) rfl block

theorem body_path (a n : Nat) (inside : a + n ≤ 8) :
    LiftCfgSim.EmissionSteps input 1#usize (bodyCursor a, bodyIndex a)
      (bodyCursor (a + n), bodyIndex (a + n)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact LiftCfgSim.EmissionSteps.append (ih (by omega)) (body_step (a + n) (by omega))

theorem info_schedule :
    LiftCfgSim.FunctionEmissionSteps input (scheduled, 0#usize) (afterInfo, 1#usize) :=
  .emit .refl ⟨1#u32, rfl, by with_unfolding_all decide⟩ info_emit rfl

private theorem body_schedule :
    LiftCfgSim.FunctionEmissionSteps input (scheduled, 0#usize) (afterBody, 2#usize) :=
  .emit info_schedule ⟨2#u32, rfl, by with_unfolding_all decide⟩ body_emit rfl

/-- A hand-built fixture: it claims no source program, so its lifts carry no origin. -/
local instance progOfLiftTryCallEmission (atoms : alloc.vec.Vec String) : LiftMixed.ProgOf (core atoms) := ⟨none⟩

def linked : LiftMixed.LinkedLift (core atomVector) caller where
  input := input
  ready := analyzed
  emitted := callerEmitted
  installed := by simp [core, functions, vec]
  prepared := ⟨callerInfo, caller_analysis⟩
  liftAll := all_emit
  compaction := compact_rows
  start := scheduled
  startEffects := rfl
  stop := 3#usize
  schedule := .emit body_schedule ⟨3#u32, rfl, by with_unfolding_all decide⟩ handler_emit rfl
  startNamed := by
    unfold LiftLiteral.ParamsBelow
    with_unfolding_all decide
  startSlots := slotsDistinct (vec [vec [], vec [0#u32], vec [3#u32]])
  startTables := rfl
  origin := fun _ named => nomatch named

theorem lift_caller : lift_function plan.prog plan.ctx plan.literals.deref 0#u32 = ok (.Ok (caller, vec [])) := by
  apply LiftFunction.lift_function_of_emission
    (info := callerInfo) (m := beamModule) (mc := moduleContext) (ready := analyzed) (emitted := callerEmitted)
    (blocks := caller.blocks) (params := caller.param_types)
  case prepared => exact caller_analysis
  case emission => exact all_emit
  case compacted => exact compact_rows
  all_goals rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
