import BeamcProofs.Sim.BeamToSsa.LiftFixtureData
import BeamcProofs.Sim.BeamToSsa.LiftFunction

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt beamc_core
open BeamcCore.Lift.ssa.program
open scoped Evaluation

/-- Use the same production verifier result when assembling a planned lift. -/
theorem planned_of_verified {plan : LiftPlan} {index : Usize} {fn : ssa.SsaFunction}
    {literals : alloc.vec.Vec ssa.LitNode}
    (lifted : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref
      (UScalar.cast .U32 index) = ok (.Ok (fn, literals)))
    (verified : ssa.verify.verify_function fn = ok (.Ok ())) :
    lift_planned plan index = ok (.Ok (fn, literals)) := by
  simp only [lift_planned, lift, bind_ok, lifted, core.result.Result.Insts.CoreOpsTry.branch]
  change Std.bind (ssa.verify.verify_function fn) _ = _
  simp only [verified, bind_ok]

macro "check_fixture_stage" : tactic =>
  `(tactic| (
    conv_lhs => cbv
    all_goals first | with_unfolding_all rfl | finish_lift_reduction))

/-- Check only the analysis phases of a closed function, recording their results. -/
macro "check_fixture_analysis" : tactic =>
  `(tactic| exact ⟨_, _, _, _, _, _,
    by check_fixture_stage, by check_fixture_stage, by check_fixture_stage, by check_fixture_stage,
    by check_fixture_stage, by check_fixture_stage, by check_fixture_stage⟩)

/-- Finish a concrete plan after reusing the checked seed, collection and atom table. -/
macro "check_fixture_prepare " prog:term:arg seed:term:arg seeded:term:arg
    collected:term:arg collection:term:arg success:term:arg table:term:arg : tactic =>
  `(tactic| (
    unfold lift_prepare lift_prepare_with_on_load
    dsimp only
    obtain ⟨_, collectorNew, seedRun⟩ := $seed
    simp only [collectorNew, seedRun, bind_ok]
    show (collect_input_modules $prog $seeded >>= _) = _
    have collectedRun := $collection
    simp only [collectedRun, bind_tc_ok]
    show (core.result.Result.Insts.CoreOpsTry.branch ($collected).1 >>= _) = _
    have collectSuccess := $success
    simp only [collectSuccess, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    show (ssa.atoms.AtomCollector.finish ($collected).2 >>= _) = _
    have finished := $table
    simp only [finished, bind_tc_ok]
    conv_lhs => cbv
    all_goals with_unfolding_all rfl))

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
