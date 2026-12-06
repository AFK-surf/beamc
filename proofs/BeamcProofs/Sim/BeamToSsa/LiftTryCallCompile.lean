import BeamcProofs.Sim.BeamToSsa.LiftTryCallEmission

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

theorem planned_caller : lift_planned plan 0#usize = ok (.Ok (caller, vec [])) := by
  have cast : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  simp only [lift_planned, cast, lift, bind_ok, lift_caller, core.result.Result.Insts.CoreOpsTry.branch]
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem planned_callee : lift_planned plan 1#usize = ok (.Ok (callee, vec [])) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    finish_lift_reduction

theorem finish : lift_finish plan functions pools = ok (.Ok (core atomVector)) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem sequential (prepared : lift_prepare beamProgram = ok (.Ok plan)) :
    lift_program beamProgram = ok (.Ok (core atomVector)) := by
  apply LiftParallel.sequential_at_prepared_base prepared finish
  · intro i within
    change i < 2 at within
    have index : i = 0 ∨ i = 1 := by omega
    rcases index with rfl | rfl
    all_goals with_unfolding_all rfl
  · intro i f locals fAt localsAt
    have within := (List.getElem?_eq_some_iff.mp fAt).1
    change i.val < 2 at within
    have index : i.val = 0 ∨ i.val = 1 := by omega
    rcases index with first | second
    · have eq : i = 0#usize := UScalar.eq_of_val_eq first
      subst i
      cases fAt
      cases localsAt
      exact planned_caller
    · have eq : i = 1#usize := UScalar.eq_of_val_eq second
      subst i
      cases fAt
      cases localsAt
      exact planned_callee

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
