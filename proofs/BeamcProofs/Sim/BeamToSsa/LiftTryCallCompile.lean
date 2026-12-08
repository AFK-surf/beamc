import BeamcProofs.Sim.BeamToSsa.LiftTryCallEmission
import BeamcProofs.Sim.BeamToSsa.LiftTryCallCallee
import BeamcProofs.Sim.BeamToSsa.LiftTryCallVerifier

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

theorem planned_caller : lift_planned plan 0#usize = ok (.Ok (caller, vec [])) := by
  apply planned_of_verified _ caller_verified
  rw [show UScalar.cast .U32 (0#usize) = 0#u32 from UScalar.eq_of_val_eq (by simp)]
  exact lift_caller

private theorem finish32 (bits : System.Platform.numBits = 32) :
    lift_finish plan functions pools = ok (.Ok (core atomVector)) := by
  conv_lhs => cbv
  with_unfolding_all rfl

private theorem finish64 (bits : System.Platform.numBits = 64) :
    lift_finish plan functions pools = ok (.Ok (core atomVector)) := by
  conv_lhs => cbv
  with_unfolding_all rfl

theorem finish : lift_finish plan functions pools = ok (.Ok (core atomVector)) :=
  System.Platform.numBits_eq.elim finish32 finish64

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
