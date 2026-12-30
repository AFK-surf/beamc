import BeamcProofs.Sim.BeamToSsa.LiftTailCallCallerAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftTailCallCalleeAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftTailCallCallerEmission
import BeamcProofs.Sim.BeamToSsa.LiftTailCallCalleeEmission
import BeamcProofs.Sim.BeamToSsa.LiftTailCallVerify

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall

open Aeneas Aeneas.Std Result
open BeamcCore.Lift BeamcCore.Opt beamc_core BeamcCore.Lift.ssa.program
open ssa.lift (lift_function)
open scoped LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem callerCompacts :
    ssa.verify.compact_and_mark_loops_core (rawRows true) = ok (.Ok caller.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem calleeCompacts :
    ssa.verify.compact_and_mark_loops_core (rawRows false) = ok (.Ok callee.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem liftCaller (table : ssa.atoms.AtomTable) :
    let p := planFromAtoms table
    lift_function p.prog p.ctx p.literals.deref 0#u32 = ok (.Ok (caller, vec [])) := by
  let l := inputFromAtoms table
  apply LiftFunction.lift_function_of_emission (m := beamModule) (mc := l.mc)
    (info := functionInfo true) (ready := analyzedState true l) (emitted := emittedState true l)
    (blocks := caller.blocks) (params := caller.param_types)
  case prepared => exact analyzeCaller table
  case emission =>
    exact System.Platform.numBits_eq.elim
      (fun bits => emitCaller32 bits table) (fun bits => emitCaller64 bits table)
  case compacted => exact callerCompacts
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem liftCallee (table : ssa.atoms.AtomTable) :
    let p := planFromAtoms table
    lift_function p.prog p.ctx p.literals.deref 1#u32 = ok (.Ok (callee, vec [])) := by
  let l := inputFromAtoms table
  apply LiftFunction.lift_function_of_emission (m := beamModule) (mc := l.mc)
    (info := functionInfo false) (ready := analyzedState false l) (emitted := emittedState false l)
    (blocks := callee.blocks) (params := callee.param_types)
  case prepared => exact analyzeCallee table
  case emission =>
    exact System.Platform.numBits_eq.elim
      (fun bits => emitCallee32 bits table) (fun bits => emitCallee64 bits table)
  case compacted => exact calleeCompacts
  all_goals
    rcases System.Platform.numBits_eq with bits | bits
    all_goals
      conv_lhs => cbv
      with_unfolding_all rfl

private theorem castZero : UScalar.cast .U32 (0#usize) = 0#u32 := by
  apply UScalar.eq_of_val_eq
  simp

private theorem castOne : UScalar.cast .U32 (1#usize) = 1#u32 := by
  apply UScalar.eq_of_val_eq
  simp

theorem plannedCaller (table : ssa.atoms.AtomTable) :
    lift_planned (planFromAtoms table) 0#usize = ok (.Ok (caller, vec [])) := by
  simp only [lift_planned, castZero, lift, bind_ok, liftCaller table,
    core.result.Result.Insts.CoreOpsTry.branch]
  change (ssa.verify.verify_function caller >>= _) = _
  rw [verifyCaller]
  conv_lhs => cbv
  with_unfolding_all rfl

theorem plannedCallee (table : ssa.atoms.AtomTable) :
    lift_planned (planFromAtoms table) 1#usize = ok (.Ok (callee, vec [])) := by
  simp only [lift_planned, castOne, lift, bind_ok, liftCallee table,
    core.result.Result.Insts.CoreOpsTry.branch]
  change (ssa.verify.verify_function callee >>= _) = _
  rw [verifyCallee]
  conv_lhs => cbv
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TailCall
