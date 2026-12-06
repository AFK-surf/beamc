import BeamcProofs.Sim.BeamToSsa.LiftTryCallPrepare32
import BeamcProofs.Sim.BeamToSsa.LiftTryCallPrepare64
import BeamcProofs.Sim.BeamToSsa.LiftTryCallCompile
import BeamcProofs.Sim.BeamToSsa.LiftTryCallRefines

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open ProgramSimulation (PairedReachable)

/-- The two stages run on the callee. The protected caller keeps its rows
and exception edge, and all three whole-program projections link both
functions at their actual positions. -/
structure ProductionUnwind : Prop where
  prepared : lift_prepare beamProgram = ok (.Ok plan)
  callerCompiled : lift_planned plan 0#usize = ok (.Ok (caller, vec []))
  calleeCompiled : lift_planned plan 1#usize = ok (.Ok (callee, vec []))
  parallel : lift_finish plan functions pools = ok (.Ok Stage.lifted.core)
  sequential : lift_program beamProgram = ok (.Ok Stage.lifted.core)
  merged : opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee)
  compacted : opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee
  changed : Stage.compacted.core ≠ Stage.lifted.core
  projected : ∀ stage : Stage, LiftSsaExt.program stage.core external = some stage.code
  sourceProjected : LiftSourceNames.projectModules linkage plan (fun _ => []) = some (raw, names)
  sourceExport : raw.tables.exports 31 32 1 = .function 2
  targetExport : ∀ stage : Stage, stage.code.tables.exports 31 32 1 = .function 0
  unwinds : ∀ stage : Stage,
    LiftMixed.StatesAgree Stage.lifted.core stage.code beamCaught ssaCaught ∧
    beamCaught.frame.regs 1024 = some value ∧ ssaCaught.frame.regs 2 = some value
  returns : ∀ stage : Stage,
    PairedReachable (LiftGuard.sourceStep runtime raw) (LiftSsaExt.step runtime stage.code)
      (sourceState 0) (ssaPrefix stage 0) (sourceState 12) ssaReturning
  sourceReturn : LiftGuard.sourceStep runtime raw (sourceState 12) =
    .done [.evReturn value] (.returned value)
  targetReturn : ∀ stage : Stage, LiftSsaExt.step runtime stage.code ssaReturning =
    .done [.evReturn value] (.returned value)
  traces : ∀ stage : Stage, Traces (LiftSsaExt.step runtime stage.code) (ssaPrefix stage 0) =
    Traces (LiftGuard.sourceStep runtime raw) (sourceState 0)

/-- A production BEAM program reaches the same protected caller and returns
its saved Y0 through the independently compiled and optimized SSA paths. -/
theorem production_try_call_restores_y : ProductionUnwind where
  prepared := System.Platform.numBits_eq.elim prepare32 prepare64
  callerCompiled := planned_caller
  calleeCompiled := planned_callee
  parallel := finish
  sequential := TryCall.sequential (System.Platform.numBits_eq.elim prepare32 prepare64)
  merged := merge_callee
  compacted := compact_callee
  changed := optimized_differs
  projected := code_projected
  sourceProjected := raw_projected
  sourceExport := raw_export
  targetExport := code_export
  unwinds := fun stage => (caught_restores_y stage).2
  returns := reached_return
  sourceReturn := source_done
  targetReturn := target_done
  traces := stage_traces

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
