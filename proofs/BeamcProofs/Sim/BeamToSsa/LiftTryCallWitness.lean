import BeamcProofs.Sim.BeamToSsa.LiftTryCallPrepare32
import BeamcProofs.Sim.BeamToSsa.LiftTryCallPrepare64
import BeamcProofs.Sim.BeamToSsa.LiftTryCallCompile
import BeamcProofs.Sim.BeamToSsa.LiftTryCallRefines

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open ProgramSimulation (PairedReachable)

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallWitness (st : Stage) : LiftMixed.ProgOf st.core := ⟨none⟩

/-- Both functions pass through the production optimizer. The caller's
exception edge follows the landing instruction through merging and
compaction, and each program is projected independently. -/
structure ProductionUnwind : Prop where
  prepared : lift_prepare beamProgram = ok (.Ok plan)
  callerCompiled : lift_planned plan 0#usize = ok (.Ok (caller, vec []))
  calleeCompiled : lift_planned plan 1#usize = ok (.Ok (callee, vec []))
  parallel : lift_finish plan functions pools = ok (.Ok Stage.lifted.core)
  sequential : lift_program beamProgram = ok (.Ok Stage.lifted.core)
  merged : opt.rewrite.merge_blocks callee = ok (1#u32, mergedCallee)
  compacted : opt.rewrite.remove_unreachable mergedCallee = ok compactedCallee
  callerMerged : opt.rewrite.merge_blocks caller = ok (2#u32, mergedCaller)
  callerCompacted : opt.rewrite.remove_unreachable mergedCaller = ok compactedCaller
  changed : Stage.compacted.core ≠ Stage.lifted.core
  projected : ∀ stage : Stage, LiftSsaExt.program (funIndex := none) stage.core external = some stage.code
  sourceProjected : LiftSourceNames.projectModules linkage plan (fun _ => []) = some (raw, names)
  sourceExport : raw.tables.exports 31 32 1 = .function 2
  targetExport : ∀ stage : Stage, stage.code.tables.exports 31 32 1 = .function 0
  exceptionEdge : ∀ stage : Stage,
    stage.code.fetch ⟨31, stage.callPc⟩ =
      some (.caughtCall (.callDirect stage.entryPc [.param 6] (.keepMany [6])) stage.callEdge)
  landing : ∀ stage : Stage,
    stage.code.fetch ⟨31, stage.landingPc⟩ = some (.landing .tryHandler [7, 8, 9])
  unwinds : ∀ (stage : Stage) (value : FullVal) (extra : Nat),
    LandedTogether (beamCaught value extra) (ssaCaught stage value extra) ∧
    (beamCaught value extra).frame.regs 1024 = some value ∧
    (ssaCaught stage value extra).frame.regs stage.savedSlot = some value
  liftedAgrees : ∀ (value : FullVal) (extra : Nat),
    LiftMixed.StatesAgree Stage.lifted.core Stage.lifted.code (beamCaught value extra) (ssaCaught .lifted value extra)
  returns : ∀ (stage : Stage) (value : FullVal) (extra : Nat),
    PairedReachable (LiftGuard.sourceStep runtime raw) (LiftSsaExt.step runtime stage.code)
      (sourceState value extra 0) (ssaPrefix stage value extra 0)
      (sourceState value extra 12) (ssaReturning stage value extra)
  sourceReturn : ∀ (value : FullVal) (extra : Nat),
    LiftGuard.sourceStep runtime raw (sourceState value extra 12) = .done [.evReturn value] (.returned value)
  targetReturn : ∀ (stage : Stage) (value : FullVal) (extra : Nat),
    LiftSsaExt.step runtime stage.code (ssaReturning stage value extra) = .done [.evReturn value] (.returned value)
  traces : ∀ (stage : Stage) (value : FullVal) (extra : Nat),
    Traces (LiftSsaExt.step runtime stage.code) (ssaPrefix stage value extra 0) =
      Traces (LiftGuard.sourceStep runtime raw) (sourceState value extra 0)
  renamedTraces : ∀ (stage : Stage) (value : FullVal) (extra : Nat),
    LiftRename.RenamedObservableRefines names
      (Traces (LiftSsaExt.step runtime stage.code)
        (ssaPrefix stage (LiftRename.value (LiftRename.forward names) value) extra 0))
      (Traces (LiftGuard.sourceStep runtime raw) (sourceState value extra 0))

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
  callerMerged := merge_caller
  callerCompacted := compact_caller
  changed := optimized_differs
  projected := code_projected
  sourceProjected := raw_projected
  sourceExport := raw_export
  targetExport := code_export
  exceptionEdge := target_call
  landing := target_landing
  unwinds := fun stage value extra => (caught_restores_y stage value extra).2
  liftedAgrees := lifted_agrees
  returns := reached_return
  sourceReturn := source_done
  targetReturn := target_done
  traces := stage_traces
  renamedTraces := exception_renamed_refines

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
