import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedPrepare
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedCaller
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedMiddle
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedFault
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedRefines
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSaved

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open ProgramSimulation (PairedReachable Relocation)
open LiftReachableFrames (SavedContinuationRelocation)
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallNestedWitness (st) : LiftMixed.ProgOf (stageCore st) := ⟨none⟩

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem finish : lift_finish plan functions pools = ok (.Ok core) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem sequential : lift_program beamProgram = ok (.Ok core) := by
  apply LiftParallel.sequential_at_prepared_base prepared finish
  · intro i within
    change i < 3 at within
    rcases i with _ | _ | _ | i
    all_goals first | omega | with_unfolding_all rfl
  · intro i f locals fAt localsAt
    have within := (List.getElem?_eq_some_iff.mp fAt).1
    change i.val < 3 at within
    have index : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases index with first | second | third
    · have eq : i = 0#usize := UScalar.eq_of_val_eq first
      subst i
      cases fAt
      cases localsAt
      exact planned_caller
    · have eq : i = 1#usize := UScalar.eq_of_val_eq second
      subst i
      cases fAt
      cases localsAt
      exact planned_middle
    · have eq : i = 2#usize := UScalar.eq_of_val_eq third
      subst i
      cases fAt
      cases localsAt
      exact planned_fault

/-- Exact compiler outputs and executions of the linked three-function program.
The two optimizer passes process all three functions and are projected separately. -/
structure ProductionNestedUnwind : Prop where
  prepared : lift_prepare beamProgram = ok (.Ok plan)
  parallel : lift_finish plan functions pools = ok (.Ok (stageCore .lifted))
  sequential : lift_program beamProgram = ok (.Ok (stageCore .lifted))
  callerMerged : opt.rewrite.merge_blocks caller = ok (2#u32, mergedCaller)
  middleMerged : opt.rewrite.merge_blocks forward = ok (1#u32, mergedMiddle)
  faultMerged : opt.rewrite.merge_blocks fault = ok (1#u32, mergedFault)
  callerCompacted : opt.rewrite.remove_unreachable mergedCaller = ok compactedCaller
  middleCompacted : opt.rewrite.remove_unreachable mergedMiddle = ok compactedMiddle
  faultCompacted : opt.rewrite.remove_unreachable mergedFault = ok compactedFault
  changed : stageCore .compacted ≠ stageCore .lifted
  sourceProjected : LiftSourceNames.projectModules linkage plan (fun _ => []) = some (raw, names)
  sourceExport : raw.tables.exports 31 32 1 = .function 2
  targetProjected : ∀ stage, LiftSsaExt.program (funIndex := none) (stageCore stage) external = some (code stage)
  targetExport : ∀ stage, (code stage).tables.exports 31 32 1 = .function 0
  sourceEntry : ∀ value extra, source value extra 0 = State.initial ⟨31, 2⟩ (process (extra + 6)) [value]
  targetEntry : ∀ stage value extra,
    target stage value extra 0 = State.initial ⟨31, 0⟩ (process (extra + 6)) [value]
  protectedCall : ∀ stage : Stage, (code stage).fetch ⟨31, stage.callPc⟩ =
    some (.caughtCall (.callDirect stage.entryPc [.param 6] (.keepMany [6])) stage.callEdge)
  middleCall : ∀ stage : Stage, (code stage).fetch ⟨31, Nested.middleCall stage⟩ =
    some (.reference (.control (.callDirect (innerEntry stage) [middleOperand stage] (.keepMany [4]))))
  landing : ∀ stage : Stage, (code stage).fetch ⟨31, stage.landingPc⟩ = some (.landing .tryHandler [7, 8, 9])
  reachedFault : ∀ stage value extra,
    PairedReachable (LiftGuard.sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (source value extra 10) (target stage value extra (faultIndex stage))
  faultStacks : ∀ stage value extra,
    (source value extra 10).stack = [sourceMiddle, sourceCaller value] ∧
    (target stage value extra (faultIndex stage)).stack = [targetMiddle stage, targetCaller stage value] ∧
    sourceMiddle.frame.handlers = [] ∧ (targetMiddle stage).frame.handlers = [] ∧
    (sourceCaller value).frame.handlers = [sourceHandler] ∧
    (targetCaller stage value).frame.handlers = [stage.callEdge.handler]
  savedRelocations : ∀ value : FullVal,
    List.Forall₂ (SavedContinuationRelocation (savedLayout .lifted .merged) (code .lifted) (code .merged))
      [targetMiddle .lifted, targetCaller .lifted value] [targetMiddle .merged, targetCaller .merged value] ∧
    List.Forall₂ (SavedContinuationRelocation (savedLayout .merged .compacted) (code .merged) (code .compacted))
      [targetMiddle .merged, targetCaller .merged value] [targetMiddle .compacted, targetCaller .compacted value]
  restored : ∀ stage value extra,
    PairedReachable (LiftGuard.sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (beamCaught value (extra + 1)) (ssaCaught stage value extra) ∧
    LiftMixed.StatesAgree (stageCore stage) (code stage) (beamCaught value (extra + 1))
      (ssaCaught stage value extra) ∧
    (beamCaught value (extra + 1)).frame.regs 1024 = some value ∧
    (ssaCaught stage value extra).frame.regs stage.savedSlot = some value
  returns : ∀ stage value extra,
    PairedReachable (LiftGuard.sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (source value extra 15) (ssaReturning stage value extra) ∧
    LiftGuard.sourceStep runtime raw (source value extra 15) = .done [.evReturn value] (.returned value) ∧
    LiftSsaExt.step runtime (code stage) (ssaReturning stage value extra) = .done [.evReturn value] (.returned value)
  traces : ∀ stage value extra,
    Traces (LiftSsaExt.step runtime (code stage)) (target stage value extra 0) =
      Traces (LiftGuard.sourceStep runtime raw) (source value extra 0)
  renamedTraces : ∀ stage value extra,
    LiftRename.RenamedObservableRefines names
      (Traces (LiftSsaExt.step runtime (code stage))
        (target stage (LiftRename.value (LiftRename.forward names) value) extra 0))
      (Traces (LiftGuard.sourceStep runtime raw) (source value extra 0))

theorem production_nested_unwind_restores_y : ProductionNestedUnwind where
  prepared := Nested.prepared
  parallel := finish
  sequential := Nested.sequential
  callerMerged := merge_caller
  middleMerged := merge_middle
  faultMerged := merge_fault
  callerCompacted := compact_caller
  middleCompacted := compact_middle
  faultCompacted := compact_fault
  changed := optimized_differs
  sourceProjected := raw_projected
  sourceExport := raw_export
  targetProjected := code_projected
  targetExport := code_export
  sourceEntry := fun _ _ => rfl
  targetEntry := by intro stage value extra; cases stage <;> rfl
  protectedCall := linked_protected_call
  middleCall := unprotected_call
  landing := Nested.landing
  reachedFault := reached_fault
  faultStacks := fault_stacks
  savedRelocations := saved_relocations
  restored := caught_restores_y
  returns := fun stage value extra =>
    ⟨reached_return stage value extra, (entry_to_return stage value extra).2.2.terminal rfl⟩
  traces := stage_traces
  renamedTraces := renamed_refines

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
