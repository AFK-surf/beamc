import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSource
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSsa
import BeamcProofs.Sim.BeamToSsa.LiftTryCallRefines
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedSavedUnwind
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSaved

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Spec FullMachine LiftGuard LiftReachableFrames
open BeamcProofs.Opt.Extracted
open ProgramSimulation (PairedReachable Steps)

theorem reached_fault (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (source value extra 10) (target stage value extra (faultIndex stage)) :=
  ⟨[], [], silent_path (source_steps value extra) 10 (by decide),
    silent_path (target_prefix stage value extra) _ (Nat.le_refl _), rfl⟩

/-- The reached fault is under exactly two saved callers. The first has no
handler, while the second carries the original TRY in both executions. -/
theorem fault_stacks (stage : Stage) (value : FullVal) (extra : Nat) :
    (source value extra 10).stack = [sourceMiddle, sourceCaller value] ∧
    (target stage value extra (faultIndex stage)).stack = [targetMiddle stage, targetCaller stage value] ∧
    sourceMiddle.frame.handlers = [] ∧ (targetMiddle stage).frame.handlers = [] ∧
    (sourceCaller value).frame.handlers = [sourceHandler] ∧
    (targetCaller stage value).frame.handlers = [stage.callEdge.handler] := by
  cases stage <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem raises (stage : Stage) (value : FullVal) (extra : Nat) :
    sourceStep runtime raw (source value extra 10) = (source value extra 10).raise badarith ∧
    LiftSsaExt.step runtime (code stage) (target stage value extra (faultIndex stage)) =
      (target stage value extra (faultIndex stage)).raise badarith :=
  arithmetic_raise (op := .Add) (source_arithmetic value extra) (target_arithmetic stage value extra)
    rfl (target_read stage value extra) (fun _ _ => .inl (by intro impossible; cases impossible))

theorem source_unwinds (_stage : Stage) (value : FullVal) (extra : Nat) :
    sourceStep runtime raw (source value extra 10) = .next [] (beamCaught value (extra + 1)) :=
  source_steps value extra 10 (by decide)

theorem target_unwinds (stage : Stage) (value : FullVal) (extra : Nat) :
    LiftSsaExt.step runtime (code stage) (target stage value extra (faultIndex stage)) =
      .next [] (ssaCaught stage value extra) := by
  let s := source value extra 10
  let t := target stage value extra (faultIndex stage)
  have clear : t.frame.handlers = [] := by cases stage <;> rfl
  obtain ⟨sourceStack, targetStack, _, middleClear, _, callerHandler⟩ := fault_stacks stage value extra
  have sourceRun := source_unwinds stage value extra
  rw [(raises stage value extra).1, State.raise, sourceStack] at sourceRun
  obtain ⟨arrived, _, run, _⟩ := unwind_paired_frames (fun agree => agree) (saved_protection stage value)
    (rightProcess := t.process) (rightFrame := t.frame) rfl clear sourceRun
  have skipped : ∀ caller ∈ [targetMiddle stage], caller.frame.handlers = [] := by
    simpa only [List.forall_mem_singleton] using middleClear
  have named := LiftSsaExt.unwind_to_saved_handler t.process badarith t.frame [targetMiddle stage] []
    (targetCaller stage value) stage.callEdge.handler [] clear skipped callerHandler
  have identified : arrived = ssaCaught stage value extra := by
    cases stage <;> exact (TracedStep.next_deterministic run named).2
  rw [(raises stage value extra).2, State.raise, targetStack, ← identified]
  exact run

/-- The raise skips g's unprotected continuation and restores f's saved Y0.
The landing state agreement refers to the same core as the projected code. -/
theorem caught_restores_y (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (beamCaught value (extra + 1)) (ssaCaught stage value extra) ∧
    LiftMixed.StatesAgree (stageCore stage) (code stage) (beamCaught value (extra + 1))
      (ssaCaught stage value extra) ∧
    (beamCaught value (extra + 1)).frame.regs 1024 = some value ∧
    (ssaCaught stage value extra).frame.regs stage.savedSlot = some value := by
  refine ⟨(reached_fault stage value extra).extend (.next (source_unwinds stage value extra) (.refl _))
    (.next (target_unwinds stage value extra) (.refl _)) rfl, ?_, rfl, ?_⟩
  · exact ⟨.inr (.inl ⟨sourceHandler, stage.callEdge.handler, badarith, rfl, rfl, rfl, rfl, rfl, rfl⟩), .nil, rfl⟩
  · cases stage <;> rfl

private theorem target_after_catch (stage : Stage) (value : FullVal) (extra : Nat) :
    Steps (LiftSsaExt.step runtime (code stage)) (ssaCaught stage value extra) [] (ssaReturning stage value extra) := by
  cases stage
  · exact .next (target_trampoline value extra) (.next (target_case .lifted value extra) (.refl _))
  · exact .next (target_case .merged value extra) (.refl _)
  · exact .next (target_case .compacted value extra) (.refl _)

theorem reached_return (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (source value extra 15) (ssaReturning stage value extra) := by
  have sourcePath : Steps (sourceStep runtime raw) (source value extra 11) [] (source value extra 15) :=
    .next (source_steps value extra 11 (by decide)) (.next (source_steps value extra 12 (by decide))
      (.next (source_steps value extra 13 (by decide)) (.next (source_steps value extra 14 (by decide)) (.refl _))))
  exact (caught_restores_y stage value extra).1.extend sourcePath (target_after_catch stage value extra) rfl

private theorem source_silent (value : FullVal) (extra : Nat) :
    Steps (sourceStep runtime raw) (source value extra 0) [] (source value extra 15) :=
  silent_path (source_steps value extra) _ (Nat.le_refl _)

private theorem target_silent (stage : Stage) (value : FullVal) (extra : Nat) :
    Steps (LiftSsaExt.step runtime (code stage)) (target stage value extra 0) [] (ssaReturning stage value extra) :=
  (silent_path (target_prefix stage value extra) _ (Nat.le_refl _)).append
    (.next (target_unwinds stage value extra) (target_after_catch stage value extra))

theorem stage_traces (stage : Stage) (value : FullVal) (extra : Nat) :
    Traces (LiftSsaExt.step runtime (code stage)) (target stage value extra 0) =
      Traces (sourceStep runtime raw) (source value extra 0) := by
  funext trace
  exact propext ((traces_of_return (target_silent stage value extra) (target_done stage value extra) trace).trans
    (traces_of_return (source_silent value extra) (source_done value extra) trace).symm)

theorem renamed_refines (stage : Stage) (value : FullVal) (extra : Nat) :
    LiftRename.RenamedObservableRefines names
      (Traces (LiftSsaExt.step runtime (code stage))
        (target stage (LiftRename.value (LiftRename.forward names) value) extra 0))
      (Traces (sourceStep runtime raw) (source value extra 0)) :=
  renamed_traces_of_return names value (source_silent value extra) (target_silent stage _ extra)
    (source_done value extra) (target_done stage _ extra)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
