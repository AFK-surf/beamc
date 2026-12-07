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

private theorem paired_landing (stage : Stage) (value : FullVal) (extra : Nat) :
    ∃ arrived index,
      let s := source value extra 10
      let t := target stage value extra (faultIndex stage)
      FullMachine.unwind t.process badarith t.frame [targetMiddle stage, targetCaller stage value] = .next [] arrived ∧
      UnwindLanding (SavedFramesAcross (OriginalSaved value) (code .lifted) (savedLayouts stage) (code stage))
        [sourceMiddle, sourceCaller value] [targetMiddle stage, targetCaller stage value]
        s.process t.process badarith [] index (beamCaught value (extra + 1)) arrived := by
  let s := source value extra 10
  let t := target stage value extra (faultIndex stage)
  have clear : t.frame.handlers = [] := by cases stage <;> rfl
  obtain ⟨sourceStack, _, _, _, _, _⟩ := fault_stacks stage value extra
  have run := source_unwinds stage value extra
  rw [(raises stage value extra).1, State.raise, sourceStack] at run
  obtain ⟨merge, compact⟩ := saved_relocations value
  have initial := lifted_protection value
  cases stage
  · exact SavedFramesAcross.unwind (fun h => h.1) (initial.imp fun _ _ h => .emitted h)
      (rightProcess := t.process) (rightFrame := t.frame) rfl clear run
  · exact SavedFramesAcross.unwind (fun h => h.1) (SavedFramesAcross.relocate_once initial merge)
      (rightProcess := t.process) (rightFrame := t.frame) rfl clear run
  · exact unwind_merged_compacted (fun h => h.1) initial merge compact
      (tProc := t.process) (tFrame := t.frame) rfl clear run

private theorem target_unwinds_with_reads (stage : Stage) (value : FullVal) (extra : Nat) :
    LiftSsaExt.step runtime (code stage) (target stage value extra (faultIndex stage)) =
      .next [] (ssaCaught stage value extra) ∧
    [Stage.lifted.savedSlot, 6].map (ssaCaught .lifted value extra).frame.regs =
      [stage.savedSlot, 6].map (ssaCaught stage value extra).frame.regs := by
  obtain ⟨arrived, index, run, landed⟩ := paired_landing stage value extra
  have depth := landed.depth
  change index + 1 + 0 = 2 at depth
  obtain rfl : index = 1 := by omega
  have recognized := landed.target_state (caller := targetCaller stage value) (handler := stage.callEdge.handler) rfl rfl
  have exactState : arrived = ssaCaught stage value extra := by
    rw [recognized]
    cases stage <;> rfl
  obtain ⟨first, handler, _, initial, registered, chain⟩ := landed.saved_landing (source := sourceCaller value) rfl
  have originalCaller : first = targetCaller .lifted value := initial.2 (List.cons_ne_nil sourceHandler [])
  subst first
  have originalHandler : Stage.lifted.callEdge.handler = handler := (List.cons.inj registered).1
  subst handler
  refine ⟨?_, landing_reads stage value extra (exactState ▸ chain)⟩
  rw [(raises stage value extra).2, State.raise, (fault_stacks stage value extra).2.1, ← exactState]
  exact run

theorem target_unwinds (stage : Stage) (value : FullVal) (extra : Nat) :
    LiftSsaExt.step runtime (code stage) (target stage value extra (faultIndex stage)) =
      .next [] (ssaCaught stage value extra) :=
  (target_unwinds_with_reads stage value extra).1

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
  obtain ⟨step, reads⟩ := target_unwinds_with_reads stage value extra
  refine ⟨(reached_fault stage value extra).extend (.next (source_unwinds stage value extra) (.refl _))
    (.next step (.refl _)) rfl, ?_, rfl, ?_⟩
  · exact ⟨.inr (.inl ⟨sourceHandler, stage.callEdge.handler, badarith, rfl, rfl, rfl, rfl, rfl, rfl⟩), .nil, rfl⟩
  · rw [← Option.some.inj (congrArg List.head? reads)]
    rfl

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
