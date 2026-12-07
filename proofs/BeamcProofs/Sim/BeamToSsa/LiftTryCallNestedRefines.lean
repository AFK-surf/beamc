import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSource
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSsa
import BeamcProofs.Sim.BeamToSsa.LiftTryCallRefines
import BeamcProofs.Sim.BeamToSsa.LiftContinuationTransfer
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

private theorem paired_saved (stage : Stage) (value : FullVal) (extra : Nat) :
    ContinuationStates (OriginalSaved value) (code .lifted) (code stage) (savedLayouts stage)
      (source value extra 10) (target stage value extra (faultIndex stage)) := by
  refine ⟨?_, by cases stage <;> rfl⟩
  rw [(fault_stacks stage value extra).1, (fault_stacks stage value extra).2.1]
  obtain ⟨merge, compact⟩ := saved_relocations value
  have initial := lifted_protection value
  cases stage
  · exact initial.imp (fun _ _ h => .emitted h)
  · exact SavedFramesAcross.relocate_once initial merge
  · exact SavedFramesAcross.relocate_merged_compacted initial merge compact

private theorem raise_site (stage : Stage) (value : FullVal) (extra : Nat) :
    ContinuationSite (stageCore .lifted) (OriginalSaved value) (code .lifted) (code stage) runtime raw
      (source value extra 10) (target stage value extra (faultIndex stage)) (.raising badarith) :=
  .raising (fun h => h.1) (raises stage value extra).1 (raises stage value extra).2 rfl
    (by cases stage <;> rfl)

private theorem unwind_location (stage : Stage) (value : FullVal) (extra : Nat) {index : Nat} {arrived : State Unit}
    (landed : UnwindLanding (SavedFramesAcross (OriginalSaved value) (code .lifted) (savedLayouts stage) (code stage))
      (source value extra 10).stack (target stage value extra (faultIndex stage)).stack
      (source value extra 10).process (target stage value extra (faultIndex stage)).process
      badarith [] index (beamCaught value (extra + 1)) arrived) :
    index = 1 ∧ arrived = ssaCaught stage value extra := by
  obtain rfl := landed.index_of_depth (expected := 1) rfl
  have recognized := landed.target_state (caller := targetCaller stage value) (handler := stage.callEdge.handler)
    (by cases stage <;> rfl) rfl
  refine ⟨rfl, ?_⟩
  rw [recognized]
  cases stage <;> rfl

private theorem target_unwinds_with_reads (stage : Stage) (value : FullVal) (extra : Nat) :
    LiftSsaExt.step runtime (code stage) (target stage value extra (faultIndex stage)) =
      .next [] (ssaCaught stage value extra) ∧
    [Stage.lifted.savedSlot, 6].map (ssaCaught .lifted value extra).frame.regs =
      [stage.savedSlot, 6].map (ssaCaught stage value extra).frame.regs := by
  obtain ⟨arrived, _, run, _, index, landed, landing⟩ :=
    (raise_site stage value extra).match_step (paired_saved stage value extra) (source_unwinds stage value extra)
  obtain ⟨rfl, exactState⟩ := unwind_location stage value extra landed
  obtain ⟨first, handler, _, initial, registered, chain⟩ := landing (chosen := sourceCaller value) rfl
  have originalCaller : first = targetCaller .lifted value := initial.2 (List.cons_ne_nil sourceHandler [])
  subst first
  have originalHandler : Stage.lifted.callEdge.handler = handler := (List.cons.inj registered).1
  subst handler
  exact ⟨exactState ▸ run, landing_reads stage value extra (exactState ▸ chain)⟩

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
    SavedStackSteps (LiftSsaExt.step runtime (code stage)) (ssaCaught stage value extra) (ssaReturning stage value extra) := by
  cases stage
  · exact .next (target_trampoline value extra) rfl (.next (target_case .lifted value extra) rfl .refl)
  · exact .next (target_case .merged value extra) rfl .refl
  · exact .next (target_case .compacted value extra) rfl .refl

/-- The production unwind crosses the handler-free saved caller, then
each machine runs its own silent handler prefix and returns the saved Y0. -/
theorem unwind_and_return (stage : Stage) (value : FullVal) (extra : Nat) :
    let start := (source value extra 10, target stage value extra (faultIndex stage))
    let finish := (source value extra 15, ssaReturning stage value extra)
    Steps (sourceStep runtime raw) start.1 [] finish.1 ∧
    Steps (LiftSsaExt.step runtime (code stage)) start.2 [] finish.2 ∧
    ContinuationChain (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (PairedContinuationStep (stageCore .lifted) (OriginalSaved value) (code .lifted) (code stage)
        (savedLayouts stage) runtime raw)
      (TerminalReturns (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage)))
      start finish [.raising badarith, .returning value] (some value) := by
  have sourcePath : SavedStackSteps (sourceStep runtime raw) (source value extra 11) (source value extra 15) :=
    .next (source_steps value extra 11 (by decide)) rfl (.next (source_steps value extra 12 (by decide)) rfl
      (.next (source_steps value extra 13 (by decide)) rfl (.next (source_steps value extra 14 (by decide)) rfl .refl)))
  have done : TerminalReturnSite raw (code stage) (source value extra 15, ssaReturning stage value extra) value := by
    refine ⟨.param (if stage = .lifted then 4 else 1), source_return_row value extra, ?_, rfl, ?_, rfl⟩
    all_goals cases stage <;> with_unfolding_all rfl
  have path : ContinuationChain (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (GuardedContinuationStep (stageCore .lifted) (OriginalSaved value) (code .lifted) (code stage)
        (savedLayouts stage) runtime raw) (TerminalReturnSite raw (code stage))
      (source value extra 10, target stage value extra (faultIndex stage))
      (source value extra 15, ssaReturning stage value extra)
      [.raising badarith, .returning value] (some value) := by
    refine ContinuationChain.append (restActions := [.returning value])
      (.transfer (middle := (beamCaught value (extra + 1), ssaCaught stage value extra))
        ⟨raise_site stage value extra, source_unwinds stage value extra, ?_⟩ .stop) rfl ?_
    · exact .silent (middle := (source value extra 15, ssaReturning stage value extra))
        sourcePath (target_after_catch stage value extra) (by cases stage <;> rfl) (.finish done)
    · intro next evidence
      obtain ⟨_, landed, _⟩ := evidence
      exact (unwind_location stage value extra landed).2
  obtain ⟨left, right, _, checked⟩ := continuation_steps path (paired_saved stage value extra)
  exact ⟨left, right, checked⟩

theorem reached_return (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (source value extra 15) (ssaReturning stage value extra) := by
  obtain ⟨left, right, _⟩ := unwind_and_return stage value extra
  exact (reached_fault stage value extra).extend left right rfl

private theorem source_silent (value : FullVal) (extra : Nat) :
    Steps (sourceStep runtime raw) (source value extra 0) [] (source value extra 15) :=
  silent_path (source_steps value extra) _ (Nat.le_refl _)

private theorem target_silent (stage : Stage) (value : FullVal) (extra : Nat) :
    Steps (LiftSsaExt.step runtime (code stage)) (target stage value extra 0) [] (ssaReturning stage value extra) :=
  (silent_path (target_prefix stage value extra) _ (Nat.le_refl _)).append
    (unwind_and_return stage value extra).2.1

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
