import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSource
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSsa
import BeamcProofs.Sim.BeamToSsa.LiftTryCallRefines
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedCalls
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSaved

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Spec FullMachine LiftGuard LiftReachableFrames
open BeamcProofs.Opt.Extracted
open ProgramSimulation (PairedReachable Steps)

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallNestedRefines (st) : LiftMixed.ProgOf (stageCore st) := ⟨none⟩

/-- Replay a chain from the two entries. The reachability results below use it. -/
private theorem reached_by {stage : Stage} {value : FullVal} {extra : Nat} {finish : State Unit × State Unit}
    {actions : List ContinuationAction} {result : Option FullVal}
    (path : CallChain stage value (source value extra 0, target stage value extra 0) finish actions result) :
    Steps (sourceStep runtime raw) (source value extra 0) [] finish.1 ∧
    Steps (LiftSsaExt.step runtime (code stage)) (target stage value extra 0) [] finish.2 ∧
    ContinuationChain (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (PairedContinuationStep (stageCore .lifted) (OriginalSaved value) (code .lifted) (code stage)
        (savedLayouts stage) runtime raw)
      (TerminalReturns (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage)))
      (source value extra 0, target stage value extra 0) finish actions result := by
  obtain ⟨left, right, _, checked⟩ := continuation_steps path
    ⟨by cases stage <;> exact .nil, by cases stage <;> rfl⟩
  exact ⟨left, right, checked⟩

theorem reached_fault (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (source value extra 10) (target stage value extra (faultIndex stage)) := by
  obtain ⟨left, right, _⟩ := reached_by (entry_to_fault stage value extra)
  exact ⟨[], [], left, right, rfl⟩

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
    rfl (target_read stage value extra) rfl

theorem source_unwinds (_stage : Stage) (value : FullVal) (extra : Nat) :
    sourceStep runtime raw (source value extra 10) = .next [] (beamCaught value (extra + 1)) :=
  source_steps value extra 10 (by decide)

private theorem paired_saved (stage : Stage) (value : FullVal) (extra : Nat) :
    ContinuationStates (OriginalSaved value) (code .lifted) (code stage) (savedLayouts stage)
      (source value extra 10) (target stage value extra (faultIndex stage)) := by
  refine ⟨?_, by cases stage <;> rfl⟩
  rw [(fault_stacks stage value extra).1, (fault_stacks stage value extra).2.1]
  exact frames_at_stage stage value

private theorem raise_site (stage : Stage) (value : FullVal) (extra : Nat) :
    ContinuationSite (stageCore .lifted) (OriginalSaved value) (code .lifted) (code stage) (savedLayouts stage)
      runtime raw (source value extra 10) (target stage value extra (faultIndex stage)) (.raising badarith) :=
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

private theorem unwind_reads (stage : Stage) (value : FullVal) (extra : Nat) :
    [Stage.lifted.savedSlot, 6].map (ssaCaught .lifted value extra).frame.regs =
      [stage.savedSlot, 6].map (ssaCaught stage value extra).frame.regs := by
  obtain ⟨arrived, _, _, _, index, landed, landing⟩ :=
    (raise_site stage value extra).match_step (paired_saved stage value extra) (source_unwinds stage value extra)
  obtain ⟨rfl, exactState⟩ := unwind_location stage value extra landed
  obtain ⟨first, handler, _, initial, registered, chain⟩ := landing (chosen := sourceCaller value) rfl
  have originalCaller : first = targetCaller .lifted value := initial.2 (List.cons_ne_nil sourceHandler [])
  subst first
  have originalHandler : Stage.lifted.callEdge.handler = handler := (List.cons.inj registered).1
  subst handler
  exact landing_reads stage value extra (exactState ▸ chain)

private theorem unwind_chain (stage : Stage) (value : FullVal) (extra : Nat) :
    CallChain stage value (source value extra 10, target stage value extra (faultIndex stage))
      (beamCaught value (extra + 1), ssaCaught stage value extra) [.raising badarith] none :=
  .transfer ⟨raise_site stage value extra, source_unwinds stage value extra,
    fun ⟨_, landed, _⟩ => (unwind_location stage value extra landed).2⟩ .stop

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
  obtain ⟨left, right, _⟩ := reached_by ((entry_to_fault stage value extra).append rfl (unwind_chain stage value extra))
  refine ⟨⟨[], [], left, right, rfl⟩, ?_, rfl, ?_⟩
  · exact ⟨.inr (.inl ⟨sourceHandler, stage.callEdge.handler, badarith, rfl, rfl, rfl, .inl rfl, rfl, rfl⟩), .nil, rfl⟩
  · rw [← Option.some.inj (congrArg List.head? (unwind_reads stage value extra))]
    rfl

private theorem target_after_catch (stage : Stage) (value : FullVal) (extra : Nat) :
    SavedStackSteps (LiftSsaExt.step runtime (code stage)) (ssaCaught stage value extra) (ssaReturning stage value extra) := by
  cases stage
  · exact .next (target_trampoline value extra) rfl (.next (target_case .lifted value extra) rfl .refl)
  · exact .next (target_case .merged value extra) rfl .refl
  · exact .next (target_case .compacted value extra) rfl .refl

private theorem handler_chain (stage : Stage) (value : FullVal) (extra : Nat) :
    CallChain stage value (source value extra 10, target stage value extra (faultIndex stage))
      (source value extra 15, ssaReturning stage value extra) [.raising badarith, .returning value] (some value) := by
  have sourcePath : SavedStackSteps (sourceStep runtime raw) (source value extra 11) (source value extra 15) :=
    .next (source_steps value extra 11 (by decide)) rfl (.next (source_steps value extra 12 (by decide)) rfl
      (.next (source_steps value extra 13 (by decide)) rfl (.next (source_steps value extra 14 (by decide)) rfl .refl)))
  have done : TerminalReturnSite raw (code stage) (source value extra 15, ssaReturning stage value extra) value := by
    refine ⟨.param (if stage = .lifted then 4 else 1), source_return_row value extra, ?_, rfl, ?_, rfl⟩
    all_goals cases stage <;> with_unfolding_all rfl
  exact (unwind_chain stage value extra).append rfl
    (.silent (middle := (source value extra 15, ssaReturning stage value extra))
      sourcePath (target_after_catch stage value extra) (by cases stage <;> rfl) (.finish done))

/-- Replay both call pushes, the unwind, and the terminal return from the
entry of the existing production program at every optimizer stage. -/
theorem entry_to_return (stage : Stage) (value : FullVal) (extra : Nat) :
    let start := (source value extra 0, target stage value extra 0)
    let finish := (source value extra 15, ssaReturning stage value extra)
    Steps (sourceStep runtime raw) start.1 [] finish.1 ∧
    Steps (LiftSsaExt.step runtime (code stage)) start.2 [] finish.2 ∧
    ContinuationChain (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (PairedContinuationStep (stageCore .lifted) (OriginalSaved value) (code .lifted) (code stage)
        (savedLayouts stage) runtime raw)
      (TerminalReturns (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage)))
      start finish [.calling (directCall stage true), .calling (directCall stage false),
        .raising badarith, .returning value] (some value) :=
  reached_by ((entry_to_fault stage value extra).append rfl (handler_chain stage value extra))

theorem reached_return (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
      (source value extra 0) (target stage value extra 0)
      (source value extra 15) (ssaReturning stage value extra) := by
  obtain ⟨left, right, _⟩ := entry_to_return stage value extra
  exact ⟨[], [], left, right, rfl⟩

theorem stage_traces (stage : Stage) (value : FullVal) (extra : Nat) :
    Traces (LiftSsaExt.step runtime (code stage)) (target stage value extra 0) =
      Traces (sourceStep runtime raw) (source value extra 0) := by
  obtain ⟨left, right, checked⟩ := entry_to_return stage value extra
  obtain ⟨sourceDone, targetDone⟩ := checked.terminal rfl
  funext trace
  exact propext ((traces_of_return right targetDone trace).trans (traces_of_return left sourceDone trace).symm)

theorem renamed_refines (stage : Stage) (value : FullVal) (extra : Nat) :
    LiftRename.RenamedObservableRefines names
      (Traces (LiftSsaExt.step runtime (code stage))
        (target stage (LiftRename.value (LiftRename.forward names) value) extra 0))
      (Traces (sourceStep runtime raw) (source value extra 0)) := by
  have left := entry_to_return stage value extra
  have right := entry_to_return stage (LiftRename.value (LiftRename.forward names) value) extra
  exact renamed_traces_of_return names value left.1 right.2.1
    (left.2.2.terminal rfl).1 (right.2.2.terminal rfl).2

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
