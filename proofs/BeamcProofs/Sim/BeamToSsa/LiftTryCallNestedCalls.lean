import BeamcProofs.Sim.BeamToSsa.LiftIndexedContinuationChain
import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedSaved

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Spec FullMachine LiftGuard LiftReachableFrames

def directCall (stage : Stage) (outer : Bool) : DirectContinuationCall :=
  if outer then ⟨18, stage.entryPc, [6], some stage.callEdge, [.nil]⟩
  else ⟨25, innerEntry stage, [4], none, [.nil]⟩

private def targetCallIndex (stage : Stage) (outer : Bool) : Nat :=
  match stage, outer with
  | .lifted, true => 3
  | .lifted, false => 6
  | _, true => 2
  | _, false => 4

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallNestedCalls (st) : LiftMixed.ProgOf (stageCore st) := ⟨none⟩

abbrev CallChain (stage : Stage) (value : FullVal) :=
  ContinuationChain (sourceStep runtime raw) (LiftSsaExt.step runtime (code stage))
    (GuardedContinuationStep (stageCore .lifted) (OriginalSaved value) (code .lifted) (code stage)
      (savedLayouts stage) runtime raw) (TerminalReturnSite raw (code stage))

private theorem call_transfer (stage : Stage) (value : FullVal) (extra : Nat) (outer : Bool) :
    let i := if outer then 5 else 8
    let j := targetCallIndex stage outer
    GuardedContinuationStep (stageCore .lifted) (OriginalSaved value) (code .lifted) (code stage)
      (savedLayouts stage) runtime raw
      (source value extra i, target stage value extra j) (source value extra (i + 1), target stage value extra (j + 1))
      (.calling (directCall stage outer)) := by
  intro i j
  refine .of_direct_call (args := [.reg 0]) (operands := if outer then [.param 6] else [middleOperand stage])
    ?_ ?_ ?_ ?_ ?_ (fun h => h.1) ?_
    (source_steps value extra i (by cases outer <;> decide))
    (target_prefix stage value extra j (by cases stage <;> cases outer <;> decide))
  · cases outer <;> exact source_call_row value extra _
  · have point : (target stage value extra j).frame.point =
        ⟨31, if outer then stage.callPc else middleCall stage⟩ := by
      cases stage <;> cases outer <;> rfl
    rw [point]
    cases outer
    · exact unprotected_call stage
    · exact protected_call stage
  · cases outer <;> rfl
  · cases stage <;> cases outer <;> rfl
  · intro _
    cases stage <;> cases outer <;> rfl
  · obtain ⟨middle, caller⟩ := List.forall₂_cons.mp (frames_at_stage stage value)
    cases outer
    · cases stage <;> exact middle
    · cases stage <;> exact (List.forall₂_cons.mp caller).1

/-- Both production calls push the saved frames used by the later unwind. -/
theorem entry_to_fault (stage : Stage) (value : FullVal) (extra : Nat) :
    CallChain stage value (source value extra 0, target stage value extra 0)
      (source value extra 10, target stage value extra (faultIndex stage))
      [.calling (directCall stage true), .calling (directCall stage false)] none := by
  let outer := targetCallIndex stage true
  let inner := targetCallIndex stage false
  let left : IndexedStackPath (sourceStep runtime raw) :=
    ⟨source value extra, 10, [5, 8], fun i hi => source_steps value extra i (by omega),
      by
        intro i hi excluded
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
        all_goals first | rfl | exact (excluded (by decide)).elim | omega⟩
  let right : IndexedStackPath (LiftSsaExt.step runtime (code stage)) :=
    ⟨target stage value extra, faultIndex stage, [outer, inner], target_prefix stage value extra, by
      intro i hi excluded
      cases stage <;> simp only [faultIndex] at hi <;>
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | rfl | exact (excluded (by decide)).elim⟩
  refine ContinuationChain.of_indexed_sites left right (start := (0, 0)) (finish := (10, faultIndex stage))
    (sites := [⟨(5, outer), .calling (directCall stage true)⟩, ⟨(8, inner), .calling (directCall stage false)⟩]) ?_
  refine ⟨⟨?_, ?_, ?_⟩, call_transfer stage value extra true,
    ⟨?_, ?_, ?_⟩, call_transfer stage value extra false, ⟨?_, ?_, ?_⟩⟩
  all_goals
    cases stage <;> first | rfl |
      (simp only [IndexedStackPath.ValidSpan, IndexedContinuationSite.afterIndex, left, right,
        outer, inner, targetCallIndex, faultIndex]; decide)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
