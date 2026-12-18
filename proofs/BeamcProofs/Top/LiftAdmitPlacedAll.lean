import BeamcProofs.Top.LiftAdmitPlacedFun
import BeamcProofs.Top.LiftAdmitPlacedCall
import BeamcProofs.Top.LiftAdmitPlacedClosureStop
import BeamcProofs.Top.LiftAdmitPlacedFrame

/-! **The `placed` field of every admitted entry** (`placed_all`) and what the hop takes from it
(`placed_outcome`, `familySitesF0_of_placed`, `stopsF0_of_placed`). The closure opcodes' cases
(`make_fun3` 171, `call_fun` 75, `call_fun2` 178) are assembled here from their continuing and stop
halves (`PlacedOk.of_parts`). -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

/-- `call_fun` (75): the continuing half (`placedCont_callFun`) and the stop half (`placedStop_callFun`). -/
theorem placed_callFun : PlacedOk LiftAdmit.specCallFun :=
  PlacedOk.of_parts placedCont_callFun placedStop_callFun

/-- `call_fun2` (178): the continuing half and the stop half. -/
theorem placed_callFun2 : PlacedOk LiftAdmit.specCallFun2 :=
  PlacedOk.of_parts placedCont_callFun2 placedStop_callFun2

/-- **The `placed` field of every entry.** -/
theorem placed_all : ∀ spec ∈ LiftAdmit.admittedSpecs, PlacedOk spec :=
  LiftAdmit.forall_spec placed_label placed_funcInfo placed_intCodeEnd placed_call placed_callLast
    placed_callOnly placed_return placed_move placed_callExtOnly placed_line placed_testHeap
    placed_callFun placed_makeFun placed_callFun2 placed_jump placed_allocate placed_allocateHeap
    placed_deallocate placed_initYregs (fun _ member => placed_test member)

/-- **A placed admitted state** continues as a site or stops as a stop site. -/
theorem placed_outcome (pi : PlacedInputs) {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry : State World} (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (noApply : F0NoApply real) (tailBif : F0TailBif real) (noHandlers : entry.frame.handlers = []) (uncaught : entry.frame.caught = none)
    (empty : entry.stack = []) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    {s t : State World} (reached : ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (agree : StatesAgree core lifted s t) (site : FramePlacement core s.frame t.frame)
    {instruction : LiftGuard.SourceInstruction} (fetched : folded.fetch s.frame.point = some instruction) :
    PlacedOutcome runtime core lifted folded s t := by
  obtain ⟨ins, first, rest, found, lowered, image⟩ :=
    pi.bridge runtime core real lifted folded s t instruction setting allowed site fetched
  obtain ⟨spec, mem, op, shape, _⟩ := pi.inputs.placed runtime core real lifted folded s.frame t.frame ins setting
    allowed site found
  exact placed_all spec mem pi runtime core real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched

/-- **Every family's sites on admitted programs** (`FamilySitesF0`), from the `placed` field: a
placement is `placed_outcome`'s continuing site, a pending block label is `ContinuingSite.blockLabel`. -/
theorem familySitesF0_of_placed (pi : PlacedInputs) (placedOrLabel : F0PlacedOrLabel) :
    ∀ fam, FamilySitesF0 fam := by
  intro fam _ pending World runtime core _ real lifted folded entry linkedEntry setting allowed noApply tailBif
    _codeFits noHandlers uncaught empty safe entryAgree s t s' events instruction reached _ fetched _ agree step
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
      empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    exact (placed_outcome pi setting allowed noApply tailBif noHandlers uncaught empty safe reached agree site fetched).1
      events s' step
  · exact ⟨some 0, .blockLabel label (pending runtime core real lifted folded s t setting allowed label)⟩

/-- **`STOPS-F0`**, from the `placed` field: a placement is `placed_outcome`'s stop site, and a
pending block label fetches a jump, which never stops. -/
theorem stopsF0_of_placed (pi : PlacedInputs) (placedOrLabel : F0PlacedOrLabel) : StopsF0 := by
  intro World runtime core _inst real lifted folded entry linkedEntry setting allowed noApply tailBif noHandlers
    uncaught empty safe entryAgree s t reached _targetReached agree noNext
  have notStuck := safe_not_stuck safe reached
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
    empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    cases fetchedAt : folded.fetch s.frame.point with
    | none => exact (notStuck (stuck_of_fetch_none fetchedAt)).elim
    | some instruction =>
      exact (placed_outcome pi setting allowed noApply tailBif noHandlers uncaught empty safe reached agree site
        fetchedAt).2 noNext
  · -- a pending block label fetches a jump, which continues
    have fetched := pendingDecodesF0 runtime core real lifted folded s t setting allowed label
    jump_never_stops

end BeamcProofs.Top.LiftF0Sites
