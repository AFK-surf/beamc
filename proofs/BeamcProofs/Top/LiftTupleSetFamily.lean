import BeamcProofs.Top.LiftTupleSetSite
import BeamcProofs.Top.LiftOpcodeOrigin
import BeamcProofs.Top.LiftFloatFamilySites
import BeamcProofs.Top.LiftHopF0Stops

/-! # `set_tuple_element` is a continuing site (F4: 67)

`tuple_set_sites`: from a clean entry of a `PlainBytecode` program, every state whose fetched source instruction
is a `tupleSet` and takes a continuing step is a continuing site. `tupleSet` is part of the family `arith`,
so this is not `FamilySites .arith`. `tuple_set_stops` is the stop case.
-/

namespace BeamcProofs.Top.LiftTupleSetFamily

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftCleanEntry
open BeamcProofs.Top.LiftFloatFamilySites (float_lowered)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

set_option maxHeartbeats 2000000

/-- The source image whose value is a `tupleSet` comes from that `tupleSet`. -/
theorem image_tuple_set {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {point : Point}
    {first : LiftGuard.SourceInstruction} {index : Nat} {a : List FullBeam.Src} {w : List Nat} {fl : Option Nat}
    (image : SourceImage real point first (.reference (.exec (.tupleSet index) a w fl))) :
    first = .reference (.exec (.tupleSet index) a w fl) := by
  unfold SourceImage at image
  cases first with
  | reference i =>
    cases i with
    | exec op a w fl =>
      cases op
      case makeFun f =>
        exfalso
        simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
        cases h : LiftSourceNames.canonicalPrimitive real.names (.makeFun f) with
        | none => rw [h] at image; cases image
        | some mapped =>
          rw [h] at image
          cases f <;> simp only [LiftSourceNames.canonicalPrimitive, Option.map_eq_some_iff,
            Option.some.injEq] at h
          all_goals first
            | (subst h; cases image; done)
            | (obtain ⟨_, _, rfl⟩ := h; cases image)
      all_goals first
        | exact image.symm
        | cases image
    | callFun fn args mode =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      unfold LiftIndirect.foldInstruction at image
      split at image
      · split at image <;> cases image
      · cases image
    | _ => cases image
  | _ => cases image

/-- `set_tuple_element` that is not stuck continues, given only `CaughtInv` (works under both
deterministic `Reachable` and `Sync`-closed `ReachableSync`). -/
theorem tuple_set_outcome_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (s t : State World) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ExecOutcome runtime folded lifted core s t := by
  obtain ⟨-, active⟩ := placed_at_exec placementPieces setting inv agree
    fetched (by simp [primFamily])
  rcases active with placed | label
  · obtain ⟨site⟩ := placed
    obtain ⟨ins, first, rest, found, lowered, image⟩ :=
      placementDecodes_of_pieces placementPieces runtime core real lifted folded s t _ setting site fetched
    obtain ⟨stop, stopAt, within⟩ :=
      placementInsideAll runtime core real lifted folded s t _ setting site fetched
        (by simp [instrFamily, primFamily])
    have below := registersBelow runtime core real lifted folded s t ins setting site stop stopAt within found
    obtain ⟨inModule, xNarrow, -⟩ := placed_layout setting fits site
    obtain rfl := image_tuple_set image
    obtain ⟨l, low, rfl⟩ := float_lowered lowered
    have op : ins.opcode.val = 67 := LiftOpcodeOrigin.lowered_origin low
      (first := .exec (.tupleSet index) a w fl) rfl
    have member := List.mem_of_getElem? found
    exact LiftTupleSetSite.set_tuple_element_decoded setting site (placed_immediates setting site)
      stopAt within found op below xNarrow
      (DecoderFacts.decoded_index real inModule member op) low fetched
      (fun single => inBlock runtime core real lifted folded s t ins (.reference (.exec (.tupleSet index) a w fl))
        setting site found (by subst single; simpa using lowered)) agree.process moves
  · have jumpFamily := pendingBlockLabel_family pendingDecodes setting label fetched
    cases jumpFamily

/-- `set_tuple_element` that is not stuck continues. -/
theorem tuple_set_outcome {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (clean : CleanEntry entry) (s t : State World) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s ≠ .stuck) :
    ExecOutcome runtime folded lifted core s t :=
  tuple_set_outcome_inv runtime core real lifted folded setting fits s t
    (caughtInv_reachable setting clean reached) fetched agree moves

/-- **`set_tuple_element` is a continuing site** (C3). -/
theorem tuple_set_sites {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (clean : CleanEntry entry) (s t s' : State World) (events : Trace) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width :=
  (tuple_set_outcome runtime core real lifted folded entry setting fits clean s t reached fetched agree
    (ne_stuck_of_next moves)).continuing

/-- The `stops` clause of `LiftReverse.Coverage` at `set_tuple_element` (G5). -/
theorem tuple_set_stops {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry : State World)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (clean : CleanEntry entry) (s t : State World) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (reached : Reachable (resumeStep (LiftGuard.sourceStep runtime folded)) entry s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  (tuple_set_outcome runtime core real lifted folded entry setting fits clean s t reached fetched agree
    (LiftCleanEntry.resumed_not_stuck safe reached)).stop agree noNext

/-- **`set_tuple_element` is a continuing site** (given only `CaughtInv`). -/
theorem tuple_set_sites_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (s t s' : State World) (events : Trace) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (moves : LiftGuard.sourceStep runtime folded s = .next events s') :
    ∃ width, ContinuingSite runtime folded lifted core s t width :=
  (tuple_set_outcome_inv runtime core real lifted folded setting fits s t inv fetched agree
    (ne_stuck_of_next moves)).continuing

/-- The `stops` clause of `LiftReverse.Coverage` at `set_tuple_element` (given only `CaughtInv`
and `sourceStep s ≠ .stuck`). -/
theorem tuple_set_stops_inv {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (setting : Setting runtime core real lifted folded) (fits : PlainBytecode real.beam)
    (s t : State World) {index : Nat} {a : List FullBeam.Src}
    {w : List Nat} {fl : Option Nat}
    (inv : LiftCaughtAtHead.CaughtInv folded s)
    (fetched : folded.fetch s.frame.point = some (.reference (.exec (.tupleSet index) a w fl)))
    (agree : StatesAgree core lifted s t)
    (notStuck : LiftGuard.sourceStep runtime folded s ≠ .stuck)
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') :
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s) :=
  (tuple_set_outcome_inv runtime core real lifted folded setting fits s t inv fetched agree
    notStuck).stop agree noNext

end BeamcProofs.Top.LiftTupleSetFamily
