import BeamcProofs.Top.LiftRecordProgram

/-! # Site totality by opcode family (G4)

`FamilySites fam` is the obligation of one family of `LiftHopGeneric.Family`, and `continuing_of_families`
the `continuing` part of the coverage from all of them.

The entry is a booted call's (`CleanEntry`). An entry pair that already carries a caught exception unrelated
to the program agrees without a placement (`PendingLanding`), so the claim fails there.

`ProgramShape` is what the sites need of the program: its size, its literals, its tables and its labels.
`check_narrow` gives it (`programShape_of_narrow`), but it refuses no opcode itself: a family is not true just
because the certified build refuses its instructions today.
-/

namespace BeamcProofs.Top.LiftFamilySites

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (CleanEntry PlainBytecode plain_of_narrow)
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

/-- The size, literals, tables and labels of an accepted program. -/
structure ProgramShape (prog : BeamcCore.Lift.beam.BeamProgram) : Prop extends PlainBytecode prog where
  tabled : RecordTable.Tabled prog
  tries : LabelNotTryBlock.TryLabels prog

theorem programShape_of_narrow {prog : BeamcCore.Lift.beam.BeamProgram} {core : BeamcCore.Opt.ssa.SsaProgram}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ())) : ProgramShape prog where
  toPlainBytecode := plain_of_narrow narrow
  tabled := RecordTable.tabled_of_narrow narrow
  tries := LabelNotTryBlock.tryLabels_of_narrow narrow

/-- **The G4 obligation of one family.** From a safe booted entry `entry`, every reachable state that agrees
with a target state, whose source instruction is in family `fam` and which takes a continuing step, is a
continuing site, of some target width (`LiftMixed.ContinuingSite` fixes it per constructor: `registers` 0,
`literalMove` 1, `jumpToLabel` count + 1, ...). -/
def FamilySites (fam : Family) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry linkedEntry : State World),
    Setting runtime core real lifted folded → ProgramShape real.beam → CleanEntry entry →
    SafeFrom (LiftGuard.sourceStep runtime folded) entry →
    LiftMixed.StatesAgree core lifted entry linkedEntry →
    ∀ (s t s' : State World) (events : Trace) (instruction : LiftGuard.SourceInstruction),
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      Reachable (LiftSsaExt.step runtime lifted) linkedEntry t →
      folded.fetch s.frame.point = some instruction →
      instrFamily instruction = fam →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- **G4 from its families**: the `continuing` field of a coverage scoped to the linked entry
(`LiftReverse.Coverage … entry (some linkedEntry)`). -/
theorem continuing_of_families (families : ∀ fam, FamilySites fam) {World : Type}
    {runtime : Runtime World} {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry linkedEntry : State World}
    (setting : Setting runtime core real lifted folded) (shape : ProgramShape real.beam) (clean : CleanEntry entry)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    (entryAgree : LiftMixed.StatesAgree core lifted entry linkedEntry) :
    ∀ s t s' events,
      Reachable (LiftGuard.sourceStep runtime folded) entry s →
      LiftReverse.CoverageTarget runtime lifted (some linkedEntry) t →
      LiftMixed.StatesAgree core lifted s t →
      LiftGuard.sourceStep runtime folded s = .next events s' →
      ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width := by
  intro s t s' events reached targetReached agree moves
  obtain ⟨instruction, fetched⟩ := fetch_of_next moves
  exact families (instrFamily instruction) runtime core real lifted folded entry linkedEntry setting shape clean
    safe entryAgree s t s' events instruction reached targetReached fetched rfl agree moves

/-- **G4 for the `record` family.** -/
theorem recordFamilySites : FamilySites .record := by
  intro World runtime core _ real lifted folded entry linkedEntry setting shape clean _ _ s t s' events
    instruction reached _ fetched family agree moves
  exact LiftRecordProgram.record_family_sites runtime core real lifted folded entry setting
    { toPlainBytecode := shape.toPlainBytecode, tabled := shape.tabled, tries := shape.tries } clean s t s' events
    instruction reached fetched family agree moves

end BeamcProofs.Top.LiftFamilySites
