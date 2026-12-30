import BeamcProofs.Top.LiftReceiveWaitSites

/-! # `CoverageAll` without the family `receive`

`LiftCoverageRest.coverageAll_of_rest` with the family `receive` and the pairs that wait filled in. What it
still takes as premises, all proved above this file (`LiftCoverageFamilies.coverage_all` fills them in):

* `FamilySites` and `FamilyStops` of the `openFamilies`: `jump`, `call`, `frame` and `try`;
* `EntryAgreeAll`.
-/

namespace BeamcProofs.Top.LiftReceiveCoverage

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeStops (FamilyStops)
open BeamcProofs.Top.LiftCoverageRest (EntryAgreeAll)

/-- The families that `coverageAll_of_open` takes as premises. Their theorems are above this file. -/
def openFamilies : List Family := [.jump, .call, .frame, .try]

private theorem with_receive {P : Family → Prop} (receive : P .receive) (rest : ∀ fam ∈ openFamilies, P fam) :
    ∀ fam ∈ LiftCoverageRest.openFamilies, P fam := by
  intro fam inside
  cases fam
  case receive => exact receive
  all_goals first
    | exact rest _ (by decide)
    | exact absurd inside (by decide)

/-- **The coverage from one entry**, from the four open families (`LiftCoverageRest.coverage_of_entry`). -/
theorem coverage_of_open (sites : ∀ fam ∈ openFamilies, FamilySites fam)
    (stops : ∀ fam ∈ openFamilies, FamilyStops fam) {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    (shape : ProgramShape real.beam)
    (bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names)
    {start booted landed : State World} {prefixEvents : Trace}
    (clean : LiftCleanEntry.CleanEntry start) (tabled : LiftCleanEntry.TabledEntry folded start)
    (safe : SafeFrom (LiftGuard.sourceStep runtime folded) start)
    (prefixSteps : Opt.Extracted.ProgramSimulation.Steps (LiftSsaExt.step runtime lifted) booted
      prefixEvents landed)
    (quiet : Opt.FullPassSound.eraseInternalEvents prefixEvents = [])
    (agreement : LiftMixed.StatesAgree core lifted start landed) :
    ∃ rc : LiftResumable.ResumableCoverage core runtime folded lifted, rc.Entry start booted :=
  LiftCoverageRest.coverage_of_entry (with_receive LiftReceiveWaitSites.receive_family sites)
    (with_receive LiftReceiveWaitSites.receive_stops stops) LiftReceiveWaitSites.waits_all setting shape bifs clean
    tabled safe prefixSteps quiet agreement

/-- **`CoverageAll` from the four open families and the entry.** -/
theorem coverageAll_of_open (sites : ∀ fam ∈ openFamilies, FamilySites fam)
    (stops : ∀ fam ∈ openFamilies, FamilyStops fam) (entries : EntryAgreeAll) : CoverageAll :=
  LiftCoverageRest.coverageAll_of_rest (with_receive LiftReceiveWaitSites.receive_family sites)
    (with_receive LiftReceiveWaitSites.receive_stops stops) entries LiftReceiveWaitSites.waits_all

end BeamcProofs.Top.LiftReceiveCoverage
