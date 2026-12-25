import BeamcProofs.Top.LiftReceiveWaitSites

/-! # `CoverageAll` without the family `receive`

`LiftCoverageRest.coverageAll_of_rest` with the family `receive` and the pairs that wait filled in. What it still takes as
premises, all proved above this file (`LiftCoverageFamilies.coverage_all` fills them in):

* `FamilySites` and `FamilyStops` of the `openFamilies`: `jump`, `call`, `frame` and `try`;
* `EntryAgreeAll`.

A program with a `receive ... after` is not covered: it has no linked form (`LiftReceiveSites.no_timeout_row`), so the
theorem says nothing about it.
-/

namespace BeamcProofs.Top.LiftReceiveCoverage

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

/-- **`CoverageAll` from the four open families and the entry.** -/
theorem coverageAll_of_open (sites : ∀ fam ∈ openFamilies, FamilySites fam)
    (stops : ∀ fam ∈ openFamilies, FamilyStops fam) (entries : EntryAgreeAll) : CoverageAll :=
  LiftCoverageRest.coverageAll_of_rest (with_receive LiftReceiveWaitSites.receive_family sites)
    (with_receive LiftReceiveWaitSites.receive_stops stops) entries LiftReceiveWaitSites.waits_all

end BeamcProofs.Top.LiftReceiveCoverage
