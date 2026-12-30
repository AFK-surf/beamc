import BeamcProofs.Top.LiftCallFamily
import BeamcProofs.Top.LiftCaughtSites
import BeamcProofs.Top.LiftEntryAgree
import BeamcProofs.Top.LiftFrameFamily
import BeamcProofs.Top.LiftJumpFamily
import BeamcProofs.Top.LiftReceiveCoverage

/-! # `CoverageAll`, proved

`jump`, `call`, `frame`, `try` and the booted entry fill in the premises that `LiftReceiveCoverage.coverageAll_of_open`
leaves. -/

namespace BeamcProofs.Top.LiftCoverageFamilies

open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftFamilySites (CoverageAll FamilySites)
open BeamcProofs.Top.LiftOpcodeStops (FamilyStops)
open BeamcProofs.Top.LiftReceiveCoverage

/-- The four open families go on. -/
theorem open_sites (fam : Family) (opened : fam ∈ openFamilies) : FamilySites fam := by
  match fam, opened with
  | .jump, _ => exact @LiftJumpFamily.jump_family
  | .call, _ => exact @LiftCallFamily.call_family
  | .frame, _ => exact @LiftFrameFamily.frame_family
  | .try, _ => exact @LiftCaughtSites.try_family_sites
  | .arith, opened | .binary, opened | .map, opened | .select, opened | .record, opened | .bif, opened
  | .receive, opened =>
    exfalso
    exact absurd opened (by decide)

/-- The four open families stop alike. -/
theorem open_stops (fam : Family) (opened : fam ∈ openFamilies) : FamilyStops fam := by
  match fam, opened with
  | .jump, _ => exact @LiftJumpFamily.jump_stops
  | .call, _ => exact @LiftCallFamily.call_family_stops
  | .frame, _ => exact @LiftFrameFamily.frame_stops
  | .try, _ => exact @LiftTryFamily.try_family_stops
  | .arith, opened | .binary, opened | .map, opened | .select, opened | .record, opened | .bif, opened
  | .receive, opened =>
    exfalso
    exact absurd opened (by decide)

theorem coverage_all : CoverageAll :=
  coverageAll_of_open open_sites open_stops LiftEntryAgree.entry_agree_all

end BeamcProofs.Top.LiftCoverageFamilies
