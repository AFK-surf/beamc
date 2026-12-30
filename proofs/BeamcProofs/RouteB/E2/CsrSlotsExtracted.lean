import BeamcCore.CertCheck.Funs
import BeamcProofs.RouteB.E2.CsrSlots
import BeamcProofs.Mach.SelectFixtureEval

/-!
# `CHECKMACH-CSR-SLOTS` (1), bridge half: the extracted `csr_slots_of` is `slotsSpec`

`csr_slots_of mask` reads only the mask's three low bits (`mach::X86_CSR` has three entries) but is
total on `U8`; the proof evaluates it on all 256 masks with the selector-fixture `cbv` rules
(`SelectFixtureEval.lean`) and compares with `slotsSpec [3, 5, 12] mask` (`CsrSlots.lean`).
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace BeamcProofs.RouteB.E2.CsrSlots

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option cbv.maxSteps 2500000

/-- `CHECKMACH-CSR-SLOTS` (1): `csr_slots_of mask` succeeds and lists `slotsSpec [3, 5, 12] mask`
(`mach::X86_CSR = [3, 5, 12]`). -/
theorem csr_slots_of_eq_slotsSpec (mask : Std.U8) :
    ∃ v, certcheck_mach.path_check.csr_slots_of mask = ok v ∧
      v.val.map (fun p => (p.1.val, p.2.val)) = slotsSpec [3, 5, 12] mask.val := by
  -- The host-width split comes first: the evaluated vector's bound proofs mention it, so the
  -- witness must be created under it.
  rcases System.Platform.numBits_eq with h | h <;>
  · obtain ⟨⟨⟨m, hm⟩⟩⟩ := mask
    have hm' : m < 256 := by simpa using hm
    interval_cases m <;>
      (apply Exists.intro
       apply And.intro
       · conv_lhs => cbv
       · cbv)

end BeamcProofs.RouteB.E2.CsrSlots
