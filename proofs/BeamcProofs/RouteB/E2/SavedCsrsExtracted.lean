import BeamcCore.CertCheck.Funs
import BeamcProofs.RouteB.E2.CsrSlots
import BeamcProofs.Mach.SelectFixtureEval

/-!
# The producer's `saved_csrs` is `savedCsrs`

`segprod::saved_csrs mf` (the CSRs the function's `FrameEnter` saves, in `X86_CSR` order) reads only
`mf.saved_csr_mask`; the proof evaluates it on all 256 masks with the selector-fixture `cbv` rules
(as `csr_slots_of_eq_slotsSpec`) and compares with `savedCsrs [3, 5, 12] mask` (`MachEv`). With
`csr_slots_of_eq_slotsSpec` it ties the producer's CSR save area (`stub_slots_ok`'s `csr_lo`) to the
checker's CSR homes (`slotsSpec`, CHECKMACH-CSR-SLOTS).
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace BeamcProofs.RouteB.E2.CsrSlots

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option cbv.maxSteps 2500000

/-- `saved_csrs mf` succeeds and lists `savedCsrs [3, 5, 12] mf.saved_csr_mask`. -/
theorem saved_csrs_eq_savedCsrs (mf : BeamcCore.Mach.mach.PhysMachFunction) :
    ∃ v, mach_verify.segprod.saved_csrs mf = ok v ∧
      v.val.map (fun x => x.val) = BeamcProofs.Sim.MachEv.savedCsrs [3, 5, 12] mf.saved_csr_mask.val := by
  obtain ⟨id, ma, fa, ar, np, nr, fs, mask, nl, ops, jt, sps, ra, ras, prims⟩ := mf
  rcases System.Platform.numBits_eq with h | h <;>
  · obtain ⟨⟨⟨m, hm⟩⟩⟩ := mask
    have hm' : m < 256 := by simpa using hm
    interval_cases m <;>
      (apply Exists.intro
       apply And.intro
       · conv_lhs => cbv
       · cbv)

end BeamcProofs.RouteB.E2.CsrSlots
