import BeamcProofs.CertCheck.SegprodBifCmp
import BeamcProofs.CertCheck.BifCmpEff
import BeamcProofs.CertCheck.SegCheckSound

/-!
# The writes of the producer's `B_BIFCMP` step are well formed (LV, for OPEN-SIDE's `swf`)

`check_segment` refuses a write to memory at address `NONE` (`loc_tree_ok`, #2071), so the step's `Walk.SegWF` is
`check_segment`'s alone (`segWF_bifcmp`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BifCmpSwf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.SegprodBifCmp
open BeamcProofs.CertCheck.SegCheckSound
open BeamcProofs.RouteB.Checker.MachInv

/-- **`SegWF` of a step** (a `B_BIFCMP` step's among them) of a segment `check_segment` accepts in the producer's arena
`ar`, in every arena `T` the walk has it in. -/
theorem segWF_bifcmp {s : opt_verify.seg.Segment} {ar T : XA}
    (wf : BeamcProofs.SsaSym.W.Arena.WF (wArena ar))
    (hck : opt_verify.seg.check_segment ar s = ok true) (pre : wArena ar <+: wArena T)
    {j : Nat} {stp : SymStep} (hs : s.steps.val[j]? = some stp) :
    BeamcProofs.CertCheck.Walk.SegWF (wArena T) (alloc.vec.Vec.deref stp.writes) :=
  BeamcProofs.CertCheck.Walk.SegWF.mono pre (segWF_of_check_segment wf hck hs)

end BeamcProofs.CertCheck.BifCmpSwf
