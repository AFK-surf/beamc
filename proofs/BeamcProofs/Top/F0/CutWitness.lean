import BeamcProofs.Top.F0.CutAccepted
import BeamcProofs.Top.F0.CutStats

/-!
# R10 of the CUT build's static facts on the F0 sample

`CutStats.stats_f0` at the producer's certificates of the sample, which the extracted checker accepts in the kernel.
-/

namespace BeamcProofs.Top.F0.CutWitness

open Aeneas Aeneas.Std
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.SsaSym (Env sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.F0.RunData (stF0)

/-- **The static facts of `StepsOwed` and `StubRun` hold together** on the really compiled sample. `dec`: DECIDE-SOUND
(c), of any function. -/
theorem together_f0
    (dec : ∀ (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (Es : Env), (∀ n, Es.fresh n = none) →
      BeamcProofs.SsaSym.Ext.JustifiesFails Es (BeamcProofs.RouteB.Cut.Word.Ok S f Es)) :
    ∃ (P : WProg Unit) (exportOf : Nat → Nat → Nat → Option (BitVec 64)),
      P.prog.funcs = stF0.mach.functions.val.map (·.ops.val) ∧ P.nfun = 3 ∧
        CutStats.Stats P CutFollowedProg.calleeRow (sigsOf (lowOf stF0)) exportOf :=
  CutStats.stats_f0 CutAccepted.accepted_f0 dec

end BeamcProofs.Top.F0.CutWitness
