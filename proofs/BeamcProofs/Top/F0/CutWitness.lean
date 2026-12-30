import BeamcProofs.Top.F0.CutAccepted
import BeamcProofs.Top.F0.CutStats

/-!
# R10 of the CUT build's static facts on the F0 sample

`CutStats.stats_f0` at the producer's certificates of the sample, which the extracted checker accepts in the kernel.
-/

namespace BeamcProofs.Top.F0.CutWitness

open Aeneas Aeneas.Std
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.SsaSym (sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.F0.RunData (stF0)

/-- **The static facts a followed run of a CUT build takes hold together** (`CutStats.Stats`) on the really
compiled sample, and `CutFollowedProg.owes_of` applies to it. -/
theorem together_f0 :
    ∃ (P : WProg Bool) (exportOf : Nat → Nat → Nat → Option (BitVec 64)),
      P.prog.funcs = stF0.mach.functions.val.map (·.ops.val) ∧ P.nfun = 3 ∧
        CutStats.Stats P CutFollowedProg.calleeRow (sigsOf (lowOf stF0)) exportOf stF0.mach.atom_table.val ∧
        ∀ cert s0 σ0, FollowRun.Boot P abiReal cert s0 σ0 →
          FollowStub.RunsOwe P abiReal CutFollowedProg.calleeRow σ0 s0 :=
  CutStats.stats_f0 CutAccepted.accepted_f0

end BeamcProofs.Top.F0.CutWitness
