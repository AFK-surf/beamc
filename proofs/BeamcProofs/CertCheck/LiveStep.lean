import BeamcProofs.CertCheck.Live
import BeamcProofs.CertCheck.SubstMemo

/-!
# `LiveCover` along the walk (WIP, follow-up Draft 12-15 20:00)

`GoodL L ar st x r`: on a machine tree `x`, every value node the substitution result `r` reaches
(through `Kid`) satisfies `L` (live, new since the walk's start, or a constant). With
`SubstMemo.subst_sound` (generic over the per-entry predicate) this gives `LiveCover` after each
substitution; the per-constructor `RebuildSound` is the remaining work.
-/

namespace BeamcProofs.CertCheck.LiveStep

open Aeneas.Std
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.Coh

/-- The per-entry predicate for `subst_sound`. -/
def GoodL (L : Nat → Prop) (ar : Arena) (st : MState) (x r : U32) : Prop :=
  BeamcProofs.SsaSym.W.Arena.WF (wArena ar) → MachTree (wArena ar) x.val →
    ∀ y, Reaches (wArena ar) r.val y → ((wArena ar)[y]?.any isValueNode) = true → L y

end BeamcProofs.CertCheck.LiveStep
