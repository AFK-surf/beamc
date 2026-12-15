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

/-- In a well-formed arena a machine-side child is an earlier node. -/
theorem Kid.lt {A : WArena} (wf : BeamcProofs.SsaSym.W.Arena.WF A) {x c : Nat} (h : Kid A x c) :
    c < x := by
  obtain ⟨w, hw, nv, k, hk, rfl⟩ := h
  have hwf := wf x w hw
  cases w <;> simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    at hk <;> simp only [isValueNode] at nv <;> (try simp only at hwf) <;>
    first
      | (cases nv; done)
      | (rcases hk with rfl | rfl <;> omega)
      | (subst hk; omega)
      | (simp at hk)

/-- In a well-formed arena a node reaches only earlier nodes (or itself). -/
theorem Reaches.le {A : WArena} (wf : BeamcProofs.SsaSym.W.Arena.WF A) {x y : Nat}
    (h : Reaches A x y) : y ≤ x := by
  induction h with
  | refl => exact le_rfl
  | tail _ hk ih => exact le_trans (le_of_lt (Kid.lt wf hk)) ih

end BeamcProofs.CertCheck.LiveStep
