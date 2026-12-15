import BeamcProofs.CertCheck.Live
import BeamcProofs.CertCheck.SubstMemo
import BeamcProofs.CertCheck.Extend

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

/-- The per-entry predicate for `subst_sound`: the entry and its result are arena nodes, and on a
machine tree every value node the result reaches satisfies `L`. -/
def GoodL (L : Nat → Prop) (ar : Arena) (st : MState) (x r : U32) : Prop :=
  x.val < ar.nodes.val.length ∧ r.val < ar.nodes.val.length ∧
    (BeamcProofs.SsaSym.W.Arena.WF (wArena ar) → MachTree (wArena ar) x.val →
      ∀ y, Reaches (wArena ar) r.val y → ((wArena ar)[y]?.any isValueNode) = true → L y)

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

/-- Reachability from an old node does not see the appended nodes. -/
theorem Reaches.down {A A' : WArena} (pre : A <+: A') (wf : BeamcProofs.SsaSym.W.Arena.WF A')
    {x y : Nat} (hx : x < A.length) (h : Reaches A' x y) : Reaches A x y := by
  induction h with
  | refl => exact .refl
  | tail hr hk ih =>
    rename_i b c
    have hb : b < A.length := lt_of_le_of_lt (Reaches.le wf hr) hx
    obtain ⟨w, hw, nv, k, hk, rfl⟩ := hk
    have hwA : A[b]? = some w := by
      rw [← BeamcProofs.CertCheck.Extend.old_at pre hb]; exact hw
    exact .tail ih ⟨w, hwA, nv, k, hk, rfl⟩

/-- **`GoodL` is monotone along `Step`.** -/
theorem goodL_mono (L : Nat → Prop) (ar : Arena) (st : MState) (ar' : Arena) (st' : MState)
    (x r : U32) (hs : Step (ar, st) (ar', st')) (hg : GoodL L ar st x r) : GoodL L ar' st' x r := by
  obtain ⟨hx, hr, hg⟩ := hg
  have pre := hs.1.1
  have preW := wArena_prefix pre
  have hxW : x.val < (wArena ar).length := by simpa [wArena] using hx
  have hrW : r.val < (wArena ar).length := by simpa [wArena] using hr
  refine ⟨lt_of_lt_of_le hx pre.length_le, lt_of_lt_of_le hr pre.length_le,
    fun wf mt y hy hv => ?_⟩
  have wf0 : BeamcProofs.SsaSym.W.Arena.WF (wArena ar) :=
    fun i n hi => wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? preW hi)
  have mt0 := MachTree.down preW hxW mt
  have hy0 := Reaches.down preW wf hrW hy
  have hyl : y < (wArena ar).length := lt_of_le_of_lt (Reaches.le wf0 hy0) hrW
  refine hg wf0 mt0 y hy0 ?_
  rw [BeamcProofs.CertCheck.Extend.old_at preW hyl] at hv
  exact hv

end BeamcProofs.CertCheck.LiveStep
