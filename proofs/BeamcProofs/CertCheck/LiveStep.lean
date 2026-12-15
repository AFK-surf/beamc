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

/-- Every value node `x` reaches satisfies `L`. -/
def ReachL (L : Nat → Prop) (A : WArena) (x : Nat) : Prop :=
  ∀ y, Reaches A x y → (A[y]?.any isValueNode) = true → L y

/-- The state's registers, flags node and memory writes reach only `L` value nodes. -/
def StateL (L : Nat → Prop) (ar : Arena) (st : MState) : Prop :=
  (∀ r x, RegHolds st r x → ReachL L (wArena ar) x) ∧
  (st.flags ≠ ssa_sym.sym.NONE → ReachL L (wArena ar) st.flags.val) ∧
  (∀ e ∈ st.mem.val, ReachL L (wArena ar) e.1.val ∧ ReachL L (wArena ar) e.2.2.val)

/-- The per-entry predicate for `subst_sound`: the entry is an arena node, and in every later
arena (along `Step`) without overflow, small and well formed, on a machine tree, with this state
reaching only `L` value nodes there, the result reaches only `L` value nodes too. Quantifying over
the later arenas makes it monotone along `Step` without a bound on the result. -/
def GoodL (L : Nat → Prop) (ar : Arena) (st : MState) (x r : U32) : Prop :=
  x.val < ar.nodes.val.length ∧
    ∀ T st', Step (ar, st) (T, st') → T.overflow = false → T.nodes.val.length ≤ 4294967295 →
      BeamcProofs.SsaSym.W.Arena.WF (wArena T) → MachTree (wArena T) x.val → StateL L T st →
      ReachL L (wArena T) r.val

/-- What a later state reaches, an earlier one (along `Step`) reaches, in any arena. -/
theorem stateL_sub {L : Nat → Prop} {T : Arena} {a b : Arena × MState} (hs : Step a b)
    (h : StateL L T b.2) : StateL L T a.2 := by
  refine ⟨fun r x hx => h.1 r x (hs.2.1 r x hx), fun hne => ?_, fun e he => ?_⟩
  · have e := hs.2.2.1 hne
    have := h.2.1 (by rw [e]; exact hne)
    rw [e] at this
    exact this
  · rw [← hs.2.2.2.1] at he
    exact h.2.2 e he

/-- In a well-formed arena a machine-side child is an earlier node, or missing (`NONE`). -/
theorem Kid.lt {A : WArena} (wf : BeamcProofs.SsaSym.W.Arena.WF A) {x c : Nat} (h : Kid A x c) :
    c < x ∨ c = wNone := by
  obtain ⟨w, hw, nv, k, hk, rfl⟩ := h
  have hwf := (wf x w hw).2
  have kb : ∀ k : U32, KidBelow k x → u k < x ∨ u k = wNone := fun k hb => by
    by_cases e : u k = wNone
    · exact .inr e
    · exact .inl (hb e)
  cases w <;> simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    at hk <;> simp only [isValueNode] at nv <;> (try simp only at hwf) <;>
    first
      | (cases nv; done)
      | (rcases hk with rfl | rfl
         · exact kb _ hwf.1
         · exact kb _ hwf.2)
      | (subst hk; exact kb _ hwf)
      | (simp at hk)

/-- `NONE` is no node of a well-formed arena, so it has no child. -/
theorem Kid.not_none {A : WArena} (wf : BeamcProofs.SsaSym.W.Arena.WF A) {c : Nat} :
    ¬ Kid A wNone c := by
  rintro ⟨w, hw, -⟩
  exact absurd (wf _ w hw).1 (Nat.lt_irrefl _)

/-- In a well-formed arena a node reaches only earlier nodes (or itself), or `NONE`. -/
theorem Reaches.le {A : WArena} (wf : BeamcProofs.SsaSym.W.Arena.WF A) {x y : Nat}
    (h : Reaches A x y) : y ≤ x ∨ y = wNone := by
  induction h with
  | refl => exact .inl le_rfl
  | tail _ hk ih =>
    rcases ih with ih | ih
    · rcases Kid.lt wf hk with h | h
      · exact .inl (le_trans (le_of_lt h) ih)
      · exact .inr h
    · subst ih; exact absurd hk (Kid.not_none wf)

/-- Reachability from an old node does not see the appended nodes. -/
theorem Reaches.down {A A' : WArena} (pre : A <+: A') (wf : BeamcProofs.SsaSym.W.Arena.WF A')
    {x y : Nat} (hx : x < A.length) (h : Reaches A' x y) : Reaches A x y := by
  induction h with
  | refl => exact .refl
  | tail hr hk ih =>
    rename_i b c
    have hb : b < A.length := by
      rcases Reaches.le wf hr with h | h
      · exact lt_of_le_of_lt h hx
      · subst h; exact absurd hk (Kid.not_none wf)
    obtain ⟨w, hw, nv, k, hk, rfl⟩ := hk
    have hwA : A[b]? = some w := by
      rw [← BeamcProofs.CertCheck.Extend.old_at pre hb]; exact hw
    exact .tail ih ⟨w, hwA, nv, k, hk, rfl⟩

/-- `ReachL` of an old node in a longer well-formed arena gives it in the shorter one, and back. -/
theorem reachL_down {L : Nat → Prop} {A A' : WArena} (pre : A <+: A')
    (wf : BeamcProofs.SsaSym.W.Arena.WF A') {x : Nat} (hx : x < A.length) (h : ReachL L A x) :
    ReachL L A' x := by
  have wf0 : BeamcProofs.SsaSym.W.Arena.WF A :=
    fun i n hi => wf i n (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hi)
  intro y hy hv
  have hy0 := Reaches.down pre wf hx hy
  have hyl : y < A.length := by
    rcases Reaches.le wf0 hy0 with h | h
    · exact lt_of_le_of_lt h hx
    · subst h
      cases hA : A'[wNone]? with
      | none => rw [hA] at hv; simp at hv
      | some w => exact absurd (wf _ w hA).1 (Nat.lt_irrefl _)
  refine h y hy0 ?_
  rw [BeamcProofs.CertCheck.Extend.old_at pre hyl] at hv
  exact hv

theorem reachL_up {L : Nat → Prop} {A A' : WArena} (pre : A <+: A')
    {x : Nat} (h : ReachL L A' x) : ReachL L A x := by
  intro y hy hv
  have hyl : y < A.length := by
    cases hw : A[y]? with
    | none => rw [hw] at hv; simp at hv
    | some _ => exact (List.getElem?_eq_some_iff.mp hw).1
  refine h y (Reaches.of_prefix pre hy) ?_
  rw [BeamcProofs.CertCheck.Extend.old_at pre hyl]
  exact hv

/-- The state's facts restrict back along `Step`. -/
theorem stateL_back {L : Nat → Prop} {a b : Arena × MState} (hs : Step a b)
    (h : StateL L b.1 b.2) : StateL L a.1 a.2 := by
  have preW := wArena_prefix hs.1.1
  refine ⟨fun r x hx => reachL_up preW (h.1 r x (hs.2.1 r x hx)), fun hne => ?_, fun e he => ?_⟩
  · have e := hs.2.2.1 hne
    have := h.2.1 (by rw [e]; exact hne)
    rw [e] at this
    exact reachL_up preW this
  · rw [← hs.2.2.2.1] at he
    exact ⟨reachL_up preW (h.2.2 e he).1, reachL_up preW (h.2.2 e he).2⟩

/-- **`GoodL` is monotone along `Step`.** -/
theorem goodL_mono (L : Nat → Prop) (ar : Arena) (st : MState) (ar' : Arena) (st' : MState)
    (x r : U32) (hs : Step (ar, st) (ar', st')) (hg : GoodL L ar st x r) : GoodL L ar' st' x r :=
  ⟨lt_of_lt_of_le hg.1 hs.1.1.length_le,
    fun T st2 hs2 no sm wf mt sl =>
      hg.2 T st2 (step_trans _ _ _ hs hs2) no sm wf mt (stateL_sub (a := (ar, st)) (b := (ar', st')) hs sl)⟩

/-- **A non-value node whose machine-side children reach only `L` value nodes does too.** -/
theorem reachL_node {L : Nat → Prop} {A : WArena} {x : Nat} {w : WNode} (hw : A[x]? = some w)
    (nv : isValueNode w = false) (kids : ∀ k ∈ kidsW w, ReachL L A (u k)) : ReachL L A x := by
  intro y hy hv
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, hk, hr⟩
  · rw [hw] at hv; simp [nv] at hv
  · obtain ⟨w', hw', -, k, hk', rfl⟩ := hk
    rw [hw] at hw'
    cases hw'
    exact kids k hk' y hr hv

/-- A leaf without machine-side children that is not a value node reaches no value node. -/
theorem reachL_leaf {L : Nat → Prop} {A : WArena} {x : Nat} {w : WNode} (hw : A[x]? = some w)
    (nv : isValueNode w = false) (nk : kidsW w = []) : ReachL L A x :=
  reachL_node hw nv (by simp [nk])

end BeamcProofs.CertCheck.LiveStep
