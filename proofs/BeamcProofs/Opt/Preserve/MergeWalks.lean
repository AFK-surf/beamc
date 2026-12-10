import BeamcProofs.Opt.Preserve.ScheduleDom
/-
  Lifting walks through a merge of segments.

  A pass may merge chains of segments of a source graph `G` into single segments of an output
  graph `G'`. `Pre n' x` says that source segment `x` is one of the pieces of output segment
  `n'`. The pieces of one output segment are linked in a line by link edges `M x y` of `G`,
  where `y` is entered only from `x`. If every output edge is the image of a source edge,
  every output walk lifts to a source walk to any piece of its last segment, through pieces of
  segments on the output walk.
-/

namespace BeamcProofs.Opt.Preserve

open BeamcCore.Opt BeamcProofs.Ssa

section Lift

variable {G G' : ssa.verify.SegGraph} {Pre : Nat → Nat → Prop} {M : Nat → Nat → Prop}

/-- Every node of a source walk is a piece of some node of the output walk `p'`. -/
def Covered (Pre : Nat → Nat → Prop) (p' p : List Nat) : Prop := ∀ y ∈ p, ∃ y' ∈ p', Pre y' y

theorem rtg_pre (mPre : ∀ {x y}, M x y → ∀ n', Pre n' x → Pre n' y) {x y : Nat}
    (h : Relation.ReflTransGen M x y) {n' : Nat} (hx : Pre n' x) : Pre n' y := by
  induction h with
  | refl => exact hx
  | tail _ hm ih => exact mPre hm n' ih

/-- Following link edges forward extends a covered walk. -/
theorem rtg_forward (mEdge : ∀ {x y}, M x y → SegmentEdge G x y)
    (mPre : ∀ {x y}, M x y → ∀ n', Pre n' x → Pre n' y) {x y : Nat}
    (h : Relation.ReflTransGen M x y) {n' : Nat} {p' p : List Nat} (hn : n' ∈ p') (hx : Pre n' x)
    (hw : SegmentWalk G x p) (hc : Covered Pre p' p) :
    ∃ q, SegmentWalk G y q ∧ Covered Pre p' q ∧ Pre n' y := by
  induction h with
  | refl => exact ⟨p, hw, hc, hx⟩
  | tail _ hm ih =>
    obtain ⟨q, hq, hcq, hz⟩ := ih
    have hy := mPre hm n' hz
    refine ⟨_ :: q, .next hq (mEdge hm), fun u hu => ?_, hy⟩
    rcases List.mem_cons.mp hu with e | hu
    · exact ⟨n', hn, e ▸ hy⟩
    · exact hcq u hu

/-- Link edges backward: a walk to `x` passes through every earlier piece. -/
theorem rtg_backward (mUnique : ∀ {x y}, M x y → y ≠ 0 ∧ ∀ src, SegmentEdge G src y → src = x)
    {y x : Nat} (h : Relation.ReflTransGen M y x) {p : List Nat} (hw : SegmentWalk G x p) :
    ∃ r, r <:+ p ∧ SegmentWalk G y r := by
  induction h generalizing p with
  | refl => exact ⟨p, List.suffix_refl _, hw⟩
  | @tail z x _ hm ih =>
    obtain ⟨h0, inX⟩ := mUnique hm
    obtain ⟨rest, rfl, hr⟩ := walk_pred h0 inX hw
    obtain ⟨r, hs, hr'⟩ := ih hr
    exact ⟨r, hs.trans (List.suffix_cons _ _), hr'⟩

/-- **Walk lifting.** -/
theorem walk_lift (entry : Pre 0 0)
    (edge : ∀ a' b', SegmentEdge G' a' b' → ∃ x y, Pre a' x ∧ Pre b' y ∧ SegmentEdge G x y)
    (cls : ∀ n' x y, Pre n' x → Pre n' y →
      Relation.ReflTransGen M x y ∨ Relation.ReflTransGen M y x)
    (mEdge : ∀ {x y}, M x y → SegmentEdge G x y)
    (mUnique : ∀ {x y}, M x y → y ≠ 0 ∧ ∀ src, SegmentEdge G src y → src = x)
    (mPre : ∀ {x y}, M x y → ∀ n', Pre n' x → Pre n' y)
    {n' : Nat} {p' : List Nat} (hw' : SegmentWalk G' n' p') :
    ∀ x, Pre n' x → ∃ p, SegmentWalk G x p ∧ Covered Pre p' p := by
  -- reaching a second piece of the same output node
  have switch : ∀ {n' : Nat} {p' p : List Nat} {v x : Nat}, n' ∈ p' → Pre n' v → Pre n' x →
      SegmentWalk G v p → Covered Pre p' p → ∃ q, SegmentWalk G x q ∧ Covered Pre p' q := by
    intro n' p' p v x hn hv hx hw hc
    rcases cls n' v x hv hx with fwd | bwd
    · obtain ⟨q, hq, hcq, _⟩ := rtg_forward mEdge mPre fwd hn hv hw hc
      exact ⟨q, hq, hcq⟩
    · obtain ⟨r, hs, hr⟩ := rtg_backward mUnique bwd hw
      exact ⟨r, hr, fun u hu => hc u (hs.subset hu)⟩
  induction hw' with
  | entry =>
    intro x hx
    exact switch (List.mem_singleton_self 0) entry hx .entry
      (fun u hu => ⟨0, List.mem_singleton_self 0, by simp at hu; subst hu; exact entry⟩)
  | @next a' q' b' _ he ih =>
    intro x hx
    obtain ⟨u, v, hu, hv, huv⟩ := edge a' b' he
    obtain ⟨pu, hpu, hcu⟩ := ih u hu
    have hc : Covered Pre (b' :: q') (v :: pu) := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨b', List.mem_cons_self .., hv⟩
      · obtain ⟨y', hy', hp⟩ := hcu y hy
        exact ⟨y', List.mem_cons_of_mem _ hy', hp⟩
    exact switch (List.mem_cons_self ..) hv hx (.next hpu huv) hc

end Lift

end BeamcProofs.Opt.Preserve
