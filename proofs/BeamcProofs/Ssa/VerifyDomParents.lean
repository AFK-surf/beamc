module
public import BeamcProofs.Ssa.VerifyDomEuler

@[expose] public section

namespace BeamcProofs.Ssa

theorem EulerLayout.encloses_trans {s : EulerLayout} {a b c : Nat}
    (hab : s.Encloses a b) (hbc : s.Encloses b c) : s.Encloses a c :=
  ⟨hab.1, hbc.2.1, Nat.lt_trans hab.2.2.1 hbc.2.2.1, Nat.lt_trans hbc.2.2.2 hab.2.2.2⟩

inductive ParentAncestor (s : EulerLayout) (a : Nat) : Nat → Prop where
  | immediate {v} : s.numbered v → v ≠ 0 → a = s.parent v → ParentAncestor s a v
  | earlier {v} : s.numbered v → v ≠ 0 → ParentAncestor s a (s.parent v) → ParentAncestor s a v

/-- The accepted Euler intervals are exactly the proper ancestry relation of the parent table. -/
theorem EulerReplay.encloses_iff_ancestor {s : EulerLayout} {limit : Nat}
    (r : EulerReplay s limit) {a v : Nat} : s.Encloses a v ↔ ParentAncestor s a v := by
  constructor
  · suffices ∀ t x, s.pre x = t → s.Encloses a x → ParentAncestor s a x from this (s.pre v) v rfl
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro x hx h
      obtain ⟨hne, he | hp⟩ := r.encloses_parent h
      · exact .immediate h.2.1 hne he
      · have hlt := (r.parent_encloses h.2.1 hne).2.2.1
        exact .earlier h.2.1 hne (ih (s.pre (s.parent x)) (by omega) _ rfl hp)
  · intro h
    induction h with
    | immediate hn ne he =>
      rw [he]
      exact r.parent_encloses hn ne
    | earlier hn ne _ ih => exact s.encloses_trans ih (r.parent_encloses hn ne)

end BeamcProofs.Ssa
