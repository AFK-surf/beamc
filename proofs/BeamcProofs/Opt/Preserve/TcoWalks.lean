import BeamcProofs.Opt.Preserve.UseTransfer
/-
  Lifting walks through a prepended entry.

  `opt.tco.tco` prepends a trampoline segment `0` whose only edge enters the old entry, now at
  output segment `H`, and turns self tail calls into further edges into `H`. Every other output
  edge is the image under `ψ` of a source edge, with `ψ H = 0`. An output walk to a segment other
  than the trampoline therefore lifts, from its last visit of `H` on, to a source walk through
  images of its segments.
-/

namespace BeamcProofs.Opt.Preserve

open BeamcCore.Opt BeamcProofs.Ssa

/-- **Walk lifting through a prepended entry.** -/
theorem walk_lift_entry {G G' : ssa.verify.SegGraph} {ψ : Nat → Nat} {H : Nat} (hH : H ≠ 0)
    (start : ψ H = 0)
    (edge : ∀ a b, SegmentEdge G' a b → b ≠ H → a ≠ 0 ∧ SegmentEdge G (ψ a) (ψ b))
    {u' : Nat} {p' : List Nat} (hw : SegmentWalk G' u' p') (hu : u' ≠ 0) :
    ∃ p, SegmentWalk G (ψ u') p ∧ ∀ x ∈ p, ∃ y ∈ p', y ≠ 0 ∧ ψ y = x := by
  induction hw with
  | entry => exact absurd rfl hu
  | @next a' q' b' hq he ih =>
    by_cases hb : b' = H
    · subst hb
      refine ⟨[0], by rw [start]; exact .entry, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      exact ⟨b', List.mem_cons_self .., hH, hx ▸ start⟩
    · obtain ⟨ha, he'⟩ := edge a' b' he hb
      obtain ⟨p, hp, hcov⟩ := ih ha
      refine ⟨ψ b' :: p, .next hp he', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b', List.mem_cons_self .., hu, rfl⟩
      · obtain ⟨y, hy, hy0, e⟩ := hcov x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hy0, e⟩

/-- Every segment walk contains the entry segment `0`. -/
theorem walk_mem_zero {G : ssa.verify.SegGraph} {n : Nat} {p : List Nat}
    (hw : SegmentWalk G n p) : 0 ∈ p := by
  induction hw with
  | entry => exact List.mem_singleton_self 0
  | next _ _ ih => exact List.mem_cons_of_mem _ ih

end BeamcProofs.Opt.Preserve
