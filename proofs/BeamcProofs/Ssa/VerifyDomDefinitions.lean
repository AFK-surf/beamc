import BeamcProofs.Ssa.VerifyDomDefBlock

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success)

private theorem resized_new {α : Type} (clone : core.clone.Clone α)
    (n : Std.Usize) (elem : α) (out : alloc.vec.Vec α)
    (hc : clone.clone elem = ok elem)
    (h : alloc.vec.Vec.resize clone (alloc.vec.Vec.new α) n elem = ok out) :
    out.val = List.replicate n.val elem := by
  have hs := alloc.vec.Vec.resize_spec clone (alloc.vec.Vec.new α) n elem hc
  rw [h] at hs
  simpa [List.resize] using (WP.spec_ok out).mp hs

/-- Every non-sentinel row in the actual verifier's definition table has a source site. -/
theorem collect_defs_sound (f : ssa.SsaFunction) (g : ssa.verify.SegGraph) (defs : ssa.verify.Defs)
    (h : ssa.verify.collect_defs f g = ok (some defs)) : DefTableSound defs (SsaDefSite f g) := by
  unfold ssa.verify.collect_defs at h
  change Std.bind (alloc.vec.Vec.resize _ _ _ _) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨node, hn, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨pos, hp, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨d, valid⟩, hloop, h⟩ := h
  cases valid
  · simp at h
  · have hout : d = defs := by simpa using h
    subst d
    have hinit : DefTableSound { node, pos } (SsaDefSite f g) := by
      have hnodes := resized_new _ _ _ _ rfl hn
      have hpos := resized_new _ _ _ _ rfl hp
      refine ⟨by simp [hnodes, hpos], ?_⟩
      intro v n p hrow _ hmarked
      simp only at hrow
      rw [hnodes, List.getElem?_replicate] at hrow
      split at hrow
      · exact (hmarked (Option.some.inj hrow).symm).elim
      · simp at hrow
    unfold ssa.verify.collect_defs_loop at hloop
    refine loop_success _
      (fun (s : ssa.verify.Defs × Bool × Std.Usize) =>
        s.2.1 = true → DefTableSound s.1 (SsaDefSite f g))
      (fun (s : ssa.verify.Defs × Bool) => s.2 = true → DefTableSound s.1 (SsaDefSite f g))
      ?_ ?_ _ _ (fun _ => hinit) hloop rfl
    · rintro ⟨current, flag, b⟩ next hinv hstep
      simp only [ssa.verify.collect_defs_loop.body] at hstep
      change (if b < alloc.vec.Vec.len f.blocks then _ else _) = _ at hstep
      split at hstep
      · rw [bind_eq_ok] at hstep; obtain ⟨⟨after, valid'⟩, hdef, hstep⟩ := hstep
        change Std.bind (b + 1#usize) _ = _ at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨b', _, hstep⟩ := hstep
        simp at hstep
        subst next
        intro htrue
        change valid' = true at htrue
        subst valid'
        split at hdef
        · rename_i hflag
          rw [bind_eq_ok] at hdef; obtain ⟨⟨keep, output⟩, hc, hdef⟩ := hdef
          change ok (output, keep) = ok (after, true) at hdef
          simp at hdef
          obtain ⟨rfl, rfl⟩ := hdef
          change ssa.verify.def_block f g current b = ok (true, output) at hc
          exact def_block_sound _ _ _ _ _ (hinv hflag) hc
        · simp_all
      · simp at hstep
    · rintro ⟨current, flag, b⟩ output hinv hdone
      simp only [ssa.verify.collect_defs_loop.body] at hdone
      change (if b < alloc.vec.Vec.len f.blocks then _ else _) = _ at hdone
      split at hdone
      · simp [bind_eq_ok] at hdone
      · simp at hdone
        subst output
        exact hinv

end BeamcProofs.Ssa
