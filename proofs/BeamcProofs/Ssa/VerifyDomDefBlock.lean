import BeamcProofs.Ssa.VerifyDomDefSites

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success)

theorem def_block_sound (f : ssa.SsaFunction) (g : ssa.verify.SegGraph)
    (before after : ssa.verify.Defs) (b : Std.Usize)
    (ht : DefTableSound before (SsaDefSite f g))
    (h : ssa.verify.def_block f g before b = ok (true, after)) :
    DefTableSound after (SsaDefSite f g) := by
  unfold ssa.verify.def_block at h
  rw [bind_eq_ok] at h; obtain ⟨blk, hb, h⟩ := h
  change Std.bind (alloc.vec.Vec.index _ g.base b) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨node, hbase, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨⟨ok', init⟩, hinit, h⟩ := h
  rw [alloc.vec.Vec.index_slice_index] at hb hbase
  have hparams : ok' = true → DefTableSound init (SsaDefSite f g) := by
    intro he
    subst ok'
    refine set_defs_sound _ _ _ _ _ _ ht ?_ hinit
    intro v hv
    exact .parameter b blk hb hbase ⟨v, by simpa only [deref_val] using hv, rfl⟩ rfl
  unfold ssa.verify.def_block_loop at h
  refine loop_success _
    (fun (s : ssa.verify.Defs × Bool × Std.Usize) =>
      s.2.1 = true → DefTableSound s.1 (SsaDefSite f g))
    (fun (s : Bool × ssa.verify.Defs) => s.1 = true → DefTableSound s.2 (SsaDefSite f g))
    ?_ ?_ _ _ hparams h rfl
  · rintro ⟨current, flag, i⟩ next hinv hstep
    simp only [ssa.verify.def_block_loop.body] at hstep
    rw [bind_eq_ok] at hstep; obtain ⟨block, _, hstep⟩ := hstep
    change (if i < alloc.vec.Vec.len block.instrs then _ else _) = _ at hstep
    split at hstep
    · rw [bind_eq_ok] at hstep; obtain ⟨⟨after, valid⟩, he, hstep⟩ := hstep
      change Std.bind (i + 1#usize) _ = _ at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨i', _, hstep⟩ := hstep
      simp at hstep
      subst next
      intro htrue
      change valid = true at htrue
      subst valid
      split at he
      · rename_i hflag
        rw [bind_eq_ok] at he; obtain ⟨⟨keep, result⟩, hcheck, he⟩ := he
        change ok (result, keep) = ok (after, true) at he
        simp at he
        obtain ⟨rfl, rfl⟩ := he
        change ssa.verify.def_instr f g current b i = ok (true, result) at hcheck
        exact def_instr_sound _ _ _ _ _ _ (hinv hflag) hcheck
      · simp_all
    · simp at hstep
  · rintro ⟨current, flag, i⟩ out hinv hdone
    simp only [ssa.verify.def_block_loop.body] at hdone
    rw [bind_eq_ok] at hdone; obtain ⟨block, _, hdone⟩ := hdone
    change (if i < alloc.vec.Vec.len block.instrs then _ else _) = _ at hdone
    split at hdone
    · simp [bind_eq_ok] at hdone
    · simp at hdone
      subst out
      exact hinv

end BeamcProofs.Ssa
