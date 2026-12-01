import BeamcProofs.Ssa.VerifyDomSlots

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def EdgeFollowsTree (idom pre post : List Std.U32) (src dst : Nat) : Prop :=
  marked pre dst ∧ (dst ≠ 0 →
    let parent := timeOf idom dst
    parent = src ∨
      marked pre parent ∧ timeOf pre parent < timeOf pre src ∧ timeOf post src < timeOf post parent)

theorem check_dom_edge_sound (idom pre post : Slice Std.U32) (src dst : Std.Usize)
    (h : ssa.verify.check_dom_edge idom pre post src dst = ok true) :
    EdgeFollowsTree idom.val pre.val post.val src.val dst.val := by
  unfold ssa.verify.check_dom_edge at h
  change (if dst >= Slice.len pre then ok false else _) = ok true at h
  split at h
  · simp at h
  · rw [bind_eq_ok] at h; obtain ⟨dest, hd, h⟩ := h
    obtain ⟨_, hd⟩ := sidx_slot hd
    split at h
    · simp at h
    · rename_i hne
      refine ⟨by simpa only [marked, ← hd] using hne, fun hnonroot => ?_⟩
      split at h
      · rename_i hzero
        have : dst.val = 0 := by simp [hzero]
        exact (hnonroot this).elim
      · rw [bind_eq_ok] at h; obtain ⟨parent, hp, h⟩ := h
        obtain ⟨_, hp⟩ := sidx_slot hp
        simp only [lift, bind_ok] at h
        split at h
        · simp at h
        · split at h
          · rename_i hsrc
            exact Or.inl (by simpa only [timeOf, ← hp, cast_usize] using congrArg UScalar.val hsrc)
          · rw [bind_eq_ok] at h; obtain ⟨pPre, hpp, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨sPre, hsp, h⟩ := h
            obtain ⟨_, hpp⟩ := sidx_slot hpp
            obtain ⟨_, hsp⟩ := sidx_slot hsp
            simp only [cast_usize] at hpp
            split at h
            · rename_i hepre
              rw [bind_eq_ok] at h; obtain ⟨sPost, hss, h⟩ := h
              rw [bind_eq_ok] at h; obtain ⟨pPost, hps, h⟩ := h
              obtain ⟨_, hss⟩ := sidx_slot hss
              obtain ⟨_, hps⟩ := sidx_slot hps
              simp only [cast_usize] at hps
              have hsp' : pPre.val < sPre.val := by simpa using hepre
              have hps' : sPost.val < pPost.val := by simpa using (Result.ok_injective h)
              have hpne : pPre ≠ ssa.verify.NONE := by
                intro he
                rw [he] at hsp'
                have hu : sPre.val ≤ ssa.verify.NONE.val := by rw [none_val]; scalar_tac
                omega
              exact Or.inr ⟨by simpa only [marked, timeOf, ← hp, ← hpp] using hpne,
                by simpa only [timeOf, ← hp, ← hpp, ← hsp] using hsp',
                by simpa only [timeOf, ← hp, ← hss, ← hps] using hps'⟩
            · simp at h

end BeamcProofs.Ssa
