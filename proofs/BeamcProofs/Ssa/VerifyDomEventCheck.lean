import BeamcProofs.Ssa.VerifyDomLayout

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Ssa
open BeamcCore.Opt

theorem check_dom_event_sound (idom pre post : Slice Std.U32) (events : List Std.U32)
    (hd : DomEvents pre.val post.val events pre.val.length) (hroot : slot pre.val 0 = 0#u32)
    (hbound : post.val.length ≤ ssa.verify.NONE.val)
    (top node next : Std.U32) (t : Std.Usize) (hnode : node = slot events t.val)
    (h : ssa.verify.check_dom_event top node t idom pre post = ok (next, true)) :
    EulerStep (recordedLayout idom.val pre.val post.val events hd hroot) t.val
      (decodedTop top) (decodedTop next) := by
  unfold ssa.verify.check_dom_event at h
  split at h
  · rename_i hnone
    have hnext : top = next := congrArg Prod.fst (Result.ok_injective h)
    refine .idle (fun v hv => ?_) (by rw [← hnext])
    obtain ⟨_, _, hpre, hpost⟩ := hd.registered v (marked_in_range hv) hv
    have hnone' : slot events t.val = ssa.verify.NONE := hnode.symm.trans hnone
    have neg (time : Nat) (hm : slotMaps events time v) : time ≠ t.val := by
      intro heq
      subst time
      exact hm.1 hnone'
    exact ⟨neg _ hpre, neg _ hpost⟩
  · rename_i hmarked
    have hem : marked events t.val := fun hno => hmarked (hnode.trans hno)
    have ⟨_, hv, htime⟩ := hd.described t.val hem
    have hval : timeOf events t.val = node.val := congrArg UScalar.val hnode.symm
    change marked pre.val (timeOf events t.val) at hv
    change t.val = timeOf pre.val (timeOf events t.val) ∨
        t.val = timeOf post.val (timeOf events t.val) at htime
    rw [hval] at hv htime
    simp only [lift, bind_ok] at h
    rw [bind_eq_ok] at h; obtain ⟨first, hf, h⟩ := h
    obtain ⟨_, hf⟩ := sidx_slot hf
    simp only [cast_usize] at hf
    split at h
    · rename_i hpre
      have hstart : timeOf pre.val node.val = t.val := by
        simpa only [timeOf, ← hf, cast_usize] using congrArg UScalar.val hpre
      split at h
      · rename_i hempty
        split at h
        · rename_i hzero
          rw [bind_eq_ok] at h; obtain ⟨parent, _, h⟩ := h
          have hnext : node = next := congrArg Prod.fst (Result.ok_injective h)
          have h0 : node.val = 0 := by simp [hzero]
          exact .enter node.val hv hstart (by simp [h0, hempty, decoded_empty])
            (by rw [← hnext, decoded_numbered _ hmarked])
        · simp at h
      · rename_i htop
        split at h
        · rename_i hnonroot
          rw [bind_eq_ok] at h; obtain ⟨parent, hp, h⟩ := h
          obtain ⟨_, hp⟩ := sidx_slot hp
          simp only [cast_usize] at hp
          obtain ⟨hnext, heq⟩ := Prod.mk.inj (Result.ok_injective h)
          have hparent : parent = top := by simpa using heq
          have hn : node.val ≠ 0 := by simpa using hnonroot
          have htop' : decodedTop top = (if node.val = 0 then none else some (timeOf idom.val node.val)) := by
            simp [hn, decoded_numbered _ htop, timeOf, ← hp, hparent]
          exact .enter node.val hv hstart htop' (by rw [← hnext, decoded_numbered _ hmarked])
        · simp at h
    · rename_i hpre
      have hstart : t.val ≠ timeOf pre.val node.val := by
        intro he
        apply hpre
        apply UScalar.eq_of_val_eq
        simpa only [cast_usize, timeOf, ← hf] using he.symm
      have hclose := (htime.resolve_left hstart).symm
      split at h
      · simp at h
      · rename_i hsame
        have hsame' : top = node := UScalar.eq_of_val_eq (by simpa using hsame)
        have htop : decodedTop top = some node.val := by rw [hsame', decoded_numbered _ hmarked]
        split at h
        · rename_i hzero
          have hnext : ssa.verify.NONE = next := congrArg Prod.fst (Result.ok_injective h)
          have h0 : node.val = 0 := by simp [hzero]
          exact .leave node.val hv hclose htop (fun hne => (hne h0).elim)
            (by rw [← hnext, decoded_empty]; simp [h0])
        · rename_i hnonroot
          rw [bind_eq_ok] at h; obtain ⟨parent, hp, h⟩ := h
          obtain ⟨_, hp⟩ := sidx_slot hp
          simp only [cast_usize] at hp
          split at h
          · rw [bind_eq_ok] at h; obtain ⟨finish, hf', h⟩ := h
            obtain ⟨hpi, hf'⟩ := sidx_slot hf'
            simp only [cast_usize] at hpi hf'
            obtain ⟨hnext, hlt⟩ := Prod.mk.inj (Result.ok_injective h)
            have hp' : timeOf idom.val node.val = parent.val := congrArg UScalar.val hp.symm
            have hparent : t.val < timeOf post.val (timeOf idom.val node.val) := by
              rw [hp']
              simpa only [timeOf, ← hf', decide_eq_true_eq, UScalar.lt_equiv, cast_usize] using hlt
            have hn : node.val ≠ 0 := fun he => hnonroot (UScalar.eq_of_val_eq (by simpa using he))
            have hparentne : parent ≠ ssa.verify.NONE := by
              intro he
              rw [he] at hpi
              omega
            exact .leave node.val hv hclose htop (fun _ => hparent)
              (by rw [← hnext, decoded_numbered _ hparentne]
                  change some parent.val = (if node.val = 0 then none else some (timeOf idom.val node.val))
                  simp [hn, hp'])
          · simp at h

end BeamcProofs.Ssa
