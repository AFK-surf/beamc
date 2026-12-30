import BeamcProofs.Ssa.VerifyDomSlots

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def RegistersInterval (pre post events next : List Std.U32) (v : Nat) (id : Std.U32) : Prop :=
  (¬ marked pre v ∧ next = events) ∨
  (marked pre v ∧ timeOf pre v < timeOf post v ∧ timeOf post v < events.length ∧
    slot events (timeOf pre v) = ssa.verify.NONE ∧ slot events (timeOf post v) = ssa.verify.NONE ∧
    next = (events.set (timeOf pre v) id).set (timeOf post v) id)

theorem record_dom_interval_sound (events idom pre post next : Slice Std.U32) (v : Std.Usize)
    (h : ssa.verify.record_dom_interval events idom pre post v = ok (true, next)) :
    RegistersInterval pre.val post.val events.val next.val v.val (UScalar.cast .U32 v) := by
  unfold ssa.verify.record_dom_interval at h
  rw [bind_eq_ok] at h; obtain ⟨first, hf, h⟩ := h
  rw [bind_eq_ok] at h; obtain ⟨last, hl, h⟩ := h
  obtain ⟨_, hf⟩ := sidx_slot hf
  obtain ⟨_, hl⟩ := sidx_slot hl
  split at h
  · rename_i hnone
    refine Or.inl ⟨fun hm => hm (hf.symm.trans hnone), ?_⟩
    split at h
    · rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h
      exact congrArg (fun a : Slice Std.U32 => a.val) (congrArg Prod.snd (Result.ok_injective h)).symm
    · simp at h
  · rename_i hmarked
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i horder
        have hlt : first.val < last.val := by
          have : ¬ last.val ≤ first.val := by simpa using horder
          omega
        simp only [lift, bind_ok] at h
        split at h
        · simp at h
        · rw [bind_eq_ok] at h; obtain ⟨oldFirst, hof, h⟩ := h
          obtain ⟨hfirst, hof'⟩ := sidx_slot hof
          simp only [cast_usize] at hfirst hof'
          split at h
          · simp at h
          · rename_i hnoneFirst
            have hoF : oldFirst = ssa.verify.NONE := UScalar.eq_of_val_eq (by simpa using hnoneFirst)
            rw [bind_eq_ok] at h; obtain ⟨oldLast, hol, h⟩ := h
            obtain ⟨hlast, hol'⟩ := sidx_slot hol
            simp only [cast_usize] at hlast hol'
            split at h
            · simp at h
            · rename_i hnoneLast
              have hoL : oldLast = ssa.verify.NONE := UScalar.eq_of_val_eq (by simpa using hnoneLast)
              rw [bind_eq_ok] at h; obtain ⟨mid, hm, h⟩ := h
              rw [bind_eq_ok] at h; obtain ⟨out, ho, h⟩ := h
              have hout : out = next := congrArg Prod.snd (Result.ok_injective h)
              subst out
              have hmid := update_eq_set (by simpa only [cast_usize] using hfirst) hm
              have hnext := update_eq_set (by simp only [cast_usize, hmid, List.length_set]; exact hlast) ho
              refine Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · simpa [marked, ← hf] using hmarked
              · simpa [timeOf, ← hf, ← hl] using hlt
              · simpa [timeOf, ← hl] using hlast
              · simpa [timeOf, ← hf, ← hof'] using hoF
              · simpa [timeOf, ← hl, ← hol'] using hoL
              · simpa [hmid, cast_usize, timeOf, ← hf, ← hl] using hnext

end BeamcProofs.Ssa
