import BeamcProofs.Ssa.VerifyDomRecording
import BeamcProofs.Ssa.VerifyDomReplay

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def LayoutFromArrays (s : EulerLayout) (idom pre post : List Std.U32) : Prop :=
  s.numbered = marked pre ∧ s.pre = timeOf pre ∧ s.post = timeOf post ∧ s.parent = timeOf idom

private theorem resized_events_empty (n : Std.Usize) (events : alloc.vec.Vec Std.U32)
    (h : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n ssa.verify.NONE = ok events) :
    ∀ t, slot events.val t = ssa.verify.NONE := by
  have hs := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n ssa.verify.NONE rfl
  rw [h] at hs
  have hev : events.val = List.replicate n.val ssa.verify.NONE := by
    simpa [List.resize] using (WP.spec_ok events).mp hs
  intro t
  simp only [hev, slot, List.getElem?_replicate]
  split <;> rfl

theorem check_dom_tree_sound (idom pre post : Slice Std.U32)
    (h : ssa.verify.check_dom_tree idom pre post = ok true) :
    pre.val.length = idom.val.length ∧ post.val.length = idom.val.length ∧
    ∃ (s : EulerLayout) (limit : Nat), LayoutFromArrays s idom.val pre.val post.val ∧
      Nonempty (EulerReplay s limit) := by
  unfold ssa.verify.check_dom_tree at h
  let n := Slice.len idom
  change (if n = 0#usize then ok false else _) = ok true at h
  split at h
  · simp at h
  · simp only [lift, bind_ok] at h
    split at h
    · simp at h
    · rename_i hmax
      have hbound : n.val ≤ ssa.verify.NONE.val := by
        simpa [n] using hmax
      split at h
      · simp at h
      · rename_i hpre
        have hepre : pre.val.length = idom.val.length := by simpa [n, Slice.len] using hpre
        split at h
        · simp at h
        · rename_i hpost
          have hepost : post.val.length = idom.val.length := by simpa [n, Slice.len] using hpost
          rw [bind_eq_ok] at h; obtain ⟨root, hroot, h⟩ := h
          obtain ⟨_, hroot⟩ := sidx_slot hroot
          split at h
          · simp at h
          · rename_i he
            have hrt : root = 0#u32 := UScalar.eq_of_val_eq (by simpa using he)
            have hs : slot pre.val 0 = 0#u32 := by simpa [hrt] using hroot.symm
            rw [bind_eq_ok] at h; obtain ⟨size, _, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨empty, hempty, h⟩ := h
            rw [bind_eq_ok] at h; obtain ⟨⟨events, good⟩, hrecord, h⟩ := h
            cases good with
            | false => simp at h
            | true =>
              have hmap := dom_recording_sound idom pre post n empty events hbound
                (resized_events_empty _ _ hempty) hrecord
              have hmap' : DomEvents pre.val post.val events.val pre.val.length := by
                simpa [n, hepre] using hmap
              change Std.bind (ssa.verify.check_dom_tree_loop1 _ _ _ _ true _ _) _ = ok true at h
              rw [bind_eq_ok] at h; obtain ⟨⟨valid, final⟩, hreplay, h⟩ := h
              cases valid with
              | false => simp at h
              | true =>
                have hpostmax : post.val.length ≤ ssa.verify.NONE.val := by
                  simpa [n, hepost] using hbound
                exact ⟨hepre, hepost, recordedLayout idom.val pre.val post.val events.val hmap' hs,
                  events.val.length, ⟨rfl, rfl, rfl, rfl⟩,
                  dom_replay_sound _ _ _ _ hmap' hs hpostmax _ hreplay⟩

end BeamcProofs.Ssa
