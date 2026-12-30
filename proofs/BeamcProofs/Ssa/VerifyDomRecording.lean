import BeamcProofs.Ssa.VerifyDomEvents
import BeamcProofs.Opt.EscapeLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success)

theorem dom_recording_sound (idom pre post : Slice Std.U32) (n : Std.Usize)
    (events out : alloc.vec.Vec Std.U32) (hn : n.val ≤ ssa.verify.NONE.val)
    (he : ∀ t, slot events.val t = ssa.verify.NONE)
    (h : ssa.verify.check_dom_tree_loop0 idom pre post n events true 0#usize = ok (out, true)) :
    DomEvents pre.val post.val out.val n.val := by
  unfold ssa.verify.check_dom_tree_loop0 at h
  refine loop_success _ (fun (s : alloc.vec.Vec Std.U32 × Bool × Std.Usize) =>
      s.2.2.val ≤ n.val ∧ (s.2.1 = true → DomEvents pre.val post.val s.1.val s.2.2.val))
    (fun o => o.2 = true → DomEvents pre.val post.val o.1.val n.val)
    ?_ ?_ _ _ ⟨by simp, fun _ => dom_events_empty he⟩ h rfl
  · rintro ⟨current, flag, k⟩ state ⟨_, hinv⟩ hstep
    simp only [ssa.verify.check_dom_tree_loop0.body] at hstep
    split at hstep
    · rename_i hlt
      have hkv : k.val < n.val := by simpa using hlt
      simp only [alloc.vec.Vec.deref_mut, lift, bind_ok] at hstep
      change Std.bind (ssa.verify.record_dom_interval current.slice idom pre post k) _ = _ at hstep
      simp only at hinv
      rw [bind_eq_ok] at hstep; obtain ⟨⟨valid, scratch⟩, hreg, hstep⟩ := hstep
      change Std.bind (k + 1#usize) _ = ok (cont state) at hstep
      rw [bind_eq_ok] at hstep; obtain ⟨j, hj, hstep⟩ := hstep
      simp at hstep
      subst state
      have hnext := add1_ok _ _ hj
      refine ⟨by simp only [hnext]; omega, fun hgood => ?_⟩
      have hflags : flag = true ∧ valid = true := by simpa using hgood
      rw [hflags.2] at hreg
      have hc := node_id_cast k (by omega)
      have hfields := record_dom_interval_sound _ _ _ _ _ _ hreg
      have hnew := (dom_events_add (hinv hflags.1) hfields hc.1 hc.2).2
      change DomEvents pre.val post.val scratch.val j.val
      simpa only [hnext] using hnew
    · simp at hstep
  · rintro ⟨current, flag, k⟩ output ⟨hbound, hinv⟩ hdone
    simp only [ssa.verify.check_dom_tree_loop0.body] at hdone
    split at hdone
    · simp [bind_eq_ok, lift, alloc.vec.Vec.deref_mut] at hdone
    · rename_i hge
      simp at hdone
      subst output
      have heq : k.val = n.val := by
        have hnle : n.val ≤ k.val := by simpa using hge
        exact Nat.le_antisymm hbound hnle
      simpa only [heq] using hinv

end BeamcProofs.Ssa
