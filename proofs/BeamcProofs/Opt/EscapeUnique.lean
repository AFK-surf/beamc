import BeamcProofs.Opt.EscapeUniqueLoop
import BeamcProofs.Opt.EscapeSend

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Opt.Escape
open BeamcCore.Opt BeamcProofs.Ssa

def UniqueSendTree (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts)
    (fi : Std.Usize) (msg : ssa.ValId) : Prop :=
  ∃ (work : List ssa.ValId) (dst : ssa.ValId), msg ∈ work ∧
    SendOf f dst msg ∧ countInFunction f dst = 0 ∧
    ∀ v ∈ work, UniqueNode f defs fx fi work v

/-- The accepted message has a single use and a finite closure of unique heap constructors.
Every field is immediate or also in that closure. The send's result has no use. -/
theorem unique_tree_sound (f : ssa.SsaFunction) (defs : Slice opt.cfg.DefSite) (fx : opt.facts.Facts)
    (fi : Std.Usize) (msg : ssa.ValId)
    (h : opt.escape.unique_tree f defs fx fi msg = ok true) : UniqueSendTree f defs fx fi msg := by
  unfold opt.escape.unique_tree at h
  rw [bind_eq_ok] at h; obtain ⟨initial, hi, h⟩ := h
  have hw : msg ∈ initial.val := by simp [push_ok _ _ _ hi]
  rw [bind_eq_ok] at h; obtain ⟨⟨f', work, cur, flag⟩, hloop, h⟩ := h
  obtain ⟨rfl, hprefix⟩ := unique_loop_sound _ _ _ _ _ _ _ _ _ _ hw hloop
  change (if flag = true then (if cur = alloc.vec.Vec.len work then _ else ok false)
    else ok false) = ok true at h
  split at h
  · rename_i hflag
    split at h
    · rename_i hcur
      obtain ⟨hmsg, _, hall⟩ := hprefix hflag
      obtain ⟨dst, hsend, hdead⟩ := unused_send_result_sound _ _ h
      refine ⟨work.val, dst, hmsg, hsend, hdead, fun v hv => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hall j hj (by simpa [hcur] using hj)
    · simp at h
  · simp at h

end BeamcProofs.Opt.Escape
