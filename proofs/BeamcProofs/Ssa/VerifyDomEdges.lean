import BeamcProofs.Ssa.VerifyDomSuccessors

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success)

def CheckedGraphEdges (g : ssa.verify.SegGraph) (idom pre post : Slice Std.U32) (limit : Nat) : Prop :=
  ∀ src dst, src < limit → marked pre.val src → SegmentEdge g src dst →
    EdgeFollowsTree idom.val pre.val post.val src dst

theorem check_dom_certificate_edges (g : ssa.verify.SegGraph) (idom pre post : Slice Std.U32)
    (h : ssa.verify.check_dom_certificate g idom pre post = ok true) :
    ssa.verify.check_dom_tree idom pre post = ok true ∧
    CheckedGraphEdges g idom pre post idom.val.length := by
  unfold ssa.verify.check_dom_certificate at h
  change Std.bind (ssa.verify.SegGraph.nodes g) _ = _ at h
  rw [bind_eq_ok] at h; obtain ⟨size, _, h⟩ := h
  split at h
  · simp at h
  · rw [bind_eq_ok] at h; obtain ⟨valid, hv, h⟩ := h
    cases valid
    · simp at h
    · refine ⟨hv, ?_⟩
      change ssa.verify.check_dom_certificate_loop g idom pre post true 0#usize = ok true at h
      unfold ssa.verify.check_dom_certificate_loop at h
      refine loop_success _
        (fun (s : Bool × Std.Usize) => s.1 = true → CheckedGraphEdges g idom pre post s.2.val)
        (fun flag => flag = true → CheckedGraphEdges g idom pre post idom.val.length)
        ?_ ?_ _ _ (by intro _ src dst hlt; simp at hlt) h rfl
      · rintro ⟨flag, cursor⟩ state hinv hstep
        simp only [ssa.verify.check_dom_certificate_loop.body] at hstep
        change (if cursor < Slice.len idom then _ else _) = _ at hstep
        split at hstep
        · rw [bind_eq_ok] at hstep; obtain ⟨v, hv, hstep⟩ := hstep
          rw [bind_eq_ok] at hstep; obtain ⟨i, hi, hstep⟩ := hstep
          simp at hstep
          subst state
          intro hgood src dst hlt hm hedge
          simp at hgood
          have hsum := add1_ok _ _ hi
          change src < i.val at hlt
          by_cases hs : src < cursor.val
          · exact hinv hgood.1 src dst hs hm hedge
          · have he : src = cursor.val := by omega
            subst src
            rw [hgood.2] at hv
            exact check_dom_successors_sound _ _ _ _ _ hv dst hm hedge
        · simp at hstep
      · rintro ⟨flag, cursor⟩ out hinv hdone
        simp only [ssa.verify.check_dom_certificate_loop.body] at hdone
        change (if cursor < Slice.len idom then _ else _) = _ at hdone
        split at hdone
        · simp [bind_eq_ok] at hdone
        · rename_i hge
          simp at hdone
          subst out
          intro hgood src dst hlt hm hedge
          have hbound : idom.val.length ≤ cursor.val := by simpa using hge
          exact hinv hgood src dst (Nat.lt_of_lt_of_le hlt hbound) hm hedge

end BeamcProofs.Ssa
