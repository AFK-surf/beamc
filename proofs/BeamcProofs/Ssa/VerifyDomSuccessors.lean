import BeamcProofs.Ssa.VerifyDomEdgeCheck
import BeamcProofs.Ssa.VerifyDomPaths
import BeamcProofs.Opt.EscapeLoop

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.Ssa
open BeamcCore.Opt
open BeamcProofs.Opt.Escape (loop_success)

private def CheckedSuccessors (g : ssa.verify.SegGraph) (idom pre post : Slice Std.U32)
    (src begin end_ : Nat) : Prop :=
  ∀ k (hk : k < g.slist.val.length), begin ≤ k → k < end_ →
    EdgeFollowsTree idom.val pre.val post.val src g.slist.val[k].val

theorem check_dom_successors_sound (g : ssa.verify.SegGraph) (idom pre post : Slice Std.U32)
    (src : Std.Usize) (h : ssa.verify.check_dom_successors g idom pre post src = ok true) :
    ∀ dst, marked pre.val src.val → SegmentEdge g src.val dst →
      EdgeFollowsTree idom.val pre.val post.val src.val dst := by
  intro dst hm ⟨ha, hz, k, hk, hlo, hhi, hd⟩
  unfold ssa.verify.check_dom_successors at h
  rw [bind_eq_ok] at h; obtain ⟨first, hf, h⟩ := h
  obtain ⟨_, hf⟩ := sidx_slot hf
  split at h
  · rename_i he
    exact (hm (hf.symm.trans he)).elim
  · rw [bind_eq_ok] at h; obtain ⟨lo, hl, h⟩ := h
    obtain ⟨_, hl⟩ := vidx_ok _ _ _ hl
    simp only [lift, bind_ok] at h
    unfold ssa.verify.check_dom_successors_loop at h
    let start := (UScalar.cast .Usize lo).val
    let finish := g.sstart.val[src.val + 1].val
    have hfinish (j : Std.Usize) (it : Std.U32) (hj : src + 1#usize = ok j)
        (he : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) g.sstart j = ok it) :
        (UScalar.cast .Usize it).val = finish := by
      obtain ⟨_, he⟩ := vidx_ok _ _ _ he
      simp only [cast_usize, he, finish]
      congr 2
      exact add1_ok _ _ hj
    have hchecked : true = true → CheckedSuccessors g idom pre post src.val start finish := by
      refine loop_success _
        (fun (s : Bool × Std.Usize) => s.1 = true →
          CheckedSuccessors g idom pre post src.val start s.2.val)
        (fun flag => flag = true → CheckedSuccessors g idom pre post src.val start finish)
        ?_ ?_ _ _ (by intro _ x _ h1 h2; change x < start at h2; omega) h
      · rintro ⟨flag, cursor⟩ state hinv hstep
        simp only [ssa.verify.check_dom_successors_loop.body] at hstep
        rw [bind_eq_ok] at hstep; obtain ⟨j, hj, hstep⟩ := hstep
        rw [bind_eq_ok] at hstep; obtain ⟨it, he, hstep⟩ := hstep
        simp only [lift, bind_ok] at hstep
        split at hstep
        · rw [bind_eq_ok] at hstep; obtain ⟨next, hn, hstep⟩ := hstep
          obtain ⟨hc, hn⟩ := vidx_ok _ _ _ hn
          rw [bind_eq_ok] at hstep; obtain ⟨valid, hv, hstep⟩ := hstep
          rw [bind_eq_ok] at hstep; obtain ⟨after, hafter, hstep⟩ := hstep
          simp at hstep
          subst state
          intro hgood x hx hxlo hxhi
          simp at hgood
          have hsum := add1_ok _ _ hafter
          by_cases hlt : x < cursor.val
          · exact hinv hgood.1 x hx hxlo hlt
          · have hxeq : x = cursor.val := by change x < after.val at hxhi; omega
            subst x
            rw [hgood.2] at hv
            simpa only [cast_usize, hn] using check_dom_edge_sound _ _ _ _ _ hv
        · simp at hstep
      · rintro ⟨flag, cursor⟩ out hinv hdone
        simp only [ssa.verify.check_dom_successors_loop.body] at hdone
        rw [bind_eq_ok] at hdone; obtain ⟨j, hj, hdone⟩ := hdone
        rw [bind_eq_ok] at hdone; obtain ⟨it, he, hdone⟩ := hdone
        simp only [lift, bind_ok] at hdone
        split at hdone
        · simp [bind_eq_ok] at hdone
        · rename_i hge
          simp at hdone
          subst out
          intro hgood x hx hxlo hxhi
          have hge' : finish ≤ cursor.val := by
            rw [← hfinish j it hj he]
            simpa using hge
          exact hinv hgood x hx hxlo (Nat.lt_of_lt_of_le hxhi hge')
    have hstart : start = g.sstart.val[src.val].val := by simp only [start, cast_usize, hl]
    rw [← hd]
    exact hchecked rfl k hk (hstart.symm ▸ hlo) hhi

end BeamcProofs.Ssa
