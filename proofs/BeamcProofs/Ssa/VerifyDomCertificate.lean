import BeamcProofs.Ssa.VerifyDomClosure
import BeamcProofs.Ssa.VerifyDomEdges
import BeamcProofs.Ssa.VerifyDomTreeCheck

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Ssa
open BeamcCore.Opt

private theorem marked_numbered (d : ssa.verify.DomInfo) (v : Nat) :
    marked d.pre.val v ↔ SegmentNumbered d v := by
  constructor
  · intro hm
    have hi := marked_in_range hm
    exact ⟨hi, by simpa only [marked, slot_of_lt hi] using hm⟩
  · rintro ⟨hi, hm⟩
    simpa only [marked, slot_of_lt hi] using hm

private theorem interval_iff (d : ssa.verify.DomInfo) (s : EulerLayout) (idom : List Std.U32)
    (hl : d.post.val.length = d.pre.val.length)
    (h : LayoutFromArrays s idom d.pre.val d.post.val) (a b : Nat) :
    InDomInterval d a b ↔ a = b ∨ s.Encloses a b := by
  obtain ⟨hn, hp, hq, _⟩ := h
  unfold InDomInterval EulerLayout.Encloses
  rw [hn, hp, hq]
  apply or_congr_right
  constructor
  · rintro ⟨hap, haq, hbp, hbq, ha, hb, hpre, hpost⟩
    simpa only [marked, timeOf, slot_of_lt hap, slot_of_lt haq, slot_of_lt hbp, slot_of_lt hbq]
      using (show d.pre.val[a] ≠ ssa.verify.NONE ∧ d.pre.val[b] ≠ ssa.verify.NONE ∧
        d.pre.val[a].val < d.pre.val[b].val ∧ d.post.val[b].val < d.post.val[a].val
        from ⟨ha, hb, hpre, hpost⟩)
  · rintro ⟨ha, hb, hpre, hpost⟩
    have hap := marked_in_range ha
    have hbp := marked_in_range hb
    have haq : a < d.post.val.length := hl.symm ▸ hap
    have hbq : b < d.post.val.length := hl.symm ▸ hbp
    refine ⟨hap, haq, hbp, hbq, ?_, ?_, ?_, ?_⟩
    · simpa only [marked, slot_of_lt hap] using ha
    · simpa only [marked, slot_of_lt hbp] using hb
    · simpa only [timeOf, slot_of_lt hap, slot_of_lt hbp] using hpre
    · simpa only [timeOf, slot_of_lt haq, slot_of_lt hbq] using hpost

/-- Successful execution of the extracted certificate checker entails closure of the
dominance intervals over actual segment edges, and an exact Euler tree. -/
theorem check_dom_certificate_sound (g : ssa.verify.SegGraph) (idom : Slice Std.U32)
    (d : ssa.verify.DomInfo)
    (h : ssa.verify.check_dom_certificate g idom d.pre.slice d.post.slice = ok true) :
    DomIntervalsClosed g d ∧ ∃ (s : EulerLayout) (limit : Nat),
      LayoutFromArrays s idom.val d.pre.val d.post.val ∧ Nonempty (EulerReplay s limit) := by
  obtain ⟨ht, he⟩ := check_dom_certificate_edges _ _ _ _ h
  obtain ⟨hpre, hpost, s, limit, ha, ⟨r⟩⟩ := check_dom_tree_sound _ _ _ ht
  refine ⟨?_, s, limit, ha, ⟨r⟩⟩
  apply interval_closure_of_replay r
  · intro src dst hedge hsrc
    have hsv : marked d.pre.val src := ha.1 ▸ hsrc
    have hix : src < idom.val.length := hpre ▸ marked_in_range hsv
    have ⟨hd, hh⟩ := he src dst hix hsv hedge
    refine ⟨ha.1.symm ▸ hd, fun hn => ?_⟩
    obtain ⟨hnumbered, hp, hq, hpar⟩ := ha
    rcases hh hn with hid | hinside
    · exact Or.inl (by simpa only [hpar] using hid)
    · right
      simp only [EulerLayout.Encloses, hnumbered, hp, hq, hpar]
      exact ⟨hinside.1, hsv, hinside.2⟩
  · intro v
    rw [ha.1]
    exact marked_numbered d v
  · exact interval_iff d s idom.val (hpost.trans hpre.symm) ha

end BeamcProofs.Ssa
