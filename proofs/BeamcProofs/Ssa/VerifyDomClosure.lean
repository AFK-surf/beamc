import BeamcProofs.Ssa.VerifyDomParents
import BeamcProofs.Ssa.VerifyDomPaths

open Aeneas Aeneas.Std

namespace BeamcProofs.Ssa
open BeamcCore.Opt

def ParentEdges (g : ssa.verify.SegGraph) (s : EulerLayout) : Prop :=
  ∀ {src dst}, SegmentEdge g src dst → s.numbered src → s.numbered dst ∧
    (dst ≠ 0 → s.parent dst = src ∨ s.Encloses (s.parent dst) src)

/-- The pure bridge from a replayed Euler tree and the checked CFG edges to dominance. -/
theorem interval_closure_of_replay {g : ssa.verify.SegGraph} {d : ssa.verify.DomInfo}
    {s : EulerLayout} {limit : Nat} (r : EulerReplay s limit) (he : ParentEdges g s)
    (hn : ∀ n, s.numbered n ↔ SegmentNumbered d n)
    (hi : ∀ a b, InDomInterval d a b ↔ a = b ∨ s.Encloses a b) : DomIntervalsClosed g d := by
  refine ⟨(hn 0).1 s.entry_numbered, ?_, ?_, ?_⟩
  · intro src dst hedge hsrc
    exact (hn dst).1 (he hedge ((hn src).2 hsrc)).1
  · intro owner hin
    rcases (hi owner 0).1 hin with heq | hs
    · exact heq
    · have hlt := hs.2.2.1
      rw [s.entry_pre] at hlt
      omega
  · intro src dst owner hedge hsrc hne hin
    have hd : s.Encloses owner dst := ((hi _ _).1 hin).resolve_left hne
    obtain ⟨hroot, hparent⟩ := r.encloses_parent hd
    have hpred := (he hedge ((hn src).2 hsrc)).2 hroot
    apply (hi _ _).2
    rcases hparent with hp | hp
    · rwa [hp]
    · rcases hpred with heq | hs
      · exact Or.inr (heq ▸ hp)
      · exact Or.inr (s.encloses_trans hp hs)

end BeamcProofs.Ssa
