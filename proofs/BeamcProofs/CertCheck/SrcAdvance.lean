import BeamcProofs.CertCheck.SrcTrace
import BeamcProofs.SsaSym.SrcRowPair

/-!
# The src rows between two barrier pairs (EVENT-STEP's src side; LV)

At an event the src walk moves from the row boundary after the pairs recorded so far to the next
pairing. In between it runs rows that consume no pair; along the row loop of a block these are
exactly the rows between two states with the same `next_pair` (`rowsNext_of_pairs`), which is what
`src_rows_sound` runs over.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck

/-- One iteration of the row loop that leaves nothing over is a `Next` row, not the taken failure
row, and keeps `next_pair` or consumes one pair. -/
theorem blk_next {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize}
    {fr : Std.U32} {n : Std.Usize} {x y : BState} (h : ContStep (blkBody f px b fr n) x y)
    (hl : y.2.2.2.2 = none) :
    ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = x.2.2.2.1.val) ∧
      (y.2.1.next_pair = x.2.1.next_pair ∨ y.2.1.next_pair.val = x.2.1.next_pair.val + 1) := by
  obtain ⟨ar, ps, w, k, left⟩ := x
  obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, -, -, rfl⟩ := blk_cont h
  simp only at hl
  subst hl
  have hr := row_left_none hleft
  subst hr
  cases takes with
  | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
  | false =>
    have hp := (BeamcProofs.SsaSym.Ext.src_row_pair hrow).2.imp And.left And.left
    exact ⟨fun e => (by simpa using htk.mpr e), hp⟩

/-- An iteration followed by more of the row loop left nothing over. -/
theorem left_none_of_chain {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {y s' : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) y s')
    (hl : s'.2.2.2.2 = none) : y.2.2.2.2 = none := by
  rcases Relation.ReflTransGen.cases_head ch with e | ⟨d, h2, -⟩
  · subst e; exact hl
  · obtain ⟨ar, ps, w, k, left⟩ := y
    exact (blk_cont h2).2.1

/-- **The pair counter only grows along the row loop.** -/
theorem chain_pair_le {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {s s' : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s s')
    (hl : s'.2.2.2.2 = none) : s.2.1.next_pair.val ≤ s'.2.1.next_pair.val := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hstep rest ih =>
    rcases (blk_next hstep (left_none_of_chain rest hl)).2 with e | e
    · rw [← e]; exact ih
    · omega

/-- **The rows between two states of the row loop with the same pair counter** are a `RowsNext` run
(`rowsNext_of_chain`, its two side conditions read off the walk). -/
theorem rowsNext_of_pairs {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {s s' : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s s')
    (hl : s'.2.2.2.2 = none) (hp : s'.2.1.next_pair = s.2.1.next_pair) :
    BeamcProofs.SsaSym.Ext.RowsNext f px b s.2.2.2.1.val (s.1, s.2.1, s.2.2.1) s'.2.2.2.1.val
      (s'.1, s'.2.1, s'.2.2.1) := by
  revert hp
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => intro _; exact .refl _ _
  | head hstep rest ih =>
    rename_i a c
    intro hp
    have hc := left_none_of_chain rest hl
    have le := chain_pair_le rest hl
    obtain ⟨-, np⟩ := blk_next hstep hc
    have np' : c.2.1.next_pair = a.2.1.next_pair := by
      rcases np with e | e
      · exact e
      · have := congrArg (·.val) hp
        omega
    have ih' := ih (hp.trans np'.symm)
    obtain ⟨ar, ps, w, k, left⟩ := a
    obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, hst, hk1, rfl⟩ :=
      blk_cont hstep
    simp only at hc
    subst hc
    have hr := row_left_none hleft
    subst hr
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
      have hk1v : k1.val = k.val + 1 := by
        have := UScalar.add_equiv k 1#usize
        rw [hk1] at this; simp at this; simpa using this.2.1
      simp only at ih' np'
      rw [hk1v] at ih'
      exact .step (ps'' := { ps1 with step := st1 }) k rfl hrow ⟨rfl, rfl, rfl, rfl⟩ np' ih'

end BeamcProofs.CertCheck.CutWalk
