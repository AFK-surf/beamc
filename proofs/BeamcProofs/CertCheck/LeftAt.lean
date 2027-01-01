import BeamcProofs.CertCheck.SrcTail

/-!
# Which barrier is a tail BIF's, by the path alone (SRC-TAIL-LEFT, TAIL-BIF-LAST; LV)

After a barrier paired with a `TailCallBif` the source waits at that row until the target returns (`SrcLeft`); after
any other paired barrier it is past the call's row (`SrcPart`'s first side). The whole program needs to know which one
it is without looking at the source's state. `LeftAt … n` says it by the path: its source walk reaches a `TailCallBif`
terminator whose pair is the `n`-th.

* `left_ahead`: every sync point of the walk is before that pair, so the two sides of `SrcPart` exclude each other
  (`srcPart_left`, `srcPart_noLeft`): the accepted walk ends at the terminator (`tail_step_ends`), and the pair
  counter only grows.
* `LeftAll X c π i`, `LeftNone X c π i`: at index `i` every accepted path of the choices `π` is at such a barrier, or
  none is; `leftNone_start` at a piece's first index, where no barrier is passed.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.PendPin (Rets)
open BeamcProofs.SsaSym.Ext (LeftTerm src_term_left)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **The `n`-th barrier pair of path `pi`'s run is a `LeftTerm`'s**: the source walk is at that terminator with
`n - 1` pairs consumed. -/
def LeftAt (X : CutCtx World) (c : Nat) (pi ci : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (n : Nat) : Prop :=
  ∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
    ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (arZ : BeamcCore.Opt.ssa_sym.sym.Arena)
      (psZ : certcheck_mach.path_check.P), X.f.blocks.val[b]? = some sb ∧
      LeftTerm sb.term ∧
      SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b sb.instrs.val.length arZ psZ ∧ psZ.next_pair.val + 1 = n ∧
      ∀ hpc : pi.val < X.cert.cut.paths.val.length, X.cert.cut.paths.val[pi.val].f_blocks.val ≠ []

section Walk

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

/-- **From a `LeftTerm` the source walk does not go on**: it exits. -/
theorem tail_step_ends {x y : WSt} (hs : ContStep (walkBody f px pc) x y) (nb1 : ∀ e, y.2.2.2.1 ≠ .Bad e)
    {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h2 : RowAt f px pc x b sb bu fr z) (hk : z.2.2.2.1.val = sb.instrs.val.length)
    (hbif : LeftTerm sb.term) : y.2.2.2.2.2 = false ∧ ∃ ts, y.2.2.2.1 = .Exit ts := by
  have hbk := h2.blk
  rw [← h2.hbu] at hbk
  have hsb : f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, -, o, more, ar1, ps2, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
  simp only at hbk nb1 ⊢
  obtain ⟨bu1, ps3, ⟨hbi, arm1, sb1, fr1, nfail, arR, psR, wR, left, k1, hbu, harm, hsb1, hfr, -, chR,
    stop, tl⟩, after⟩ := src_block_spec hblk nb1
  have hbb : bu1 = bu := by
    apply UScalar.eq_of_val_eq
    rw [List.getElem?_eq_getElem hbi] at hbk
    simp only [Option.map_some, Option.some.injEq] at hbk
    rw [hbu]; exact hbk
  subst hbb
  obtain rfl : sb1 = sb := Option.some.inj (hsb1.symm.trans hsb)
  have hzR : RowAt f px pc (ar, ps, w, out, bi, going) bu1.val sb1 bu1 fr1 z :=
    rowAt_block h2.going hbk hsb harm hfr (.inr ⟨sb1, bu1, fr, h2.hbu.symm ▸ h2⟩)
  have chz := rtg_to_last hzR.rows chR (blk_stop stop)
  have ez : z = (arR, psR, wR, k1, left) := by
    rcases Relation.ReflTransGen.cases_head chz with e | ⟨d, h, -⟩
    · exact e
    · exfalso
      obtain ⟨a0, p0, w0, k0, l0⟩ := z
      have h1 : k0.val < (alloc.vec.Vec.len sb1.instrs).val := (blk_cont h).1
      have h2 : (alloc.vec.Vec.len sb1.instrs).val = sb1.instrs.val.length := rfl
      simp only at hk
      omega
  subst ez
  have hl : left = none := hzR.left
  rcases tl with ⟨h, -⟩ | ⟨-, -, ps4, st3, ⟨i2, -, ht⟩, -, -⟩
  · rw [hl] at h; cases h
  obtain ⟨ts, rfl⟩ := term_bif_exit ht nb1 hsb hbif
  rcases after with ⟨t, a, h, -⟩ | ⟨-, hm, -⟩
  · cases h
  · exact ⟨hm, ts, rfl⟩

/-- In one block, no row is past its terminator. -/
theorem row_pair_le_end {x : WSt} {b1 b2 : Nat} {sb1 sb2 : BeamcCore.Opt.ssa.SsaBlock} {bu1 bu2 : Std.Usize}
    {fr1 fr2 : Std.U32} {z1 z2 : BState} (r1 : RowAt f px pc x b1 sb1 bu1 fr1 z1)
    (r2 : RowAt f px pc x b2 sb2 bu2 fr2 z2) (hk : z2.2.2.2.1.val = sb2.instrs.val.length) :
    z1.2.1.next_pair.val ≤ z2.2.1.next_pair.val := by
  obtain rfl : b1 = b2 := Option.some.inj (r1.blk.symm.trans r2.blk)
  obtain rfl : sb1 = sb2 := Option.some.inj (r1.hsb.symm.trans r2.hsb)
  obtain rfl : bu1 = bu2 := UScalar.eq_of_val_eq (r1.hbu.trans r2.hbu.symm)
  obtain ⟨arm1, ha1, hf1⟩ := r1.harm
  obtain ⟨arm2, ha2, hf2⟩ := r2.harm
  obtain rfl : arm1 = arm2 := Option.some.inj (ha1.symm.trans ha2)
  obtain rfl : fr1 = fr2 := Result.ok_injective (hf1.symm.trans hf2)
  have det : Relator.RightUnique (ContStep (blkBody f px bu1 fr1 (alloc.vec.Vec.len sb1.instrs))) := by
    intro a u v h h'
    have e := (show blkBody f px bu1 fr1 _ a = _ from h).symm.trans h'
    simpa using e
  rcases Relation.ReflTransGen.total_of_right_unique det r1.rows r2.rows with h | h
  · refine rows_pair_le h fun e he => ?_
    rw [r2.left] at he
    cases he
  · rcases Relation.ReflTransGen.cases_head h with e | ⟨d, h, -⟩
    · rw [e]
    · exfalso
      obtain ⟨a0, p0, w0, k0, l0⟩ := z2
      have h1 : k0.val < (alloc.vec.Vec.len sb1.instrs).val := (blk_cont h).1
      have h2 : (alloc.vec.Vec.len sb1.instrs).val = sb1.instrs.val.length := rfl
      simp only at hk
      omega

/-- **No row of an accepted source walk is past a `LeftTerm`**, by the pair counter. -/
theorem walk_pair_le_tail {x0 x1 x2 xe : WSt} (c1 : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 x1)
    (c2 : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 x2)
    (chE : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 xe) {ye}
    (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) {b1 b2 : Nat}
    {sb1 sb2 : BeamcCore.Opt.ssa.SsaBlock} {bu1 bu2 : Std.Usize} {fr1 fr2 : Std.U32} {z1 z2 : BState}
    (r1 : RowAt f px pc x1 b1 sb1 bu1 fr1 z1) (r2 : RowAt f px pc x2 b2 sb2 bu2 fr2 z2)
    (hk : z2.2.2.2.1.val = sb2.instrs.val.length) (hbif : LeftTerm sb2.term) :
    z1.2.1.next_pair.val ≤ z2.2.1.next_pair.val := by
  have det : Relator.RightUnique (ContStep (walkBody f px pc)) := by
    intro a u v h h'
    have e := (show walkBody f px pc a = _ from h).symm.trans h'
    simpa using e
  have e2 := rtg_to_last c2 chE last
  rcases Relation.ReflTransGen.total_of_right_unique det c1 c2 with h | h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hs, rest⟩
    · exact row_pair_le_end r1 r2 hk
    -- a block before the terminator's
    have nb1 := step_nb hs (rest.trans e2) nb
    have nb2 : ∀ e, x2.2.2.2.1 ≠ .Bad e := by
      rcases Relation.ReflTransGen.cases_tail rest with rfl | ⟨u, -, hu⟩
      · exact nb1
      · exact step_nb hu e2 nb
    refine le_trans ?_ ((walk_pair_le rest nb2).trans (rows_pair_le r2.rows fun e he => by
      rw [r2.left] at he; cases he))
    have hbk := r1.blk
    rw [← r1.hbu] at hbk
    have hsb : f.blocks.val[bu1.val]? = some sb1 := by rw [r1.hbu]; exact r1.hsb
    obtain ⟨ar, ps, w, out, bi, going⟩ := x1
    obtain ⟨-, -, o, more, ar1, ps2, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    simp only at hbk nb1 ⊢
    obtain ⟨bu, ps3, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb', hfr, -, chR, stop, tl⟩,
      after⟩ := src_block_spec hblk nb1
    have hbb : bu = bu1 := by
      apply UScalar.eq_of_val_eq
      rw [List.getElem?_eq_getElem hbi] at hbk
      simp only [Option.map_some, Option.some.injEq] at hbk
      rw [hbu]; exact hbk
    subst hbb
    have hzR : RowAt f px pc (ar, ps, w, out, bi, going) bu.val sb bu fr z1 :=
      rowAt_block r1.going hbk hsb' harm hfr (.inr ⟨sb1, bu, fr1, r1.hbu.symm ▸ r1⟩)
    refine (rows_pair_le (rtg_to_last hzR.rows chR (blk_stop stop)) ?_).trans (tail_pair_le nb1 hsb' tl after)
    intro e he
    simp only at he
    rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
    · rw [he] at hl; exact nb1 e (Option.some.inj hl).symm
    · rw [he] at hl; cases hl
  · -- a block after the terminator's: there is none
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hs, rest⟩
    · exact row_pair_le_end r1 r2 hk
    exfalso
    have hy := (tail_step_ends hs (step_nb hs (rest.trans (rtg_to_last c1 chE last)) nb) r2 hk hbif).1
    rcases Relation.ReflTransGen.cases_head rest with rfl | ⟨u, hu, -⟩
    · have := r1.going
      rw [hy] at this
      cases this
    · obtain ⟨ar, ps, w, out, bi, going⟩ := y
      simp only at hy
      subst hy
      cases (walk_cont hu).1

end Walk

variable {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}

/-- **An accepted path's source walk, to its end**, from the run's start. -/
theorem walk_last_of (hA : Accepted X pi ci ar0 w0) {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ []) :
    ∃ xe ye, Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
        (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) xe ∧
      walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] xe = ok (done ye) ∧
      ∀ e, xe.2.2.2.1 ≠ .Bad e := by
  obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
  exact ⟨_, _, chE, last, nb⟩

/-- **A row boundary of an accepted path is a row of its walk.** -/
theorem row_of_sync {b0 b k : Nat} {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} (sy : SrcRows X pi b0 arS0 psS0 wS0 b k arS psS) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hpx : pi.val < X.cert.paths.val.length) (hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ []) {xe : WSt} {ye}
    (chE : Relation.ReflTransGen
      (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
      (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) xe)
    (last : walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] xe = ok (done ye))
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) :
    ∃ x sb bu fr z, Relation.ReflTransGen
        (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
        (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x ∧
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x b sb bu fr z ∧ z.1 = arS ∧ z.2.1 = psS ∧
      z.2.2.2.1.val = k := by
  obtain ⟨_, _, ⟨he, -⟩ | ⟨arB, psB, wB, out, bi, h1, hbk, h⟩⟩ := sy
  · exact absurd he hne
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, hbu, hsb, harm, hfr, rows, rfl⟩
  · rcases Relation.ReflTransGen.cases_head (rtg_to_last h1 chE last) with rfl | ⟨y, hs, rest⟩
    · exact (last_not_going last rfl hbk).elim
    have nb1 := step_nb hs rest nb
    obtain ⟨-, -, o, more, ar1, ps2, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    obtain ⟨bu, ps3, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, -, -, -, -⟩, -⟩ :=
      src_block_spec hblk nb1
    have hbb : bu.val = b := by
      rw [List.getElem?_eq_getElem hbi] at hbk
      simp only [Option.map_some, Option.some.injEq] at hbk
      rw [hbu]; exact hbk
    subst hbb
    exact ⟨_, sb, bu, fr, _, h1, rowAt_block rfl hbk hsb harm hfr (.inl rfl), rfl, rfl, rfl⟩
  · exact ⟨_, sb, bu, fr, _, h1, ⟨rfl, hbk, hbu, hsb, ⟨arm, harm, hfr⟩, rows, rfl⟩, rfl, rfl, rfl⟩

/-- **Every sync point of an accepted path is before its tail BIF's pair.** -/
theorem left_ahead {c n : Nat} (hA : Accepted X pi ci ar0 w0) {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) {b0 b k : Nat}
    (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS) (L : LeftAt X c pi ci ar0 w0 n) : psS.next_pair.val < n := by
  obtain ⟨_, _, _, hs', b2, sb2, arZ, psZ, hb2, hbif, sy2, hn, hne⟩ := L
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  rcases sy with sy | ⟨hpc, hpx, w, t, a, bi, going, ch, last, -, hr, -⟩
  swap
  · -- a walk that is over by a raise ended along an edge; one with a tail BIF ends at its exit
    exfalso
    have nb : ∀ e, certcheck_mach.path_check.SrcOut.Edge t a ≠ .Bad e := fun _ h => by cases h
    obtain ⟨x2, sb, _, _, z2, c2, r2, -, -, hk⟩ := row_of_sync sy2 hpc hpx hr.ne ch last nb
    obtain rfl : sb2 = sb := Option.some.inj (hb2.symm.trans r2.hsb)
    rcases Relation.ReflTransGen.cases_head (rtg_to_last c2 ch last) with e | ⟨y, hs1, rest⟩
    · subst e
      exact last_not_going last r2.going r2.blk
    obtain ⟨hy, ts, ho⟩ := tail_step_ends hs1 (step_nb hs1 rest nb) r2 hk hbif
    rcases Relation.ReflTransGen.cases_head rest with e | ⟨u, hu, -⟩
    · subst e
      cases ho
    · obtain ⟨ar, ps, w, out, bi, going⟩ := y
      simp only at hy
      subst hy
      cases (walk_cont hu).1
  obtain ⟨hpc, hpx, -⟩ := id sy
  obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx (hne hpc)
  obtain ⟨x1, _, _, _, z1, c1, r1, -, rfl, -⟩ := row_of_sync sy hpc hpx (hne hpc) chE last nb
  obtain ⟨x2, sb, _, _, z2, c2, r2, -, rfl, hk⟩ := row_of_sync sy2 hpc hpx (hne hpc) chE last nb
  obtain rfl : sb2 = sb := Option.some.inj (hb2.symm.trans r2.hsb)
  have := walk_pair_le_tail c1 c2 chE last nb r1 r2 hk hbif
  omega

/-- **At a sync point the pairs consumed are rows'.** -/
theorem sync_paired (hA : Accepted X pi ci ar0 w0) {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) {b0 b k : Nat}
    (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS) :
    ∃ hpx : pi.val < X.cert.paths.val.length, Paired X.cert.paths.val[pi.val] psS := by
  obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
  rcases sy with sy | ⟨hpc, hpx, w, t, a, bi, going, ch, -⟩
  swap
  · -- the walk is over by a raise: its last block was left along an edge
    refine ⟨hpx, ?_⟩
    have pS : Paired X.cert.paths.val[pi.val] psS0 := ⟨by omega, fun j hj => by omega⟩
    have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
      rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
    have nb : ∀ e, certcheck_mach.path_check.SrcOut.Edge t a ≠ .Bad e := fun _ h => by cases h
    rcases Relation.ReflTransGen.cases_tail ch with e | ⟨u, h1, hs1⟩
    · exact absurd (congrArg (·.2.2.2.1) e) (by simp)
    have gu : u.2.2.2.2.2 = true := by
      obtain ⟨_, _, _, _, _, _⟩ := u
      exact (walk_cont hs1).1
    obtain ⟨-, p⟩ := walk_count (xe := (arS, psS, w, .Edge t a, bi, going)) h1 nb c0 pS (.single hs1) gu
    exact edge_paired hs1 nb rfl p
  obtain ⟨hpc, hpx, h⟩ := id sy
  have pS : Paired X.cert.paths.val[pi.val] psS0 := ⟨by omega, fun j hj => by omega⟩
  refine ⟨hpx, ?_⟩
  by_cases hne : X.cert.cut.paths.val[pi.val].f_blocks.val = []
  · rcases h with ⟨-, -, -, -, e⟩ | ⟨_, _, _, _, _, -, hbk, -⟩
    · rw [e]; exact pS
    · rw [hne] at hbk; simp at hbk
  obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
  obtain ⟨x1, _, _, _, z, c1, r1, -, rfl, -⟩ := row_of_sync sy hpc hpx hne chE last nb
  have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
    rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
  obtain ⟨-, p⟩ := walk_count c1 nb c0 pS (rtg_to_last c1 chE last) r1.going
  exact (rows_count r1.rows rfl (by intro e; rw [r1.left]; simp)).2.2.2 p

/-- The waiting source is at a tail BIF's pair, the last one passed. -/
theorem SrcLeft.leftAt {c : Nat} {σs : State World} {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psT : certcheck_mach.path_check.P} {wS0 : Std.U64} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {pw : Rets} {ep : Nat} {rv : Std.U32 → FullVal → Prop} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (h : SrcLeft X c σs pi ci ar0 w0 arS0 psS0 wS0 psT vn pw ep rv) : LeftAt X c pi ci ar0 w0 psT.bars.val.length := by
  obtain ⟨hpx, bu, sb, arZ, arS, psZ, psS, arm, w, w', rs, r, Es, hsb, ⟨sy, hbif, hne⟩, hst, -,
    hn, -⟩ := h
  obtain ⟨_, _, _, _, _, _, hpb, -⟩ := src_term_left hst hsb hbif
  have := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
  exact ⟨_, _, _, hs, bu.val, sb, arZ, psZ, hsb, hbif, sy, by omega, hne⟩

/-- **After a tail BIF's pair the source waits at its row.** -/
theorem srcPart_left {c : Nat} {σs : State World} {psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : Std.U32 → FullVal → Prop}
    (hA : Accepted X pi ci ar0 w0) (L : LeftAt X c pi ci ar0 w0 psT.bars.val.length)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) :
    SrcLeft X c σs pi ci ar0 w0 arS0 psS0 wS0 psT vn pw ep rv := by
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, _, -, sy, hnp, -⟩ | h
  · have := left_ahead hA hs sy L
    omega
  · exact h

/-- **After any other pair the source is in the function**, at the walk's sync point. -/
theorem srcPart_noLeft {c : Nat} {σs : State World} {psT : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : Std.U32 → FullVal → Prop}
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) : ¬ SrcLeft X c σs pi ci ar0 w0 arS0 psS0 wS0 psT vn pw ep rv :=
  fun h => nl (h.leftAt hs)

/-- **After a `B_TAIL_APPLY` barrier the source waits at a `LeftTerm`**: no row pairs it (`Paired`). -/
theorem tailBar_left_any (R : BeamcProofs.SsaSym.W.Reads) {c : Nat} {σs : State World} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : Std.U32 → FullVal → Prop}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {bar : certcheck_mach.path_check.Bar} (hbar : psT.bars.val[psT.bars.val.length - 1]? = some bar)
    (hop : bar.op = certcheck_mach.path_check.B_TAIL_APPLY ∨ bar.op = certcheck_mach.path_check.B_TAIL_FUN)
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) :
    LeftAt X c pi ci ar0 w0 psT.bars.val.length := by
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, _, -, sy, hnp, -⟩ | h
  swap
  · exact h.leftAt hs
  exfalso
  obtain ⟨-, p0, q0⟩ := srcStart_zero hs
  obtain ⟨hpx, p⟩ := sync_paired hA hs sy
  have hl := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨_, b1, -, hb, -, hne, hneF⟩ := p.2 (psT.bars.val.length - 1) (by omega)
  obtain ⟨-, -, logZ, -, -⟩ := src_sync_facts_of hA hs sy (by omega) (fun hpc he => by
    rcases id sy with ⟨_, _, ⟨-, -, -, -, e⟩ | ⟨_, _, _, _, _, -, hbk, -⟩⟩ | ⟨_, _, _, _, _, _, _, -, -, -, hr, -⟩
    · have : psS.next_pair.val = 0 := by rw [e]; exact p0
      omega
    · rw [he] at hbk; simp at hbk
    · exact absurd he hr.ne)
  rw [show psS.bars = psS0.bars from congrArg (·.1) logZ, bars_before R ht hy hs _ hl, hbar] at hb
  cases hb
  exact hop.elim hne hneF

/-- **After a dynamic tail apply's barrier the source waits at a `LeftTerm`**: no row pairs one with `imm = []` (`Paired`). -/
theorem tailBar_left (R : BeamcProofs.SsaSym.W.Reads) {c : Nat} {σs : State World} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : Std.U32 → FullVal → Prop}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {bar : certcheck_mach.path_check.Bar} (hbar : psT.bars.val[psT.bars.val.length - 1]? = some bar)
    (hop : bar.op = certcheck_mach.path_check.B_TAIL_APPLY ∨ bar.op = certcheck_mach.path_check.B_TAIL_FUN) (_himm : bar.imm.val = [])
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) :
    LeftAt X c pi ci ar0 w0 psT.bars.val.length :=
  tailBar_left_any R hA ht hy hbar hop src

/-- **The source is at a dynamic tail apply's row** (`TailCallApply`). -/
def AtApply (X : CutCtx World) (σ : State World) : Prop :=
  ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock), X.f.blocks.val[b]? = some sb ∧
    σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + sb.instrs.val.length ∧
    ((∃ m fn a, sb.term = .TailCallApply m fn a) ∨ ∃ fn a, sb.term = .TailCallFun fn a)

/-- **After a dynamic tail apply's or tail fun call's barrier the source waits at a `TailCallApply` or `TailCallFun`**:
a `TailCallBif` pairs either `B_CALL_BIF` or a static `B_TAIL_APPLY` with `imm = [m, f]`. -/
theorem tailBar_apply (R : BeamcProofs.SsaSym.W.Reads) {c : Nat} {σs : State World} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep : Nat} {rv : Std.U32 → FullVal → Prop}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {bar : certcheck_mach.path_check.Bar} (hbar : psT.bars.val[psT.bars.val.length - 1]? = some bar)
    (hop : bar.op = certcheck_mach.path_check.B_TAIL_APPLY ∨ bar.op = certcheck_mach.path_check.B_TAIL_FUN)
    (himm : bar.imm.val = [])
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv) :
    AtApply X σs := by
  have L := tailBar_left R hA ht hy hbar hop himm src
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  obtain ⟨hpx, bu, sb, arZ, arS, psZ, psS, arm, w, w', rs, r, Es, hsb, ⟨sy, hbif, hne⟩, hst, -, hn, -, pos, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, hpc, -⟩ := srcPart_left hA L hs src
  refine ⟨bu.val, sb, hsb, hpc, ?_⟩
  rcases hbif with ⟨m, fn, a, e⟩ | ⟨m, fn, a, e⟩ | ⟨fn, a, e⟩
  · exfalso
    obtain ⟨_, op1, imm1, _, _, hpb, -, -, hkind⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb e
    obtain ⟨b1, hb, -, hop1, himm1⟩ := pair_barrier_imm hpb
    have nxt := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
    obtain ⟨_, p⟩ := sync_paired hA hs (.inl sy)
    obtain ⟨-, p0, q0⟩ := srcStart_zero hs
    have hl := (List.getElem?_eq_some_iff.mp hbar).1
    obtain ⟨-, -, logZ, -, -⟩ := src_sync_facts_of hA hs (.inl sy) (by omega) (fun hpc he => absurd he (hne hpc))
    rw [show psZ.bars = psS0.bars from congrArg (·.1) logZ, p.1,
      show psZ.next_pair.val = psT.bars.val.length - 1 by omega, bars_before R ht hy hs _ hl, hbar] at hb
    cases hb
    rcases hkind with ⟨ho1, -⟩ | ⟨-, hi1, -⟩
    · rcases hop with hop | hop <;> rw [hop, ho1] at hop1
      · exact key_ne_tail.2.1 hop1.symm
      · exact key_ne_tailFun.2.1 hop1.symm
    · rw [himm, hi1] at himm1
      cases himm1
  · exact .inl ⟨m, fn, a, e⟩
  · exact .inr ⟨fn, a, e⟩

/-! ## At an index of a piece -/

/-- **At index `i` every accepted path of the choices is past a tail BIF's barrier**, the last one it passed. -/
def LeftAll (X : CutCtx World) (c : Nat) (π : Nat → Nat) (i : Nat) : Prop :=
  ∀ pi ci ar0 w0 tr, ci.val = c → Accepted X pi ci ar0 w0 → PathTrace X pi ci tr → i < tr.length →
    (∀ j < i, BeamcProofs.CertCheck.CutShape.choiceAt tr j = π j) →
    ∀ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true →
      LeftAt X c pi ci ar0 w0 psT.bars.val.length

/-- **At index `i` no accepted path of the choices is past a tail BIF's barrier.** -/
def LeftNone (X : CutCtx World) (c : Nat) (π : Nat → Nat) (i : Nat) : Prop :=
  ∀ pi ci ar0 w0 tr, ci.val = c → Accepted X pi ci ar0 w0 → PathTrace X pi ci tr → i < tr.length →
    (∀ j < i, BeamcProofs.CertCheck.CutShape.choiceAt tr j = π j) →
    ∀ y psT lits, TgtAt X pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true →
      ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length

/-- They read only the choices before `i`. -/
theorem leftAll_congr {X : CutCtx World} {c : Nat} {π π' : Nat → Nat} {i : Nat} (h : LeftAll X c π i)
    (e : ∀ j < i, π' j = π j) : LeftAll X c π' i :=
  fun pi ci ar0 w0 tr hc hA ct hi hp => h pi ci ar0 w0 tr hc hA ct hi fun j hj => (hp j hj).trans (e j hj)

theorem leftNone_congr {X : CutCtx World} {c : Nat} {π π' : Nat → Nat} {i : Nat} (h : LeftNone X c π i)
    (e : ∀ j < i, π' j = π j) : LeftNone X c π' i :=
  fun pi ci ar0 w0 tr hc hA ct hi hp => h pi ci ar0 w0 tr hc hA ct hi fun j hj => (hp j hj).trans (e j hj)

/-- **No barrier is passed at a piece's first index.** -/
theorem leftNone_start (X : CutCtx World) (c : Nat) (π : Nat → Nat) : LeftNone X c π 0 := by
  intro pi ci ar0 w0 tr _ _ _ _ _ y psT lits ht hr L
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, -, -, -, -, -, -, -, hasp, -, hw⟩ := ht
  obtain ⟨-, rfl, -⟩ := WalkRun.zero hw rfl
  obtain ⟨_, _, _, -, _, _, _, _, -, -, -, hn, -⟩ := L
  obtain ⟨_, _, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
  rw [hps0] at hn
  simp [startP] at hn

end BeamcProofs.CertCheck.CutWalk
