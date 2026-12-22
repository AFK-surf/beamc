import BeamcProofs.CertCheck.SrcToNext
import BeamcProofs.SsaSym.SrcRowBarrier

/-!
# The src walk's step numbers and its pairs (EVENT-STEP; LV)

* `PairsMatch`: the walk's two pairing cursors agree, and every pair it consumed names its barrier's
  step (`pair_barrier_match`). Along the walk: `walk_match`.
* `SrcRow f pc ss b k`: the path's src walk visits row `k` of block `b` at step `ss`. A block left at its
  failure row counts a step per row up to that one, any other block a step per row and one for its
  terminator (`blkLen`, CUT-PAIR-ROW). `srcRow_of_rowAt`: the walk's step counter at a row is this number.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.Ext (src_row_pair src_row_taken_ne_next src_row_not_left src_taken_keep
  src_term_pair src_term_bif src_row_barrier LogS iteB_f iteB_t iteP_f iteP_t)

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : certfmt.PathExt} {pc : opt_verify.cut.PathCert}

local macro "bindv " h:ident " as " x:rcasesPat " with " hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx:ident, $h:ident⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h:ident)

/-- **What a consumed pair is**: the certificate's next one, of the next barrier's step and the walk's. -/
theorem pair_barrier_match {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps1 : certcheck_mach.path_check.P} {key} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key w = ok (some r, ar1, ps1, w1)) :
    ∃ ts bar, px.pairs.val[ps.next_pair.val]? = some (ts, ps.step) ∧
      ps.bars.val[ps.next_bar.val]? = some bar ∧ ts = bar.step := by
  unfold certcheck_mach.path_check.pair_barrier at h
  by_cases c1 : ps.next_pair >= alloc.vec.Vec.len px.pairs
  · exact absurd (iteP_t c1 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteP_f c1 h
  by_cases c2 : ps.next_bar >= alloc.vec.Vec.len ps.bars
  · exact absurd (iteP_t c2 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteP_f c2 h
  bindv h as ⟨ts, ss⟩ with h1
  bindv h as bar with h2
  cases c3 : (ts != bar.step)
  case true => exact absurd (iteB_t c3 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  replace h := iteB_f c3 h
  cases c4 : (ss != ps.step)
  case true => exact absurd (iteB_t c4 h) (fun e => by have e' := Result.ok_injective e; simp at e')
  obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h1
  obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h2
  have e3 : ts = bar.step := by simpa using c3
  have e4 : ss = ps.step := by simpa using c4
  exact ⟨ts, bar, by rw [List.getElem?_eq_getElem l1, ← e1, e4], by rw [List.getElem?_eq_getElem l2, ← e2],
    e3⟩

/-! ## The pairs -/

/-- The cursors agree, and every consumed pair is of its barrier's step. -/
def PairsMatch (px : certfmt.PathExt) (p : certcheck_mach.path_check.P) : Prop :=
  p.next_bar.val = p.next_pair.val ∧ ∀ j < p.next_pair.val, ∃ x bar,
    px.pairs.val[j]? = some x ∧ p.bars.val[j]? = some bar ∧ x.1 = bar.step

theorem PairsMatch.keep {p q : certcheck_mach.path_check.P} (h : PairsMatch px p)
    (h1 : q.next_pair = p.next_pair) (h2 : q.next_bar = p.next_bar) (h3 : q.bars = p.bars) :
    PairsMatch px q := by
  unfold PairsMatch
  rw [h1, h2, h3]; exact h

theorem PairsMatch.pair {p q : certcheck_mach.path_check.P} (h : PairsMatch px p)
    (h1 : q.next_pair.val = p.next_pair.val + 1) (h2 : q.next_bar.val = p.next_bar.val + 1)
    (h3 : q.bars = p.bars) {ts : Std.U32} {bar} (hp : px.pairs.val[p.next_pair.val]? = some (ts, p.step))
    (hb : p.bars.val[p.next_bar.val]? = some bar) (e : ts = bar.step) : PairsMatch px q := by
  refine ⟨by rw [h1, h2, h.1], fun j hj => ?_⟩
  rw [h3]
  rw [h1] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact h.2 j hj
  · exact ⟨_, bar, hp, by rw [← h.1]; exact hb, e⟩

/-- Along a block's rows. -/
theorem rows_match {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y)
    (nb : ∀ e, y.2.2.2.2 ≠ some (.Bad e)) (h : PairsMatch px x.2.1) : PairsMatch px y.2.1 := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | @head x c hs rest ih =>
    apply ih
    obtain ⟨ar, ps, w, k, left⟩ := x
    obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, rfl⟩ := blk_cont hs
    cases r with
    | Next =>
      cases takes with
      | true => exact absurd hrow src_row_taken_ne_next
      | false =>
        obtain ⟨hl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := src_row_pair hrow
        · exact PairsMatch.keep (q := { ps1 with step := st1 }) h h1 h2 (congrArg (·.1) hl)
        · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, _, _, -, -, -, key, _, _, _, -, hpb, -⟩ :=
            src_row_barrier hrow (fun e => by rw [e] at h1; omega)
          obtain ⟨ts, bar, m1, m2, m3⟩ := pair_barrier_match hpb
          exact PairsMatch.pair (q := { ps1 with step := st1 }) h h1 h2 (congrArg (·.1) hl) m1 m2 m3
    | Left t a =>
      cases takes with
      | false => exact absurd hrow src_row_not_left
      | true =>
        have hk := src_taken_keep hrow
        simp only [Prod.mk.injEq] at hk
        exact PairsMatch.keep (q := { ps1 with step := st1 }) h hk.1 hk.2.1 hk.2.2.1
    | Bad e =>
      simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
      subst hleft
      rcases Relation.ReflTransGen.cases_head rest with e2 | ⟨d, h2, -⟩
      · subst e2; exact absurd rfl (nb _)
      · exact absurd (blk_cont h2).2.1 (by simp)

/-- **Every pair the walk consumed is of its barrier's step.** -/
theorem walk_match {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) (h : PairsMatch px x.2.1) : PairsMatch px xe.2.1 := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | @head x x1 hs rest ih =>
    apply ih
    have nb1 := step_nb hs rest nb
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
    obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, -, -, hsb, -, -, chR, -, tl⟩,
      after⟩ := src_block_spec hblk nb1
    have hR : PairsMatch px psR := by
      refine rows_match chR ?_ h
      intro e he
      simp only at he
      rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
      · rw [he] at hl; exact nb1 e (Option.some.inj hl).symm
      · rw [he] at hl; cases hl
    have h2 : PairsMatch px ps2 := by
      rcases tl with ⟨-, -, rfl, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, rfl⟩
      · exact hR
      · rcases src_term_pair ht hsb nb1 with hk | ⟨h1, h2, h3, ⟨ts, ho⟩, m, fn, args, hbif⟩
        · simp only [Prod.mk.injEq] at hk
          exact PairsMatch.keep (q := { ps3 with step := st3 }) hR hk.1 hk.2.1 hk.2.2.1
        · simp only at ho
          subst ho
          obtain ⟨_, _, _, _, hpb, -, -⟩ := src_term_bif ht hsb hbif
          obtain ⟨ts', bar, m1, m2, m3⟩ := pair_barrier_match hpb
          exact PairsMatch.pair (q := { ps3 with step := st3 }) hR h1 h2 (congrArg (·.1) h3) m1 m2 m3
    rcases after with ⟨t, a, -, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
    · exact h2.keep (bind_params_pair hbp) (bind_params_bar hbp) (congrArg (·.1) (bind_params_log hbp))
    · exact h2
    · exact h2

/-! ## The step numbers -/

/-- The steps the src walk counts in a block whose taken arm's failure row is `fr`. -/
def blkLen (sb : BeamcCore.Opt.ssa.SsaBlock) (fr : Std.U32) : Nat :=
  if fr ≠ ssa_sym.sym.NONE ∧ fr.val < sb.instrs.val.length then fr.val + 1 else sb.instrs.val.length + 1

/-- Block `bi` of the path's src blocks starts at step `s`. -/
inductive StepAt (f : BeamcCore.Opt.ssa.SsaFunction) (pc : opt_verify.cut.PathCert) : Nat → Nat → Prop
  | zero : StepAt f pc 0 0
  | succ {bi s b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {arm fr : Std.U32} : StepAt f pc bi s →
      (pc.f_blocks.val[bi]?.map (·.val)) = some b → f.blocks.val[b]? = some sb →
      pc.f_arms.val[bi]? = some arm → opt_verify.cut.failure_row sb arm = ok fr →
      StepAt f pc (bi + 1) (s + blkLen sb fr)

/-- **Step `ss` of the path's src walk is row `k` of block `b`.** -/
def SrcRow (f : BeamcCore.Opt.ssa.SsaFunction) (pc : opt_verify.cut.PathCert) (ss b k : Nat) : Prop :=
  ∃ bi s sb arm fr, StepAt f pc bi s ∧ (pc.f_blocks.val[bi]?.map (·.val)) = some b ∧
    f.blocks.val[b]? = some sb ∧ pc.f_arms.val[bi]? = some arm ∧
    opt_verify.cut.failure_row sb arm = ok fr ∧ ss = s + k ∧ k < sb.instrs.val.length ∧
    (fr ≠ ssa_sym.sym.NONE → k ≤ fr.val)

/-- One row: the counter and the row index advance together. -/
theorem blk_count {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (hs : ContStep (blkBody f px b fr n) x y) (nb : ∀ e, y.2.2.2.2 ≠ some (.Bad e)) :
    y.2.1.step.val = x.2.1.step.val + 1 ∧ y.2.2.2.1.val = x.2.2.2.1.val + 1 ∧
      (y.2.2.2.2 ≠ none ↔ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = x.2.2.2.1.val)) := by
  obtain ⟨ar, ps, w, k, left⟩ := x
  obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, hst, hk1, rfl⟩ := blk_cont hs
  have e1 := UScalar.add_equiv ps1.step 1#u32
  rw [hst] at e1; simp at e1
  have e2 := UScalar.add_equiv k 1#usize
  rw [hk1] at e2; simp at e2
  have key : ps1.step = ps.step ∧ (left1 ≠ none ↔ takes = true) := by
    cases r with
    | Next =>
      have hl : left1 = none := by
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft; exact hleft.symm
      cases takes with
      | true => exact absurd hrow src_row_taken_ne_next
      | false => exact ⟨LogS.step (src_row_pair hrow).1, by simp [hl]⟩
    | Left t a =>
      have hl : left1 ≠ none := by
        simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
        rw [← hleft]; simp
      cases takes with
      | false => exact absurd hrow src_row_not_left
      | true =>
        have hk := src_taken_keep hrow
        exact ⟨LogS.step (Prod.mk.inj (Prod.mk.inj hk).2).2, by simp [hl]⟩
    | Bad e =>
      simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
      exact absurd hleft.symm (nb e)
  refine ⟨?_, by simpa using e2.2.1, key.2.trans htk⟩
  show st1.val = ps.step.val + 1
  rw [← key.1]; simpa using e1.2.1

/-- Rows that did not leave the block: the counter is the start's and the rows', and the failure row is
still ahead. -/
theorem rows_count {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {x y : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) x y) (hl : y.2.2.2.2 = none) :
    y.2.1.step.val + x.2.2.2.1.val = x.2.1.step.val + y.2.2.2.1.val ∧
      (fr ≠ ssa_sym.sym.NONE → x.2.2.2.1.val ≤ fr.val → y.2.2.2.1.val ≤ fr.val) := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨rfl, fun _ h => h⟩
  | @head x c hs rest ih =>
    have hc := left_none_of_chain rest hl
    obtain ⟨h1, h2, h3⟩ := blk_count hs (fun e => by rw [hc]; simp)
    refine ⟨by omega, fun hf le => ih.2 hf ?_⟩
    have : ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = x.2.2.2.1.val) := fun e => (h3.mpr e) hc
    have : fr.val ≠ x.2.2.2.1.val := fun e => this ⟨hf, e⟩
    omega

/-- **A block that goes on counts `blkLen` steps.** -/
theorem block_count {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps ps' : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w w' : Std.U64} {o : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, true), ar', ps', w')) :
    ∃ b sb arm fr, (pc.f_blocks.val[bi.val]?.map (·.val)) = some b ∧ f.blocks.val[b]? = some sb ∧
      pc.f_arms.val[bi.val]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr ∧
      ps'.step.val = ps.step.val + blkLen sb fr := by
  obtain ⟨t0, a0, ho⟩ := src_block_more h
  have nb : ∀ e, o ≠ .Bad e := fun e => by rw [ho]; simp
  obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hb, harm, hsb, hfr, -, chR, stop, tl⟩,
    after⟩ := src_block_spec h nb
  refine ⟨bu.val, sb, arm, fr, by rw [List.getElem?_eq_getElem hbi, hb]; rfl, hsb, harm, hfr, ?_⟩
  have h2 : ps'.step = ps2.step := by
    rcases after with ⟨t, a, -, ⟨-, -, -, hbp⟩ | ⟨hm, -, -⟩⟩ | ⟨-, hm, -⟩
    · obtain ⟨q', -, hq⟩ := BeamcProofs.RouteB.Cut.Word.bind_params_step (p := ps2) (n := ps2.step) hbp
      rw [hq]
    · cases hm
    · cases hm
  rw [h2]
  have hlen : (alloc.vec.Vec.len sb.instrs).val = sb.instrs.val.length := by simp
  rcases tl with ⟨hl, -, rfl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, ht⟩, hst, rfl⟩
  · -- left at the failure row: the last row step
    rcases Relation.ReflTransGen.cases_tail chR with e | ⟨z, hz, hs⟩
    · simp only [Prod.mk.injEq] at e
      rw [hl] at e; cases e.2.2.2.2
    · have hz0 : z.2.2.2.2 = none := by
        obtain ⟨ar, ps, w, k, l⟩ := z; exact (blk_cont hs).2.1
      have hzn : z.2.2.2.1.val < sb.instrs.val.length := by
        obtain ⟨ar, ps, w, k, l⟩ := z
        have := (blk_cont hs).1
        rw [← hlen]; exact this
      obtain ⟨c1, -⟩ := rows_count hz hz0
      obtain ⟨c2, -, c3⟩ := blk_count hs (fun e he => by
        simp only at he; rw [hl] at he; exact nb e (Option.some.inj he))
      have c4 := c3.mp (by simp only; rw [hl]; simp)
      unfold blkLen
      rw [if_pos ⟨c4.1, by omega⟩]
      simp only at c1 c2
      have : (0#usize : Std.Usize).val = 0 := rfl
      omega
  · -- through the terminator
    subst hl
    have hk1 : alloc.vec.Vec.len sb.instrs ≤ k1 := stop.resolve_right (by simp)
    have hk1' : sb.instrs.val.length ≤ k1.val := by rw [← hlen]; exact hk1
    have hk2 : k1.val ≤ sb.instrs.val.length := by
      have := rows_k_le chR (by simp)
      simpa using this
    obtain ⟨c1, c2⟩ := rows_count chR rfl
    simp only at c1 c2
    have c3 : ps3.step = psR.step := by
      rcases src_term_pair ht hsb nb with hk | ⟨-, -, hk, -⟩
      · exact LogS.step (Prod.mk.inj (Prod.mk.inj hk).2).2
      · exact LogS.step hk
    have e1 := UScalar.add_equiv ps3.step 1#u32
    rw [hst] at e1; simp at e1
    have e2 : st3.val = ps3.step.val + 1 := by simpa using e1.2.1
    have hn : ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val < sb.instrs.val.length) := by
      rintro ⟨h1, h2⟩
      have := c2 h1 (Nat.zero_le _)
      omega
    unfold blkLen
    rw [if_neg hn]
    simp only
    have : (0#usize : Std.Usize).val = 0 := rfl
    rw [c3] at e2
    omega

/-- **The step counter at a block's start.** -/
theorem walk_count {x y : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x y)
    (h : StepAt f pc x.2.2.2.2.1.val x.2.1.step.val) (hy : y.2.2.2.2.2 = true) :
    StepAt f pc y.2.2.2.2.1.val y.2.1.step.val := by
  induction ch with
  | refl => exact h
  | @tail y z _ hs ih =>
    obtain ⟨ar, ps, w, out, bi, going⟩ := y
    obtain ⟨hg, -, o, more, ar1, ps1, w1, bi1, hblk, hbi, rfl⟩ := walk_cont hs
    simp only at hy
    subst hy
    obtain ⟨b, sb, arm, fr, h1, h2, h3, h4, h5⟩ := block_count hblk
    have e := UScalar.add_equiv bi 1#usize
    rw [hbi] at e; simp at e
    have e' : bi1.val = bi.val + 1 := by simpa using e.2.1
    simp only
    rw [e', h5]
    exact .succ (ih hg) h1 h2 h3 h4

/-- **The step counter at a row the walk has reached and has not left the block at.** -/
theorem srcRow_of_rowAt {x : WSt} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize}
    {fr : Std.U32} {z : BState} (h : RowAt f px pc x b sb bu fr z)
    (h0 : StepAt f pc x.2.2.2.2.1.val x.2.1.step.val) (hk : z.2.2.2.1.val < sb.instrs.val.length) :
    SrcRow f pc z.2.1.step.val b z.2.2.2.1.val := by
  obtain ⟨arm, harm, hfr⟩ := h.harm
  obtain ⟨c1, c2⟩ := rows_count h.rows h.left
  have : (0#usize : Std.Usize).val = 0 := rfl
  exact ⟨_, _, sb, arm, fr, h0, h.blk, h.hsb, harm, hfr, by simp only at c1; omega, hk,
    fun hf => c2 hf (Nat.zero_le _)⟩

end BeamcProofs.CertCheck.CutWalk
