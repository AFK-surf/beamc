import BeamcProofs.CertCheck.CutTrace

/-! # The src walk's loops as traces (LV, CUT-SWITCH walk glue)

`src_walk` walks the path's src blocks (`src_walk_loop1`; `src_walk_loop0` is the same body), each block its rows
(`src_block_loop`, one `src_row` per iteration). A sync point of the cut walk is a row boundary
of this walk; the per-row facts are P2's (rule 8: `RowsNext` / `src_rows_sound`, barrier rows
P1's rule 6). This file gives the one-iteration shapes the `Inv` is stated with. -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck

/-- The row loop of `src_block` for block `b` (failure row `fr`, `n` rows), as one function. -/
def blkBody (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt) (b : Std.Usize)
    (fr : Std.U32) (n : Std.Usize)
    (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 × Std.Usize ×
      Option certcheck_mach.path_check.SrcOut) :=
  certcheck_mach.path_check.src_block_loop.body f.id f.mod_atom f.fun_atom f.arity f.conv
    f.param_types f.ret_types f.blocks f.val_types px b fr n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-- **One row of a src block**: `src_row` at row `k` (taking the failure edge iff `k` is the
block's failure row), the walk's step counter advanced. -/
theorem blk_cont {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize}
    {fr : Std.U32} {n : Std.Usize} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {w : Std.U64} {k : Std.Usize}
    {left : Option certcheck_mach.path_check.SrcOut}
    {x' : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 × Std.Usize ×
      Option certcheck_mach.path_check.SrcOut}
    (h : blkBody f px b fr n (ar, ps, w, k, left) = ok (cont x')) :
    k < n ∧ left = none ∧
    ∃ takes r ar1 ps1 w1 left1 st1 k1,
      (takes = true ↔ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = k.val)) ∧
      certcheck_mach.path_check.src_row ar f px ps b k takes w = ok (r, ar1, ps1, w1) ∧
      certcheck_mach.path_check.row_left r = ok left1 ∧
      ps1.step + 1#u32 = ok st1 ∧ k + 1#usize = ok k1 ∧
      x' = (ar1, { ps1 with step := st1 }, w1, k1, left1) := by
  unfold blkBody certcheck_mach.path_check.src_block_loop.body at h
  dsimp only at h
  by_cases hk : k < n
  · rw [if_pos hk] at h
    cases left with
    | some _ => simp at h
    | none =>
      refine ⟨hk, rfl, ?_⟩
      simp only [core.option.Option.is_none, if_true] at h
      peel_bind h as takes with ht
      peel_bind h as ⟨r, ar1, ps1, w1⟩ with hrow
      peel_bind h as left1 with hl
      peel_bind h as st1 with hst
      peel_bind h as k1 with hk1
      refine ⟨takes, r, ar1, ps1, w1, left1, st1, k1, ?_, ?_, hl, hst, hk1, ?_⟩
      · by_cases hfr : fr = ssa_sym.sym.NONE
        · rw [if_neg (by simp [hfr])] at ht
          ok_inj ht; subst ht
          simp [hfr]
        · rw [if_pos (by simpa [bne_iff_ne] using hfr)] at ht
          peel_bind ht as i3 with hi3
          ok_inj ht; subst ht
          have hv : i3.val = fr.val := BeamcProofs.SsaSym.Ext.cast_usize_val hi3
          simp only [decide_eq_true_eq, hfr, ne_eq, not_false_eq_true, true_and]
          constructor
          · intro e; rw [← hv, e]
          · intro e; apply UScalar.eq_of_val_eq; rw [hv, e]
      · exact hrow
      · ok_inj h; exact h.symm
  · rw [if_neg hk] at h
    simp at h

/-- `row_left` is `none` only on `Next`. -/
theorem row_left_none {r : certcheck_mach.path_check.RowOut}
    (h : certcheck_mach.path_check.row_left r = ok none) : r = .Next := by
  cases r <;> simp [certcheck_mach.path_check.row_left] at h ⊢

/-- The row-loop state of a src block. -/
abbrev BState := BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
  Std.Usize × Option certcheck_mach.path_check.SrcOut

/-- The row index only grows along the row loop. -/
theorem chain_k_le {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {s s' : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s s') :
    s.2.2.2.1.val ≤ s'.2.2.2.1.val := by
  induction ch with
  | refl => exact le_rfl
  | @tail x y _ hstep ih =>
    obtain ⟨ar, ps, w, k, left⟩ := x
    obtain ⟨-, -, _, _, _, _, _, _, _, k1, -, -, -, -, hk1, rfl⟩ := blk_cont hstep
    have := UScalar.add_equiv k 1#usize
    rw [hk1] at this; simp at this
    simp only at ih ⊢
    have := this.2.1
    omega

/-- **Rows without a barrier pair are P2's `RowsNext`**: a run of the row loop that ends with no
row left over (`left = none`), consumes no barrier pair and never takes the failure row is a
`RowsNext` run (rule 8's `src_rows_sound` input). -/
theorem rowsNext_of_chain {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {b : Std.Usize} {fr : Std.U32} {n : Std.Usize} {s s' : BState}
    (ch : Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s s')
    (hl : s'.2.2.2.2 = none)
    (hnp : ∀ x y, Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s x →
      ContStep (blkBody f px b fr n) x y → Relation.ReflTransGen (ContStep (blkBody f px b fr n)) y s' →
      ∀ r ar1 ps1 w1, certcheck_mach.path_check.src_row x.1 f px x.2.1 b x.2.2.2.1 false x.2.2.1 =
        ok (r, ar1, ps1, w1) → ps1.next_pair = x.2.1.next_pair)
    (hnt : ∀ x, Relation.ReflTransGen (ContStep (blkBody f px b fr n)) s x →
      x.2.2.2.1.val < s'.2.2.2.1.val → ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = x.2.2.2.1.val)) :
    BeamcProofs.SsaSym.Ext.RowsNext f px b s.2.2.2.1.val (s.1, s.2.1, s.2.2.1) s'.2.2.2.1.val
      (s'.1, s'.2.1, s'.2.2.1) := by
  revert hnp hnt
  refine Relation.ReflTransGen.head_induction_on (motive := fun a _ =>
    (∀ x y, Relation.ReflTransGen (ContStep (blkBody f px b fr n)) a x →
      ContStep (blkBody f px b fr n) x y → Relation.ReflTransGen (ContStep (blkBody f px b fr n)) y s' →
      ∀ r ar1 ps1 w1, certcheck_mach.path_check.src_row x.1 f px x.2.1 b x.2.2.2.1 false x.2.2.1 =
        ok (r, ar1, ps1, w1) → ps1.next_pair = x.2.1.next_pair) →
    (∀ x, Relation.ReflTransGen (ContStep (blkBody f px b fr n)) a x →
      x.2.2.2.1.val < s'.2.2.2.1.val → ¬ (fr ≠ ssa_sym.sym.NONE ∧ fr.val = x.2.2.2.1.val)) →
    BeamcProofs.SsaSym.Ext.RowsNext f px b a.2.2.2.1.val (a.1, a.2.1, a.2.2.1) s'.2.2.2.1.val
      (s'.1, s'.2.1, s'.2.2.1)) ch ?_ ?_
  · intro _ _; exact .refl _ _
  · intro a c hstep rest ih hnp hnt
    obtain ⟨ar, ps, w, k, left⟩ := a
    obtain ⟨-, hleft0, takes, r, ar1, ps1, w1, left1, st1, k1, htk, hrow, hleft, hst, hk1, rfl⟩ :=
      blk_cont hstep
    subst hleft0
    have hk1v : k1.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      rw [hk1] at this; simp at this; simpa using this.2.1
    have hl1 : left1 = none := by
      rcases Relation.ReflTransGen.cases_head rest with e | ⟨d, h2, -⟩
      · subst e; exact hl
      · exact (blk_cont h2).2.1
    subst hl1
    have hr := row_left_none hleft
    subst hr
    have kle := chain_k_le rest
    have htf : takes = false := by
      cases takes
      · rfl
      · exfalso
        exact hnt (ar, ps, w, k, none) .refl (by simp only at kle ⊢; omega) (htk.mp rfl)
    subst htf
    have np := hnp (ar, ps, w, k, none) _ .refl hstep rest _ _ _ _ hrow
    have ih' := ih (fun x y hx => hnp x y (.head hstep hx))
      (fun x hx => hnt x (.head hstep hx))
    simp only at ih'
    rw [hk1v] at ih'
    exact .step (ps'' := { ps1 with step := st1 }) k rfl hrow ⟨rfl, rfl, rfl, rfl⟩ np ih'

/-- The row loop stops at the block's end or at a row that left the block, unchanged. -/
theorem blk_done {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize}
    {fr : Std.U32} {n : Std.Usize} {x : BState}
    {y : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
      Option certcheck_mach.path_check.SrcOut}
    (h : blkBody f px b fr n x = ok (done y)) :
    y = (x.1, x.2.1, x.2.2.1, x.2.2.2.2) ∧ (n ≤ x.2.2.2.1 ∨ x.2.2.2.2 ≠ none) := by
  obtain ⟨ar, ps, w, k, left⟩ := x
  unfold blkBody certcheck_mach.path_check.src_block_loop.body at h
  dsimp only at h
  by_cases hk : k < n
  · rw [if_pos hk] at h
    cases left with
    | some o =>
      rw [if_neg (by simp [core.option.Option.is_none])] at h
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at h
      exact ⟨h.symm, .inr (by simp)⟩
    | none =>
      exfalso
      rw [if_pos (by simp [core.option.Option.is_none])] at h
      peel_bind h
      peel_bind h as ⟨r, ar1, ps1, w1⟩
      peel_bind h
      peel_bind h
      peel_bind h
      simp at h
  · rw [if_neg hk] at h
    simp only [Result.ok.injEq, ControlFlow.done.injEq] at h
    exact ⟨h.symm, .inl (by scalar_tac)⟩

/-- **The row loop of a block as a trace**: from row `0` with nothing left over, continuing row
iterations to a state where the loop stops (block end, or a row that left). -/
theorem src_block_loop_trace {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps : certcheck_mach.path_check.P} {w : Std.U64} {b : Std.Usize} {fr : Std.U32}
    {n : Std.Usize} {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps1 : certcheck_mach.path_check.P}
    {w1 : Std.U64} {left : Option certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_block_loop ar f.id f.mod_atom f.fun_atom f.arity f.conv
      f.param_types f.ret_types f.blocks f.val_types px ps w b fr n 0#usize none =
      ok (ar1, ps1, w1, left)) :
    ∃ k1 : Std.Usize, Relation.ReflTransGen (ContStep (blkBody f px b fr n))
        (ar, ps, w, 0#usize, none) (ar1, ps1, w1, k1, left) ∧
      (n ≤ k1 ∨ left ≠ none) := by
  unfold certcheck_mach.path_check.src_block_loop at h
  obtain ⟨xn, chain, last⟩ := loop_trace _ _ _ h
  obtain ⟨e, hend⟩ := blk_done (f := f) (px := px) (b := b) (fr := fr) (n := n) last
  obtain ⟨a, p, ww, k, l⟩ := xn
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  exact ⟨k, chain, hend⟩

/-- **What a src block did before its tail** (`src_block` up to the `match res`): its rows from
row `0` (`blkBody`'s trace), then either a row that left the block (a taken failure row), or the
terminator (`src_term` at arm `arm - nfail`) with the step counter advanced. -/
def BlockBody (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (pc : BeamcCore.Opt.opt_verify.cut.PathCert) (bi : Std.Usize) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) (w : Std.U64) (b : Std.Usize)
    (res : certcheck_mach.path_check.SrcOut) (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps2 : certcheck_mach.path_check.P) (w2 : Std.U64) : Prop :=
  ∃ (hbi : bi.val < pc.f_blocks.val.length) (arm : Std.U32) (sb : BeamcCore.Opt.ssa.SsaBlock)
    (fr : Std.U32) (nfail : Std.U32) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps1 : certcheck_mach.path_check.P) (w1 : Std.U64)
    (left : Option certcheck_mach.path_check.SrcOut) (k1 : Std.Usize),
    b.val = (pc.f_blocks.val[bi.val]).val ∧ pc.f_arms.val[bi.val]? = some arm ∧
    f.blocks.val[b.val]? = some sb ∧
    opt_verify.cut.failure_row sb arm = ok fr ∧
    certcheck_mach.path_check.fail_rows (alloc.vec.Vec.deref sb.instrs) = ok nfail ∧
    Relation.ReflTransGen (ContStep (blkBody f px b fr (alloc.vec.Vec.len sb.instrs)))
      (ar, ps, w, 0#usize, none) (ar1, ps1, w1, k1, left) ∧
    (alloc.vec.Vec.len sb.instrs ≤ k1 ∨ left ≠ none) ∧
    ((left = some res ∧ ar2 = ar1 ∧ ps2 = ps1 ∧ w2 = w1) ∨
     (left = none ∧ ¬ arm < nfail ∧ ∃ ps3 st3,
        -- the block leaves through its terminator (`src_term` at arm `arm - nfail`)
        (∃ i2, arm - nfail = ok i2 ∧
            certcheck_mach.path_check.src_term ar1 f px ps1 b i2 w1 = ok (res, ar2, ps3, w2)) ∧
        ps3.step + 1#u32 = ok st3 ∧ ps2 = { ps3 with step := st3 }))

/-- **A src block that did not fail** (`src_block`'s result is not `Bad`): its body, then at an
edge either the next listed block is the edge's target with its parameters bound (`more`), or the
path's src blocks end there; an exit or raise ends the walk. -/
theorem src_block_spec {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps : certcheck_mach.path_check.P}
    {bi : Std.Usize} {w : Std.U64} {o : certcheck_mach.path_check.SrcOut} {more : Bool}
    {ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {ps' : certcheck_mach.path_check.P} {w' : Std.U64}
    (h : certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, more), ar', ps', w'))
    (nb : ∀ x, o ≠ .Bad x) :
    ∃ b ps2, BlockBody f px pc bi ar ps w b o ar' ps2 w' ∧
      ((∃ t a, o = .Edge t a ∧
          ((more = true ∧ ∃ (h1 : bi.val + 1 < pc.f_blocks.val.length),
              pc.f_blocks.val[bi.val + 1] = t ∧
              certcheck_mach.path_check.bind_params f ps2 t (alloc.vec.Vec.deref a) =
                ok (true, ps')) ∨
           (more = false ∧ pc.f_blocks.val.length ≤ bi.val + 1 ∧ ps' = ps2))) ∨
       ((∃ t, o = .Exit t) ∨ (∃ c r, o = .Raise c r)) ∧ more = false ∧ ps' = ps2) := by
  unfold certcheck_mach.path_check.src_block at h
  peel_bind h as i with hi
  obtain ⟨hbi, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi
  peel_bind h as b with hb
  have hbv := BeamcProofs.SsaSym.Ext.cast_usize_val hb
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨hlt, h⟩
  · ok_inj h; exact absurd h.1.1.symm (nb _)
  peel_bind h as arm with harm
  obtain ⟨harml, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm
  peel_bind h as sb with hsb
  obtain ⟨hsbl, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
  peel_bind h as fr with hfr
  peel_bind h as nfail with hnf
  peel_bind h as ⟨ar1, ps1, w1, left⟩ with hloop
  obtain ⟨k1, chain, stop⟩ := src_block_loop_trace hloop
  -- main's SELF-TAIL-ENTRY: `by_term` / `last_only` (a block ending in a self tail call is last)
  change (Std.bind _ _) = _ at h
  peel_bind h as byt with hbyt
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar2, ps2, w2, res⟩ with hmid
  change (Std.bind _ _) = _ at h
  peel_bind h as lastOnly with hlo
  have hres : ∀ x, res ≠ .Bad x := by
    rintro x rfl
    change ok _ = _ at h
    ok_inj h
    exact nb _ h.1.1.symm
  have body : BlockBody f px pc bi ar ps w b res ar2 ps2 w2 := by
    refine ⟨hbi, _, _, fr, nfail, ar1, ps1, w1, left, k1, hbv, List.getElem?_eq_getElem harml,
      List.getElem?_eq_getElem hsbl, hfr, hnf, chain, stop, ?_⟩
    cases left with
    | some x =>
      ok_inj hmid
      exact .inl ⟨by rw [hmid.2.2.2], hmid.1.symm, hmid.2.1.symm, hmid.2.2.1.symm⟩
    | none =>
      change (ite _ _ _) = _ at hmid
      rw [ite_eq_iff] at hmid
      rcases hmid with ⟨hc, hmid⟩ | ⟨hc, hmid⟩
      · exfalso
        ok_inj hmid
        exact hres _ hmid.2.2.2.symm
      · refine .inr ⟨rfl, hc, ?_⟩
        peel_bind hmid as i2 with hi2
        peel_bind hmid as ⟨r, ar4, ps4, w4⟩ with hterm
        peel_bind hmid as st3 with hst
        ok_inj hmid
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hmid
        exact ⟨ps4, st3, ⟨i2, hi2, hterm⟩, hst, rfl⟩
  cases res with
  | Bad x => exact absurd rfl (hres x)
  | Exit t =>
    change ok _ = _ at h
    ok_inj h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    exact ⟨b, _, body, .inr ⟨.inl ⟨t, rfl⟩, rfl, rfl⟩⟩
  | Raise c r =>
    change ok _ = _ at h
    ok_inj h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    exact ⟨b, _, body, .inr ⟨.inr ⟨c, r, rfl⟩, rfl, rfl⟩⟩
  | Edge t a =>
    change (Std.bind _ _) = _ at h
    peel_bind h as i2 with hi2
    have hi2v : i2.val = bi.val + 1 := by
      have := UScalar.add_equiv bi 1#usize
      rw [hi2] at this; simp at this; simpa using this.2.1
    rw [ite_eq_iff] at h
    rcases h with ⟨hlt2, h⟩ | ⟨hge, h⟩
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · ok_inj h; exact absurd h.1.1.symm (nb _)
      peel_bind h as i4 with hi4
      obtain ⟨hi4l, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi4
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨heq, h⟩
      · ok_inj h; exact absurd h.1.1.symm (nb _)
      peel_bind h as ⟨b1, ps3⟩ with hbp
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨hb1, h⟩ | ⟨-, h⟩
      · ok_inj h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
        refine ⟨b, _, body, .inl ⟨t, a, rfl, .inl ⟨rfl, by rw [← hi2v]; exact hi4l, ?_, ?_⟩⟩⟩
        · have e : pc.f_blocks.val[i2.val] = t := by
            simp only [bne_iff_ne, ne_eq, beq_eq_false_iff_ne, not_not] at heq
            exact heq
          simpa [hi2v] using e
        · rw [hb1] at hbp; exact hbp
      · ok_inj h; exact absurd h.1.1.symm (nb _)
    · ok_inj h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
      exact ⟨b, _, body, .inl ⟨t, a, rfl, .inr ⟨rfl, by
        have : ¬ i2 < alloc.vec.Vec.len pc.f_blocks := hge
        scalar_tac, rfl⟩⟩⟩

/-- The block loop of `src_walk`, as one function. -/
def walkBody (f : BeamcCore.Opt.ssa.SsaFunction) (px : BeamcCore.Opt.certfmt.PathExt)
    (pc : BeamcCore.Opt.opt_verify.cut.PathCert)
    (x : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
      certcheck_mach.path_check.SrcOut × Std.Usize × Bool) :=
  certcheck_mach.path_check.src_walk_loop1.body f px pc.g_blocks pc.g_arms pc.f_blocks pc.f_arms
    pc.end x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

/-- **One block of the src walk**: `src_block` at the next listed block. -/
theorem walk_cont {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps : certcheck_mach.path_check.P} {w : Std.U64} {out : certcheck_mach.path_check.SrcOut}
    {bi : Std.Usize} {going : Bool}
    {x' : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.path_check.P × Std.U64 ×
      certcheck_mach.path_check.SrcOut × Std.Usize × Bool}
    (h : walkBody f px pc (ar, ps, w, out, bi, going) = ok (cont x')) :
    going = true ∧ bi.val < pc.f_blocks.val.length ∧
    ∃ o more ar1 ps1 w1 bi1,
      certcheck_mach.path_check.src_block ar f px pc ps bi w = ok ((o, more), ar1, ps1, w1) ∧
      bi + 1#usize = ok bi1 ∧ x' = (ar1, ps1, w1, o, bi1, more) := by
  unfold walkBody certcheck_mach.path_check.src_walk_loop1.body at h
  dsimp only at h
  cases going
  · simp at h
  · rw [if_pos rfl] at h
    by_cases hb : bi < alloc.vec.Vec.len pc.f_blocks
    · rw [if_pos hb] at h
      refine ⟨rfl, by scalar_tac, ?_⟩
      peel_bind h as ⟨⟨o, more⟩, ar1, ps1, w1⟩ with hblk
      peel_bind h as bi1 with hbi1
      ok_inj h
      exact ⟨o, more, ar1, ps1, w1, bi1, hblk, hbi1, h.symm⟩
    · rw [if_neg hb] at h
      simp at h

/-- **The path's last source block is left by a raise** (U1): the arm it takes there is the exception edge of a
`CallBif`. A fact of the certificate and the source function alone. The source leaves such a block in the step of the
call, before the target path comes to its end. A row that fails inline (a fallible operation) is not one: its edge is
taken at the target path's own branch, with no barrier. -/
def RaiseEnd (f : BeamcCore.Opt.ssa.SsaFunction) (pc : BeamcCore.Opt.opt_verify.cut.PathCert) : Prop :=
  ∃ (b arm fr : Std.U32) (sb : BeamcCore.Opt.ssa.SsaBlock) (t : BeamcCore.Opt.ssa.BlockId),
    pc.f_blocks.val[pc.f_blocks.val.length - 1]? = some b ∧
    pc.f_arms.val[pc.f_blocks.val.length - 1]? = some arm ∧ f.blocks.val[b.val]? = some sb ∧
    opt_verify.cut.failure_row sb arm = ok fr ∧ fr ≠ ssa_sym.sym.NONE ∧
    ((∃ d m fn xs, sb.instrs.val[fr.val]? = some (.CallBif d m fn xs (some t))) ∨
      (∃ ds fn xs, sb.instrs.val[fr.val]? = some (.CallDirect ds fn xs (some t))) ∨
      (∃ ds pa, sb.instrs.val[fr.val]? = some (.Prim ds .MapGetElements pa (some t))) ∨
      (∃ d m fn xs, sb.instrs.val[fr.val]? = some (.CallApply d m fn xs (some t))))

theorem RaiseEnd.ne {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    (h : RaiseEnd f pc) : pc.f_blocks.val ≠ [] := by
  obtain ⟨b, _, _, _, _, hb, -⟩ := h
  intro he
  rw [he] at hb
  simp at hb

end BeamcProofs.CertCheck.CutWalk
