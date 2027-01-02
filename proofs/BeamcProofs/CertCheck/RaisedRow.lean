import BeamcProofs.CertCheck.AddSound
import BeamcProofs.CertCheck.LeftAt
import BeamcProofs.CertCheck.SubstMemo
import BeamcProofs.CertCheck.SyncRecord

/-!
# The row of a builtin's call that raised, on a source walk (U1; P2)

* `raisedAt_row`: such a row is a builtin's call with a barrier key, its exception edge taken (`TakenExc`).
* `raised_callBif`: on an accepted path it is a `CallBif` with a failure edge.
* `raised_ahead`: it is no tail BIF's pair: the walk goes on past it, and it ends at a tail BIF.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.Ext (TakenExc TakenOut src_row_not_left src_row_taken)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.Spec FullMachine

variable {World : Type}

section Walk

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

/-- **A raised row takes its exception edge** (`src_row`'s taken outcome that consumes a pair): either an exception
check (`TakenExc`) or a `MapGetElements` branch-only check (`TakenPrimBo`). -/
theorem raisedAt_exc {x : WSt} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32}
    {z : BState} (h2 : RowAt f px pc x b sb bu fr z) (h : RaisedAt f px sb bu fr z) :
    ∃ (t : Std.U32) (a : alloc.vec.Vec Std.U32) (ar' : BeamcCore.Opt.ssa_sym.sym.Arena)
      (ps' : certcheck_mach.path_check.P) (w' : Std.U64) (ins : BeamcCore.Opt.ssa.SsaInstr)
      (uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (args : alloc.vec.Vec Std.U32)
      (ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym),
      (∃ z', ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z' ∧ z'.1 = ar') ∧
      certcheck_mach.path_check.src_row z.1 f px z.2.1 bu z.2.2.2.1 true z.2.2.1 = ok (.Left t a, ar', ps', w') ∧
      sb.instrs.val[z.2.2.2.1.val]? = some ins ∧
      BeamcCore.CertCheck.ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok uses ∧
      certcheck_mach.path_check.syms z.1 f z.2.1 uses.deref = ok (args, ar1) ∧ ar1.overflow = false ∧
      certcheck_mach.path_check.has_none args.deref = ok false ∧
      certcheck_mach.path_check.handler_edge_unrelated f ins = ok false ∧
      certcheck_mach.path_check.instr_sym ar1 f ins args.deref = ok (s3, ar2) ∧ ar2.overflow = false ∧
      (TakenExc f px z.2.1 z.2.2.1 ins s3 ar2 ar' ps' w' t ∨
        BeamcProofs.SsaSym.Ext.TakenPrimBo f px z.2.1 z.2.2.1 ins s3 ar2 ar' ps' w' t) ∧ a.val = [] := by
  obtain ⟨z', t, a, hstep, hl, hq⟩ := h
  have hsb : f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
  obtain ⟨arz, ps, w, k, left⟩ := z
  obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1, k1, -, hrow, hleft, -, -, rfl⟩ := blk_cont hstep
  simp only at hl hq ⊢
  subst hl
  cases r with
  | Next => simp [certcheck_mach.path_check.row_left] at hleft
  | Bad e => simp [certcheck_mach.path_check.row_left] at hleft
  | Left t' a' =>
    simp only [certcheck_mach.path_check.row_left, Result.ok.injEq, Option.some.injEq,
      certcheck_mach.path_check.SrcOut.Edge.injEq] at hleft
    obtain ⟨rfl, rfl⟩ := hleft
    cases takes with
    | false => exact absurd hrow src_row_not_left
    | true =>
      obtain ⟨blk, ins, uses, args, ara, hb, hins, hu, hs, nov1, hn, hec, s3, arb, hq3, nov2, tk, ha⟩ :=
        src_row_taken hrow
      rw [hsb] at hb
      obtain rfl := Option.some.inj hb
      refine ⟨_, _, _, _, _, ins, uses, args, ara, arb, s3, ⟨_, hstep, rfl⟩, hrow, hins, hu, hs, nov1,
        hn, hec, hq3, nov2, ?_, ha⟩
      rcases tk with tk | tk | tk
      · exfalso
        -- a fallible row's edge consumes no pair
        obtain ⟨-, vi, i1, d, ps2, -, hnd, -, -, -, _, -, rfl⟩ := tk
        obtain ⟨n', rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
        simp only at hq
        omega
      · exact .inl tk
      · exact .inr tk

/-- The raised row has a barrier key. -/
theorem raisedAt_row {x : WSt} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32}
    {z : BState} (h2 : RowAt f px pc x b sb bu fr z) (h : RaisedAt f px sb bu fr z) :
    ∃ ins key, sb.instrs.val[z.2.2.2.1.val]? = some ins ∧
      certcheck_mach.path_check.barrier_key ins = ok (some key) := by
  obtain ⟨_, _, _, _, _, ins, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ :=
    raisedAt_exc h2 h
  rcases tk with ⟨-, -, key, -, -, -, -, -, hkey, -⟩ | ⟨-, -, key, -, -, -, -, hkey, -⟩
  · exact ⟨ins, key, hins, hkey⟩
  · exact ⟨ins, key, hins, hkey⟩

/-- **The accepted walk's tail BIF comes after a raised row's pair.** -/
theorem raised_pair_le_tail {x0 x1 x2 xe : WSt}
    (c1 : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 x1)
    (c2 : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 x2)
    (chE : Relation.ReflTransGen (ContStep (walkBody f px pc)) x0 xe) {ye}
    (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) {b1 b2 : Nat}
    {sb1 sb2 : BeamcCore.Opt.ssa.SsaBlock} {bu1 bu2 : Std.Usize} {fr1 fr2 : Std.U32} {z1 z2 : BState}
    (r1 : RowAt f px pc x1 b1 sb1 bu1 fr1 z1) (h : RaisedAt f px sb1 bu1 fr1 z1)
    (r2 : RowAt f px pc x2 b2 sb2 bu2 fr2 z2)
    (hk : z2.2.2.2.1.val = sb2.instrs.val.length)
    (hbif : BeamcProofs.SsaSym.Ext.LeftTerm sb2.term) :
    z1.2.1.next_pair.val + 1 ≤ z2.2.1.next_pair.val := by
  obtain ⟨z', t, a, hstep, hl, hq⟩ := h
  rw [← hq]
  have detB : ∀ {bu fr n}, Relator.RightUnique (ContStep (blkBody f px bu fr n)) := by
    intro bu fr n a u v h h'
    have e := (show blkBody f px bu fr n a = _ from h).symm.trans h'
    simpa using e
  -- in one block the terminator is after the row
  have here : ∀ {x : WSt} {b1 b2 : Nat} {sb1 sb2 : BeamcCore.Opt.ssa.SsaBlock} {bu1 bu2 : Std.Usize}
      {fr1 fr2 : Std.U32}, RowAt f px pc x b1 sb1 bu1 fr1 z1 → RowAt f px pc x b2 sb2 bu2 fr2 z2 →
      z2.2.2.2.1.val = sb2.instrs.val.length →
      ContStep (blkBody f px bu1 fr1 (alloc.vec.Vec.len sb1.instrs)) z1 z' →
      z'.2.1.next_pair.val ≤ z2.2.1.next_pair.val := by
    intro x b1 b2 sb1 sb2 bu1 bu2 fr1 fr2 r1 r2 hk hstep
    obtain rfl : b1 = b2 := Option.some.inj (r1.blk.symm.trans r2.blk)
    obtain rfl : sb1 = sb2 := Option.some.inj (r1.hsb.symm.trans r2.hsb)
    obtain rfl : bu1 = bu2 := UScalar.eq_of_val_eq (r1.hbu.trans r2.hbu.symm)
    obtain ⟨arm1, ha1, hf1⟩ := r1.harm
    obtain ⟨arm2, ha2, hf2⟩ := r2.harm
    obtain rfl : arm1 = arm2 := Option.some.inj (ha1.symm.trans ha2)
    obtain rfl : fr1 = fr2 := Result.ok_injective (hf1.symm.trans hf2)
    have stuck : ∀ {d}, ¬ ContStep (blkBody f px bu1 fr1 (alloc.vec.Vec.len sb1.instrs)) z2 d := by
      intro d h
      obtain ⟨a0, p0, w0, k0, l0⟩ := z2
      have h1 : k0.val < (alloc.vec.Vec.len sb1.instrs).val := (blk_cont h).1
      have h2 : (alloc.vec.Vec.len sb1.instrs).val = sb1.instrs.val.length := rfl
      simp only at hk
      omega
    rcases Relation.ReflTransGen.total_of_right_unique detB r1.rows r2.rows with h | h
    · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hd, rest⟩
      · exact (stuck hstep).elim
      · obtain rfl := detB hstep hd
        exact rows_pair_le rest fun e he => by rw [r2.left] at he; cases he
    · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hd, -⟩
      · exact (stuck hstep).elim
      · exact (stuck hd).elim
  have det : Relator.RightUnique (ContStep (walkBody f px pc)) := by
    intro a u v h h'
    have e := (show walkBody f px pc a = _ from h).symm.trans h'
    simpa using e
  have e2 := rtg_to_last c2 chE last
  rcases Relation.ReflTransGen.total_of_right_unique det c1 c2 with h | h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hs, rest⟩
    · exact here r1 r2 hk hstep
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
    obtain rfl : sb = sb1 := Option.some.inj (hsb'.symm.trans hsb)
    obtain ⟨arm1, ha1, hf1⟩ := r1.harm
    obtain rfl : arm1 = arm := Option.some.inj (ha1.symm.trans harm)
    obtain rfl : fr1 = fr := Result.ok_injective (hf1.symm.trans hfr)
    refine (rows_pair_le (rtg_to_last (r1.rows.tail hstep) chR (blk_stop stop)) ?_).trans
      (tail_pair_le nb1 hsb' tl after)
    intro e he
    simp only at he
    rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
    · rw [he] at hl; exact nb1 e (Option.some.inj hl).symm
    · rw [he] at hl; cases hl
  · -- a block after the terminator's: there is none
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨y, hs, rest⟩
    · exact here r1 r2 hk hstep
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

/-- **The walk's last arena extends the one a raised row leaves.** -/
theorem raised_fr {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe) {ye}
    (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) {b : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z z' : BState} (r : RowAt f px pc x b sb bu fr z)
    (step : ContStep (blkBody f px bu fr (alloc.vec.Vec.len sb.instrs)) z z') : Fr z'.1 xe.1 := by
  rcases Relation.ReflTransGen.cases_head ch with rfl | ⟨x1, hs, rest⟩
  · -- the walk does not end before a block of it
    exfalso
    have hbk := r.blk
    have hg := r.going
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    simp only at hg hbk
    subst hg
    have hlt : bi < alloc.vec.Vec.len pc.f_blocks := by
      cases hq : pc.f_blocks.val[bi.val]? with
      | none => rw [hq] at hbk; simp at hbk
      | some v =>
        have := (List.getElem?_eq_some_iff.mp hq).1
        scalar_tac
    unfold walkBody certcheck_mach.path_check.src_walk_loop1.body at last
    dsimp only at last
    rw [if_pos rfl, if_pos hlt] at last
    peel_bind last as ⟨⟨o, more⟩, ar1, ps1, w1⟩
    peel_bind last
    simp at last
  have nb1 := step_nb hs rest nb
  have hbk := r.blk
  rw [← r.hbu] at hbk
  have hsb : f.blocks.val[bu.val]? = some sb := by rw [r.hbu]; exact r.hsb
  have hrows := r.rows
  obtain ⟨arm1, ha1, hf1⟩ := r.harm
  obtain ⟨ar, ps, w, out, bi, going⟩ := x
  obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
  simp only at hbk hrows ha1
  obtain ⟨bu', ps2, ⟨hbi, arm, sb', fr', nfail, arR, psR, wR, left, k1, hbu, harm, hsb', hfr, -, chR, stop,
    tl⟩, -⟩ :=
    src_block_spec hblk nb1
  obtain rfl : bu' = bu := by
    apply UScalar.eq_of_val_eq
    rw [List.getElem?_eq_getElem hbi] at hbk
    simp only [Option.map_some, Option.some.injEq] at hbk
    rw [hbu]; exact hbk
  obtain rfl : sb' = sb := Option.some.inj (hsb'.symm.trans hsb)
  obtain rfl : arm1 = arm := Option.some.inj (ha1.symm.trans harm)
  obtain rfl : fr = fr' := Result.ok_injective (hf1.symm.trans hfr)
  have chz := rtg_to_last (hrows.tail step) chR (blk_stop stop)
  refine ((rows_fr (rowFr _ _) chz).trans ?_).trans (walk_fr (rowFr _ _) (termFr _ _) rest nb)
  rcases tl with ⟨-, rfl, -, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, -⟩
  · exact Fr.refl _
  · exact termFr _ _ _ _ _ _ _ _ _ _ _ ht

end Walk

variable {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}

/-- **A raised row on an accepted path is a `CallBif` or single-result `CallDirect` with a failure edge.** -/
theorem raised_call_exc (hA : Accepted X pi ci ar0 w0) {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {hpc : pi.val < X.cert.cut.paths.val.length} {hpx : pi.val < X.cert.paths.val.length} {x' : WSt} {b' : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
      (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (h : RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z) :
    (∃ d m fn xs t, sb.instrs.val[z.2.2.2.1.val]? = some (.CallBif d m fn xs (some t))) ∨
      (∃ ds fn xs t, sb.instrs.val[z.2.2.2.1.val]? = some (.CallDirect ds fn xs (some t)) ∧ ds.val.length = 1) ∨
      (∃ ds pa t, sb.instrs.val[z.2.2.2.1.val]? = some (.Prim ds .MapGetElements pa (some t))) ∨
      ∃ ds pa t, sb.instrs.val[z.2.2.2.1.val]? = some (.Prim ds .BsStartMatch pa (some t)) := by
  obtain ⟨t, a, ar', ps', w', ins, uses, args, ar1, ar2, s3, ⟨z', hstep, rfl⟩, -, hins, -, -, -, -, -, hq, nov2, tk, -⟩ := raisedAt_exc h2 h
  obtain ⟨hpc', hpx', arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  have finE := fin_of_accepted hA _ _ _ hs hpc' hpx' _ _ _ _ hwalk
  have hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
  rcases tk with ⟨hkind, hx, key, r, ar3, ps1, w1, ps2, -, hp, nov3, -, -, hex, -⟩ |
    ⟨hkind, hx, key, r, ar3, ps1, w1, hkey, hp, nov3, hbo⟩
  · have g : Fr ar2 z'.1 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hp).trans
      (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex)
    obtain ⟨-, bd, -⟩ := arOK_down (g.trans (raised_fr (rtg_to_last h1 chE last) last nb h2 hstep)) finE
    have rel := BeamcProofs.SsaSym.Ext.instr_sym_realizes hq nov2 (by omega)
    have hkA : (BeamcProofs.SsaSym.Ext.absInstrSym s3).kind = .effect ∨
        (BeamcProofs.SsaSym.Ext.absInstrSym s3).kind = .raising := by
      rcases hkind with h | h <;> simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, h]
    obtain ⟨dd, hrc, -, -⟩ | ⟨ds, hrc, -, -⟩ := BeamcProofs.SsaSym.Ext.recipeR_exit
      (rel.2.resolve_left (by rcases hkA with h | h <;> rw [h] <;> simp))
      (by simp [BeamcProofs.SsaSym.Ext.absInstrSym, hx] : _ = some t) hkA
    · rcases BeamcProofs.SsaSym.Ext.recipe_effectExit hrc with ⟨m, fn, xs, rfl⟩ | ⟨ds, fn, xs, rfl, hds⟩
      · exact .inl ⟨dd, m, fn, xs, t, hins⟩
      · exact .inr (.inl ⟨ds, fn, xs, t, hins, by simp [hds]⟩)
    · obtain ⟨dvec, avec, rfl⟩ := BeamcProofs.SsaSym.Ext.recipe_effectExits hrc
      exact .inr (.inr (.inl ⟨dvec, avec, t, hins⟩))
  · rcases hbo with ⟨his, hbo⟩ | ⟨his, hbo⟩
    · right; right; left
      have hk1 : key.1 = certcheck_mach.path_check.B_PRIM := by
        unfold certcheck_mach.path_check.is_prim_branch_only at his
        split at his
        · assumption
        · exact absurd (Result.ok_injective his) (by decide)
      have hprim : ∃ ds op pa fail1, ins = .Prim ds op pa fail1 := by
        cases ins <;> simp only [certcheck_mach.path_check.barrier_key,
          certcheck_mach.path_check.B_ADD, certcheck_mach.path_check.B_SUB,
          certcheck_mach.path_check.B_MUL,
          certcheck_mach.path_check.B_CALL_DIRECT, certcheck_mach.path_check.B_CALL_BIF,
          certcheck_mach.path_check.B_CALL_APPLY, certcheck_mach.path_check.B_SEND,
          certcheck_mach.path_check.B_MAKE_FUN, certcheck_mach.path_check.B_CALL_FUN,
          certcheck_mach.path_check.B_PRIM] at hkey hk1
        all_goals try exact ⟨_, _, _, _, rfl⟩
        all_goals try exact absurd (Result.ok_injective hkey) (by simp)
        all_goals (
          have e : key.1 ≠ 7#u32 := by
            obtain ⟨_, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            first
            | (have h1' := Option.some.inj (Result.ok_injective h1)
               rw [← h1']; dsimp only; decide)
            | (obtain ⟨_, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
               obtain ⟨_, -, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
               have h3' := Option.some.inj (Result.ok_injective h3)
               rw [← h3']; dsimp only; decide)
          exact absurd hk1 e)
      obtain ⟨ds, op, pa, fail1, rfl⟩ := hprim
      have hb1 : certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref pa)
          (core.option.Option.is_some fail1) = ok true :=
        (barrier_key_prim_eq
          (show certcheck_mach.path_check.barrier_key (.Prim ds op pa fail1) =
              ok (some (certcheck_mach.path_check.B_PRIM, key.2.1, key.2.2)) by
            rw [← hk1]; exact hkey)).1
      have hfail : fail1 = some t := by
        rw [show certcheck_mach.path_check.instr_sym ar1 X.f (.Prim ds op pa fail1) args.deref = (do
          let b1 ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref pa) (core.option.Option.is_some fail1)
          if b1 then do
            let b2 ← certcheck_mach.path_check.map_prim_args_ok X.f (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref pa)
            if b2 then do
              let v ← certcheck_mach.path_check.unnamed_defs (alloc.vec.Vec.deref ds)
              ok ({ kind := .Effect, defs := v, fails := ssa_sym.sym.NONE, exit := fail1 }, ar1)
            else ssa_sym.ssa.instr_sym_ext ar1 X.f (.Prim ds op pa fail1) args.deref
          else ssa_sym.ssa.instr_sym_ext ar1 X.f (.Prim ds op pa fail1) args.deref) from by
          unfold certcheck_mach.path_check.instr_sym; simp only [bind_ok]; rfl] at hq
        rw [hb1] at hq
        simp only [bind_ok, ite_true] at hq
        obtain ⟨b2, -, hq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hq
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hq
          unfold certcheck_mach.path_check.prim_defs_ok at hb1
          obtain ⟨⟨code, pkey⟩, hcode, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
          obtain ⟨o, ho, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
          cases o with
          | none => exact absurd (Result.ok_injective hb1) (by decide)
          | some row =>
            have hpro := BeamcProofs.SsaSym.Ext.prim_row_ok ho row rfl
            unfold encode.prim_key at hcode
            obtain ⟨⟨c2, pl2⟩, hser, hcode⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcode
            obtain ⟨_, -, hcode⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcode
            obtain ⟨_, -, hcode⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcode
            obtain ⟨_, -, hcode⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcode
            have ec : c2 = code := (Prod.mk.inj (Result.ok_injective hcode)).1
            subst ec
            have hadm := BeamcProofs.SsaSym.Ext.serialize_prim_admitted hser
            have hop : op = .IsFunctionArity ∨ op = .HasMapFields ∨
                (∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∨ op = .MapGetElements ∨
                op = .MapPutAssoc ∨ op = .MapPutExact ∨ op = .GetException ∨ op = .ReRaise ∨
                op = .NifStart := by
              rcases hpro.2.2 with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
              · exact .inl (hadm.1 hc)
              · exact .inr (.inl (hadm.2.1 hc))
              · exact .inr (.inr (.inl (hadm.2.2.1 hc)))
              · exact .inr (.inr (.inr (.inl (hadm.2.2.2.1 hc))))
              · exact .inr (.inr (.inr (.inr (.inl (hadm.2.2.2.2.1 hc)))))
              · exact .inr (.inr (.inr (.inr (.inr (.inl (hadm.2.2.2.2.2.1 hc))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (hadm.2.2.2.2.2.2.1 hc)))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (hadm.2.2.2.2.2.2.2.1 hc))))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (hadm.2.2.2.2.2.2.2.2 hc))))))))
            have g : Fr ar2 z'.1 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hp).trans
              (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hbo)
            obtain ⟨-, bd, -⟩ := arOK_down (g.trans (raised_fr (rtg_to_last h1 chE last) last nb h2 hstep)) finE
            have ext := BeamcProofs.SsaSym.Ext.ext_realizes hq nov2 (by omega)
            rw [BeamcProofs.SsaSym.Ext.extRecipe_exc hop] at ext
            have hunsup : (BeamcProofs.SsaSym.Ext.absInstrSym s3).kind = .unsupported := by
              rcases ext.2 with k | rr
              · exact k
              · exact rr.2
            rcases hkind with h | h <;>
              simp [BeamcProofs.SsaSym.Ext.absInstrSym, BeamcProofs.SsaSym.Ext.absKind, h] at hunsup
        | true =>
          simp only [ite_true] at hq
          obtain ⟨ud, -, hq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hq
          have := (Prod.mk.inj (Result.ok_injective hq)).1
          subst this
          exact hx
      subst hfail
      unfold certcheck_mach.path_check.prim_defs_ok at hb1
      obtain ⟨⟨code, pkey⟩, hcode, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
      obtain ⟨o, ho, hb1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb1
      cases o with
      | none => exact absurd (Result.ok_injective hb1) (by decide)
      | some row =>
        have hpro := BeamcProofs.SsaSym.Ext.prim_row_ok ho row rfl
        have hbo : row.branch_only = true := by
          simp only [core.option.Option.is_some] at hb1
          cases hrb : row.branch_only with
          | false => simp [hrb] at hb1
          | true => rfl
        have h11 : code = 11#u32 := by
          rcases hpro.2.2 with ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨h, _, _⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩
          · exact absurd (hf.symm.trans hbo) (by decide)
          · exact absurd (hf.symm.trans hbo) (by decide)
          · exact absurd (hf.symm.trans hbo) (by decide)
          · exact h
          · exact absurd (hf.symm.trans hbo) (by decide)
          · exact absurd (hf.symm.trans hbo) (by decide)
          · exact absurd (hf.symm.trans hbo) (by decide)
          · exact absurd (hf.symm.trans hbo) (by decide)
          · exact absurd (hf.symm.trans hbo) (by decide)
        unfold encode.prim_key at hcode
        obtain ⟨⟨c2, pl2⟩, hser, hcode⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcode
        obtain ⟨_, -, hcode⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcode
        obtain ⟨_, -, hcode⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcode
        obtain ⟨_, -, hcode⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hcode
        have ec : c2 = code := (Prod.mk.inj (Result.ok_injective hcode)).1
        subst ec
        have hop := (BeamcProofs.SsaSym.Ext.serialize_prim_admitted hser).2.2.2.1 h11
        subst hop
        exact ⟨ds, pa, t, hins⟩
    · right; right; right
      have hk1 : key.1 = certcheck_mach.path_check.B_BS_START := by
        unfold certcheck_mach.path_check.is_bs_start_branch_only at his
        split at his
        · assumption
        · exact absurd (Result.ok_injective his) (by decide)
      cases ins <;> simp only [certcheck_mach.path_check.barrier_key] at hkey
      case Prim ds op pa fail1 =>
        obtain ⟨bs, hbs, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        have tail_ne : ∀ {t0 : Result (Option (Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId))},
            t0 = (do
              let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref pa)
                (core.option.Option.is_some fail1)
              if b = true then do
                let o1 ← certcheck_mach.path_check.prim_query_key op
                match o1 with
                | none => ok none
                | some imm => do
                  let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone pa
                  ok (some (certcheck_mach.path_check.B_PRIM, imm, v))
              else ok none) →
            t0 = ok (some key) → False := by
          intro t0 ht0 hok; rw [ht0] at hok
          obtain ⟨b, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
          split at hok
          swap; · exact absurd (Result.ok_injective hok) (by simp)
          obtain ⟨o1, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
          cases o1 with
          | none => exact absurd (Result.ok_injective hok) (by simp)
          | some imm =>
            obtain ⟨_, -, hok⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hok
            have e := Option.some.inj (Result.ok_injective hok); rw [← e] at hk1
            exact absurd hk1 (by simp [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_BS_START])
        have not_bs_match_tail : ∀ {b2 : Bool},
            (if b2 = true then
                if core.option.Option.is_none fail1 = true then do
                  let i4 ← lift (UScalar.cast .U64 lower_rt.BSM_GET_TAIL)
                  let imm1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U64) i4
                  let imm2 ← alloc.vec.Vec.push imm1 0#u64
                  let imm3 ← alloc.vec.Vec.push imm2 0#u64
                  ok (some (certcheck_mach.path_check.B_BS_MATCH, imm3, alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId))
                else do
                  let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref pa)
                    (core.option.Option.is_some fail1)
                  if b = true then do
                    let o1 ← certcheck_mach.path_check.prim_query_key op
                    match o1 with
                    | none => ok none
                    | some imm => do
                      let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone pa
                      ok (some (certcheck_mach.path_check.B_PRIM, imm, v))
                  else ok none
              else do
                let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref ds) op (alloc.vec.Vec.deref pa)
                  (core.option.Option.is_some fail1)
                if b = true then do
                  let o1 ← certcheck_mach.path_check.prim_query_key op
                  match o1 with
                  | none => ok none
                  | some imm => do
                    let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone pa
                    ok (some (certcheck_mach.path_check.B_PRIM, imm, v))
                else ok none) = ok (some key) → False := by
          intro b2 h2
          split at h2
          · split at h2
            · obtain ⟨_, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
              obtain ⟨_, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
              obtain ⟨_, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
              obtain ⟨_, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
              have e := Option.some.inj (Result.ok_injective h2); rw [← e] at hk1
              exact absurd hk1 (by simp [certcheck_mach.path_check.B_BS_MATCH, certcheck_mach.path_check.B_BS_START])
            · exact tail_ne rfl h2
          · exact tail_ne rfl h2
        have hok_bs_and_fail : op = .BsStartMatch ∧ fail1.isSome = true := by
          split at hkey
          · rename_i hbs_true
            have hop_eq : op = .BsStartMatch := by
              cases op <;> simp only [] at hbs <;> first
              | rfl
              | (exfalso; have := Result.ok_injective hbs; subst this; cases hbs_true)
            split at hkey
            · split at hkey
              · split at hkey
                · exact ⟨hop_eq, by simpa [core.option.Option.is_some] using ‹_›⟩
                · obtain ⟨b2, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
                  exact absurd hkey not_bs_match_tail
              · obtain ⟨b2, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
                split at hkey <;> exact absurd hkey (tail_ne rfl)
            · obtain ⟨b2, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
              split at hkey <;> exact absurd hkey (tail_ne rfl)
          · obtain ⟨b2, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
            exfalso
            split at hkey
            · split at hkey
              · split at hkey
                · split at hkey
                  · obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
                    obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
                    obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
                    obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
                    have e := Option.some.inj (Result.ok_injective hkey); rw [← e] at hk1
                    exact absurd hk1 (by simp [certcheck_mach.path_check.B_BS_MATCH, certcheck_mach.path_check.B_BS_START])
                  · exact tail_ne rfl hkey
                · exact tail_ne rfl hkey
              · exact tail_ne rfl hkey
            · exact tail_ne rfl hkey
        obtain ⟨hok_bs, hfail1⟩ := hok_bs_and_fail
        cases fail1 with
        | none => simp at hfail1
        | some t' =>
          subst hok_bs
          exact ⟨ds, pa, t', hins⟩
      all_goals
        first
        | exact absurd (Result.ok_injective hkey) (by simp)
        | (iterate 6 (try (rw [BeamcProofs.Ssa.bind_eq_ok] at hkey; obtain ⟨_, _, hkey⟩ := hkey))
           have e := Option.some.inj (Result.ok_injective hkey)
           rw [← e] at hk1
           dsimp only at hk1
           exact absurd hk1 (by
             first
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_ADD; decide)
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_SUB; decide)
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_MUL; decide)
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_CALL_DIRECT; decide)
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_CALL_BIF; decide)
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_CALL_APPLY; decide)
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_SEND; decide)
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_MAKE_FUN; decide)
             | (unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_CALL_FUN; decide)))

/-- **A raised row on an accepted path is a `CallBif` or `MapGetElements` with a failure edge** (when not a `CallDirect`). -/
theorem raised_callBif (hA : Accepted X pi ci ar0 w0) {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {hpc : pi.val < X.cert.cut.paths.val.length} {hpx : pi.val < X.cert.paths.val.length} {x' : WSt} {b' : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
      (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (h : RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z)
    (nbd : ∀ ds fn xs t, sb.instrs.val[z.2.2.2.1.val]? ≠ some (.CallDirect ds fn xs (some t)))
    (nbs : ∀ ds pa t, sb.instrs.val[z.2.2.2.1.val]? ≠ some (.Prim ds .BsStartMatch pa (some t))) :
    (∃ d m fn xs t, sb.instrs.val[z.2.2.2.1.val]? = some (.CallBif d m fn xs (some t))) ∨
      ∃ ds pa t, sb.instrs.val[z.2.2.2.1.val]? = some (.Prim ds .MapGetElements pa (some t)) := by
  rcases raised_call_exc hA hs h1 h2 h with hcb | ⟨ds, fn, xs, t, he, -⟩ | hmp | ⟨ds, pa, t, hbs⟩
  · exact .inl hcb
  · exact absurd he (nbd ds fn xs t)
  · exact .inr hmp
  · exact absurd hbs (nbs ds pa t)

/-- **A raised row's pair is no tail BIF's.** -/
theorem raised_ahead {c n : Nat} (hA : Accepted X pi ci ar0 w0) {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {hpc : pi.val < X.cert.cut.paths.val.length} {hpx : pi.val < X.cert.paths.val.length} {x' : WSt} {b' : Nat}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val]))
      (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (h : RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z) (L : LeftAt X c pi ci ar0 w0 n) :
    z.2.1.next_pair.val + 1 < n := by
  obtain ⟨_, _, _, hs', b2, sb2, arZ, psZ, hb2, hbif, sy2, hn, hne⟩ := L
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx (hne hpc)
  obtain ⟨x2, sb', _, _, z2, c2, r2, -, rfl, hk⟩ := row_of_sync sy2 hpc hpx (hne hpc) chE last nb
  obtain rfl : sb2 = sb' := Option.some.inj (hb2.symm.trans r2.hsb)
  have := raised_pair_le_tail h1 c2 chE last nb h2 h r2 hk hbif
  omega

private theorem mapGet_prim_query_key {imm1 : alloc.vec.Vec Std.U64}
    (ho1 : certcheck_mach.path_check.prim_query_key .MapGetElements = ok (some imm1)) :
    imm1.val[0]? = some 11#u64 := by
  unfold certcheck_mach.path_check.prim_query_key at ho1
  obtain ⟨⟨code, k1⟩, hk1, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
  obtain ⟨o2, -, ho1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ho1
  cases o2 with
  | none => simp at ho1
  | some _ =>
    have e3 := Option.some.inj (Result.ok_injective ho1)
    subst e3
    unfold encode.prim_key at hk1
    obtain ⟨⟨c1, p1⟩, hser, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
    have hc1 : c1 = 11#u32 := by
      unfold encode.serialize_prim at hser
      simp only [BeamcCore.CertCheck.ssa.prim_opcode, bind_ok,
        BeamcCore.CertCheck.ssa.PRIM_MAP_GET_ELEMENTS, Result.ok.injEq, Prod.mk.injEq] at hser
      exact hser.1.symm
    subst hc1
    obtain ⟨i1, hi1, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
    obtain ⟨k0, hk0, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
    obtain ⟨k2, hlp, hk1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk1
    obtain ⟨_, e2⟩ := Prod.mk.inj (Result.ok_injective hk1)
    subst e2
    have hi1' : i1 = 11#u64 := by
      have h' : UScalar.cast .U64 11#u32 = i1 := Result.ok_injective hi1
      rw [← h']
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]
      rfl
    subst hi1'
    have hk0' : k0.val = [11#u64] := by
      simpa using BeamcProofs.CertCheck.SubstMemo.vec_push_ok hk0
    have hpre : k0.val <+: k2.val := by
      unfold encode.prim_key_loop at hlp
      exact BeamcProofs.Opt.Escape.loop_success _ (fun s => k0.val <+: s.1.val)
        (fun r => k0.val <+: r.val)
        (fun ⟨a, idx⟩ ⟨a', idx'⟩ hp hb => by
          unfold encode.prim_key_loop.body at hb
          by_cases hlt : idx < p1.len
          · simp only [hlt, ite_true] at hb
            obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨a1, ha1, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            cases Result.ok_injective hb
            have := BeamcProofs.CertCheck.SubstMemo.vec_push_ok ha1
            exact hp.trans (by rw [this]; exact List.prefix_append _ _)
          · simp only [hlt, ite_false] at hb
            cases Result.ok_injective hb)
        (fun ⟨a, idx⟩ r hp hb => by
          unfold encode.prim_key_loop.body at hb
          by_cases hlt : idx < p1.len
          · simp only [hlt, ite_true] at hb
            obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            obtain ⟨_, -, hb⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hb
            cases Result.ok_injective hb
          · simp only [hlt, ite_false] at hb
            cases Result.ok_injective hb
            exact hp)
        (k0, 0#usize) k2 (List.prefix_refl _) hlp
    have h0 : k0.val[0]? = some 11#u64 := by simp [hk0']
    exact BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre h0

/-- The barrier key of a `MapGetElements` instruction has opcode `B_PRIM` and first immediate `11`. -/
theorem mapGet_barrier_key {ds pa edge key}
    (hkey : certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa edge) = ok (some key)) :
    key.1 = certcheck_mach.path_check.B_PRIM ∧ key.2.1.val[0]? = some 11#u64 := by
  have finish :
      (do
        let o1 ← certcheck_mach.path_check.prim_query_key .MapGetElements
        match o1 with
        | none => ok none
        | some imm1 => do
          let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone pa
          ok (some (certcheck_mach.path_check.B_PRIM, imm1, v))) = ok (some key) →
      key.1 = certcheck_mach.path_check.B_PRIM ∧ key.2.1.val[0]? = some 11#u64 := by
    intro hk
    obtain ⟨o1, ho1, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
    cases o1 with
    | none => exact absurd (Result.ok_injective hk) (by simp)
    | some imm1 =>
      obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
      have e := Option.some.inj (Result.ok_injective hk)
      rw [← e]
      exact ⟨rfl, mapGet_prim_query_key ho1⟩
  unfold certcheck_mach.path_check.barrier_key at hkey
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hkey
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
  split at h
  · exact finish h
  · exact absurd (Result.ok_injective h) (by simp)

/-- **A path whose row raised, at a call that returned, has lost its source** (`SRC-OFF`): `exc_decide` took the path's
decision with the call's first literal, `SetCC(Eq, r, THE_NON_VALUE)` true, and the word `r` is pinned to is another. A
fact of the checker alone: nothing of the run is asked but the pin. -/
def RaisedOff (X : CutCtx World) : Prop :=
  ∀ {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}, Accepted X pi ci ar0 w0 →
    ∀ {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
      {lits : certcheck_word.Lits}, TgtAt X pi ci ar0 w0 i y psT lits →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
      {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
      {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args},
    BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false) →
    certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
    ∀ npin : Nat → Option (BitVec 64),
    (∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] →
      ∃ w, npin r.val = some w ∧ w ≠ BeamcProofs.Sim.MachEv.theNonValue) →
    ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpx : pi.val < X.cert.paths.val.length) x' b' sb bu fr (z : BState),
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' →
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z →
      RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z → z.2.1.next_pair.val = psT.bars.val.length →
      (∀ ds pa t, sb.instrs.val[z.2.2.2.1.val]? ≠ some (.Prim ds .MapGetElements pa (some t))) →
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin

end BeamcProofs.CertCheck.CutWalk
