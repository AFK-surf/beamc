import BeamcProofs.CertCheck.SrcToNext
import BeamcProofs.CertCheck.WalkRecord
import BeamcProofs.CertCheck.CutInv0
import BeamcProofs.CertCheck.FinishBarrierWalk
import BeamcProofs.RouteB.Checker.OkEpoch

/-!
# The src walk's record at a sync point, and `Ok` at a barrier (EVENT-STEP; LV)

`src_sync_facts`: at a sync point of an accepted path the src walk's record still has the target's log
(`Log`: barriers and literals), its two pairing cursors agree, and its arena is a prefix of the walk's
last one. `tgt_rest`: that log is the one at the end of the target walk, which goes on from the
walk's current state (`WalkRecord.rtg_rest`).

`barrier_epochs`: when the target walk stops at a barrier, what the src walk's record says of the
barrier's epoch is what the target's holds there (`WalkRecord.litsAt_closed`, `litEp_closed`), and the
next barrier the src walk pairs is this one (`bar_final`). `ok_at_barrier`: so the run invariant `Ok`
holds there, from the completed epochs (`EpsOk`) and the current valuation (`epochOk_of_coh`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped denote valLane)
open BeamcProofs.SsaSym.Ext (absArena Log)
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.Walk (Facts CohAtW)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)

variable {World : Type}

/-! ## The src walk's side -/

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}

/-- **A row state of the accepted src walk** has an arena the walk's last one extends. -/
theorem row_fr {x xe : WSt} (ch : Relation.ReflTransGen (ContStep (walkBody f px pc)) x xe)
    {ye} (last : walkBody f px pc xe = ok (done ye)) (nb : ∀ e, xe.2.2.2.1 ≠ .Bad e) (z : BState)
    (b : Nat) (hg : x.2.2.2.2.2 = true)
    (hbk : (pc.f_blocks.val[x.2.2.2.2.1.val]?.map (·.val)) = some b)
    (hz : z = (x.1, x.2.1, x.2.2.1, 0#usize, none) ∨ ∃ sb bu fr, RowAt f px pc x b sb bu fr z) :
    Fr z.1 xe.1 := by
  rcases Relation.ReflTransGen.cases_head ch with rfl | ⟨x1, hs, rest⟩
  · exfalso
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
  · have nb1 := step_nb hs rest nb
    obtain ⟨ar, ps, w, out, bi, going⟩ := x
    obtain ⟨-, hbilt, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
    simp only at hbk hz hg
    obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, hnf, chR,
      stop, tl⟩, after⟩ := src_block_spec hblk nb1
    have hbb : bu.val = b := by
      rw [List.getElem?_eq_getElem hbi] at hbk
      simp only [Option.map_some, Option.some.injEq] at hbk
      rw [hbu]; exact hbk
    subst hbb
    have hzR : RowAt f px pc (ar, ps, w, out, bi, going) bu.val sb bu fr z := by
      rcases hz with rfl | ⟨sb', bu', fr', h⟩
      · exact ⟨hg, hbk, rfl, hsb, ⟨arm, harm, hfr⟩, .refl, rfl⟩
      · have e1 : bu' = bu := UScalar.eq_of_val_eq h.hbu
        have e2 : sb' = sb := Option.some.inj (h.hsb.symm.trans hsb)
        subst e1 e2
        obtain ⟨arm', ha', hf'⟩ := h.harm
        have e3 : arm' = arm := Option.some.inj (ha'.symm.trans harm)
        subst e3
        have e4 : fr' = fr := Result.ok_injective (hf'.symm.trans hfr)
        subst e4
        exact h
    have chz := rtg_to_last hzR.rows chR (blk_stop stop)
    refine ((rows_fr (rowFr _ _) chz).trans ?_).trans (walk_fr (rowFr _ _) (termFr _ _) rest nb)
    rcases tl with ⟨-, rfl, -, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, -⟩
    · exact Fr.refl _
    · exact termFr _ _ _ _ _ _ _ _ _ _ _ ht

/-- **The src walk's record at a sync point** where the accepted walk has a src block, or still
has a barrier to pair. -/
theorem src_sync_facts_of {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} {b0 b k : Nat} (hA : Accepted X pi ci ar0 w0)
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (h0 : psS0.next_bar.val = psS0.next_pair.val)
    (more : ∀ hpc : pi.val < X.cert.cut.paths.val.length, (X.cert.cut.paths.val[pi.val]).f_blocks.val = [] →
      psS.next_pair.val < psS0.bars.val.length) :
    ArOK X.linked arS ∧ arS0.nodes.val <+: arS.nodes.val ∧ Log psS = Log psS0 ∧
      psS.next_bar.val = psS.next_pair.val ∧ arS0.overflow = false ∧
      BeamcProofs.SsaSym.Ext.Held psS = BeamcProofs.SsaSym.Ext.Held psS0 := by
  obtain ⟨hpc, hpx, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  obtain ⟨hbar, -⟩ := hall nb
  have finE := fin_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  obtain ⟨_, _, ⟨he, -, -, -, rfl⟩ | ⟨arB, psB, wB, out, bi, chB, hbk, hpos⟩⟩ | ov := sy
  rotate_right
  · obtain ⟨_, _, -, -, hr, har, hps, -⟩ := src_over_end ov hwalk nb
    obtain ⟨biE, gE, chE, -⟩ := src_walk_trace hwalk nb hr.ne
    have hsyn : Sync2 psS0' psE := walk_cursors chE nb
    have g : Fr arS0' arE := walk_fr (rowFr _ _) (termFr _ _) chE nb
    rw [har, hps]
    have nov : arS0'.overflow = false := by
      cases hov : arS0'.overflow
      · rfl
      · have := g.1 hov
        rw [finE.1] at this; cases this
    exact ⟨finE, BeamcProofs.SsaSym.Ext.ext_prefix (g.2 finE.1 (by have := finE.2.1; omega)), hsyn.log,
      hsyn.2 h0, nov, hsyn.1⟩
  · exfalso
    have hp := src_walk_empty_ps hwalk he
    subst hp
    have : psE.next_bar.val = psE.bars.val.length := by rw [hbar]; rfl
    have := more hpc he
    omega
  · have hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ [] := by
      intro he
      rw [he] at hbk; simp at hbk
    obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
    have rest := rtg_to_last chB chE last
    -- up to the current block
    have pB : Sync2 psS0' psB ∧ Fr arS0' arB := by
      rcases Relation.ReflTransGen.cases_tail chB with e | ⟨x1, h1, hl⟩
      · simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        exact ⟨⟨rfl, id⟩, Fr.refl _⟩
      · have nbB := step_nb hl rest nb
        exact ⟨walk_cursors chB nbB, walk_fr (rowFr _ _) (termFr _ _) chB nbB⟩
    -- and its rows
    obtain ⟨pS, frE⟩ : (Sync2 psB psS ∧ Fr arB arS) ∧ Fr arS arE := by
      rcases hpos with ⟨rfl, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, hbu, hsb, harm, hfr, chR, rfl⟩
      · exact ⟨⟨⟨rfl, id⟩, Fr.refl _⟩,
          row_fr rest last nb (arS, psS, wB, 0#usize, none) b rfl hbk (.inl rfl)⟩
      · exact ⟨⟨rows_cursors chR (by simp), rows_fr (rowFr _ _) chR⟩,
          row_fr rest last nb (arS, psS, wS, kk, none) b rfl hbk
            (.inr ⟨sb, bu, fr, ⟨rfl, hbk, hbu, hsb, ⟨arm, harm, hfr⟩, chR, rfl⟩⟩)⟩
    have okS := arOK_down frE finE
    have hsyn := pB.1.trans pS.1
    have nov : arS0'.overflow = false := by
      cases hov : arS0'.overflow
      · rfl
      · have := (pB.2.trans pS.2).1 hov
        rw [okS.1] at this; cases this
    exact ⟨okS, BeamcProofs.SsaSym.Ext.ext_prefix ((pB.2.trans pS.2).2 okS.1 (by have := okS.2.1; omega)),
      hsyn.log, hsyn.2 h0, nov, hsyn.1⟩

/-- A src walk without blocks only grows the arena. -/
theorem src_walk_empty_fr {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (he : pc.f_blocks.val = []) : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar ar' := by
  have rf := BeamcProofs.RouteB.Checker.ArenaFrame.Fr.refl ar
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h; rw [← h.2.1]; exact rf
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h; rw [← h.2.1]; exact rf
  peel_bind h as ⟨_, start⟩
  peel_bind h as b with hemp
  have hb : b = true := by
    unfold alloc.vec.Vec.is_empty at hemp
    have := Result.ok_injective hemp
    rw [← this]; simp [he]
  subst hb
  rw [if_pos rfl, if_pos rfl] at h
  split at h
  · rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; rw [← h.2.1]; exact rf
    peel_bind h as ⟨params, ar1⟩ with hb
    have g := PathGrows.gt_block_params _ hb
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; rw [← h.2.1]; exact g)
  all_goals (ok_inj h; rw [← h.2.1]; exact rf)

/-- **SRC-TYPED**: at every sync point of an accepted path the src arena is typed: it grows into the arena the
walk ends in, which is (`EndFacts`). -/
theorem typed_of_accepted {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {b0 : Nat} (hA : Accepted X pi ci ar0 w0) :
    ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ b k arS psS,
      SrcSync X pi b0 arS0 psS0 wS0 b k arS psS →
      BeamcProofs.SsaSym.TypedOps X.f (BeamcProofs.SsaSym.Ext.absArena arS) := by
  intro arS0 psS0 wS0 hs b k arS psS sy
  obtain ⟨hpc, hpx, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  have hE := end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  suffices frE : Fr arS arE from (PathGrows.endFacts_down frE hE).2.2.1
  obtain ⟨_, _, ⟨he, -, -, rfl, rfl⟩ | ⟨arB, psB, wB, out, bi, chB, hbk, hpos⟩⟩ | ov := sy
  rotate_right
  · obtain ⟨_, _, -, -, -, har, -⟩ := src_over_end ov hwalk nb
    exact har ▸ Fr.refl arS
  · exact src_walk_empty_fr hwalk he
  · have hne : X.cert.cut.paths.val[pi.val].f_blocks.val ≠ [] := by
      intro he
      rw [he] at hbk; simp at hbk
    obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
    have rest := rtg_to_last chB chE last
    rcases hpos with ⟨rfl, rfl, rfl⟩ | ⟨wS, kk, sb, arm, fr, bu, hbu, hsb, harm, hfr, chR, rfl⟩
    · exact row_fr rest last nb (arS, psS, wB, 0#usize, none) b rfl hbk (.inl rfl)
    · exact row_fr rest last nb (arS, psS, wS, kk, none) b rfl hbk
        (.inr ⟨sb, bu, fr, ⟨rfl, hbk, hbu, hsb, ⟨arm, harm, hfr⟩, chR, rfl⟩⟩)

/-- **The src walk's record at a sync point** where the accepted walk still has a barrier to pair. -/
theorem src_sync_facts {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} {b0 b k : Nat} (hA : Accepted X pi ci ar0 w0)
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (h0 : psS0.next_bar.val = psS0.next_pair.val)
    (more : psS.next_pair.val < psS0.bars.val.length) :
    ArOK X.linked arS ∧ arS0.nodes.val <+: arS.nodes.val ∧ Log psS = Log psS0 ∧
      psS.next_bar.val = psS.next_pair.val :=
  let ⟨h1, h2, h3, h4, _⟩ := src_sync_facts_of hA hs sy h0 (fun _ _ => more)
  ⟨h1, h2, h3, h4⟩

/-- … and what `path` handed the src walk. -/
theorem src_sync_held {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} {b0 b k : Nat} (hA : Accepted X pi ci ar0 w0)
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (h0 : psS0.next_bar.val = psS0.next_pair.val)
    (more : psS.next_pair.val < psS0.bars.val.length) :
    BeamcProofs.SsaSym.Ext.Held psS = BeamcProofs.SsaSym.Ext.Held psS0 :=
  (src_sync_facts_of hA hs sy h0 (fun _ _ => more)).2.2.2.2.2

/-! ## The target walk's side -/

/-- `tgt_event` keeps the src walk's barrier cursor, step counter and seed. -/
theorem tgt_event_cursor {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {r}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev = ok r) :
    (r.2.2.2.1.next_bar, r.2.2.2.1.step, r.2.2.2.1.seed) = (ps.next_bar, ps.step, ps.seed) := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps,
      vsd, vlt, vals⟩ with h0
    have k : (i1, i4, vsd) = (ps.next_bar, ps.step, ps.seed) := by
      unfold certcheck_mach.path_check.tgt_event_loop0 at h0
      refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
        (fun r => (r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) =
          (ps.next_bar, ps.step, ps.seed)) (fun _ _ _ _ => trivial) ?_ _ _ trivial h0
      rintro ⟨v, k⟩ y - step
      unfold certcheck_mach.path_check.tgt_event_loop0.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as ⟨i1, v1⟩
        change (Std.bind _ _) = _ at step
        peel_bind step
        peel_bind step
        simp at step
      · rw [← ControlFlow.done.inj (Result.ok_injective step)]
    simp only [Prod.mk.injEq] at k
    obtain ⟨rfl, rfl, rfl⟩ := k
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar2, st1, cur1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as b1
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as l1
        peel_bind h as now
        peel_bind h as v12
        peel_bind h as v13
        rw [← Result.ok_injective h]
      · peel_bind h as now
        peel_bind h as now1
        peel_bind h as v11
        peel_bind h as v12
        rw [← Result.ok_injective h]
    · rw [← Result.ok_injective h]
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [← Result.ok_injective h]
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [← Result.ok_injective h]
  | Gc _ =>
    peel_bind h
    peel_bind h
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as i
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v1
    rw [← Result.ok_injective h]
  | End _ e => simp only at h; rw [← Result.ok_injective h]
  | Bad x => simp only at h; rw [← Result.ok_injective h]

theorem tgt_event_nextBar {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {r}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev = ok r) :
    r.2.2.2.1.next_bar = ps.next_bar := (Prod.mk.inj (tgt_event_cursor h)).1

/-- The target walk keeps the src walk's step counter. -/
theorem WalkRun.srcStep {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) : ps.step = ps0.step := by
  induction h with
  | refl => rfl
  | iter _ _ ih => exact ih
  | event _ ht ih => exact (Prod.mk.inj (Prod.mk.inj (tgt_event_cursor ht)).2).1.trans ih

theorem WalkRun.nextBar {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) : ps.next_bar = ps0.next_bar := by
  induction h with
  | refl => rfl
  | iter _ _ ih => exact ih
  | event _ ht ih => exact (tgt_event_nextBar ht).trans ih

/-- The target walk keeps the seed. -/
theorem WalkRun.seed {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) : ps.seed = ps0.seed := by
  induction h with
  | refl => rfl
  | iter _ _ ih => exact ih
  | event _ ht ih => exact (Prod.mk.inj (Prod.mk.inj (tgt_event_cursor ht)).2).2.trans ih

/-- The src walk starts with no seed. -/
theorem srcStart_seed {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) : psS0.seed.val = [] := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, tr, sp, ar4s, st2s, ps0, ar5, st3, ps, cur, tend, mem, ar6, st4,
    heap, st5, heap0, st0, st6, room, al, -, -, -, -, -, -, -, hasp, hloop, -, -, -, -, -, -, rfl⟩ := hs
  have hsd : ps0.seed.val = [] := by
    unfold certcheck_mach.path_check.apply_src_projs at hasp
    obtain ⟨⟨_, _, _⟩, -, hasp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hasp
    have e := Result.ok_injective hasp; simp only [Prod.mk.injEq] at e; obtain ⟨-, -, rfl⟩ := e
    rfl
  obtain ⟨n, stp, e, -, hw⟩ := path_loop1_walk hloop
  show ps.seed.val = []
  rw [WalkRun.seed hw, hsd]

/-- `tgt_event` preserves the record's stack bounds (`stack_lo`, `stack_hi`). -/
theorem tgt_event_stack {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {r}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev = ok r) :
    (r.2.2.2.1.stack_lo, r.2.2.2.1.stack_hi) = (ps.stack_lo, ps.stack_hi) := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps,
      vsd, vlt, vals⟩ with h0
    have k : (isLo, isHi) = (ps.stack_lo, ps.stack_hi) := by
      unfold certcheck_mach.path_check.tgt_event_loop0 at h0
      refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
        (fun r => (r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) =
          (ps.stack_lo, ps.stack_hi)) (fun _ _ _ _ => trivial) ?_ _ _ trivial h0
      rintro ⟨v, k⟩ y - step
      unfold certcheck_mach.path_check.tgt_event_loop0.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as ⟨i1, v1⟩
        change (Std.bind _ _) = _ at step
        peel_bind step
        peel_bind step
        simp at step
      · rw [← ControlFlow.done.inj (Result.ok_injective step)]
    simp only [Prod.mk.injEq] at k
    obtain ⟨rfl, rfl⟩ := k
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar2, st1, cur1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as b1
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as l1
        peel_bind h as now
        peel_bind h as v12
        peel_bind h as v13
        rw [← Result.ok_injective h]
      · peel_bind h as now
        peel_bind h as now1
        peel_bind h as v11
        peel_bind h as v12
        rw [← Result.ok_injective h]
    · rw [← Result.ok_injective h]
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [← Result.ok_injective h]
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [← Result.ok_injective h]
  | Gc _ =>
    peel_bind h
    peel_bind h
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as i
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v1
    rw [← Result.ok_injective h]
  | End _ e => simp only at h; rw [← Result.ok_injective h]
  | Bad x => simp only at h; rw [← Result.ok_injective h]

/-- The target walk keeps the record's stack bounds. -/
theorem WalkRun.stack {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) :
    ps.stack_lo = ps0.stack_lo ∧ ps.stack_hi = ps0.stack_hi := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | iter _ _ ih => exact ih
  | event _ ht ih =>
    have hs := tgt_event_stack ht
    exact ⟨(Prod.mk.inj hs).1.trans ih.1, (Prod.mk.inj hs).2.trans ih.2⟩

/-- The src walk starts with the ABI's stack bounds. -/
theorem srcStart_stack {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    psS0.stack_lo = X.abi.stack_lo ∧ psS0.stack_hi = X.abi.stack_hi := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, tr, sp, ar4s, st2s, ps0, ar5, st3, ps, cur, tend, mem, ar6, st4,
    heap, st5, heap0, st0, st6, room, al, -, -, -, -, -, -, -, hasp, hloop, -, -, -, -, -, -, rfl⟩ := hs
  obtain ⟨-, -, -, ⟨ws, hps0⟩⟩ := apply_src_projs_fields hasp
  obtain ⟨n, stp, e, -, hw⟩ := path_loop1_walk hloop
  obtain ⟨hlo, hhi⟩ := WalkRun.stack hw
  rw [hps0] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- `tgt_event` preserves the record's `lit_tuples`. -/
theorem tgt_event_lit_tuples {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {cur : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev} {r}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev = ok r) :
    r.2.2.2.1.lit_tuples = ps.lit_tuples := by
  unfold certcheck_mach.path_check.tgt_event at h
  cases ev with
  | Barrier step op imm args =>
    simp only at h
    peel_bind h as i
    peel_bind h as ss
    peel_bind h as nres
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, isLo, isHi, v11a, vmv, vps,
      vsd, vlt, vals⟩ with h0
    have k : vlt = ps.lit_tuples := by
      unfold certcheck_mach.path_check.tgt_event_loop0 at h0
      refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
        (fun r => r.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.lit_tuples)
        (fun _ _ _ _ => trivial) ?_ _ _ trivial h0
      rintro ⟨v, k⟩ y - step
      unfold certcheck_mach.path_check.tgt_event_loop0.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · peel_bind step as ⟨i1, v1⟩
        change (Std.bind _ _) = _ at step
        peel_bind step
        peel_bind step
        simp at step
      · rw [← ControlFlow.done.inj (Result.ok_injective step)]
    subst k
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨ar1, res⟩
    change (Std.bind _ _) = _ at h
    peel_bind h as prev
    change (Std.bind _ _) = _ at h
    peel_bind h as terms
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, ar2, st1, cur1⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h
      peel_bind h as b1
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · peel_bind h as l1
        peel_bind h as now
        peel_bind h as v12
        peel_bind h as v13
        rw [← Result.ok_injective h]
      · peel_bind h as now
        peel_bind h as now1
        peel_bind h as v11
        peel_bind h as v12
        rw [← Result.ok_injective h]
    · rw [← Result.ok_injective h]
  | Branch step cond taken =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [← Result.ok_injective h]
  | Fails step fails failed =>
    simp only at h
    peel_bind h as l
    peel_bind h as v
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [← Result.ok_injective h]
  | Gc _ =>
    peel_bind h
    peel_bind h
    peel_bind h as l
    peel_bind h as b
    peel_bind h as v
    peel_bind h as i
    peel_bind h as prev
    peel_bind h as now
    peel_bind h as v1
    rw [← Result.ok_injective h]
  | End _ e => simp only at h; rw [← Result.ok_injective h]
  | Bad x => simp only at h; rw [← Result.ok_injective h]

/-- The target walk keeps the record's `lit_tuples`. -/
theorem WalkRun.litTuples {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) :
    ps.lit_tuples = ps0.lit_tuples := by
  induction h with
  | refl => rfl
  | iter _ _ ih => exact ih
  | event _ ht ih => exact (tgt_event_lit_tuples ht).trans ih

/-- The src walk starts with the ABI's `lit_tuples`. -/
theorem srcStart_litTuples {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    psS0.lit_tuples = X.abi.lit_tuples := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, tr, sp, ar4s, st2s, ps0, ar5, st3, ps, cur,
    tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al, -, -, -, -, -, -, -, hasp, hloop, -, -, -, -, -, -, rfl⟩ := hs
  obtain ⟨-, -, -, ⟨ws, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  obtain ⟨n, stp, e, -, hw⟩ := path_loop1_walk hloop
  exact (WalkRun.litTuples hw).trans (by rw [hps0]; rfl)

/-- **The rest of the path's target walk**: from the walk's state `y` (index `i`) to its `End`, whose
record is the src walk's log. The record at `y` is well formed for `y`'s epoch (`RecOk`). -/
theorem tgt_rest (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    ∃ (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
      (arE : BeamcCore.Opt.ssa_sym.sym.Arena) (stE : certcheck_mach.MState)
      (curE : certcheck_mach.Cursor) (stp : Std.U32) (e : opt_verify.seg.SegEnd)
      (psE : certcheck_mach.path_check.P),
      Relation.ReflTransGen (MStep X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) (y, psT)
        ((arE, stE, curE, .End stp e, false), psE) ∧
      Log psS0 = Log psE ∧ arE.nodes.val <+: arS0.nodes.val ∧ RecOk y.2.1.epoch.val psT ∧
      psS0.next_bar.val = psS0.next_pair.val := by
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hw⟩ := ht
  obtain ⟨hpc', hpx', hsg', w1', ar3', st', stM', env', rd', lits', ar4', br', bf', tr', sp', ar4s', st2s', ps0', ar5, st3, ps, cur,
    tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al', hsr', hal', hpr', htr', hsm', hbf', hsp', hasp', hloop, hmem, hh1,
    hst0, hh2, hrm, rfl, rfl⟩ := hs
  obtain ⟨-, -, ⟨ts, tg, sz, hst2s⟩, ⟨ws, hps0⟩⟩ := apply_src_projs_fields hasp
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hsp] at hsp'; obtain rfl := Result.ok_injective hsp'
  rw [hasp] at hasp'
  have eap := Result.ok_injective hasp'
  simp only [Prod.mk.injEq] at eap
  obtain ⟨rfl, rfl, rfl⟩ := eap
  obtain ⟨n, stp, e, -, hw2⟩ := path_loop1_walk hloop
  obtain ⟨-, -, knp, -⟩ := WalkRun.keep hw2
  have knb := WalkRun.nextBar hw2
  have r1 := rtg_of_walkRun hw
  have hstM_ep : stM.epoch = st.epoch := by
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
    rw [hmf]
  obtain ⟨e1, -, he1, rk, -⟩ := run_rec R r1 (.inl hy) (e0 := st.epoch.val)
    (.inr ⟨.inl rfl, by dsimp only; rw [hst2s, hstM_ep]⟩)
    ⟨(fun x hx => by dsimp only at hx; rw [hps0] at hx; simp [startP] at hx),
     (fun x hx => by dsimp only at hx; rw [hps0] at hx; simp [startP] at hx),
     (by dsimp only; rw [hps0]; exact AliveRun.epoch_le hal)⟩
  have ee := he1.of_run hy
  simp only at ee
  subst ee
  refine ⟨hpc, hsg, _, _, _, stp, e, ps, rtg_rest r1 (rtg_of_walkRun hw2) end_stuck, rfl,
    heapRead_prefix hh1, rk, ?_⟩
  simp only
  rw [knp, knb, hps0]
  rfl

/-- **The finished record has every collection the walk has made so far.** -/
theorem gcs_sub (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hl : Log psS = Log psS0) :
    ∀ g ∈ psT.gc_epochs.val, g ∈ psS.gc_epochs.val := by
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, run, hlog, -, -, -⟩ := tgt_rest R ht hy hs
  have hl' := hl.trans hlog
  simp only [Prod.mk.injEq] at hl'
  rw [hl'.2.2.2.2.2.1]
  exact run_gcs run

/-! ## At a barrier -/

/-- **What the src walk's record says of the epoch a barrier closes**: the barrier is the record's next
unpaired one, its literals of the epoch are those the target walk holds there. -/
theorem barrier_epochs (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    st.epoch.val = y.2.1.epoch.val ∧ st2.epoch.val = st.epoch.val + 1 ∧
      (ar.nodes.val <+: ar2.nodes.val ∧ ar2.nodes.val <+: arS0.nodes.val) ∧
      psS0.next_bar.val = psS0.next_pair.val ∧
      (∃ res, psS0.bars.val[psT.bars.val.length]? =
        some { step, op, imm, args, results := res, epoch := st.epoch }) ∧
      ∀ psS, Log psS = Log psS0 →
        (∀ now, certcheck_mach.path_check.lits_at psS st.epoch = ok now → now.v.val = psT.lits.v.val) ∧
        (∀ stp lit pol, (stp, lit, pol, st.epoch) ∈ psS.lit_at.val → (lit, pol) ∈ psT.lits.v.val) ∧
        ∀ alv, certcheck_mach.path_check.alive_at psS st.epoch = ok alv →
          certcheck_mach.path_check.alive_at psT st.epoch = ok alv := by
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, run, hlog, preE, rk, hnb⟩ := tgt_rest R ht hy hs
  have hz : Relation.ReflTransGen (MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) (y, psT)
      ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps') :=
    (Relation.ReflTransGen.single (.iter hi)).tail (.event hte)
  have rest := rtg_rest hz run end_stuck
  -- the epochs at the stop and after the barrier
  have evz := iter_evEp R hi (.inr (fun k hk => by cases hk)) (.inr ⟨.inl hy, rfl⟩)
  have hep : st.epoch.val = y.2.1.epoch.val := by
    rcases evz with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact h
  obtain ⟨e1, le1, ev1, rk1, -⟩ := run_rec R hz (.inl rfl) (.inr ⟨.inl hy, rfl⟩) rk
  have he1 := ev1.of_run rfl
  simp only at he1
  cases tgt_event_rec R hte with
  | same _ nb _ _ => exact absurd rfl (nb _ _ _ _)
  | lit _ _ _ _ nb _ _ _ _ _ _ => exact absurd rfl (nb _ _ _ _)
  | barrier res L prev nw h1 h2 h3 h4 h5 _ hprev h6 =>
    obtain ⟨-, -, -, -, later⟩ := run_rec R rest (.inr (fun k hk => by cases hk)) ev1 rk1
    rw [← he1, h1] at later
    -- the arena before the barrier
    have g1 : ar.nodes.val <+: ar2.nodes.val := (tgt_event_grow (barGrows gcG) hte).1
    have g2 : ar2.nodes.val <+: arE.nodes.val := by
      have key : ∀ a b : RState, Relation.ReflTransGen (MStep X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) a b → Good b.1 →
          ∃ m, WalkRun X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) a.1 a.2 m b.1 b.2 := by
        intro a b h _
        induction h with
        | refl => exact ⟨0, .refl⟩
        | tail _ hs ih =>
          cases hs with
          | iter hi =>
            obtain ⟨m, hm⟩ := ih (.inl (iter_running hi))
            exact ⟨m + 1, .iter hm hi⟩
          | @event ar st cur ev ps ar2 st2 ps1 cur2 ht =>
            obtain ⟨m, hm⟩ := ih (.inr (by
              intro k hk
              subst hk
              unfold certcheck_mach.path_check.tgt_event at ht
              have e := Result.ok_injective ht
              simp only [Prod.mk.injEq] at e
              exact e.1.1))
            exact ⟨m, .event hm ht⟩
      obtain ⟨m, hm⟩ := key _ _ rest (.inr (fun k hk => by cases hk))
      exact (walkRun_grow R gcG (barGrows gcG) hm (.inr (fun k hk => by cases hk))).1
    refine ⟨hep, h1, ⟨g1, g2.trans preE⟩, hnb, ⟨res, ?_⟩, fun psS hl => ⟨?_, ?_, ?_⟩⟩
    · rw [show psS0.bars = psE.bars from congrArg (·.1) hlog]
      exact bar_final h5 later
    · intro now hn
      have hl' := hl.trans hlog
      simp only [Prod.mk.injEq] at hl'
      have sameL : certcheck_mach.path_check.lits_at psS st.epoch =
          certcheck_mach.path_check.lits_at psE st.epoch := by
        simp only [certcheck_mach.path_check.lits_at, hl'.2.1, hl'.2.2.2.1]
      rw [sameL] at hn
      exact litsAt_closed rfl h2 h3 later hn
    · intro stp1 lit pol hq
      have hl' := hl.trans hlog
      simp only [Prod.mk.injEq] at hl'
      rw [hl'.2.2.1] at hq
      exact litEp_closed hep (hep ▸ rk) h4 (hep ▸ later) hq
    · intro alv ha
      have hl' := hl.trans hlog
      simp only [Prod.mk.injEq] at hl'
      rw [BeamcProofs.RouteB.Cut.Word.alive_at_congr hl'.2.2.2.2.1] at ha
      rw [aliveAt_closed rfl h1 h6 later hprev ha]
      exact hprev

/-- **Closure of `B_PRIM` query barriers (`PrimBarBoolInv`)**: every barrier at index `< ps.next_bar`
that is a `B_PRIM` query (`imm[0] = 2` `IsFunctionArity`, or `imm[0] = 8` `HasMapFields`) with single
result `cond` resolving to `Node.Val v` in the final arena `arE` has `f.val_types[v] = some .Bool`. -/
def PrimBarBoolInv (f : BeamcCore.Opt.ssa.SsaFunction) (arE : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ (j : Nat) (b : certcheck_mach.path_check.Bar) (cond v : Std.U32),
    j < ps.next_bar.val →
    ps.bars.val[j]? = some b →
    b.op = certcheck_mach.path_check.B_PRIM →
    b.results.val = [cond] →
    (∃ h0 : 0 < b.imm.val.length,
      UScalar.cast .U32 b.imm.val[0] = 2#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 8#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 49#u32) →
    arE.nodes.val[cond.val]? = some (.Val v) →
    f.val_types.val[v.val]? = some .Bool

private theorem prim_key_head {op : BeamcCore.Opt.ssa.PrimOp} {code : Std.U32}
    {key : alloc.vec.Vec Std.U64} (h : encode.prim_key op = ok (code, key)) :
    ∃ h0 : 0 < key.val.length, key.val[0] = UScalar.cast .U64 code := by
  unfold encode.prim_key at h
  obtain ⟨⟨c, payload⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨k0, hk0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨k1, hk1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hi' : i = UScalar.cast .U64 c := by
    simp only [lift] at hi
    exact (Result.ok_injective hi).symm
  subst hi'
  have hk0' : k0.val = [UScalar.cast .U64 c] := by
    simpa [alloc.vec.Vec.new] using BeamcProofs.CertCheck.SubstMemo.vec_push_ok hk0
  have hpre : k0.val <+: k1.val := by
    have hloop : ∀ (p : alloc.vec.Vec Std.U8) (acc : alloc.vec.Vec Std.U64) (idx : Std.Usize)
        (res : alloc.vec.Vec Std.U64),
        encode.prim_key_loop p acc idx = ok res → acc.val <+: res.val := by
      intro p acc idx res hl
      unfold encode.prim_key_loop at hl
      refine BeamcProofs.Opt.Escape.loop_success _
        (fun s : alloc.vec.Vec Std.U64 × Std.Usize => acc.val <+: s.1.val)
        (fun r => acc.val <+: r.val)
        (fun s s' hI hs => ?_) (fun s r hI hs => ?_) _ _ (List.prefix_refl _) hl
      · obtain ⟨a, d⟩ := s
        change encode.prim_key_loop.body p a d = ok (cont s') at hs
        unfold encode.prim_key_loop.body at hs
        by_cases hlt : d < alloc.vec.Vec.len p
        · replace hs := BeamcProofs.SsaSym.Ext.iteP_t hlt hs
          obtain ⟨bt, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨u, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨a', ha', hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨d', -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          have e' := Result.ok_injective hs
          simp only [ControlFlow.cont.injEq] at e'
          subst e'
          exact hI.trans (by rw [BeamcProofs.CertCheck.SubstMemo.vec_push_ok ha']; exact List.prefix_append _ _)
        · replace hs := BeamcProofs.SsaSym.Ext.iteP_f hlt hs
          simp at hs
      · obtain ⟨a, d⟩ := s
        change encode.prim_key_loop.body p a d = ok (done r) at hs
        unfold encode.prim_key_loop.body at hs
        by_cases hlt : d < alloc.vec.Vec.len p
        · replace hs := BeamcProofs.SsaSym.Ext.iteP_t hlt hs
          obtain ⟨bt, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨u, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨a', -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          obtain ⟨d', -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
          simp at hs
        · replace hs := BeamcProofs.SsaSym.Ext.iteP_f hlt hs
          have e' := Result.ok_injective hs
          simp only [ControlFlow.done.injEq] at e'
          subst e'
          exact hI
    exact hloop payload k0 0#usize k1 hk1
  obtain ⟨tl, htl⟩ := hpre
  rw [hk0'] at htl
  rw [← htl]
  exact ⟨by simp, rfl⟩

private theorem vec_u64_eq_of_ne_false {a b : alloc.vec.Vec Std.U64}
    (h : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU64 a b = ok false) :
    a.val = b.val := by
  simp only [alloc.vec.partial_eq.PartialEqVec.ne] at h
  split at h
  · rename_i lengths
    change a.val.length = b.val.length at lengths
    have hfalse : ∀ {l : List (Std.U64 × Std.U64)},
        List.anyM (fun p : Std.U64 × Std.U64 =>
          liftFun2 core.cmp.impls.PartialEqU64.ne p.1 p.2) l = ok false →
        ∀ p ∈ l, p.1 = p.2 := by
      intro l hl
      induction l with
      | nil => intro _ hp; cases hp
      | cons hd tl ih =>
        simp only [List.anyM] at hl
        obtain ⟨b0, hb0, hl'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hl
        cases b0 with
        | true => simp [pure] at hl'
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hl'
          have hhd : hd.1 = hd.2 := by
            simp only [liftFun2, core.cmp.impls.PartialEqU64.ne, lift] at hb0
            have := Result.ok_injective hb0
            exact UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using this)
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hhd
          · exact ih hl' p hp'
    have pairs := hfalse h
    apply List.ext_getElem lengths
    intro i left right
    have member : (a.val[i], b.val[i]) ∈ a.val.zip b.val := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [List.length_zip]; omega, by simp⟩
    exact pairs _ member
  · simp at h

private theorem val_ty_is_bool_spec {f : BeamcCore.Opt.ssa.SsaFunction}
    {v : BeamcCore.Opt.ssa.ValId}
    (h : certcheck_mach.path_check.val_ty_is f v .Bool = ok true) :
    f.val_types.val[v.val]? = some .Bool := by
  unfold certcheck_mach.path_check.val_ty_is at h
  obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hlt : i < alloc.vec.Vec.len f.val_types
  swap
  · simp [hlt] at h
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨vt, hvt, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hi' : i.val = v.val := by
    have := congrArg UScalar.val (Result.ok_injective hi)
    exact (by simpa using this : v.val = i.val).symm
  obtain ⟨hlt', hget⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hvt
  have hvt' : vt = .Bool := by
    unfold ssa.ValType.Insts.CoreCmpPartialEqValType.eq at heq
    cases vt <;> first | rfl | (
      simp [read_discriminant, BeamcCore.Opt.ssa.ValType.read_discriminant] at heq)
  rw [show f.val_types.val[v.val]? = some f.val_types.val[i.val] by
    rw [← hi']; exact List.getElem?_eq_getElem hlt', ← hget, hvt']

private theorem barrier_prim_types_ok_fun_arity {f : BeamcCore.Opt.ssa.SsaFunction}
    {ins : BeamcCore.Opt.ssa.SsaInstr} {imm : alloc.vec.Vec Std.U64}
    {kargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hk : certcheck_mach.path_check.barrier_key ins = ok (some (certcheck_mach.path_check.B_PRIM, imm, kargs)))
    (hi2 : ∃ h0 : 0 < imm.val.length,
      UScalar.cast .U32 imm.val[0] = 2#u32 ∨ UScalar.cast .U32 imm.val[0] = 8#u32 ∨ UScalar.cast .U32 imm.val[0] = 49#u32)
    (hbt : certcheck_mach.path_check.barrier_prim_types_ok f ins = ok true) :
    ∃ dsts args d0,
      (ins = .Prim dsts .IsFunctionArity args none ∨ ins = .Prim dsts .HasMapFields args none ∨
        ins = .Prim dsts .NifStart args none) ∧
      dsts.val = [d0] ∧
      ((ins = .Prim dsts .IsFunctionArity args none ∨ ins = .Prim dsts .NifStart args none) →
        f.val_types.val[d0.val]? = some .Bool) ∧
      ∃ op, ins = .Prim dsts op args none ∧
        certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref dsts) op (alloc.vec.Vec.deref args) false = ok true := by
  have hprim : ∃ dsts op args exc, ins = .Prim dsts op args exc ∧
      certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref dsts) op (alloc.vec.Vec.deref args)
        (core.option.Option.is_some exc) = ok true ∧
      certcheck_mach.path_check.prim_query_key op = ok (some imm) := by
    unfold certcheck_mach.path_check.barrier_key at hk
    cases ins with
    | Prim dsts op args exc =>
      simp only at hk
      obtain ⟨bs, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
      have step_b2 : ∀ {b2 : Bool},
          (if b2 = true then do
            let i ← alloc.vec.Vec.push (alloc.vec.Vec.new U64) 22#u64
            let i1 ← alloc.vec.Vec.push i 0#u64
            let i2 ← alloc.vec.Vec.push i1 0#u64
            ok (some (certcheck_mach.path_check.B_BS_MATCH, i2, alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId))
          else do
            let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref dsts) op (alloc.vec.Vec.deref args)
              (core.option.Option.is_some exc)
            if b = true then do
              let o ← certcheck_mach.path_check.prim_query_key op
              match o with
              | none => ok none
              | some imm' => do
                let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone args
                ok (some (certcheck_mach.path_check.B_PRIM, imm', v))
            else ok none) = ok (some (certcheck_mach.path_check.B_PRIM, imm, kargs)) →
          ∃ imm' , certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref dsts) op (alloc.vec.Vec.deref args)
              (core.option.Option.is_some exc) = ok true ∧
            certcheck_mach.path_check.prim_query_key op = ok (some imm') ∧ imm' = imm := by
        intro b2 hk2
        cases b2 with
        | true =>
          simp only [↓reduceIte] at hk2
          repeat (rw [BeamcProofs.Ssa.bind_eq_ok] at hk2; obtain ⟨_, -, hk2⟩ := hk2)
          have e := Result.ok_injective hk2; simp only [Option.some.injEq, Prod.mk.injEq] at e
          exact absurd e.1 (by unfold certcheck_mach.path_check.B_BS_MATCH certcheck_mach.path_check.B_PRIM; decide)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hk2
          obtain ⟨b, hb, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk2
          cases b with
          | false => simp at hk2
          | true =>
            simp only [↓reduceIte] at hk2
            obtain ⟨o, ho, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk2
            cases o with
            | none => simp at hk2
            | some imm' =>
              simp only at hk2
              obtain ⟨v, -, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk2
              have e := Result.ok_injective hk2
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              exact ⟨imm', hb, ho, e.2.1⟩
      have after_bs : ∀ (hrest : _), _ := fun hrest => by
        obtain ⟨b2, -, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrest
        obtain ⟨imm', hb, ho, rfl⟩ := step_b2 hk2
        exact ⟨dsts, op, args, exc, rfl, hb, ho⟩
      cases bs with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hk
        exact after_bs hk
      | true =>
        simp only [↓reduceIte] at hk
        by_cases h1 : alloc.vec.Vec.len dsts = 1#usize
        · simp only [h1, ↓reduceIte] at hk
          by_cases h2 : alloc.vec.Vec.len args = 1#usize
          · simp only [h2, ↓reduceIte] at hk
            by_cases h3 : core.option.Option.is_some exc = true
            · simp only [h3, ↓reduceIte] at hk
              obtain ⟨_, -, hk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk
              have e := Result.ok_injective hk; simp only [Option.some.injEq, Prod.mk.injEq] at e
              exact absurd e.1 (by unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_PRIM; decide)
            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hk
              exact after_bs hk
          · simp only [h2, ↓reduceIte] at hk
            exact after_bs hk
        · simp only [h1, ↓reduceIte] at hk
          exact after_bs hk
    | _ =>
      all_goals try simp at hk
      all_goals (
        repeat (rw [BeamcProofs.Ssa.bind_eq_ok] at hk; obtain ⟨_, -, hk⟩ := hk)
        have hres := Result.ok_injective hk
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        exact absurd hres.1 (by
          unfold certcheck_mach.path_check.B_PRIM
          first
          | (unfold certcheck_mach.path_check.B_ADD; decide)
          | (unfold certcheck_mach.path_check.B_SUB; decide)
          | (unfold certcheck_mach.path_check.B_MUL; decide)
          | (unfold certcheck_mach.path_check.B_CALL_DIRECT; decide)
          | (unfold certcheck_mach.path_check.B_CALL_BIF; decide)
          | (unfold certcheck_mach.path_check.B_CALL_APPLY; decide)
          | (unfold certcheck_mach.path_check.B_SEND; decide)
          | (unfold certcheck_mach.path_check.B_MAKE_FUN; decide)
          | (unfold certcheck_mach.path_check.B_CALL_FUN; decide)))
  obtain ⟨dsts, op, args, exc, rfl, hdefs, hqk⟩ := hprim
  unfold certcheck_mach.path_check.prim_query_key at hqk
  obtain ⟨⟨code, key⟩, hpk, hqk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hqk
  obtain ⟨o, ho, hqk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hqk
  cases o with
  | none => simp at hqk
  | some r =>
    have heq : key = imm := Option.some.inj (Result.ok_injective hqk)
    subst heq
    obtain ⟨h0, hhead⟩ := prim_key_head hpk
    obtain ⟨h0', hc2⟩ := hi2
    have hok := BeamcProofs.SsaSym.Ext.prim_row_ok ho r rfl
    have hcode : code = 2#u32 ∨ code = 8#u32 ∨ code = 49#u32 := by
      rcases hc2 with hc2 | hc8 | hc49
      · left
        have : UScalar.cast .U32 (UScalar.cast .U64 code) = 2#u32 := by rw [← hhead, hc2]
        rcases hok.2.2 with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
        · exact hc
        all_goals (subst hc; simp at this)
      · right; left
        have : UScalar.cast .U32 (UScalar.cast .U64 code) = 8#u32 := by rw [← hhead, hc8]
        rcases hok.2.2 with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
        · subst hc; simp at this
        · exact hc
        all_goals (subst hc; simp at this)
      · right; right
        have : UScalar.cast .U32 (UScalar.cast .U64 code) = 49#u32 := by rw [← hhead, hc49]
        rcases hok.2.2 with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
        · subst hc; simp at this
        · subst hc; simp at this
        · subst hc; simp at this
        · subst hc; simp at this
        · subst hc; simp at this
        · subst hc; simp at this
        · subst hc; simp at this
        · subst hc; simp at this
        · exact hc
    rcases hcode with hcode | hcode | hcode
    · have hop : op = .IsFunctionArity := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).1 hcode
      subst hop
      have hexc : exc = none := by
        cases exc with
        | none => rfl
        | some _ =>
          have := (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hdefs).1 rfl
          cases this
      subst hexc
      have hlen : dsts.val.length = 1 := by
        rcases (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hdefs).2 with ⟨-, hl⟩ | ⟨hx, -⟩ | ⟨⟨_, _, _, hx⟩, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
        · simpa [BeamcProofs.Ssa.deref_val] using hl
        all_goals cases hx
      unfold certcheck_mach.path_check.barrier_prim_types_ok at hbt
      have hfun : certcheck_mach.path_check.fun_arity_types_ok f (.Prim dsts .IsFunctionArity args none) = ok true := by
        simpa [bind_ok] using hbt
      unfold certcheck_mach.path_check.fun_arity_types_ok at hfun
      simp only at hfun
      split at hfun
      · split at hfun
        · obtain ⟨d0, hd0, hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
          obtain ⟨bt, hbt1, hfun⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hfun
          cases bt with
          | false => simp at hfun
          | true =>
            obtain ⟨hlt0, hg0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hd0
            have hdv : dsts.val = [d0] := by
              cases hlst : dsts.val with
              | nil => simp [hlst] at hlen
              | cons x xs =>
                cases xs with
                | cons _ _ => simp [hlst] at hlen
                | nil =>
                  have : x = d0 := by
                    have : dsts.val[0] = d0 := hg0.symm
                    simp [hlst] at this
                    exact this
                  subst this; rfl
            exact ⟨dsts, args, d0, .inl rfl, hdv, fun _ => val_ty_is_bool_spec hbt1, _, rfl, hdefs⟩
        · simp at hfun
      · simp at hfun
    · have hop : op = .HasMapFields := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).2.1 hcode
      subst hop
      have hexc : exc = none := by
        cases exc with
        | none => rfl
        | some _ =>
          have := (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hdefs).1 rfl
          cases this
      subst hexc
      have hlen : dsts.val.length = 1 := by
        rcases (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hdefs).2 with ⟨hx, -⟩ | ⟨-, hl⟩ | ⟨⟨_, _, _, hx⟩, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
        · cases hx
        · simpa [BeamcProofs.Ssa.deref_val] using hl
        all_goals cases hx
      obtain ⟨d0, hdv⟩ : ∃ d0, dsts.val = [d0] := by
        cases hlst : dsts.val with
        | nil => simp [hlst] at hlen
        | cons x xs =>
          cases xs with
          | cons _ _ => simp [hlst] at hlen
          | nil => exact ⟨x, rfl⟩
      exact ⟨dsts, args, d0, .inr (.inl rfl), hdv, (fun he => by rcases he with he | he <;> cases he), _, rfl, hdefs⟩
    · have hop : op = .NifStart := (BeamcProofs.SsaSym.Ext.prim_key_admitted hpk).2.2.2.2.2.2.2.2 hcode
      subst hop
      have hexc : exc = none := by
        cases exc with
        | none => rfl
        | some _ =>
          have := (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hdefs).1 rfl
          cases this
      subst hexc
      have hlen : dsts.val.length = 1 := by
        rcases (BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hdefs).2 with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨⟨_, _, _, hx⟩, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨-, hl⟩
        · cases hx
        · cases hx
        · cases hx
        · cases hx
        · cases hx
        · cases hx
        · cases hx
        · cases hx
        · simpa [BeamcProofs.Ssa.deref_val] using hl
      unfold certcheck_mach.path_check.barrier_prim_types_ok at hbt
      have hnif : certcheck_mach.path_check.nif_start_types_ok f (.Prim dsts .NifStart args none) = ok true := by
        simpa [bind_ok] using hbt
      unfold certcheck_mach.path_check.nif_start_types_ok at hnif
      simp only at hnif
      split at hnif
      · split at hnif
        · obtain ⟨d0, hd0, hnif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnif
          obtain ⟨bt, hbt1, hnif⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hnif
          cases bt with
          | false => simp at hnif
          | true =>
            obtain ⟨hlt0, hg0⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hd0
            have hdv : dsts.val = [d0] := by
              cases hlst : dsts.val with
              | nil => simp [hlst] at hlen
              | cons x xs =>
                cases xs with
                | cons _ _ => simp [hlst] at hlen
                | nil =>
                  have : x = d0 := by
                    have : dsts.val[0] = d0 := hg0.symm
                    simp [hlst] at this
                    exact this
                  subst this; rfl
            exact ⟨dsts, args, d0, .inr (.inr rfl), hdv, fun _ => val_ty_is_bool_spec hbt1, _, rfl, hdefs⟩
        · simp at hnif
      · simp at hnif

private theorem pair_barrier_bar_spec {ar ar1 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps1 : certcheck_mach.path_check.P} {code : Std.U32}
    {imm : alloc.vec.Vec Std.U64} {kargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32}
    (hp : certcheck_mach.path_check.pair_barrier ar f px ps (code, imm, kargs) w = ok (some r, ar1, ps1, w1)) :
    ∃ bar : certcheck_mach.path_check.Bar,
      ps.bars.val[ps.next_bar.val]? = some bar ∧
      bar.op = code ∧ bar.imm.val = imm.val ∧ bar.results = r ∧
      ps1.bars = ps.bars ∧ ps1.next_bar.val = ps.next_bar.val + 1 := by
  unfold certcheck_mach.path_check.pair_barrier at hp
  dsimp only at hp
  split at hp
  · simp at hp
  split at hp
  · simp at hp
  obtain ⟨⟨ts, ss⟩, -, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
  obtain ⟨bar, hbar, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
  split at hp
  · simp at hp
  split at hp
  · simp at hp
  simp only [uncurry_apply_pair] at hp
  split at hp
  · simp at hp
  rename_i c5
  have hop : bar.op = code := UScalar.eq_of_val_eq (by simpa using c5)
  obtain ⟨bne_imm, hbne, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
  cases bne_imm with
  | true => simp at hp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hp
    have himm : bar.imm.val = imm.val := vec_u64_eq_of_ne_false hbne
    obtain ⟨i5, -, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
    obtain ⟨i6, -, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
    split at hp
    · simp at hp
    obtain ⟨⟨b1, ar1', w1'⟩, -, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
    cases b1 with
    | false => simp at hp
    | true =>
      obtain ⟨res, hres, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
      obtain ⟨i7, hi7, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
      obtain ⟨i8, -, hp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hp
      have e := Result.ok_injective hp
      simp only [Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨hlt, hg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbar
      have hres' : res = bar.results := by
        unfold alloc.vec.CloneVec.clone at hres
        obtain ⟨s, hs, hres⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hres
        have sp := Slice.clone_spec (clone := liftFun1 core.clone.impls.CloneU32.clone) (s := bar.results.slice) (fun _ _ => rfl)
        rw [hs] at sp
        have hs' := (Aeneas.Std.WP.spec_ok _).mp sp
        subst hs'
        have := Result.ok_injective hres
        subst this
        rfl
      have hi7' : i7.val = ps.next_bar.val + 1 := by
        have := UScalar.add_equiv ps.next_bar 1#usize
        rw [hi7] at this; simpa using this.2.1
      exact ⟨bar, by rw [List.getElem?_eq_getElem hlt, hg], hop, himm, hres'.symm, rfl, hi7'⟩

private theorem instr_sym_ext_prim_unsupported {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {dsts pargs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {op : BeamcCore.Opt.ssa.PrimOp} {fl : Option BeamcCore.Opt.ssa.BlockId} {args : Slice Std.U32}
    {s : BeamcCore.Opt.ssa_sym.ssa.InstrSym}
    (hop : op = .IsFunctionArity ∨ op = .HasMapFields ∨ (∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∨
      op = .MapGetElements ∨ op = .MapPutAssoc ∨ op = .MapPutExact ∨ op = .GetException ∨ op = .ReRaise ∨
      op = .NifStart)
    (h : BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext ar f (.Prim dsts op pargs fl) args = ok (s, ar')) :
    s.kind = .Unsupported := by
  have hun : ∀ {k : BeamcCore.Opt.ssa_sym.ssa.Kind},
      (do let r ← BeamcCore.CertCheck.ssa_sym.ssa.other k; ok (r, ar)) = ok (s, ar') →
      s.kind = k := by
    intro k hk
    unfold BeamcCore.CertCheck.ssa_sym.ssa.other at hk
    simp only [bind_ok] at hk
    have := congrArg (fun p : BeamcCore.Opt.ssa_sym.ssa.InstrSym × BeamcCore.Opt.ssa_sym.sym.Arena => p.1.kind)
      (Result.ok_injective hk)
    exact this.symm
  rcases hop with rfl | rfl | ⟨sz, idxs, ip, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym_ext at h
     simp only [ite_self] at h
     unfold BeamcCore.CertCheck.ssa_sym.ssa.instr_sym at h
     dsimp only at h
     repeat' (first
       | exact hun h
       | (split at h)
       | (obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h)
       | (dsimp only at h)))

private theorem src_row_barrier_prim_bool {ar ar' arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {bar : certcheck_mach.path_check.Bar} {cond v : Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (pair : ps'.next_bar.val ≠ ps.next_bar.val)
    (hbar : ps.bars.val[ps.next_bar.val]? = some bar)
    (hop : bar.op = certcheck_mach.path_check.B_PRIM)
    (hres : bar.results.val = [cond])
    (himm : ∃ h0 : 0 < bar.imm.val.length,
      UScalar.cast .U32 bar.imm.val[0] = 2#u32 ∨ UScalar.cast .U32 bar.imm.val[0] = 8#u32 ∨ UScalar.cast .U32 bar.imm.val[0] = 49#u32)
    (hfr : ∀ a, BeamcProofs.RouteB.Checker.ArenaFrame.Fr a ar' → a.nodes.val <+: arE.nodes.val)
    (hvE : arE.nodes.val[cond.val]? = some (.Val v)) :
    f.val_types.val[v.val]? = some .Bool := by
  have htail : ∃ ins args ar1,
      certcheck_mach.path_check.srcTail ar1 f px ps ins args false w = ok (.Next, ar', ps', w') := by
    rcases BeamcProofs.SsaSym.Ext.src_row_tail h with ht | ⟨-, dst, m_at, f_at, bargs, exc, args, ar1, hcba⟩
    · exact ht
    · exfalso
      obtain ⟨-, -, b', -, -, -, -, hb', -, -, hbop', -⟩ :=
        BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcba
      rw [hbar] at hb'
      cases hb'
      rw [hop] at hbop'
      exact absurd hbop' (by unfold certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_CALL_APPLY; decide)
  obtain ⟨ins, args, ar1, ht⟩ := htail
  have hne_pair : ps'.next_pair ≠ ps.next_pair := by
    have hc := BeamcProofs.SsaSym.Ext.srcTail_pair ht
    intro hp; apply pair
    rcases hc.2 with ⟨_, hb⟩ | ⟨hp1, _⟩
    · rw [hb]
    · rw [hp] at hp1; omega
  obtain ⟨-, s3, ar2, hin, -, hbn⟩ := BeamcProofs.SsaSym.Ext.srcTail_barrier ht hne_pair
  have hbn_k : s3.kind = .Raising ∨ s3.kind = .Effect := by
    rcases hbn with ⟨hk, -⟩ | ⟨hk, -⟩ <;> exact hk
  have hchk : ∀ {key ps1 ar3 r w1},
      certcheck_mach.path_check.barrier_prim_types_ok f ins = ok true →
      certcheck_mach.path_check.barrier_key ins = ok (some key) →
      certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) →
      certcheck_mach.path_check.results_are_dsts ar3 (alloc.vec.Vec.deref s3.defs) (alloc.vec.Vec.deref r) = ok true →
      BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar3 ar' →
      f.val_types.val[v.val]? = some .Bool := by
    intro key ps1 ar3 r w1 hbt hk hp hdsts hfr3
    rcases key with ⟨code, imm, kargs⟩
    obtain ⟨bar', hbar', hcode, himm', hres', -, -⟩ := pair_barrier_bar_spec hp
    rw [hbar] at hbar'; cases hbar'
    rw [hop] at hcode; subst hcode
    have hi2 : ∃ h0 : 0 < imm.val.length,
        UScalar.cast .U32 imm.val[0] = 2#u32 ∨ UScalar.cast .U32 imm.val[0] = 8#u32 ∨ UScalar.cast .U32 imm.val[0] = 49#u32 := by
      obtain ⟨h0, h2⟩ := himm
      refine ⟨by rw [← himm']; exact h0, ?_⟩
      simpa [himm'] using h2
    obtain ⟨dsts, pargs, d0, hins, hdv, hty_ifa, op, hprim, hpd⟩ :=
      barrier_prim_types_ok_fun_arity hk hi2 hbt
    rcases hins with rfl | rfl | rfl
    · have hty := hty_ifa (.inl rfl)
      cases hprim
      have hd0 : (s3.defs.val.map (·.1))[0]? = some d0 := by
        have hmap : s3.defs.val.map (·.1) = dsts.val := by
          unfold certcheck_mach.path_check.instr_sym at hin
          simp only [bind_ok] at hin
          obtain ⟨bp, hbp, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
          have hbt_p : bp = true := Result.ok_injective (hbp.symm.trans (by simpa [core.option.Option.is_some] using hpd))
          subst hbt_p
          simp only [↓reduceIte] at hin
          obtain ⟨bm, -, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
          cases bm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hin
            have hku := instr_sym_ext_prim_unsupported (.inl rfl) hin
            rcases hbn_k with hk1 | hk1 <;> rw [hku] at hk1 <;> cases hk1
          | true =>
            simp only [↓reduceIte] at hin
            obtain ⟨vv, hvv, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
            have e := Prod.mk.inj (Result.ok_injective hin)
            rw [← e.1]
            have hcomp : ((fun x : BeamcCore.Opt.ssa.ValId × Std.U32 => x.1) ∘
                fun x : BeamcCore.Opt.ssa.ValId => (x, BeamcCore.CertCheck.ssa_sym.sym.NONE)) = id := rfl
            simp [BeamcProofs.SsaSym.Ext.unnamed_defs_ok hvv, BeamcProofs.Ssa.deref_val, hcomp]
        rw [hmap, hdv]; rfl
      have hcond : r.val[0]? = some cond := by rw [← hres', hres]; rfl
      have hval3 : ar3.nodes.val[cond.val]? = some (.Val d0) :=
        BeamcProofs.SsaSym.Ext.results_are_dsts_at hdsts 0
          (by rw [BeamcProofs.Ssa.deref_val]; exact hd0)
          (by rw [BeamcProofs.Ssa.deref_val]; exact hcond)
      have hvalE : arE.nodes.val[cond.val]? = some (.Val d0) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? (hfr ar3 hfr3) hval3
      rw [hvalE] at hvE; cases hvE
      exact hty
    · cases hprim
      have ⟨hmap_ok, hty⟩ :
          s3.defs.val.map (·.1) = dsts.val ∧ f.val_types.val[d0.val]? = some .Bool := by
        unfold certcheck_mach.path_check.instr_sym at hin
        simp only [bind_ok] at hin
        obtain ⟨bp, hbp, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
        have hbt_p : bp = true := Result.ok_injective (hbp.symm.trans hpd)
        subst hbt_p
        simp only [↓reduceIte] at hin
        obtain ⟨bm, hbm, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
        cases bm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hin
          have hku := instr_sym_ext_prim_unsupported (.inr (.inl rfl)) hin
          rcases hbn_k with hk1 | hk1 <;> rw [hku] at hk1 <;> cases hk1
        | true =>
          simp only [↓reduceIte] at hin
          obtain ⟨vv, hvv, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
          have e := Prod.mk.inj (Result.ok_injective hin)
          have hbool := (BeamcProofs.SsaSym.Ext.map_prim_args_ok_sound hbm (.inl rfl)).2 rfl d0
            (by simp [BeamcProofs.Ssa.deref_val, hdv])
          refine ⟨?_, hbool⟩
          rw [← e.1]
          have hcomp : ((fun x : BeamcCore.Opt.ssa.ValId × Std.U32 => x.1) ∘
              fun x : BeamcCore.Opt.ssa.ValId => (x, BeamcCore.CertCheck.ssa_sym.sym.NONE)) = id := rfl
          simp [BeamcProofs.SsaSym.Ext.unnamed_defs_ok hvv, BeamcProofs.Ssa.deref_val, hcomp]
      have hd0 : (s3.defs.val.map (·.1))[0]? = some d0 := by rw [hmap_ok, hdv]; rfl
      have hcond : r.val[0]? = some cond := by rw [← hres', hres]; rfl
      have hval3 : ar3.nodes.val[cond.val]? = some (.Val d0) :=
        BeamcProofs.SsaSym.Ext.results_are_dsts_at hdsts 0
          (by rw [BeamcProofs.Ssa.deref_val]; exact hd0)
          (by rw [BeamcProofs.Ssa.deref_val]; exact hcond)
      have hvalE : arE.nodes.val[cond.val]? = some (.Val d0) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? (hfr ar3 hfr3) hval3
      rw [hvalE] at hvE; cases hvE
      exact hty
    · cases hprim
      have hd0 : (s3.defs.val.map (·.1))[0]? = some d0 := by
        have hmap : s3.defs.val.map (·.1) = dsts.val := by
          unfold certcheck_mach.path_check.instr_sym at hin
          simp only [bind_ok] at hin
          obtain ⟨bp, hbp, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
          have hbt_p : bp = true := Result.ok_injective (hbp.symm.trans (by simpa [core.option.Option.is_some] using hpd))
          subst hbt_p
          simp only [↓reduceIte] at hin
          obtain ⟨bm, -, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
          cases bm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hin
            have hku := instr_sym_ext_prim_unsupported
              (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))) hin
            rcases hbn_k with hk1 | hk1 <;> rw [hku] at hk1 <;> cases hk1
          | true =>
            simp only [↓reduceIte] at hin
            obtain ⟨vv, hvv, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
            have e := Prod.mk.inj (Result.ok_injective hin)
            rw [← e.1]
            have hcomp : ((fun x : BeamcCore.Opt.ssa.ValId × Std.U32 => x.1) ∘
                fun x : BeamcCore.Opt.ssa.ValId => (x, BeamcCore.CertCheck.ssa_sym.sym.NONE)) = id := rfl
            simp [BeamcProofs.SsaSym.Ext.unnamed_defs_ok hvv, BeamcProofs.Ssa.deref_val, hcomp]
        rw [hmap, hdv]; rfl
      have hcond : r.val[0]? = some cond := by rw [← hres', hres]; rfl
      have hval3 : ar3.nodes.val[cond.val]? = some (.Val d0) :=
        BeamcProofs.SsaSym.Ext.results_are_dsts_at hdsts 0
          (by rw [BeamcProofs.Ssa.deref_val]; exact hd0)
          (by rw [BeamcProofs.Ssa.deref_val]; exact hcond)
      have hvalE : arE.nodes.val[cond.val]? = some (.Val d0) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? (hfr ar3 hfr3) hval3
      rw [hvalE] at hvE; cases hvE
      exact hty_ifa (.inr rfl)
  have hbo : ∀ {key ps1 ar3 r w1 handler},
      certcheck_mach.path_check.barrier_prim_types_ok f ins = ok true →
      certcheck_mach.path_check.barrier_key ins = ok (some key) →
      certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1) →
      certcheck_mach.path_check.exit_block s3.exit = ok handler →
      certcheck_mach.path_check.is_prim_branch_only key.1 handler = ok false := by
    intro key ps1 ar3 r w1 handler hbt hk hp hex
    rcases key with ⟨code, imm, kargs⟩
    obtain ⟨bar', hbar', hcode, himm', -, -, -⟩ := pair_barrier_bar_spec hp
    rw [hbar] at hbar'; cases hbar'
    rw [hop] at hcode; subst hcode
    have hi2 : ∃ h0 : 0 < imm.val.length,
        UScalar.cast .U32 imm.val[0] = 2#u32 ∨ UScalar.cast .U32 imm.val[0] = 8#u32 ∨ UScalar.cast .U32 imm.val[0] = 49#u32 := by
      obtain ⟨h0, h2⟩ := himm
      exact ⟨by rw [← himm']; exact h0, by simpa [himm'] using h2⟩
    obtain ⟨dsts, pargs, d0, hins, -, -, op, hprim, hpd⟩ :=
      barrier_prim_types_ok_fun_arity hk hi2 hbt
    have hexit : s3.exit = none := by
      rcases hins with rfl | rfl | rfl <;> (
        cases hprim
        unfold certcheck_mach.path_check.instr_sym at hin
        simp only [bind_ok] at hin
        obtain ⟨bp, hbp, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
        have hbt_p : bp = true := Result.ok_injective (hbp.symm.trans hpd)
        subst hbt_p
        simp only [↓reduceIte] at hin
        obtain ⟨bm, -, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
        cases bm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hin
          have hku := instr_sym_ext_prim_unsupported
            (by first | exact .inl rfl | exact .inr (.inl rfl) |
              exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))) hin
          rcases hbn_k with hk1 | hk1 <;> rw [hku] at hk1 <;> cases hk1
        | true =>
          simp only [↓reduceIte] at hin
          obtain ⟨vv, -, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
          have e := Prod.mk.inj (Result.ok_injective hin)
          rw [← e.1])
    rw [hexit] at hex
    have hh : handler = ssa_sym.sym.NONE := (Result.ok_injective hex).symm
    subst hh
    simp [certcheck_mach.path_check.is_prim_branch_only]
  -- Extract `hbt`, `hdsts`, and `Fr ar3 ar'` from `srcTail`
  unfold certcheck_mach.path_check.srcTail at ht
  obtain ⟨b1, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
  cases b1 with
  | true =>
    simp only [↓reduceIte] at ht
    cases (Prod.mk.inj (Result.ok_injective ht)).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨⟨s3', ar2'⟩, hin', ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
    have e_in := Prod.mk.inj (Result.ok_injective (hin.symm.trans hin'))
    rcases e_in with ⟨rfl, rfl⟩
    change (if ar2.overflow = true then _ else _) = _ at ht
    cases hov2 : ar2.overflow with
    | true =>
      simp only [hov2, ↓reduceIte] at ht
      cases (Prod.mk.inj (Result.ok_injective ht)).1
    | false =>
      simp only [hov2, Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨k1, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
      have hnot_pure : k1 ≠ .Pure := by
        intro hkp; rw [hkp] at ht
        simp only at ht
        by_cases h1 : alloc.vec.Vec.len s3.defs != 1#usize
        · simp [h1] at ht
        simp only [h1, ↓reduceIte] at ht
        obtain ⟨b3, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
        cases b3 with
        | false =>
          obtain ⟨⟨_, i1⟩, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          by_cases h2 : i1 = ssa_sym.sym.NONE
          · simp [h2] at ht
          have ht := BeamcProofs.SsaSym.Ext.iteP_f h2 ht
          obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          have e := Prod.mk.inj (Result.ok_injective ht)
          exact hne_pair (by rcases e with ⟨-, -, rfl, -⟩; rfl)
        | true =>
          simp only [↓reduceIte] at ht
          obtain ⟨b4, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          cases b4 with
          | false => simp at ht
          | true =>
            simp only [↓reduceIte] at ht
            by_cases h2 : alloc.vec.Vec.len args != 2#usize
            · simp [h2] at ht
            simp only [h2, ↓reduceIte] at ht
            obtain ⟨i2, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            by_cases h3 : i2 = ssa_sym.sym.NONE
            · simp [h3] at ht
            simp only [h3, ↓reduceIte] at ht
            obtain ⟨i3, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            by_cases h4 : i3 = ssa_sym.sym.NONE
            · simp [h4] at ht
            simp only [h4, ↓reduceIte] at ht
            obtain ⟨⟨_, _⟩, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            obtain ⟨⟨_, _⟩, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            have e := Prod.mk.inj (Result.ok_injective ht)
            exact hne_pair (by rcases e with ⟨-, -, rfl, -⟩; rfl)
      have hnot_fallible : k1 ≠ .Fallible := by
        intro hkf; rw [hkf] at ht
        simp only at ht
        by_cases h1 : alloc.vec.Vec.len s3.defs != 1#usize
        · simp [h1] at ht
        simp only [h1, ↓reduceIte] at ht
        replace ht := BeamcProofs.SsaSym.Ext.iteB_f (c := false) rfl ht
        split at ht
        · cases (Prod.mk.inj (Result.ok_injective ht)).1
        obtain ⟨⟨o, ps1⟩, hnd, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
        cases o with
        | none => simp at ht
        | some _ =>
          obtain ⟨⟨just, ar3, _⟩, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          change (if ar3.overflow = true then _ else _) = _ at ht
          cases hov3 : ar3.overflow with
          | true => simp [hov3] at ht
          | false =>
            replace ht := BeamcProofs.SsaSym.Ext.iteB_f hov3 ht
            cases just with
            | false => simp at ht
            | true =>
              replace ht := BeamcProofs.SsaSym.Ext.iteB_t rfl ht
              obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
              obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
              obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
              obtain ⟨_, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
              have e := Prod.mk.inj (Result.ok_injective ht)
              have hk' := BeamcProofs.SsaSym.Ext.next_dec_keeps hnd
              exact hne_pair (by rcases e with ⟨-, -, rfl, -⟩; exact hk'.2.2)
      cases hk : k1 with
      | Pure => exact absurd hk hnot_pure
      | Fallible => exact absurd hk hnot_fallible
      | Marker =>
        simp only [hk] at ht
        have e := Prod.mk.inj (Result.ok_injective ht)
        have : ps' = ps := by rcases e with ⟨-, -, rfl, -⟩; rfl
        exact absurd (congrArg (fun p => p.next_bar.val) this) pair
      | Unsupported =>
        simp only [hk] at ht
        have e := Prod.mk.inj (Result.ok_injective ht)
        cases e.1
      | Raising =>
        try simp only [hk] at ht
        obtain ⟨bt0, hbt0, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
        cases bt0 with
        | false => simp at ht
        | true =>
          simp only [↓reduceIte] at ht
          obtain ⟨handler, hhandler, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          obtain ⟨bt, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          cases bt with
          | true =>
            simp only [↓reduceIte] at ht
            cases (Prod.mk.inj (Result.ok_injective ht)).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ht
            obtain ⟨o, ho, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            cases o with
            | none => simp at ht
            | some key =>
              obtain ⟨⟨paired, ar3, ps1, w1⟩, hp, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
              change (if ar3.overflow = true then _ else _) = _ at ht
              cases hov3 : ar3.overflow with
              | true => simp [hov3] at ht
              | false =>
                replace ht := BeamcProofs.SsaSym.Ext.iteB_f hov3 ht
                cases paired with
                | none => simp at ht
                | some r =>
                  dsimp only at ht
                  obtain ⟨b5, hb5, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                  have hb5f : b5 = false := Result.ok_injective (hb5.symm.trans (hbo hbt0 ho hp hhandler))
                  subst hb5f
                  simp only [Bool.false_eq_true, ↓reduceIte] at ht
                  obtain ⟨b6, hb6, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                  have hb6f : b6 = false := by
                    obtain ⟨bar', hbar', hcode, -, -, -, -⟩ := pair_barrier_bar_spec hp
                    rw [hbar] at hbar'; cases hbar'
                    rw [hop] at hcode; rw [← hcode] at hb6
                    unfold certcheck_mach.path_check.is_bs_start_branch_only at hb6
                    simp [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_BS_START] at hb6
                    exact hb6
                  subst hb6f
                  simp only [Bool.false_eq_true, ↓reduceIte] at ht
                  cases hlr : (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) with
                  | true =>
                    have hbad := BeamcProofs.SsaSym.Ext.iteB_t hlr ht
                    simp at hbad
                  | false =>
                    replace ht := BeamcProofs.SsaSym.Ext.iteB_f hlr ht
                    obtain ⟨b3, hb3, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                    cases b3 with
                    | false => simp at ht
                    | true =>
                      simp only [↓reduceIte] at ht
                      obtain ⟨⟨ex, ar4, ps2, w2⟩, hex, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                      by_cases hraised : ex = certcheck_mach.path_check.EXC_RAISED
                      · have hbad := BeamcProofs.SsaSym.Ext.iteP_t hraised ht
                        obtain ⟨ps3, -, hbad⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbad
                        simp at hbad
                      replace ht := BeamcProofs.SsaSym.Ext.iteP_f hraised ht
                      cases hvalid : (ex != opt_verify.VALID) with
                      | true =>
                        have hbad := BeamcProofs.SsaSym.Ext.iteB_t hvalid ht
                        simp at hbad
                      | false =>
                        replace ht := BeamcProofs.SsaSym.Ext.iteB_f hvalid ht
                        obtain ⟨ps3, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                        have e := Result.ok_injective ht
                        simp only [Prod.mk.injEq] at e
                        obtain ⟨-, rfl, -, -⟩ := e
                        exact hchk hbt0 ho hp hb3
                          (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex)
      | Effect =>
        dsimp at ht
        try simp only [hk] at ht
        obtain ⟨bt0, hbt0, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
        cases bt0 with
        | false => simp at ht
        | true =>
          simp only [↓reduceIte] at ht
          obtain ⟨handler, hhandler, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          obtain ⟨bt, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
          cases bt with
          | true =>
            simp only [↓reduceIte] at ht
            cases (Prod.mk.inj (Result.ok_injective ht)).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ht
            obtain ⟨o, ho, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
            cases o with
            | none => simp at ht
            | some key =>
              obtain ⟨⟨paired, ar3, ps1, w1⟩, hp, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
              change (if ar3.overflow = true then _ else _) = _ at ht
              cases hov3 : ar3.overflow with
              | true => simp [hov3] at ht
              | false =>
                replace ht := BeamcProofs.SsaSym.Ext.iteB_f hov3 ht
                cases paired with
                | none => simp at ht
                | some r =>
                  dsimp only at ht
                  obtain ⟨b5, hb5, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                  have hb5f : b5 = false := Result.ok_injective (hb5.symm.trans (hbo hbt0 ho hp hhandler))
                  subst hb5f
                  simp only [Bool.false_eq_true, ↓reduceIte] at ht
                  obtain ⟨b6, hb6, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                  have hb6f : b6 = false := by
                    obtain ⟨bar', hbar', hcode, -, -, -, -⟩ := pair_barrier_bar_spec hp
                    rw [hbar] at hbar'; cases hbar'
                    rw [hop] at hcode; rw [← hcode] at hb6
                    unfold certcheck_mach.path_check.is_bs_start_branch_only at hb6
                    simp [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_BS_START] at hb6
                    exact hb6
                  subst hb6f
                  simp only [Bool.false_eq_true, ↓reduceIte] at ht
                  cases hlr : (alloc.vec.Vec.len s3.defs != alloc.vec.Vec.len r) with
                  | true =>
                    have hbad := BeamcProofs.SsaSym.Ext.iteB_t hlr ht
                    simp at hbad
                  | false =>
                    replace ht := BeamcProofs.SsaSym.Ext.iteB_f hlr ht
                    obtain ⟨b3, hb3, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                    cases b3 with
                    | false => simp at ht
                    | true =>
                      simp only [↓reduceIte] at ht
                      obtain ⟨⟨ex, ar4, ps2, w2⟩, hex, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                      by_cases hraised : ex = certcheck_mach.path_check.EXC_RAISED
                      · have hbad := BeamcProofs.SsaSym.Ext.iteP_t hraised ht
                        obtain ⟨ps3, -, hbad⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbad
                        simp at hbad
                      replace ht := BeamcProofs.SsaSym.Ext.iteP_f hraised ht
                      cases hvalid : (ex != opt_verify.VALID) with
                      | true =>
                        have hbad := BeamcProofs.SsaSym.Ext.iteB_t hvalid ht
                        simp at hbad
                      | false =>
                        replace ht := BeamcProofs.SsaSym.Ext.iteB_f hvalid ht
                        obtain ⟨ps3, -, ht⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp ht
                        have e := Result.ok_injective ht
                        simp only [Prod.mk.injEq] at e
                        obtain ⟨-, rfl, -, -⟩ := e
                        exact hchk hbt0 ho hp hb3
                          (BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex)

private theorem all_fresh_spec_local {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {res : Slice Std.U32}
    (h : certcheck_mach.path_check.all_fresh ar res = ok true) :
    ∀ r ∈ res.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k) := by
  unfold certcheck_mach.path_check.all_fresh certcheck_mach.path_check.all_fresh_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun st : Bool × Std.Usize => st.1 = true →
      ∀ r ∈ res.val.take st.2.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k))
    (fun b : Bool => b = true → ∀ r ∈ res.val, ∃ k, ar.nodes.val[r.val]? = some (.Fresh k))
    (fun st st' hI hs => ?_) (fun st y hI hs => ?_) _ _ (fun _ _ hr => by simp at hr) h rfl
  · obtain ⟨ok1, d⟩ := st
    change certcheck_mach.path_check.all_fresh_loop.body ar res ok1 d = ok (cont st') at hs
    unfold certcheck_mach.path_check.all_fresh_loop.body at hs
    by_cases hlt : d < Slice.len res
    swap
    · have hs := BeamcProofs.SsaSym.Ext.iteP_f hlt hs; simp at hs
    replace hs := BeamcProofs.SsaSym.Ext.iteP_t hlt hs
    cases ok1 with
    | false => have hs := BeamcProofs.SsaSym.Ext.iteB_f rfl hs; simp at hs
    | true =>
      replace hs := BeamcProofs.SsaSym.Ext.iteB_t rfl hs
      obtain ⟨i1, hi1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨n, hn, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨ok2, hok, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨d1, hd1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      have e := Result.ok_injective hs
      simp only [ControlFlow.cont.injEq] at e
      subst e
      obtain ⟨hr, rfl⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hi1
      have node := BeamcProofs.CertCheck.ArenaFacts.get_ok hn
      have hd := BeamcProofs.Ssa.add1_ok _ _ hd1
      intro he r hrm
      simp only at he hrm hI hd
      rw [hd, List.take_succ_eq_append_getElem hr] at hrm
      rcases List.mem_append.mp hrm with hm | hm
      · exact hI trivial r hm
      · obtain rfl := List.mem_singleton.mp hm
        subst he
        cases n <;> first | exact ⟨_, node⟩ | (simp at hok)
  · obtain ⟨ok1, d⟩ := st
    change certcheck_mach.path_check.all_fresh_loop.body ar res ok1 d = ok (done y) at hs
    unfold certcheck_mach.path_check.all_fresh_loop.body at hs
    by_cases hlt : d < Slice.len res
    · replace hs := BeamcProofs.SsaSym.Ext.iteP_t hlt hs
      cases ok1 with
      | false =>
        have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteB_f rfl hs)
        simp only [ControlFlow.done.injEq] at e
        intro hy; rw [← e] at hy; cases hy
      | true =>
        replace hs := BeamcProofs.SsaSym.Ext.iteB_t rfl hs
        obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        simp at hs
    · have e := Result.ok_injective (BeamcProofs.SsaSym.Ext.iteP_f hlt hs)
      simp only [ControlFlow.done.injEq] at e
      have hge : res.val.length ≤ d.val := by
        have : ¬ d.val < (Slice.len res).val := hlt
        simpa [Slice.len] using this
      intro hy r hr
      exact hI (e.trans hy) r (by rwa [List.take_of_length_le hge])

private theorem src_taken_not_prim_query_val {ar ar' arE : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    {bar : certcheck_mach.path_check.Bar} {cond v : Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w'))
    (pair : ps'.next_bar.val ≠ ps.next_bar.val)
    (hbar : ps.bars.val[ps.next_bar.val]? = some bar)
    (hprim_op : bar.op = certcheck_mach.path_check.B_PRIM)
    (hres : bar.results.val = [cond])
    (hfr : ∀ a, BeamcProofs.RouteB.Checker.ArenaFrame.Fr a ar' → a.nodes.val <+: arE.nodes.val)
    (hvE : arE.nodes.val[cond.val]? = some (.Val v)) : False := by
  obtain ⟨blk, ins, uses, args, ar1, -, -, -, -, -, -, -, s3, ar2, hin, -, tk, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_taken h
  rcases tk with tk | tk | tk
  · obtain ⟨-, vi, i1, d, ps2, -, hnd, -, -, -, _, -, rfl⟩ := tk
    obtain ⟨n', rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    exact pair rfl
  · obtain ⟨-, -, key, r, ar3, ps1, w1, ps2, -, hp, -, -, haf, hex, -⟩ := tk
    simp only [certcheck_mach.path_check.results_named, ↓reduceIte] at haf
    rcases key with ⟨code, imm, kargs⟩
    obtain ⟨bar', hbar', -, -, hres', -, -⟩ := pair_barrier_bar_spec hp
    rw [hbar] at hbar'; cases hbar'
    have hmem : cond ∈ (alloc.vec.Vec.deref r).val := by
      rw [BeamcProofs.Ssa.deref_val, ← hres', hres]; simp
    obtain ⟨kf, hkf⟩ := all_fresh_spec_local haf cond hmem
    have hfr3 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar3 ar' :=
      BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_decide _ hex
    have hfreshE := BeamcProofs.CertCheck.AddSound.prefix_getElem? (hfr ar3 hfr3) hkf
    rw [hfreshE] at hvE; cases hvE
  · obtain ⟨htk_k, htk_x, key, r, ar3, ps1, w1, hbk, hp, -, hbo_flag⟩ := tk
    rcases key with ⟨code, imm, kargs⟩
    obtain ⟨bar', hbar', hcode, -, hres', -, -⟩ := pair_barrier_bar_spec hp
    rw [hbar] at hbar'; injection hbar' with hbar'; subst hbar'
    have hlen_r : r.val.length = 1 := by rw [← hres', hres]; rfl
    rcases hbo_flag with ⟨hbo_flag, hbo⟩ | ⟨hbo_flag, _⟩
    swap
    · exfalso
      rw [hprim_op] at hcode
      unfold certcheck_mach.path_check.is_bs_start_branch_only at hbo_flag
      rw [← hcode] at hbo_flag
      simp [certcheck_mach.path_check.B_PRIM, certcheck_mach.path_check.B_BS_START] at hbo_flag
    unfold certcheck_mach.path_check.prim_bo_row at hbo
    dsimp only at hbo
    obtain ⟨i2, hi2, hbo⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbo
    by_cases hlen_eq : (Slice.len r.deref != i2) = true
    · simp only [hlen_eq, ↓reduceIte] at hbo
      exact absurd (Prod.mk.inj (Result.ok_injective hbo)).1 (by simp)
    · simp only [hlen_eq, Bool.false_eq_true, ↓reduceIte] at hbo
      have hdefs0 : s3.defs.val.length = 0 := by
        have heq_len : r.val.length = i2.val := by
          simpa [bne_iff_ne] using hlen_eq
        have hadd := UScalar.add_equiv (Slice.len s3.defs.deref) 1#usize
        rw [hi2] at hadd
        have hi2v : i2.val = (Slice.len s3.defs.deref).val + 1 := by simpa using hadd.2.1
        have hdv : (Slice.len s3.defs.deref).val = s3.defs.val.length := by
          simp [Slice.length, BeamcProofs.Ssa.deref_val]
        omega
      cases ins with
      | Prim dsts op pargs fl =>
        unfold certcheck_mach.path_check.barrier_key at hbk
        simp only at hbk
        have hcode_prim : code = certcheck_mach.path_check.B_PRIM := by
          obtain ⟨bar', hbar', hcode, -, -, -, -⟩ := pair_barrier_bar_spec hp
          rw [hbar] at hbar'; cases hbar'; exact hcode.symm.trans hprim_op
        obtain ⟨bs, -, hbk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbk
        have step_b2 : ∀ {b2 : Bool},
            (if b2 = true then do
              let i ← alloc.vec.Vec.push (alloc.vec.Vec.new U64) 22#u64
              let i1 ← alloc.vec.Vec.push i 0#u64
              let i2 ← alloc.vec.Vec.push i1 0#u64
              ok (some (certcheck_mach.path_check.B_BS_MATCH, i2, alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId))
            else do
              let b ← certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref dsts) op (alloc.vec.Vec.deref pargs)
                (core.option.Option.is_some fl)
              if b = true then do
                let o ← certcheck_mach.path_check.prim_query_key op
                match o with
                | none => ok none
                | some imm' => do
                  let v ← alloc.vec.CloneVec.clone BeamcCore.Opt.ssa.ValId.Insts.CoreCloneClone pargs
                  ok (some (certcheck_mach.path_check.B_PRIM, imm', v))
              else ok none) = ok (some (code, imm, kargs)) →
            certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref dsts) op (alloc.vec.Vec.deref pargs)
              (core.option.Option.is_some fl) = ok true := by
          intro b2 hk2
          cases b2 with
          | true =>
            simp only [↓reduceIte] at hk2
            repeat (rw [BeamcProofs.Ssa.bind_eq_ok] at hk2; obtain ⟨_, -, hk2⟩ := hk2)
            have e := Result.ok_injective hk2; simp only [Option.some.injEq, Prod.mk.injEq] at e
            exact absurd (e.1.symm.trans hcode_prim) (by unfold certcheck_mach.path_check.B_BS_MATCH certcheck_mach.path_check.B_PRIM; decide)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hk2
            obtain ⟨b, hb, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk2
            cases b with
            | false => simp at hk2
            | true => exact hb
        have hb1 : certcheck_mach.path_check.prim_defs_ok (alloc.vec.Vec.deref dsts) op (alloc.vec.Vec.deref pargs)
            (core.option.Option.is_some fl) = ok true := by
          cases bs with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbk
            obtain ⟨b2, -, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbk
            exact step_b2 hk2
          | true =>
            simp only [↓reduceIte] at hbk
            by_cases h1 : alloc.vec.Vec.len dsts = 1#usize
            · simp only [h1, ↓reduceIte] at hbk
              by_cases h2 : alloc.vec.Vec.len pargs = 1#usize
              · simp only [h2, ↓reduceIte] at hbk
                by_cases h3 : core.option.Option.is_some fl = true
                · simp only [h3, ↓reduceIte] at hbk
                  obtain ⟨_, -, hbk⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbk
                  have e := Result.ok_injective hbk; simp only [Option.some.injEq, Prod.mk.injEq] at e
                  exact absurd (e.1.symm.trans hcode_prim) (by unfold certcheck_mach.path_check.B_BS_START certcheck_mach.path_check.B_PRIM; decide)
                · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hbk
                  obtain ⟨b2, -, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbk
                  exact step_b2 hk2
              · simp only [h2, ↓reduceIte] at hbk
                obtain ⟨b2, -, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbk
                exact step_b2 hk2
            · simp only [h1, ↓reduceIte] at hbk
              obtain ⟨b2, -, hk2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbk
              exact step_b2 hk2
        have hspec := BeamcProofs.SsaSym.Ext.prim_defs_ok_spec hb1
        unfold certcheck_mach.path_check.instr_sym at hin
        simp only [bind_ok] at hin
        obtain ⟨bp, hbp, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
        have hbp_t : bp = true := Result.ok_injective (hbp.symm.trans hb1)
        subst hbp_t
        simp only [↓reduceIte] at hin
        obtain ⟨bm, -, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
        cases bm with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hin
            have hop7 : op = .IsFunctionArity ∨ op = .HasMapFields ∨
                (∃ sz idxs ip, op = .UpdateRecord sz idxs ip) ∨ op = .MapGetElements ∨
                op = .MapPutAssoc ∨ op = .MapPutExact ∨ op = .GetException ∨ op = .ReRaise ∨
                op = .NifStart := by
              rcases hspec.2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (.inl h))
              · exact .inr (.inr (.inr (.inl h)))
              · exact .inr (.inr (.inr (.inr (.inl h))))
              · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
              · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
            have hku := instr_sym_ext_prim_unsupported hop7 hin
            rcases htk_k with htk_k | htk_k <;> rw [hku] at htk_k <;> cases htk_k
          | true =>
            simp only [↓reduceIte] at hin
            obtain ⟨vv, hvv, hin⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hin
            have he := congrArg Prod.fst (Result.ok_injective hin)
            dsimp only at he
            have hdl : dsts.val.length = 0 := by
              rw [← he] at hdefs0
              simpa [BeamcProofs.SsaSym.Ext.unnamed_defs_ok hvv, BeamcProofs.Ssa.deref_val] using hdefs0
            have hfl_some : fl.isSome = true := by
              cases fl with
              | some _ => rfl
              | none => rw [← he] at htk_x; cases htk_x
            have hop_mge : op = .MapGetElements := by
              exact hspec.1 (by simpa [core.option.Option.is_some] using hfl_some)
            subst hop_mge
            rcases hspec.2 with ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨⟨_, _, _, hx⟩, -⟩ | ⟨-, h1, h2⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
            all_goals (try cases hx)
            simp only [BeamcProofs.Ssa.deref_val, hdl] at h1 h2
            omega
      | _ =>
        unfold certcheck_mach.path_check.barrier_key at hbk
        all_goals try simp at hbk
        all_goals (
          repeat (rw [BeamcProofs.Ssa.bind_eq_ok] at hbk; obtain ⟨_, -, hbk⟩ := hbk)
          have hres' := Result.ok_injective hbk
          simp only [Option.some.injEq, Prod.mk.injEq] at hres'
          have hbp := hres'.1
          unfold certcheck_mach.path_check.is_prim_branch_only at hbo_flag
          simp only [← hbp] at hbo_flag
          exact absurd hbo_flag (by
            unfold certcheck_mach.path_check.B_PRIM
            first
            | (unfold certcheck_mach.path_check.B_ADD; simp)
            | (unfold certcheck_mach.path_check.B_SUB; simp)
            | (unfold certcheck_mach.path_check.B_MUL; simp)
            | (unfold certcheck_mach.path_check.B_CALL_DIRECT; simp)
            | (unfold certcheck_mach.path_check.B_CALL_BIF; simp)
            | (unfold certcheck_mach.path_check.B_CALL_APPLY; simp)
            | (unfold certcheck_mach.path_check.B_SEND; simp)
            | (unfold certcheck_mach.path_check.B_MAKE_FUN; simp)
            | (unfold certcheck_mach.path_check.B_CALL_FUN; simp)))

/-- **Every `B_PRIM` query barrier in an accepted path's src walk resolves to a `Bool`-typed SSA value.** -/
theorem prim_query_bar_bool_of_accepted {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    ∃ arE : BeamcCore.Opt.ssa_sym.sym.Arena,
      arS0.nodes.val <+: arE.nodes.val ∧
      ∀ (b : certcheck_mach.path_check.Bar) (cond v : Std.U32),
        b ∈ psS0.bars.val → b.op = certcheck_mach.path_check.B_PRIM →
        b.results.val = [cond] →
        (∃ h0 : 0 < b.imm.val.length,
          UScalar.cast .U32 b.imm.val[0] = 2#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 8#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 49#u32) →
        arE.nodes.val[cond.val]? = some (.Val v) →
        X.f.val_types.val[v.val]? = some .Bool := by
  obtain ⟨hpc, hpx, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, hall⟩ :=
    src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he; have := hbad e he; subst this; exact src_walk_nv hwalk he
  obtain ⟨hbar_end, -⟩ := hall nb
  have hEnd := end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk
  have hnb0 : psS0.next_bar.val = 0 := by
    obtain ⟨hpc', hpx', hsg', w1, ar3, st, stM, env, rd, lits, ar4, br, bf, tr, sp, ar4s, st2s, ps0,
      ar5, st3, ps, cur, tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al,
      -, -, -, -, -, -, -, hasp, hloop, -, -, -, -, -, -, rfl⟩ := hs
    obtain ⟨_, _, _, -, hw⟩ := path_loop1_walk hloop
    obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    show ps.next_bar.val = 0
    rw [WalkRun.nextBar hw]; simp [startP, hps0]
  by_cases hne : X.cert.cut.paths.val[pi.val].f_blocks.val = []
  · refine ⟨arE, PathGrows.prefix_down (src_walk_empty_fr hwalk hne) hEnd, fun b cond v hb hop hres himm hvE => ?_⟩
    exfalso
    have he := hbar_end
    have hsyn : psE.bars = psS0.bars ∧ psE.next_bar = psS0.next_bar := by
      unfold certcheck_mach.path_check.src_walk at hwalk
      dsimp only at hwalk
      rw [ite_eq_iff] at hwalk
      rcases hwalk with ⟨-, hw⟩ | ⟨-, hw⟩
      · ok_inj hw; rw [← hw.2.2.1]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_iff] at hw
        rcases hw with ⟨-, hw⟩ | ⟨-, hw⟩
        · ok_inj hw; rw [← hw.2.2.1]; exact ⟨rfl, rfl⟩
        · peel_bind hw as ⟨_, _⟩
          peel_bind hw as b with hemp
          have hb : b = true := by
            unfold alloc.vec.Vec.is_empty at hemp
            rw [← Result.ok_injective hemp]; simp [hne]
          subst hb
          rw [if_pos rfl, if_pos rfl] at hw
          split at hw
          · rw [ite_eq_iff] at hw
            rcases hw with ⟨-, hw⟩ | ⟨-, hw⟩
            · ok_inj hw; rw [← hw.2.2.1]; exact ⟨rfl, rfl⟩
            · peel_bind hw as ⟨_, _⟩
              change (ite _ _ _) = _ at hw
              rw [ite_eq_iff] at hw
              rcases hw with ⟨-, hw⟩ | ⟨-, hw⟩ <;> (ok_inj hw; rw [← hw.2.2.1]; exact ⟨rfl, rfl⟩)
          all_goals (ok_inj hw; rw [← hw.2.2.1]; exact ⟨rfl, rfl⟩)
    obtain ⟨lt, hlt, -⟩ := List.mem_iff_getElem.mp hb
    have hlen_e : psE.bars.val.length = 0 := by
      have h1 : psE.next_bar.val = psE.bars.val.length := by
        simpa [alloc.vec.Vec.len] using congrArg UScalar.val he
      rw [← h1, hsyn.2, hnb0]
    rw [hsyn.1] at hlen_e; omega
  obtain ⟨biE, gE, chE, last⟩ := src_walk_trace hwalk nb hne
  have hsyn := walk_cursors chE nb
  have hbarsE : psE.bars = psS0.bars := congrArg (·.1) hsyn.log
  have hwalkInv : ∀ (x : WSt),
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val])) x
        (arE, psE, wE, fo, biE, gE) →
      (∀ e, fo ≠ .Bad e) →
      PrimBarBoolInv X.f arE x.2.1 →
      PrimBarBoolInv X.f arE psE := by
    intro x ch
    induction ch using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ hI; exact hI
    | @head x x1 hstep rest ih =>
      intro nbE hI
      have nb1 := step_nb hstep rest nbE
      refine ih nbE ?_
      obtain ⟨ar, ps, w, out, bi, going⟩ := x
      obtain ⟨hg, hbilt, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hstep
      have hbk : (X.cert.cut.paths.val[pi.val].f_blocks.val[bi.val]?.map (·.val)) =
          some (X.cert.cut.paths.val[pi.val].f_blocks.val[bi.val].val) := by
        rw [List.getElem?_eq_getElem hbilt]; rfl
      obtain ⟨bu, ps2, ⟨hbi, arm, sb, fr, nfail, arR, psR, wR, left, k1, hbu, harm, hsb, hfr, hnf,
        chR, stop, tl⟩, after⟩ := src_block_spec hblk nb1
      have hbk_bu : (X.cert.cut.paths.val[pi.val].f_blocks.val[bi.val]?.map (·.val)) = some bu.val := by
        rw [List.getElem?_eq_getElem hbilt]
        simp only [Option.map_some, Option.some.injEq]
        exact hbu.symm
      have hfrR : Fr arR arE := by
        refine (?_ : Fr arR ar1).trans (walk_fr (rowFr _ _) (termFr _ _) rest nbE)
        rcases tl with ⟨-, rfl, -, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, -⟩
        · exact Fr.refl _
        · exact termFr _ _ _ _ _ _ _ _ _ _ _ ht
      have hrowsInv : ∀ (y : BState),
          Relation.ReflTransGen (ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr
            (alloc.vec.Vec.len sb.instrs))) y (arR, psR, wR, k1, left) →
          (∀ z, (z = y ∨ Relation.ReflTransGen (ContStep (blkBody X.f X.cert.paths.val[pi.val] bu fr
            (alloc.vec.Vec.len sb.instrs))) y z) → z.2.2.2.2 = none →
            Fr z.1 arE) →
          PrimBarBoolInv X.f arE y.2.1 →
          PrimBarBoolInv X.f arE psR := by
        intro y chY
        induction chY using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ hIy; exact hIy
        | @head y y1 hsy restY ihY =>
          intro hfrY hIy
          refine ihY (fun z hz hzn => hfrY z (.inr (.head hsy (hz.elim (fun e => e ▸ .refl) id))) hzn) ?_
          obtain ⟨ay, py, wy, ky, ly⟩ := y
          obtain ⟨-, -, takes, r, ay1, py1, wy1, ly1, st1, ky1, -, hrow, hleft, -, -, rfl⟩ :=
            blk_cont hsy
          intro j bar cond v hj hbar hop hres himm hvE
          by_cases old : j < py.next_bar.val
          · have hbars1 : py1.bars = py.bars := by
              cases r with
              | Next =>
                cases takes with
                | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
                | false => exact congrArg (·.1.1.1) (BeamcProofs.SsaSym.Ext.src_row_pair hrow).1
              | Left t a =>
                cases takes with
                | false => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_not_left
                | true => exact congrArg (·.1.1.1) (BeamcProofs.SsaSym.Ext.src_taken_cursors hrow).1
              | Bad e =>
                simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
                subst hleft
                rcases Relation.ReflTransGen.cases_head restY with e2 | ⟨d, h2, -⟩
                · simp only [Prod.mk.injEq] at e2
                  rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
                  · rw [← e2.2.2.2.2] at hl; exact absurd (Option.some.inj hl).symm (nb1 e)
                  · rw [← e2.2.2.2.2] at hl; cases hl
                · exact absurd (blk_cont h2).2.1 (by simp)
            rw [hbars1] at hbar
            exact hIy j bar cond v old hbar hop hres himm hvE
          · cases r with
            | Next =>
              cases takes with
              | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
              | false =>
                simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
                subst hleft
                have hfr1 : ∀ a, BeamcProofs.RouteB.Checker.ArenaFrame.Fr a ay1 → a.nodes.val <+: arE.nodes.val :=
                  fun a ha => PathGrows.prefix_down (ha.trans (hfrY _ (.inr (.single hsy)) rfl)) hEnd
                have hc := BeamcProofs.SsaSym.Ext.src_row_pair hrow
                have hstep1 : py1.next_bar.val = py.next_bar.val ∨
                    py1.next_bar.val = py.next_bar.val + 1 := by
                  rcases hc.2 with ⟨_, hb⟩ | ⟨_, hb⟩
                  · exact .inl (by rw [hb])
                  · exact .inr hb
                rcases hstep1 with he | he
                · rw [he] at hj; exact absurd hj old
                · have hj_eq : j = py.next_bar.val := by rw [he] at hj; omega
                  subst hj_eq
                  rw [show py1.bars = py.bars from congrArg (·.1.1.1) hc.1] at hbar
                  exact src_row_barrier_prim_bool hrow (by rw [he]; omega) hbar hop hres himm hfr1 hvE
            | Left t a =>
              cases takes with
              | false => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_not_left
              | true =>
                simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
                subst hleft
                have hfr1 : ∀ a, BeamcProofs.RouteB.Checker.ArenaFrame.Fr a ay1 → a.nodes.val <+: arE.nodes.val := by
                  rcases Relation.ReflTransGen.cases_head restY with e2 | ⟨d, h2, -⟩
                  · simp only [Prod.mk.injEq] at e2
                    intro a ha; rw [e2.1] at ha
                    exact PathGrows.prefix_down (ha.trans hfrR) hEnd
                  · exact absurd (blk_cont h2).2.1 (by simp)
                have hc := BeamcProofs.SsaSym.Ext.src_taken_cursors hrow
                have hstep1 : py1.next_bar.val = py.next_bar.val ∨
                    py1.next_bar.val = py.next_bar.val + 1 := by
                  rcases hc.2 with ⟨_, hb⟩ | ⟨_, hb⟩
                  · exact .inl (by rw [hb])
                  · exact .inr hb
                rcases hstep1 with he | he
                · rw [he] at hj; exact absurd hj old
                · have hj_eq : j = py.next_bar.val := by rw [he] at hj; omega
                  subst hj_eq
                  rw [show py1.bars = py.bars from congrArg (·.1.1.1) hc.1] at hbar
                  exact absurd (src_taken_not_prim_query_val hrow (by rw [he]; omega) hbar hop hres hfr1 hvE) id
            | Bad e =>
              simp only [certcheck_mach.path_check.row_left, Result.ok.injEq] at hleft
              subst hleft
              rcases Relation.ReflTransGen.cases_head restY with e2 | ⟨d, h2, -⟩
              · simp only [Prod.mk.injEq] at e2
                rcases tl with ⟨hl, -⟩ | ⟨hl, -⟩
                · rw [← e2.2.2.2.2] at hl; exact absurd (Option.some.inj hl).symm (nb1 e)
                · rw [← e2.2.2.2.2] at hl; cases hl
              · exact absurd (blk_cont h2).2.1 (by simp)
      have hInvR : PrimBarBoolInv X.f arE psR :=
        hrowsInv (ar, ps, w, 0#usize, none) chR
          (fun z hz hzn => row_fr (Relation.ReflTransGen.head hstep rest) last nbE z bu.val hg hbk_bu
            (hz.elim (fun e => .inl e) fun ch => .inr ⟨sb, bu, fr, ⟨hg, hbk_bu, rfl, hsb, ⟨arm, harm, hfr⟩, ch, hzn⟩⟩))
          hI
      have hInv2 : PrimBarBoolInv X.f arE ps2 := by
        rcases tl with ⟨-, -, rfl, -⟩ | ⟨-, -, ps3, st3, ⟨i2, -, ht⟩, -, rfl⟩
        · exact hInvR
        · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht hsb nb1 with hq | ⟨_, hnb2, hheld2, ⟨ts, rfl⟩, hlt⟩
          · intro j bar cond v hj hbar hop hres himm hvE
            simp only [Prod.mk.injEq] at hq
            dsimp only at hj hbar
            rw [show ps3.bars = psR.bars from hq.2.2.1.1.1] at hbar
            rw [show ps3.next_bar = psR.next_bar from hq.2.1] at hj
            exact hInvR j bar cond v hj hbar hop hres himm hvE
          · intro j bar cond v hj hbar hop hres himm hvE
            rw [show ps3.bars = psR.bars from congrArg (·.1.1.1) hheld2] at hbar
            by_cases old : j < psR.next_bar.val
            · exact hInvR j bar cond v old hbar hop hres himm hvE
            · have hj_eq : j = psR.next_bar.val := by rw [hnb2] at hj; omega
              subst hj_eq
              obtain ⟨ar1', op', imm', args', res, r, hpb, -, -, hop_cases⟩ :=
                BeamcProofs.SsaSym.Ext.src_term_left ht hsb hlt
              obtain ⟨bar', hbar', hcode, -, -, -, -⟩ := pair_barrier_bar_spec hpb
              rw [hbar] at hbar'; cases hbar'
              rw [hop] at hcode
              rcases hop_cases with rfl | rfl | rfl
              · exact absurd hcode (by
                  unfold certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_CALL_BIF; decide)
              · exact absurd hcode (by
                  unfold certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_TAIL_APPLY; decide)
              · exact absurd hcode (by
                  unfold certcheck_mach.path_check.B_PRIM certcheck_mach.path_check.B_TAIL_FUN; decide)
      rcases after with ⟨t, a, -, ⟨-, -, -, hbp⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, -, rfl⟩
      · intro j bar cond v hj hbar hop hres himm hvE
        dsimp only at hj hbar
        rw [show ps1.bars = ps2.bars from congrArg (·.1.1.1) (BeamcProofs.SsaSym.Ext.bind_params_held hbp)] at hbar
        rw [bind_params_bar hbp] at hj
        exact hInv2 j bar cond v hj hbar hop hres himm hvE
      · exact hInv2
      · exact hInv2
  have hInvE : PrimBarBoolInv X.f arE psE :=
    hwalkInv (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) chE nb
      (fun j _ _ _ hj => by simp only [hnb0] at hj; omega)
  have h0lt : 0 < X.cert.cut.paths.val[pi.val].f_blocks.val.length := List.length_pos_of_ne_nil hne
  have hpre0E : arS0.nodes.val <+: arE.nodes.val := by
    have hbk0 : (X.cert.cut.paths.val[pi.val].f_blocks.val[0]?.map (·.val)) =
        some (X.cert.cut.paths.val[pi.val].f_blocks.val[0].val) := by
      rw [List.getElem?_eq_getElem h0lt]; rfl
    exact PathGrows.prefix_down (row_fr chE last nb (arS0, psS0, wS0, 0#usize, none)
      (X.cert.cut.paths.val[pi.val].f_blocks.val[0].val) rfl hbk0 (.inl rfl)) hEnd
  refine ⟨arE, hpre0E, fun b cond v hb hop hres himm hvE => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hjE : j < psE.next_bar.val := by rw [hbar_end, hbarsE]; exact hj
  exact hInvE j psS0.bars.val[j] cond v hjE
    (by rw [hbarsE]; exact List.getElem?_eq_getElem hj) hop hres himm hvE

/-- **`Ok` at a barrier**: the src walk's run invariant holds at the sync point before the pair, from
the completed epochs the cut walk's invariant carries and the target's valuation where its walk stopped.
`typed`: the src arena at the sync point is typed. `side`: what the walk's environment
predicate `P` gives of the epoch (its number, `EnvSpan`, its alive value nodes live), and `aliveLt`, that they
are nodes of the arena. -/
theorem ok_at_barrier (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    -- the target's valuation at the stop
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {P : WEnv → Prop}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP P Zn RT hv cm ma vn npin psT.lits (ar, st)) (fa : Facts ar)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    -- the src walk at the sync point
    {b0 b k : Nat} {arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS : certcheck_mach.path_check.P} {Es : Env}
    (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS) (hnp : psS.next_pair.val = psT.bars.val.length)
    (side : ∀ E, P E → E.epoch = st.epoch.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena ar)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < ar.nodes.val.length)
    (envT : EnvTyped X.f Es) (link : ValLinkV arS arS vn Es)
    (noDeadVal : ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
      ∀ u, arS.nodes.val[i]? ≠ some (.Val u))
    (eps : EpsOk X.linked X.f Es arS psS y.2.1.epoch.val)
    (typed : BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (ltOk : ∀ ps : certcheck_mach.path_check.P, ps.lit_tuples = X.abi.lit_tuples →
      BeamcProofs.RouteB.Cut.Word.LitTuplesOk Es ps) :
    Ok X.linked X.f Es arS psS ∧ EpochOk X.linked X.f Es arS psS st.epoch := by
  obtain ⟨hep, -, pre0, hnb, ⟨res, hbar⟩, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have more : psS.next_pair.val < psS0.bars.val.length := by
    rw [hnp]; exact (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨okS, preS, hlog, hcur⟩ := src_sync_facts hA hs sy hnb more
  obtain ⟨hnow, hat, hal⟩ := hrec psS hlog
  have pre := (pre0.1.trans pre0.2).trans preS
  obtain ⟨nov, bd, fu⟩ := okS
  obtain ⟨kidsS, wfS, linS⟩ := fu _ (List.prefix_refl _)
  obtain ⟨-, -, -, lb, E, ρ, φ, hc, -, -, lt, ll, vw, ci, -, -, evn, -, hP⟩ := coh
  obtain ⟨hE, es, hlv⟩ := side E hP
  obtain ⟨arE, preSE, hvtE⟩ := prim_query_bar_bool_of_accepted hA hs
  have cur : EpochOk X.linked X.f Es arS psS st.epoch := by
    refine epochOk_of_coh_val pre (fu _ pre).1 kidsS wfS typed envT hc.pv hE ?_ ?_ lt ?_ lb ?_ hat
      (es.sub (gcs_sub R ht hy hs hlog))
      (fun alv ha u hu => ⟨aliveLt alv (hal alv ha) u hu, hlv alv (hal alv ha) u hu⟩) hc.fv ci.1
      (ltOk psS ((congrArg (·.2.2.2.2.2.2) hlog).trans (srcStart_litTuples hs)))
      (primBoolRun_of_valTypes pre hc.pv
        (fun i t v hi hv => by rw [evn] at hv; exact link i t v (Nat.lt_of_lt_of_le hi pre.length_le) hv)
        (fun i t v hd hv u => by rw [evn] at hv; exact noDeadVal i t v hd hv u)
        (fun w v hr => termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr))
        envT
        (fun b cond v hb hop _ hres himm hvc =>
          hvtE b cond v (by rwa [← show psS.bars = psS0.bars from congrArg (·.1) hlog])
            hop hres himm
            (BeamcProofs.CertCheck.AddSound.prefix_getElem? ((pre0.1.trans pre0.2).trans preSE) hvc)))
    · intro i t v hi hv
      rw [evn] at hv
      exact link i t v (Nat.lt_of_lt_of_le hi pre.length_le) hv
    · intro w v hr
      exact termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr)
    · intro p hp
      exact ll p hp ar ⟨List.prefix_refl _, id⟩ fa.2.2.1 fa.2.2.2.1 fa.1
    · intro now hn p hp
      rw [hnow now hn] at hp
      exact hp
  have hbS : psS.bars.val[psS.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show psS.bars = psS0.bars from congrArg (·.1) hlog, hcur, hnp]
    exact hbar
  refine ⟨ok_of_below hbS ⟨kidsS, wfS, linS, ?_⟩ cur, cur⟩
  simp only
  rw [hep]
  exact eps

end BeamcProofs.CertCheck.CutWalk
