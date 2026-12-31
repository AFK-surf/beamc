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
  have cur : EpochOk X.linked X.f Es arS psS st.epoch := by
    refine epochOk_of_coh_val pre (fu _ pre).1 kidsS wfS typed envT hc.pv hE ?_ ?_ lt ?_ lb ?_ hat
      (es.sub (gcs_sub R ht hy hs hlog))
      (fun alv ha u hu => ⟨aliveLt alv (hal alv ha) u hu, hlv alv (hal alv ha) u hu⟩) hc.fv ci.1
      (ltOk psS ((congrArg (·.2.2.2.2.2.2) hlog).trans (srcStart_litTuples hs)))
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
