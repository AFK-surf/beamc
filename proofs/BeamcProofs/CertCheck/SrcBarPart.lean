import BeamcProofs.CertCheck.SrcTail
import BeamcProofs.CertCheck.GcClose
import BeamcProofs.CertCheck.RetWord

/-!
# The src part of the invariant across a paired barrier (EVENT-STEP; LV)

`srcPart_barrier`: from `SrcPart` before the barrier the source runs silently to the row that pairs with it
(`barrier_ready`), the call returns there (`land`, `SrcRet`), and `SrcPart` holds at the next row
(`srcPart_barrier_row`). The target's valuation before the step is `InvBody`'s.

A barrier paired with a `TailCallBif` leaves the source at that row, about to return from the function (`SrcLeft`):
`SrcTail.srcLeft_of_row` (SRC-TAIL-LEFT).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.PendPin (Pend PendVal Rets ValAt)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane valType valTypeCode)
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet AtBarrier)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open BeamcProofs.Spec FullMachine

variable {World : Type}

theorem pair_results_left_nil {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    {bu k : Std.Usize} (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r)
    (hrow : certcheck_mach.path_check.src_row_at f pc ss = ok (some (bu, k, true)))
    {vs : alloc.vec.Vec Std.U32} (hv : r.1 = core.result.Result.Ok (some vs)) :
    vs.val = [] := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o with ho
  rw [hrow] at ho
  have := Result.ok_injective ho
  subst this
  peel_bind h as sb
  peel_bind h as row
  peel_bind h as o1
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h; subst h; simp at hv
  · rw [ite_eq_left rfl] at h
    ok_inj h; subst h; simp only [core.result.Result.Ok.injEq, Option.some.injEq] at hv
    subst hv; simp [alloc.vec.Vec.new]

set_option maxHeartbeats 2000000 in
theorem paired_results_from_left {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {px : BeamcCore.Opt.certfmt.PathExt}
    {rd : Slice Bool} {out : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U32)}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (some out, ar')) :
    ∀ e ∈ out.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧ certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
        (x.2.2 = true → e.2.val = []) := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0 with hsn
  peel_bind h as ⟨ar1, out1, ok1⟩ with hl
  have inv : ∀ e ∈ out1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
      px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
        certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
        (x.2.2 = true → e.2.val = []) := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
          certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
          (x.2.2 = true → e.2.val = []))
      (fun s => ∀ e ∈ s.2.1.val, ∃ (i : Nat) (p : Std.U32 × Std.U32) (x : Std.Usize × Std.Usize × Bool),
        px.pairs.val[i]? = some p ∧ e.1 = p.1 ∧
          certcheck_mach.path_check.src_row_at f pc p.2 = ok (some x) ∧
          (x.2.2 = true → e.2.val = []))
      ?_ ?_ _ _ (fun e he => by simp [alloc.vec.Vec.new] at he) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩ with hq
          obtain ⟨hlt, eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hq
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          have row := @BeamcProofs.CertCheck.CutWalk.pair_results_row _ _ _ _ _ _ hp
          simp only at row
          rcases r with o | _
          · change (Std.bind _ _) = _ at hm
            peel_bind hm as v with hpush
            ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            rcases o with _ | vs
            · ok_inj hpush; subst hpush
              exact hou
            · obtain ⟨⟨bu, kk, lf⟩, hx⟩ := row (vs := vs) rfl
              rw [BeamcProofs.Ssa.push_ok _ _ _ hpush]
              intro e he
              rcases List.mem_append.mp he with he | he
              · exact hou e he
              · simp only [List.mem_singleton] at he
                subst he
                refine ⟨i.val, (ts, ss), (bu, kk, lf), by rw [List.getElem?_eq_getElem hlt, ← eq], rfl, hx, fun hlf => ?_⟩
                subst hlf
                exact pair_results_left_nil hp hx rfl
          · ok_inj hm
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
            exact hou
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y hou step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact hou
      · ok_inj step; subst step; exact hou
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · ok_inj h
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact inv
  · ok_inj h; simp at h

theorem walkRun_append_mstep {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    {a b : BeamcProofs.CertCheck.WalkRecord.RState}
    (h : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep s ch) a b)
    {n : Nat} (w : WalkRun s ch x0 ps0 n a.1 a.2) :
    ∃ n', WalkRun s ch x0 ps0 n' b.1 b.2 := by
  induction h with
  | refl => exact ⟨n, w⟩
  | @tail u v _ hs ih =>
    obtain ⟨nu, wu⟩ := ih
    cases hs with
    | iter hi => exact ⟨nu + 1, wu.iter hi⟩
    | event hte => exact ⟨nu, wu.event hte⟩

theorem bars_pairwise_lt {s : opt_verify.seg.Segment}
    (sf : BeamcProofs.CertCheck.BarStepOnce.SegFwd s) {ch : Slice Std.U32}
    {tr : List (Nat × Nat)} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps : certcheck_mach.path_check.P}
    (w : WalkRun s ch x0 ps0 n y ps) (h0 : x0.2.2.2.2 = true) (c0 : CurRun s ch x0.2.2.1 tr)
    (hb0 : ps0.bars.val = []) :
    ps.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
  induction w with
  | refl => rw [hb0]; exact .nil
  | iter _ _ ih => exact ih
  | @event n' ar st cur ev ps' ar2 st2 ps1 cur2 w' hte ih =>
    have B := BeamcProofs.CertCheck.BarStepOnce.barsBelow_walk sf w' h0 c0 hb0
    cases ev with
    | Barrier step op imm args =>
      obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
      have heq_step : cur.step = step := by
        have I := BeamcProofs.CertCheck.CutEndLabel.runInv_walk w' h0 c0
        rcases I.2 rfl with ⟨_, h, -⟩ | ⟨hm, -⟩ | ⟨_, _, _, _, h, _, -⟩ | ⟨_, h, -⟩
        · cases h
        · rcases hm with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> cases h
        · simp only [certcheck_mach.Ev.Barrier.injEq] at h; exact h.1.symm
        · cases h
      rw [hbars]
      refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      have hlt := B.1 (fun _ _ he => by cases he) a ha
      simpa [heq_step] using hlt
    | Branch _ _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      peel_bind hte
      peel_bind hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih
    | Fails _ _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      peel_bind hte
      peel_bind hte
      rw [ite_eq_iff] at hte
      rcases hte with ⟨-, hte⟩ | ⟨-, hte⟩
      · ok_inj hte
        exact absurd hte.1.1 (by unfold certcheck.CC_END opt_verify.VALID; decide)
      · ok_inj hte
        obtain ⟨-, -, -, rfl, -⟩ := hte
        exact ih
    | Gc _ =>
      unfold certcheck_mach.path_check.tgt_event at hte
      dsimp only at hte
      iterate 9 peel_bind hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih
    | End _ _ =>
      unfold certcheck_mach.path_check.tgt_event at hte; simp at hte
    | Bad _ =>
      simp only [certcheck_mach.path_check.tgt_event] at hte
      ok_inj hte
      obtain ⟨-, -, -, rfl, -⟩ := hte
      exact ih

set_option maxHeartbeats 2000000 in
theorem src_row_at_left {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {BI S k : Nat}
    (cS : Cnt f pc BI S) {i arm fr0 : Std.U32} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    (hss : ss.val = S + k) (hk : k < sb.instrs.val.length)
    (hfr_ne : fr0 ≠ ssa_sym.sym.NONE) (hfr_k : k = fr0.val)
    {o : Option (Std.Usize × Std.Usize × Bool)} (h : certcheck_mach.path_check.src_row_at f pc ss = ok o) :
    ∃ b' k', o = some (b', k', true) := by
  have cS_before : ∀ {bj s' : Nat}, Cnt f pc bj s' → ∀ bi < bj,
      ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
        pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bj s' hc
    induction hc with
    | zero => intro bi hb; omega
    | @next bj' t i' arm' fr' sb' c' q1' q2' q3' q4' ih =>
      intro bi hb
      rcases Nat.lt_or_ge bi bj' with lt | ge
      · exact ih bi lt
      · obtain rfl : bi = bj' := by omega
        exact ⟨i', sb', arm', fr', q1', q2', q3', q4'⟩
  have all : ∀ bi ≤ BI, ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
      pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bi hb
    rcases Nat.lt_or_ge bi BI with lt | ge
    · exact cS_before cS bi lt
    · obtain rfl : bi = BI := by omega
      exact ⟨i, sb, arm, fr0, h1, h2, h3, h4⟩
  have bss : ss.val < 4294967296 := by scalar_tac
  unfold certcheck_mach.path_check.src_row_at at h
  peel_bind h as ⟨out, bad⟩ with hl
  have post : bad = false ∧ ∃ b' k', out = some (b', k', true) := by
    unfold certcheck_mach.path_check.src_row_at_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.2.2.1 = false ∧ ((x.2.1 = none ∧ x.2.2.2.val ≤ BI ∧ Cnt f pc x.2.2.2.val x.1.val) ∨
        ∃ b' k', x.2.1 = some (b', k', true)))
      (fun y => y.2 = false ∧ ∃ b' k', y.1 = some (b', k', true)) ?_ ?_ _ _
      ⟨rfl, .inl ⟨rfl, by simp, by first | exact Cnt.zero | simpa using (Cnt.zero (f := f) (pc := pc))⟩⟩ hl
    · rintro ⟨st, ou, bd, bi⟩ ⟨st', ou', bd', bi'⟩ ⟨hbd, inv⟩ step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step hbd inv ⊢
      subst hbd
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hou, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hbad, -⟩ | ⟨-, step⟩
      · cases hbad
      obtain ⟨rfl, hle, c⟩ : ou = none ∧ bi.val ≤ BI ∧ Cnt f pc bi.val st.val := by
        rcases inv with inv | ⟨_, _, rfl⟩
        · exact inv
        · simp [core.option.Option.is_none] at hou
      obtain ⟨i0, sb0, arm0, fr, q1, q2, q3, q4⟩ := all bi.val hle
      peel_bind step as i1 with hi1
      obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
      obtain rfl : i1 = i0 := by
        rw [List.getElem?_eq_getElem l1, ← e1] at q1
        exact Option.some.inj q1
      peel_bind step as b1 with hb1
      have hb1v := BeamcProofs.SsaSym.Ext.cast_usize_val hb1
      peel_bind step as ⟨s1, o1, d1⟩ with hm
      peel_bind step as bi1 with hbi1
      have hbi1v := BeamcProofs.CertCheck.RegRoles.add1 hbi1
      ok_inj step
      obtain ⟨es, eo, ed, eb⟩ := step
      rw [← es, ← eo, ← ed, ← eb]
      clear es eo ed eb
      rw [ite_eq_iff] at hm
      rcases hm with ⟨g, -⟩ | ⟨-, hm⟩
      · exfalso
        have g' : f.blocks.val.length ≤ b1.val := g
        have := (List.getElem?_eq_some_iff.mp q2).1
        omega
      rw [ite_eq_iff] at hm
      rcases hm with ⟨g, -⟩ | ⟨-, hm⟩
      · exfalso
        have g' : pc.f_arms.val.length ≤ bi.val := g
        have := (List.getElem?_eq_some_iff.mp q3).1
        omega
      peel_bind hm as sb1 with hsb'
      obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
      obtain rfl : sb1 = sb0 := by
        rw [← hb1v, List.getElem?_eq_getElem l2, ← e2] at q2
        exact Option.some.inj q2
      peel_bind hm as arm1 with harm'
      obtain ⟨l3, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm'
      obtain rfl : arm1 = arm0 := by
        rw [List.getElem?_eq_getElem l3, ← e3] at q3
        exact Option.some.inj q3
      peel_bind hm as fr' with hfr
      obtain rfl : fr = fr' := Result.ok_injective (q4.symm.trans hfr)
      peel_bind hm as n with hn
      peel_bind hm as out2 with ho
      peel_bind hm as i5 with hi5
      peel_bind hm as st2 with hst2
      peel_bind hm as st3 with hst3
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2.1, ← e.2.2]
      clear e hm
      refine ⟨rfl, ?_⟩
      have hnv : (fr = ssa_sym.sym.NONE ∧ n.val = sb1.instrs.val.length ∧
            width sb1 fr = sb1.instrs.val.length + 1) ∨
          (fr ≠ ssa_sym.sym.NONE ∧ n.val = fr.val + 1 ∧ width sb1 fr = fr.val + 1) := by
        rw [ite_eq_iff] at hn
        rcases hn with ⟨c, hn⟩ | ⟨c, hn⟩
        · have c' : fr ≠ ssa_sym.sym.NONE := by simpa using c
          peel_bind hn as j with hj
          exact .inr ⟨c', by rw [BeamcProofs.CertCheck.RegRoles.add1 hn, BeamcProofs.SsaSym.Ext.cast_usize_val hj], if_neg c'⟩
        · have c' : fr = ssa_sym.sym.NONE := Classical.byContradiction fun g => c (by simpa using g)
          exact .inl ⟨c', congrArg UScalar.val (Result.ok_injective hn).symm, if_pos c'⟩
      have bst : st.val < 4294967296 := by scalar_tac
      by_cases hlt : bi.val < BI
      · left
        have c' : Cnt f pc (bi.val + 1) (st.val + width sb1 fr) := .next c q1 q2 q3 q4
        have m := cS.mono c' (by omega)
        have ho' : out2 = none := by
          rw [ite_eq_iff] at ho
          rcases ho with ⟨c1, ho⟩ | ⟨-, ho⟩
          · peel_bind ho as j with hj
            peel_bind ho as j1 with hj1
            rw [ite_eq_iff] at ho
            rcases ho with ⟨c2, ho⟩ | ⟨-, ho⟩
            · exfalso
              have a := BeamcProofs.SsaSym.Ext.cast_usize_val hj1
              have b := BeamcProofs.CertCheck.RegRoles.sub32 hj
              have c2' : j1.val < n.val := c2
              have c1' : st.val ≤ ss.val := c1
              rcases hnv with ⟨-, a1, b1⟩ | ⟨-, a1, b1⟩ <;> omega
            · exact (Result.ok_injective ho).symm
          · exact (Result.ok_injective ho).symm
        have s2 : st2.val = min 4294967295 (st.val + i5.val) := by
          rw [← Result.ok_injective hst2]; exact BeamcProofs.CertCheck.CutWalk.sat_val _ _
        have s3 : (fr = ssa_sym.sym.NONE ∧ st3.val = min 4294967295 (st2.val + 1)) ∨
            (fr ≠ ssa_sym.sym.NONE ∧ st3.val = st2.val) := by
          rw [ite_eq_iff] at hst3
          rcases hst3 with ⟨c, h⟩ | ⟨c, h⟩
          · exact .inr ⟨by simpa using c, congrArg UScalar.val (Result.ok_injective h).symm⟩
          · refine .inl ⟨Classical.byContradiction fun g => c (by simpa using g), ?_⟩
            have one : (1#u32 : Std.U32).val = 1 := by first | rfl | simp
            have := BeamcProofs.CertCheck.CutWalk.sat_val st2 1#u32
            rw [one] at this
            rw [← Result.ok_injective h]; exact this
        have n32 : n.val < 4294967296 := by
          rcases hnv with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> omega
        have i5v := BeamcProofs.CertCheck.CutWalk.usize_u32 hi5 n32
        have e3 : st3.val = st.val + width sb1 fr := by
          rcases hnv with ⟨g, a, b⟩ | ⟨g, a, b⟩ <;> rcases s3 with ⟨g', s3⟩ | ⟨g', s3⟩
          · omega
          · exact absurd g g'
          · exact absurd g' g
          · omega
        refine ⟨ho', by omega, ?_⟩
        rw [hbi1v, e3]
        exact c'
      · right
        obtain rfl : BI = bi.val := by omega
        have es := cS.det c
        obtain rfl := Option.some.inj (h1.symm.trans q1)
        obtain rfl := Option.some.inj (h2.symm.trans q2)
        obtain rfl := Option.some.inj (h3.symm.trans q3)
        obtain rfl := Result.ok_injective (h4.symm.trans q4)
        have kn : k < n.val := by
          rcases hnv with ⟨g, -, -⟩ | ⟨-, a, -⟩
          · exact absurd g hfr_ne
          · omega
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c1, -⟩
        swap
        · exact (c1 (show st.val ≤ ss.val by omega)).elim
        peel_bind ho as j with hj
        have b := BeamcProofs.CertCheck.RegRoles.sub32 hj
        peel_bind ho as j1 with hj1
        have a := BeamcProofs.SsaSym.Ext.cast_usize_val hj1
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c2, -⟩
        swap
        · exact (c2 (show j1.val < n.val by omega)).elim
        peel_bind ho as k1 with hk1
        have a1 := BeamcProofs.SsaSym.Ext.cast_usize_val hk1
        peel_bind ho as i7 with hi7
        have hfr0_lt : fr0.val < 4294967296 := by scalar_tac
        have hk1_eq : k1.val = fr0.val := by omega
        have a7 : i7.val = k1.val := by
          have := Result.ok_injective hi7
          rw [← this]
          exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [UScalar.max, UScalarTy.numBits]; omega)
        have heq7 : i7 = fr0 := UScalar.eq_of_val_eq (by omega)
        have ho_eq := (Result.ok_injective ho).symm
        rw [heq7] at ho_eq
        exact ⟨b1, k1, by simpa using ho_eq⟩
    · rintro ⟨st, ou, bd, bi⟩ ⟨o1, d1⟩ ⟨hbd, inv⟩ step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step hbd inv ⊢
      subst hbd
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨g, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨g, step⟩
        · rw [ite_eq_iff] at step
          rcases step with ⟨hbad, -⟩ | ⟨-, step⟩
          · cases hbad
          · peel_bind step as i1
            peel_bind step as b1
            peel_bind step as ⟨s1, o1', d1'⟩
            peel_bind step as bi1
            simp at step
        · ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          refine ⟨rfl, ?_⟩
          rcases inv with ⟨rfl, -⟩ | h'
          · simp [core.option.Option.is_none] at g
          · exact h'
      · rcases inv with ⟨-, hle, -⟩ | h'
        · exfalso
          have hg' : pc.f_blocks.val.length ≤ bi.val := Nat.le_of_not_lt g
          have := (List.getElem?_eq_some_iff.mp h1).1; omega
        · ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          exact ⟨rfl, h'⟩
  change (if bad = true then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hbad, -⟩ | ⟨-, h⟩
  · exact absurd (hbad ▸ post.1) (by decide)
  · rw [← Result.ok_injective h]; exact post.2

set_option maxHeartbeats 2000000 in
private theorem src_row_at_pos {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {BI S k : Nat}
    (cS : Cnt f pc BI S) {i arm fr0 : Std.U32} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (h1 : pc.f_blocks.val[BI]? = some i) (h2 : f.blocks.val[i.val]? = some sb)
    (h3 : pc.f_arms.val[BI]? = some arm) (h4 : opt_verify.cut.failure_row sb arm = ok fr0)
    (hss : ss.val = S + k) (hk : k < sb.instrs.val.length)
    (runs : fr0 ≠ ssa_sym.sym.NONE → k ≤ fr0.val)
    {o : Option (Std.Usize × Std.Usize × Bool)} (h : certcheck_mach.path_check.src_row_at f pc ss = ok o) :
    ∃ b' k' l, o = some (b', k', l) ∧ b'.val = i.val ∧ k'.val = k := by
  have cS_before : ∀ {bj s' : Nat}, Cnt f pc bj s' → ∀ bi < bj,
      ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
        pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bj s' hc
    induction hc with
    | zero => intro bi hb; omega
    | @next bj' t i' arm' fr' sb' c' q1' q2' q3' q4' ih =>
      intro bi hb
      rcases Nat.lt_or_ge bi bj' with lt | ge
      · exact ih bi lt
      · obtain rfl : bi = bj' := by omega
        exact ⟨i', sb', arm', fr', q1', q2', q3', q4'⟩
  have all : ∀ bi ≤ BI, ∃ i sb arm fr, pc.f_blocks.val[bi]? = some i ∧ f.blocks.val[i.val]? = some sb ∧
      pc.f_arms.val[bi]? = some arm ∧ opt_verify.cut.failure_row sb arm = ok fr := by
    intro bi hb
    rcases Nat.lt_or_ge bi BI with lt | ge
    · exact cS_before cS bi lt
    · obtain rfl : bi = BI := by omega
      exact ⟨i, sb, arm, fr0, h1, h2, h3, h4⟩
  have bss : ss.val < 4294967296 := by scalar_tac
  unfold certcheck_mach.path_check.src_row_at at h
  peel_bind h as ⟨out, bad⟩ with hl
  have post : bad = false ∧ ∃ b' k' l, out = some (b', k', l) ∧ b'.val = i.val ∧ k'.val = k := by
    unfold certcheck_mach.path_check.src_row_at_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun x => x.2.2.1 = false ∧ ((x.2.1 = none ∧ x.2.2.2.val ≤ BI ∧ Cnt f pc x.2.2.2.val x.1.val) ∨
        ∃ b' k' l, x.2.1 = some (b', k', l) ∧ b'.val = i.val ∧ k'.val = k))
      (fun y => y.2 = false ∧ ∃ b' k' l, y.1 = some (b', k', l) ∧ b'.val = i.val ∧ k'.val = k) ?_ ?_ _ _
      ⟨rfl, .inl ⟨rfl, by simp, by first | exact Cnt.zero | simpa using (Cnt.zero (f := f) (pc := pc))⟩⟩ hl
    · rintro ⟨st, ou, bd, bi⟩ ⟨st', ou', bd', bi'⟩ ⟨hbd, inv⟩ step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step hbd inv ⊢
      subst hbd
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hou, step⟩ | ⟨-, step⟩
      swap
      · simp at step
      rw [ite_eq_iff] at step
      rcases step with ⟨hbad, -⟩ | ⟨-, step⟩
      · cases hbad
      obtain ⟨rfl, hle, c⟩ : ou = none ∧ bi.val ≤ BI ∧ Cnt f pc bi.val st.val := by
        rcases inv with inv | ⟨_, _, _, rfl, -⟩
        · exact inv
        · simp [core.option.Option.is_none] at hou
      obtain ⟨i0, sb0, arm0, fr, q1, q2, q3, q4⟩ := all bi.val hle
      peel_bind step as i1 with hi1
      obtain ⟨l1, e1⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi1
      obtain rfl : i1 = i0 := by
        rw [List.getElem?_eq_getElem l1, ← e1] at q1
        exact Option.some.inj q1
      peel_bind step as b1 with hb1
      have hb1v := BeamcProofs.SsaSym.Ext.cast_usize_val hb1
      peel_bind step as ⟨s1, o1, d1⟩ with hm
      peel_bind step as bi1 with hbi1
      have hbi1v := BeamcProofs.CertCheck.RegRoles.add1 hbi1
      ok_inj step
      obtain ⟨es, eo, ed, eb⟩ := step
      rw [← es, ← eo, ← ed, ← eb]
      clear es eo ed eb
      rw [ite_eq_iff] at hm
      rcases hm with ⟨g, -⟩ | ⟨-, hm⟩
      · exfalso
        have g' : f.blocks.val.length ≤ b1.val := g
        have := (List.getElem?_eq_some_iff.mp q2).1
        omega
      rw [ite_eq_iff] at hm
      rcases hm with ⟨g, -⟩ | ⟨-, hm⟩
      · exfalso
        have g' : pc.f_arms.val.length ≤ bi.val := g
        have := (List.getElem?_eq_some_iff.mp q3).1
        omega
      peel_bind hm as sb1 with hsb'
      obtain ⟨l2, e2⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb'
      obtain rfl : sb1 = sb0 := by
        rw [← hb1v, List.getElem?_eq_getElem l2, ← e2] at q2
        exact Option.some.inj q2
      peel_bind hm as arm1 with harm'
      obtain ⟨l3, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm'
      obtain rfl : arm1 = arm0 := by
        rw [List.getElem?_eq_getElem l3, ← e3] at q3
        exact Option.some.inj q3
      peel_bind hm as fr' with hfr
      obtain rfl : fr = fr' := Result.ok_injective (q4.symm.trans hfr)
      peel_bind hm as n with hn
      peel_bind hm as out2 with ho
      peel_bind hm as i5 with hi5
      peel_bind hm as st2 with hst2
      peel_bind hm as st3 with hst3
      have e := Result.ok_injective hm
      simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2.1, ← e.2.2]
      clear e hm
      refine ⟨rfl, ?_⟩
      have hnv : (fr = ssa_sym.sym.NONE ∧ n.val = sb1.instrs.val.length ∧
            width sb1 fr = sb1.instrs.val.length + 1) ∨
          (fr ≠ ssa_sym.sym.NONE ∧ n.val = fr.val + 1 ∧ width sb1 fr = fr.val + 1) := by
        rw [ite_eq_iff] at hn
        rcases hn with ⟨c, hn⟩ | ⟨c, hn⟩
        · have c' : fr ≠ ssa_sym.sym.NONE := by simpa using c
          peel_bind hn as j with hj
          exact .inr ⟨c', by rw [BeamcProofs.CertCheck.RegRoles.add1 hn, BeamcProofs.SsaSym.Ext.cast_usize_val hj], if_neg c'⟩
        · have c' : fr = ssa_sym.sym.NONE := Classical.byContradiction fun g => c (by simpa using g)
          exact .inl ⟨c', congrArg UScalar.val (Result.ok_injective hn).symm, if_pos c'⟩
      have bst : st.val < 4294967296 := by scalar_tac
      by_cases hlt : bi.val < BI
      · left
        have c' : Cnt f pc (bi.val + 1) (st.val + width sb1 fr) := .next c q1 q2 q3 q4
        have m := cS.mono c' (by omega)
        have ho' : out2 = none := by
          rw [ite_eq_iff] at ho
          rcases ho with ⟨c1, ho⟩ | ⟨-, ho⟩
          · peel_bind ho as j with hj
            peel_bind ho as j1 with hj1
            rw [ite_eq_iff] at ho
            rcases ho with ⟨c2, ho⟩ | ⟨-, ho⟩
            · exfalso
              have a := BeamcProofs.SsaSym.Ext.cast_usize_val hj1
              have b := BeamcProofs.CertCheck.RegRoles.sub32 hj
              have c2' : j1.val < n.val := c2
              have c1' : st.val ≤ ss.val := c1
              rcases hnv with ⟨-, a1, b1⟩ | ⟨-, a1, b1⟩ <;> omega
            · exact (Result.ok_injective ho).symm
          · exact (Result.ok_injective ho).symm
        have s2 : st2.val = min 4294967295 (st.val + i5.val) := by
          rw [← Result.ok_injective hst2]; exact BeamcProofs.CertCheck.CutWalk.sat_val _ _
        have s3 : (fr = ssa_sym.sym.NONE ∧ st3.val = min 4294967295 (st2.val + 1)) ∨
            (fr ≠ ssa_sym.sym.NONE ∧ st3.val = st2.val) := by
          rw [ite_eq_iff] at hst3
          rcases hst3 with ⟨c, h⟩ | ⟨c, h⟩
          · exact .inr ⟨by simpa using c, congrArg UScalar.val (Result.ok_injective h).symm⟩
          · refine .inl ⟨Classical.byContradiction fun g => c (by simpa using g), ?_⟩
            have one : (1#u32 : Std.U32).val = 1 := by first | rfl | simp
            have := BeamcProofs.CertCheck.CutWalk.sat_val st2 1#u32
            rw [one] at this
            rw [← Result.ok_injective h]; exact this
        have n32 : n.val < 4294967296 := by
          rcases hnv with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> omega
        have i5v := BeamcProofs.CertCheck.CutWalk.usize_u32 hi5 n32
        have e3 : st3.val = st.val + width sb1 fr := by
          rcases hnv with ⟨g, a, b⟩ | ⟨g, a, b⟩ <;> rcases s3 with ⟨g', s3⟩ | ⟨g', s3⟩
          · omega
          · exact absurd g g'
          · exact absurd g' g
          · omega
        refine ⟨ho', by omega, ?_⟩
        rw [hbi1v, e3]
        exact c'
      · right
        obtain rfl : BI = bi.val := by omega
        have es := cS.det c
        obtain rfl := Option.some.inj (h1.symm.trans q1)
        obtain rfl := Option.some.inj (h2.symm.trans q2)
        obtain rfl := Option.some.inj (h3.symm.trans q3)
        obtain rfl := Result.ok_injective (h4.symm.trans q4)
        have kn : k < n.val := by
          rcases hnv with ⟨-, a, -⟩ | ⟨g, a, -⟩
          · omega
          · have := runs g; omega
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c1, -⟩
        swap
        · exact (c1 (show st.val ≤ ss.val by omega)).elim
        peel_bind ho as j with hj
        have b := BeamcProofs.CertCheck.RegRoles.sub32 hj
        peel_bind ho as j1 with hj1
        have a := BeamcProofs.SsaSym.Ext.cast_usize_val hj1
        rw [ite_eq_iff] at ho
        rcases ho with ⟨-, ho⟩ | ⟨c2, -⟩
        swap
        · exact (c2 (show j1.val < n.val by omega)).elim
        peel_bind ho as k1 with hk1
        have a1 := BeamcProofs.SsaSym.Ext.cast_usize_val hk1
        peel_bind ho as i7
        exact ⟨b1, k1, _, (Result.ok_injective ho).symm, hb1v, by omega⟩
    · rintro ⟨st, ou, bd, bi⟩ ⟨o1, d1⟩ ⟨hbd, inv⟩ step
      unfold certcheck_mach.path_check.src_row_at_loop.body at step
      dsimp only at step hbd inv ⊢
      subst hbd
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨g, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨g, step⟩
        · rw [ite_eq_iff] at step
          rcases step with ⟨hbad, -⟩ | ⟨-, step⟩
          · cases hbad
          · peel_bind step as i1
            peel_bind step as b1
            peel_bind step as ⟨s1, o1', d1'⟩
            peel_bind step as bi1
            simp at step
        · ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          refine ⟨rfl, ?_⟩
          rcases inv with ⟨rfl, -⟩ | h'
          · simp [core.option.Option.is_none] at g
          · exact h'
      · rcases inv with ⟨-, hle, -⟩ | h'
        · exfalso
          have hg' : pc.f_blocks.val.length ≤ bi.val := Nat.le_of_not_lt g
          have := (List.getElem?_eq_some_iff.mp h1).1; omega
        · ok_inj step
          obtain ⟨rfl, rfl⟩ := step
          exact ⟨rfl, h'⟩
  change (if bad = true then _ else _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hbad, -⟩ | ⟨-, h⟩
  · exact absurd (hbad ▸ post.1) (by decide)
  · rw [← Result.ok_injective h]; exact post.2

variable {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
  {pc : BeamcCore.Opt.opt_verify.cut.PathCert}



/-- Extra facts from a barrier's `SrcSync` branches so `CallMove` can construct
`NonLeftTvr` without rebuilding `NonLeftTvr.lean`. -/
def SrcBarrierSync (X : CutCtx World) (c : Nat) (pi ci : Std.Usize)
    (ar0 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (psT ps' : certcheck_mach.path_check.P)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal))
    (npin : Nat → Option (BitVec 64)) (σ' : State World) : Prop :=
  (¬ ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock),
    X.f.blocks.val[b]? = some sb ∧
    BeamcProofs.SsaSym.Ext.LeftTerm sb.term ∧
    σ'.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) →
  ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
    ∃ (b k : Nat) (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P)
      (Es : Env),
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
      ar2.nodes.val <+: arS.nodes.val ∧
      psS.bars.val = psS0.bars.val ∧
      psS.next_bar.val = ps'.bars.val.length ∧
      (∀ (w : Std.U32) (v : BeamcCore.Opt.ssa.ValId) (x : FullVal),
        arS.nodes.val[w.val]? = some (.Val v) →
        excVn psT ps' npin vn w.val = some (.Term, x) →
        BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena arS) Es w.val = some x) ∧
      ∃ pos, BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es X.f X.entry psS
        σ'.frame.regs pos

/-- **`SrcPart` across a paired barrier.** `land`: how the call returns, at the one source state the row's
barrier is reached in, with PW-VAL there (`RetWord.pwVal_at`); `gone`: how a tail BIF's call
returns, with everything the walk knows at the terminator. It is a premise of a call that *returned*: a BIF
that raised leaves by the raise's arrival (`src_exit_bif_raise`), and the assembly tells the two apart first.
`exc`: a path whose row leaves by its exception edge claims a raise, so it has lost its source (`SrcOff`). -/
theorem srcPart_barrier (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (nf : ¬ IsFunArity op imm)
    (no2 : ar2.overflow = false)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {σs σ' : State World}
    {rv rv' : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    -- the target's valuation before the step
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {Vw : BeamcProofs.Sim.HeapView → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {npin : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (gone : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpx : pi.val < X.cert.paths.val.length) x' b' sb bu fr (z : BState) arm ts ar' ps1 w',
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' →
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z →
      z.2.2.2.1.val = sb.instrs.val.length → BeamcProofs.SsaSym.Ext.LeftTerm sb.term →
      certcheck_mach.path_check.src_term z.1 X.f X.cert.paths.val[pi.val] z.2.1 bu arm z.2.2.1 =
        ok (.Exit ts, ar', ps1, w') → ps1.next_pair.val = z.2.1.next_pair.val + 1 →
      z.2.1.next_pair.val = psT.bars.val.length →
      ∀ (Es : Env) (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
      EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es →
      ValLinkV z.1 z.1 vn Es → VnIn z.1 vn → PendVal pw z.1 psT vn Es →
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 →
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
        σ'.frame.point.pc = blockPc X.f X.base b' + sb.instrs.val.length ∧ SrcLeaves X σ' fun v =>
        ∀ bar r, ps'.bars.val[psT.bars.val.length]? = some bar → bar.results.val = [r] → rv' r v)
    (land : ∀ (Es : Env) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (z : BState) (σ1 : State World)
      (tr1 : BeamcProofs.Spec.Trace), ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 →
      X.f.blocks.val[b']? = some sb → z.2.1.next_pair.val = psT.bars.val.length →
      ∀ ins key, sb.instrs.val[z.2.2.2.1.val]? = some ins →
        certcheck_mach.path_check.barrier_key ins = ok (some key) → BeamcProofs.SsaSym.Ext.addSub ins = false →
        BeamcProofs.SsaSym.Ext.funArityPrim ins = false →
        (SrcRet X.runtime X.code X.entry ins σ1 σ' ∧
        (∀ d r, verifierDestinations ins = [d] →
          (∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧ bar.results.val = [r]) → Pend psT r.val →
          ¬ Pend ps' r.val → ValAt ar r.val d.val → pw.val d.val = σ'.frame.regs (slot X.entry d))) ∨
        ExcRet X psT ps' ar pw ins σ1 σ')
    -- a path on which the row raised claims the other outcome
    {npin' : Nat → Option (BitVec 64)}
    (exc : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∀ (hpx : pi.val < X.cert.paths.val.length) x' b' sb bu fr (z : BState) (σ1 : State World)
        (tr1 : BeamcProofs.Spec.Trace) (Es : Env),
      Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' →
      RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z →
      RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z → z.2.1.next_pair.val = psT.bars.val.length →
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1 →
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin') :
    (SrcPart X c σ' pi ci ar0 w0 ps' (excVn psT ps' npin vn) pw st2.epoch.val rv' ∧
      SrcBarrierSync X c pi ci ar0 ar2 w0 psT ps' vn npin σ') ∨
      (SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin' ∧
        ∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
          ∃ (hpx : pi.val < X.cert.paths.val.length), ∃ x' b' sb bu fr z,
            Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
              X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' ∧
            RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z ∧
            RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z ∧
            z.2.1.next_pair.val = psT.bars.val.length) := by
  by_cases hOffR : SrcOff X pi ci ar0 w0 ps' st2.epoch.val npin' ∧
      ∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 ∧
        ∃ (hpx : pi.val < X.cert.paths.val.length), ∃ x' b' sb bu fr z,
          Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
            X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x' ∧
          RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z ∧
          RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z ∧
          z.2.1.next_pair.val = psT.bars.val.length
  · exact .inr hOffR
  refine .inl ?_
  suffices Hback : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      (∃ (b k : Nat) (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P)
        (Es : Env) (σp : State World),
        Lag X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS σ' σp ∧
        SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
        psS.next_pair.val = ps'.bars.val.length ∧
        σp.currentModule = X.m ∧ σp.frame.point.pc = blockPc X.f X.base b + k ∧
        BeamcProofs.SsaSym.Ext.EnvDenote (absArena arS) Es X.f X.entry psS σp.frame.regs (b, k) ∧
        EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
        (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
        DeadIsMapGet arS psS ps' (excVn psT ps' npin vn) Es ∧
        PendVal pw arS ps' (excVn psT ps' npin vn) Es ∧
        EpsOk X.linked X.f Es arS psS st2.epoch.val ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k) ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp ∧
        ar2.nodes.val <+: arS.nodes.val ∧
        psS.bars.val = psS0.bars.val ∧
        psS.next_bar.val = ps'.bars.val.length ∧
        σp = σ') ∨
      SrcLeft X c σ' pi ci arS0 psS0 wS0 ps' (excVn psT ps' npin vn) pw st2.epoch.val rv' by
    refine ⟨fun arS0 psS0 wS0 hs => ?_, fun hnl arS0 psS0 wS0 hs => ?_⟩
    · rcases Hback arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, -, -, -, -⟩ | hL
      · exact .inl ⟨b, k, arS, psS, Es, σp, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
      · exact .inr hL
    · rcases Hback arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, -, r2, -, -, -, r6, -, -, -, r10, r11, -, -, -, -, hpre, hbars, hnb, hσ⟩ | hL
      · subst hσ
        refine ⟨b, k, arS, psS, Es, r2, hpre, hbars, hnb, ?_, ⟨(b, k), r6⟩⟩
        intro w v x hwS hvn
        rcases r10.1 w.val .Term x (r10.2 w.val _ hvn) hvn with hd | hdead
        · exact hd
        · exact absurd hwS ((r11 w.val .Term x hdead hvn).2 v)
      · obtain ⟨_, bu, sb, _, _, _, _, _, _, _, _, _, _, hsb, ⟨_, hterm, _⟩,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpc, _⟩ := hL
        exact (hnl ⟨bu.val, sb, hsb, hterm, hpc⟩).elim
  intro arS0 psS0 wS0 hs
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep : st.epoch = y.2.1.epoch := by
    have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl hy, rfl⟩)
    rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact UScalar.eq_of_val_eq h
  have pre : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow R gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  obtain ⟨-, -, ⟨-, pre2⟩, hnb0, ⟨res, hbar⟩, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit,
    hnames, ⟨link, vin⟩, hnd, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · -- the source has left: it has no barrier pair to come
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hbar).1
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) (Vw := Vw) hep al pre
    hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, h1, h2, h5, hn, st1, er1, at1, -, g, pk1, hreadZ⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
      hmod hpcσ env S link (fun i t v hd hv u => (hnd i t v hd hv).2 u) eps reach safe
      (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
      (fun _ h => litTuplesOk_of_facts lf hlit hnames.1 h)
  obtain ⟨tr1, st1, er1, -⟩ := sil.1.andThen st1 er1 pk1
  -- the arena at the row
  have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
    srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨⟨nov, bd, -⟩, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
  have gz : arS.nodes.val <+: z.1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix (g.2 nov (by omega))
  obtain ⟨link', vin'⟩ := ValLinkV.grow gz vin link
  have hndZ : DeadIsMapGet z.1 z.2.1 psT vn Es :=
    deadIsMapGet_of_env gz vin hnd hreadZ (by
      have hlen : (BeamcProofs.SsaSym.Ext.absArena z.1).length = z.1.nodes.val.length := List.length_map _
      have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
      omega) at1.env
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, ar', ps1, w', hterm, hst, hnp1⟩ | hrais
  rotate_left 2
  · exact absurd ⟨exc arS0 psS0 wS0 hs hpx x' b' sb bu fr z σ1 tr1 Es h1 h2 hrais hn st1 at1,
      arS0, psS0, wS0, hs, hpx, x', b', sb, bu, fr, z, h1, h2, hrais, hn⟩ hOffR
  rotate_left
  · exact .inr (srcLeft_of_row R gcG hA ht hpc hsg sf ct hi hte no2 hs envT hlit hnames h1 h2 hidx hterm hst hnp1
      hn at1 link' vin' hndZ (pend.of_push gz rfl fun _ hb => hb)
      (gone arS0 psS0 wS0 hs hpx x' b' sb bu fr z arm ts ar' ps1 w' h1 h2 hidx hterm hst hnp1 hn Es σ1 tr1
        envT hlit hnames link' vin' (pend.of_push gz rfl fun _ hb => hb) st1 er1 at1))
  exact .inl (srcPart_barrier_row R gcG hA ht hpc hsg sf ct hi hte no2 hs
    S hnames (.refl _) h1 h2 hstep hl hq hn at1 link' vin' hndZ
    (pend.of_push gz rfl fun _ hb => hb)
    fun ins key hins hkey h => by
      have hnfs : BeamcProofs.SsaSym.Ext.funArityPrim ins = false := by
        obtain ⟨-, -, -, hnb0', ⟨res, hbar⟩, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
        have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
            some { step, op, imm, args, results := res, epoch := st.epoch } := by
          obtain ⟨-, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
          rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
        have hleft0 := h2.left
        have hsb0 := h2.hsb
        have hbu0 := h2.hbu
        obtain ⟨arz, ps, w, k0, left⟩ := z
        simp only at hleft0; subst hleft0
        obtain ⟨-, -, takes, r0, ar1, ps1, w1, left1, st1', k1', -, hrow, hl1, -, -, rfl⟩ := blk_cont hstep
        simp only at hl; subst hl
        obtain rfl := row_left_none hl1
        cases takes with
        | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
        | false =>
          simp only at hq hbz
          obtain ⟨blk, ins', uses, argsv, ara, hb, hins', -, -, -, -, hcase⟩ :=
            BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply hrow (fun e => by rw [e] at hq; omega)
          rw [hbu0, hsb0] at hb; cases hb
          rw [hins] at hins'; cases hins'
          rcases hcase with ⟨-, s3, arb, -, -, hbar_or⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_cb, -⟩
          · have ⟨key', ps1', ar3', r', w1', hkey', hpb⟩ :
                ∃ key' ps1' ar3' r' w1',
                  certcheck_mach.path_check.barrier_key ins = ok (some key') ∧
                  certcheck_mach.path_check.pair_barrier arb X.f X.cert.paths.val[pi.val] ps key' w = ok (some r', ar3', ps1', w1') := by
              rcases hbar_or with ⟨-, key', ps1', ar3', r', w1', _, _, hk', hp', -⟩ | ⟨-, key', ps1', ar3', r', w1', _, hk', hp', -⟩
              · exact ⟨key', ps1', ar3', r', w1', hk', hp'⟩
              · exact ⟨key', ps1', ar3', r', w1', hk', hp'⟩
            have hk : key' = key := Option.some.inj (Result.ok_injective (hkey'.symm.trans hkey))
            subst hk
            exact pair_notFunArity hpb hkey hbz nf
          · subst hins_cb
            rfl
      exact land Es b' sb z σ1 tr1 st1 er1 at1 h2.hsb hn ins key hins hkey ((h.resolve_left na).resolve_left nm) hnfs)

end BeamcProofs.CertCheck.CutWalk
