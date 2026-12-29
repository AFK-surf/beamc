import BeamcProofs.CertCheck.WalkSide
import BeamcProofs.CertCheck.WalkRecord
import BeamcProofs.CertCheck.ResVal
import BeamcProofs.CertCheck.PairedDisj

/-!
# The alive table along the target walk (EVENT-STEP; LV)

`aliveIn_run`: from a start where every alive node is in the arena and none is a pending paired result
(`AliveIn`), the same holds at every running state of the walk, for its epoch. A boundary's table has
only nodes of the table before and, at a `Barrier`, the barrier's results (`barrier_alive`,
`gc_alive`): those are new `Fresh` nodes, or the paired values of its own `bar_res` entry, which no
other entry has (`ResDisj`, `PairedVal.paired_results_disj`) and which stop being pending there.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.AliveStep

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.CutWalk (WalkRun iter_running GcGrows BarrierGcGrowsP barGrows walkRun_grow
  tgt_event_grow finishBarrier_grow)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.PendPin (Pend)
open BeamcProofs.CertCheck.ResVal (ResVal tgtEvent_barRes walkRun_barRes resVal_run)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)

/-! ## The table a boundary pushes -/

theorem boundary_alive_loop0_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {prev : Slice Std.U32} {out0 out : alloc.vec.Vec Std.U32} {i : Std.Usize}
    (h : certcheck_mach.path_check.boundary_alive_loop0 ar st prev out0 i = ok out)
    (h0 : ∀ u ∈ out0.val, u ∈ prev.val) : ∀ u ∈ out.val, u ∈ prev.val := by
  unfold certcheck_mach.path_check.boundary_alive_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec Std.U32 × Std.Usize => ∀ u ∈ x.1.val, u ∈ prev.val)
    (fun y => ∀ u ∈ y.val, u ∈ prev.val) ?_ ?_ _ _ h0 h
  · rintro ⟨o, k⟩ x' hI step
    unfold certcheck_mach.path_check.boundary_alive_loop0.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step as n with hn
      peel_bind step as n1
      peel_bind step as iv
      peel_bind step as held
      peel_bind step as held1
      peel_bind step as held2
      peel_bind step as o1 with ho
      peel_bind step as k1
      ok_inj step; subst step
      obtain ⟨hlt, hnv⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hn
      show ∀ u ∈ o1.val, u ∈ prev.val
      split at ho
      · split at ho
        · peel_bind ho as b
          split at ho
          · rw [← Result.ok_injective ho]; exact hI
          · intro u hu
            rw [push_val ho] at hu
            rcases List.mem_append.mp hu with hu | hu
            · exact hI u hu
            · rw [List.mem_singleton] at hu
              rw [hu, hnv]; exact List.getElem_mem hlt
        · rw [← Result.ok_injective ho]; exact hI
      · rw [← Result.ok_injective ho]; exact hI
    · simp at step
  · rintro ⟨o, k⟩ y hI step
    unfold certcheck_mach.path_check.boundary_alive_loop0.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      simp at step
    · ok_inj step; subst step; exact hI

theorem boundary_alive_loop1_sub {res : Slice Std.U32} {out0 out : alloc.vec.Vec Std.U32}
    {i : Std.Usize} (h : certcheck_mach.path_check.boundary_alive_loop1 res out0 i = ok out) :
    ∀ u ∈ out.val, u ∈ out0.val ∨ u ∈ res.val := by
  unfold certcheck_mach.path_check.boundary_alive_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec Std.U32 × Std.Usize => ∀ u ∈ x.1.val, u ∈ out0.val ∨ u ∈ res.val)
    (fun y => ∀ u ∈ y.val, u ∈ out0.val ∨ u ∈ res.val) ?_ ?_ _ _ (fun u hu => .inl hu) h
  · rintro ⟨o, k⟩ x' hI step
    unfold certcheck_mach.path_check.boundary_alive_loop1.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step as n with hn
      peel_bind step as b
      peel_bind step as o1 with ho
      peel_bind step as k1
      ok_inj step; subst step
      obtain ⟨hlt, hnv⟩ := BeamcProofs.CertCheck.Samples.sidx_ok hn
      show ∀ u ∈ o1.val, u ∈ out0.val ∨ u ∈ res.val
      split at ho
      · rw [← Result.ok_injective ho]; exact hI
      · intro u hu
        rw [push_val ho] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hI u hu
        · rw [List.mem_singleton] at hu
          rw [hu, hnv]; exact .inr (List.getElem_mem hlt)
    · simp at step
  · rintro ⟨o, k⟩ y hI step
    unfold certcheck_mach.path_check.boundary_alive_loop1.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step
      peel_bind step
      peel_bind step
      peel_bind step
      simp at step
    · ok_inj step; subst step; exact hI

theorem tgt_event_loop2_sub {res now0 now : alloc.vec.Vec Std.U32}
    {i : Std.Usize} (h : certcheck_mach.path_check.tgt_event_loop2 res now0 i = ok now) :
    ∀ u ∈ now.val, u ∈ now0.val ∨ u ∈ res.val := by
  unfold certcheck_mach.path_check.tgt_event_loop2 at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : alloc.vec.Vec Std.U32 × Std.Usize => ∀ u ∈ x.1.val, u ∈ now0.val ∨ u ∈ res.val)
    (fun y => ∀ u ∈ y.val, u ∈ now0.val ∨ u ∈ res.val) ?_ ?_ _ _ (fun u hu => .inl hu) h
  · rintro ⟨o, k⟩ x' hI step
    unfold certcheck_mach.path_check.tgt_event_loop2.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step as n with hn
      peel_bind step as o1 with ho
      peel_bind step as k1
      ok_inj step; subst step
      obtain ⟨hlt, hnv⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hn
      show ∀ u ∈ o1.val, u ∈ now0.val ∨ u ∈ res.val
      intro u hu
      rw [push_val ho] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hI u hu
      · rw [List.mem_singleton] at hu
        rw [hu, hnv]; exact .inr (List.getElem_mem hlt)
    · simp at step
  · rintro ⟨o, k⟩ y hI step
    unfold certcheck_mach.path_check.tgt_event_loop2.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step
      peel_bind step
      peel_bind step
      simp at step
    · ok_inj step; subst step; exact hI

/-- **A collection's alive table** has only nodes of the one before and results. -/
theorem boundary_alive_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {prev res : Slice Std.U32} {out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.boundary_alive ar st prev res = ok out) :
    ∀ u ∈ out.val, u ∈ prev.val ∨ u ∈ res.val := by
  unfold certcheck_mach.path_check.boundary_alive at h
  peel_bind h as o with ho
  exact fun u hu => (boundary_alive_loop1_sub h u hu).imp_left
    (boundary_alive_loop0_sub ho (by simp [alloc.vec.Vec.new]) u)

/-- **A `Gc` step's alive table** has only nodes of the one before. -/
theorem gc_step_alive_sub {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {seg : opt_verify.seg.Segment}
    {st : certcheck_mach.MState} {step : Std.U32} {prev out : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.gc_step_alive ar seg st step prev = ok out) :
    ∀ u ∈ out.val, u ∈ prev.val := by
  unfold certcheck_mach.path_check.gc_step_alive at h
  peel_bind h as b
  split at h
  · rw [← Result.ok_injective h]; exact fun _ hu => hu
  · peel_bind h as s1 with hs
    have h1 : s1.val = [] := by
      rw [← Result.ok_injective hs]; first | rfl | simp [Std.Array.empty]
    intro u hu
    rcases boundary_alive_sub h u hu with hu | hu
    · simpa [BeamcProofs.Ssa.deref_val] using hu
    · rw [h1] at hu; cases hu

/-- `alive_at` at the epoch of the table pushed last. -/
theorem alive_at_push {q : certcheck_mach.path_check.P} {ep : Std.U32} {nw alv : alloc.vec.Vec Std.U32}
    {l : List (Std.U32 × alloc.vec.Vec Std.U32)} (hc : q.alive.val = l ++ [(ep, nw)])
    (h : certcheck_mach.path_check.alive_at q ep = ok alv) : alv = nw := by
  rw [alive_at_val h, hc, lastAl_append]
  simp [lastAl]

set_option maxHeartbeats 3000000 in
/-- **The alive table an accepted `Barrier` event pushes.** -/
theorem barrier_alive (bgc : BarrierGcGrowsP) {s : opt_verify.seg.Segment}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ (vals : alloc.vec.Vec Std.U32) (ar1 : BeamcCore.Opt.ssa_sym.sym.Arena)
      (res nw prev : alloc.vec.Vec Std.U32),
      (vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals) ∧
      BeamcProofs.CertCheck.TgtBarrier.L1Inv ar vals.val ar1 res.val ∧ Grow (ar1, st) (ar2, st2) ∧
      certcheck_mach.path_check.alive_at ps st.epoch = ok prev ∧
      ps1.alive.val = ps.alive.val ++ [(st2.epoch, nw)] ∧
      (∀ u ∈ nw.val, u ∈ prev.val ∨ u ∈ res.val) ∧
      ps1.bars.val = ps.bars.val ++ [{ step, op, imm, args, results := res, epoch := st.epoch }] := by
  unfold certcheck_mach.path_check.tgt_event at h
  simp only at h
  peel_bind h as i
  peel_bind h as ss
  peel_bind h as nres
  peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, v6, v7', v8', v9t, v10g, v11a, vmv, vps, vsd, vsp, vpw, vals⟩ with h0
  have hv : vals.val = [] ∨ ∃ e ∈ ps.bar_res.val, e.1 = step ∧ e.2 = vals := by
    simpa using BeamcProofs.CertCheck.TgtBarrier.loop0_vals h0 (.inl rfl)
  have k := loop0_log h0
  simp only at k
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := k
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨ar1, res⟩ with h1
  change (Std.bind _ _) = _ at h
  peel_bind h as prev with hprev
  have hpv : certcheck_mach.path_check.alive_at ps st.epoch = ok prev := by
    rw [← hprev]; exact (BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).symm
  change (Std.bind _ _) = _ at h
  peel_bind h as terms
  change (Std.bind _ _) = _ at h
  peel_bind h as ⟨b, ar3, st1, cur1⟩ with hf
  have l1 := BeamcProofs.CertCheck.TgtBarrier.loop1_spec h1 rfl
  have remap_eq : ∀ {st' : certcheck_mach.MState} {p0 p1 : certcheck_mach.path_check.P},
      certcheck_mach.path_check.remap_src_projs st' p0 = ok p1 →
      ∃ out, p1 = { p0 with src_proj_words := out } := by
    intro st' p0 p1 hrm
    unfold certcheck_mach.path_check.remap_src_projs at hrm
    obtain ⟨⟨_, gc⟩, -, hrm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrm
    cases gc
    · simp [Bool.false_eq_true] at hrm; exact ⟨p0.src_proj_words, hrm.symm⟩
    · simp at hrm
      obtain ⟨out, -, hrm⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrm
      exact ⟨out, (Result.ok_injective hrm).symm⟩
  have asp_spec : ∀ {a0 a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {s0 s1 : certcheck_mach.MState}
      {p0 p1 : certcheck_mach.path_check.P} {at_ : Std.U32},
      certcheck_mach.path_check.apply_src_projs a0 s0 p0 at_ = ok (a1, s1, p1) →
      Grow (a0, s0) (a1, s1) ∧ s1.epoch = s0.epoch ∧
      p1.alive = p0.alive ∧ p1.bars = p0.bars := by
    intro a0 a1 s0 s1 p0 p1 at_ hap
    unfold certcheck_mach.path_check.apply_src_projs at hap
    obtain ⟨⟨a', s', w'⟩, hl', hap⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hap
    have e := Result.ok_injective hap
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    refine ⟨?_, ?_, rfl, rfl⟩
    · unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
      refine BeamcProofs.Opt.Escape.loop_success _
        (fun y => Grow (a0, s0) (y.1, s0))
        (fun y => Grow (a0, s0) (y.1, s0)) ?_ ?_ _ _ ⟨List.prefix_refl _, id⟩ hl'
      · rintro ⟨a, s, ws, kl, j⟩ x' hg step
        unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
        dsimp only at step
        split at step
        · peel_bind step as q; peel_bind step as ⟨a2', s2', ws2', kl2'⟩ with hbr; peel_bind step as j1
          ok_inj step; subst step
          split at hbr
          · peel_bind hbr as bk; peel_bind hbr as ⟨s3', w1⟩
            change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a2', s2', ws2', kl2') at hbr
            split at hbr
            · peel_bind hbr as b'; peel_bind hbr as v3'; peel_bind hbr as b1'
              peel_bind hbr as v4'; peel_bind hbr as v5'; peel_bind hbr as i1'
              obtain ⟨⟨kk, a2''⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
              obtain ⟨⟨ad, a3''⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
              obtain ⟨⟨ll, a4''⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
              peel_bind hbr as v6'
              have e3 := Result.ok_injective hbr
              simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3
              have g1 := BeamcProofs.CertCheck.AddSound.imm_grows himm
              have g2 := BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd
              have g3 := BeamcProofs.CertCheck.AddSound.intern_grows hint
              exact ⟨hg.1.trans (g1.1.trans (g2.1.trans g3.1)),
                fun ho => g3.2 (g2.2.1 (g1.2 (hg.2 ho)))⟩
            · peel_bind hbr as kl_p
              have e3 := Result.ok_injective hbr
              simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact hg
          · have e3 := Result.ok_injective hbr
            simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, -, -, -⟩ := e3; exact hg
        · simp at step
      · rintro ⟨a, s, ws, kl, j⟩ y hg step
        unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
        dsimp only at step
        split at step
        · peel_bind step as q; peel_bind step as ⟨a2', s2', ws2', kl2'⟩; peel_bind step as j1; simp at step
        · ok_inj step; subst step; exact hg
    · unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
      refine BeamcProofs.Opt.Escape.loop_success _
        (fun y => y.2.1.epoch = s0.epoch)
        (fun y => y.2.1.epoch = s0.epoch) ?_ ?_ _ _ rfl hl'
      · rintro ⟨a, s, ws, kl, j⟩ x' hep step
        unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
        dsimp only at step
        split at step
        · peel_bind step as q; peel_bind step as ⟨a2', s2', ws2', kl2'⟩ with hbr; peel_bind step as j1
          ok_inj step; subst step
          split at hbr
          · peel_bind hbr as bk; peel_bind hbr as ⟨s3', w1⟩ with hw1
            have es3 : s3' = s := by
              split at hw1
              · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
              · peel_bind hw1 as w_p
                split at hw1
                · peel_bind hw1 as w2; exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
                · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a2', s2', ws2', kl2') at hbr
            split at hbr
            · peel_bind hbr as b'; peel_bind hbr as v3'; peel_bind hbr as b1'
              peel_bind hbr as v4'; peel_bind hbr as v5'; peel_bind hbr as i1'
              peel_bind hbr as ⟨kk, a2''⟩; peel_bind hbr as ⟨ad, a3''⟩
              peel_bind hbr as ⟨ll, a4''⟩; peel_bind hbr as v6'
              have e3 := Result.ok_injective hbr
              simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
              show s3'.epoch = s0.epoch; rw [es3]; exact hep
            · peel_bind hbr as kl_p
              have e3 := Result.ok_injective hbr
              simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3
              show s3'.epoch = s0.epoch; rw [es3]; exact hep
          · have e3 := Result.ok_injective hbr
            simp only [Prod.mk.injEq] at e3; obtain ⟨-, rfl, -, -⟩ := e3; exact hep
        · simp at step
      · rintro ⟨a, s, ws, kl, j⟩ y hep step
        unfold certcheck_mach.path_check.apply_src_projs_loop.body at step
        dsimp only at step
        split at step
        · peel_bind step as q; peel_bind step as ⟨a2', s2', ws2', kl2'⟩; peel_bind step as j1; simp at step
        · ok_inj step; subst step; exact hep
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨hb, h⟩ | ⟨-, h⟩
  · subst hb
    have g := finishBarrier_grow bgc hf
    peel_bind h as L
    peel_bind h as v13
    peel_bind h as b1
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h as l1'
      peel_bind h as v11
      peel_bind h as now with hnow
      peel_bind h as v12 with h12
      peel_bind h as v16 with h16
      peel_bind h as ps1' with hrm
      peel_bind h as ⟨ar4, st3, ps2'⟩ with hap
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      obtain ⟨g2, hep2, hal2, hbr2⟩ := asp_spec hap
      obtain ⟨out, rfl⟩ := remap_eq hrm
      refine ⟨vals, ar1, res, now, prev, hv, l1,
        ⟨g.1.trans g2.1, fun ho => g2.2 (g.2 ho)⟩, hpv, ?_, fun u hu => ?_, ?_⟩
      · rw [hal2]; dsimp only; rw [hep2]; exact push_val h12
      · simpa [BeamcProofs.Ssa.deref_val] using boundary_alive_sub hnow u hu
      · rw [hbr2]; exact push_val h16
    · peel_bind h as now with hc
      peel_bind h as now1 with hnow
      peel_bind h as v11 with h12
      peel_bind h as v16 with h16
      peel_bind h as ps1' with hrm
      peel_bind h as ⟨ar4, st3, ps2'⟩ with hap
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, -⟩ := e
      obtain ⟨g2, hep2, hal2, hbr2⟩ := asp_spec hap
      obtain ⟨out, rfl⟩ := remap_eq hrm
      rw [BeamcProofs.SsaSym.Ext.clone_u32] at hc
      obtain rfl := Result.ok_injective hc
      refine ⟨vals, ar1, res, now1, prev, hv, l1,
        ⟨g.1.trans g2.1, fun ho => g2.2 (g.2 ho)⟩, hpv, ?_, tgt_event_loop2_sub hnow, ?_⟩
      · rw [hal2]; dsimp only; rw [hep2]; exact push_val h12
      · rw [hbr2]; exact push_val h16
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    exact absurd e.1.1 (by simp [certcheck.CC_SYNC, opt_verify.VALID])

set_option maxHeartbeats 1000000 in
/-- **The alive table an accepted `Gc` event pushes.** -/
theorem gc_alive {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {k}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ∃ (ep : Std.U32) (nw prev : alloc.vec.Vec Std.U32), ep.val + 1 = st.epoch.val ∧ st2 = st ∧
      certcheck_mach.path_check.alive_at ps ep = ok prev ∧
      ps1.alive.val = ps.alive.val ++ [(st2.epoch, nw)] ∧ ps1.bars = ps.bars ∧
      ∀ u ∈ nw.val, u ∈ prev.val := by
  unfold certcheck_mach.path_check.tgt_event at h
  try simp only at h
  peel_bind h as ep with hep
  peel_bind h as L
  peel_bind h as v1
  peel_bind h as l
  peel_bind h as b
  peel_bind h as v
  peel_bind h as prev with hprev
  peel_bind h as now with hnow
  peel_bind h as v3 with h3
  have e := Result.ok_injective h
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨-, rfl, rfl, -⟩ := e
  have hs := UScalar.sub_equiv st.epoch 1#u32
  rw [hep] at hs
  simp at hs
  refine ⟨ep, now, prev, by omega, rfl, ?_, push_val h3, rfl, gc_step_alive_sub hnow⟩
  rw [← hprev]; exact (BeamcProofs.RouteB.Cut.Word.alive_at_congr rfl _).symm

/-! ## `AliveIn` across an event and along the walk -/

/-- No node is a paired result of two barriers. -/
def ResDisj (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ e ∈ ps.bar_res.val, ∀ e' ∈ ps.bar_res.val, ∀ v ∈ e.2.val, v ∈ e'.2.val → e = e'

/-- **An accepted event keeps `AliveIn`**: from the epoch `ep` the record is in to the epoch of the
state the walk restarts in. -/
theorem aliveIn_event (R : BeamcProofs.SsaSym.W.Reads) (bgc : BarrierGcGrowsP)
    {s : opt_verify.seg.Segment} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {ps ps1 : certcheck_mach.path_check.P}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar s st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) {ep : Std.U32}
    (he : EvEp (ar, st, cur, ev, false) ep.val) (rv : ResVal ps ar) (dj : ResDisj ps)
    (no : ar2.overflow = false) (al : AliveIn ar ps ep) : AliveIn ar2 ps1 st2.epoch := by
  have hr := tgtEvent_barRes h
  have g : Grow (ar, st) (ar2, st2) :=
    tgt_event_grow (fun _ _ _ _ _ _ _ _ _ _ h => finishBarrier_grow bgc h) h
  have cure : (∀ k, ev ≠ .Gc k) → st.epoch = ep := by
    intro ng
    rcases he with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · exact absurd hk (ng k)
    · exact UScalar.eq_of_val_eq h
  -- the events that leave the tables alone
  have plain : st2.epoch = ep → ps1.alive = ps.alive → ps1.bars = ps.bars → AliveIn ar2 ps1 st2.epoch := by
    intro e1 e2 e3 alv ha x hx
    rw [e1, BeamcProofs.RouteB.Cut.Word.alive_at_congr e2] at ha
    obtain ⟨h1, h2⟩ := al alv ha x hx
    exact ⟨lt_of_lt_of_le h1 g.1.length_le,
      fun p => h2 (BeamcProofs.CertCheck.PendPin.Pend.of_push hr (by rw [e3]; exact fun _ hb => hb) p)⟩
  cases ev with
  | Barrier step op imm args =>
    obtain ⟨vals, ar1, res, nw, prev, hv, l1, g1, hp, hal, sub, hbars⟩ := barrier_alive bgc h
    have hps := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps h
    intro alv ha x hx
    rw [alive_at_push hal ha] at hx
    rw [cure (by simp)] at hp
    rcases sub x hx with hx | hx
    · obtain ⟨h1, h2⟩ := al prev hp x hx
      exact ⟨lt_of_lt_of_le h1 g.1.length_le,
        fun p => h2 (BeamcProofs.CertCheck.PendPin.Pend.of_push hps.1 hps.2 p)⟩
    · have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no
      rcases l1.2.2.2 x hx with hin | hnew
      · rcases hv with h0 | ⟨e, hee, hes, rfl⟩
        · rw [h0] at hin; cases hin
        · obtain ⟨k, hk⟩ := rv e hee x hin
          refine ⟨lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 g.1.length_le, ?_⟩
          rintro ⟨e', he', hn, w, hw, hwx⟩
          rw [hr] at he'
          obtain rfl : w = x := UScalar.eq_of_val_eq hwx
          have := dj e hee e' he' w hin hw
          subst this
          exact hn _ (by rw [hbars]; exact List.mem_append_right _ (List.mem_singleton_self _)) hes.symm
      · obtain ⟨lo, hi⟩ := hnew no1
        refine ⟨lt_of_lt_of_le hi g1.1.length_le, ?_⟩
        rintro ⟨e', he', -, w, hw, hwx⟩
        rw [hr] at he'
        obtain ⟨k, hk⟩ := rv e' he' w hw
        have := (List.getElem?_eq_some_iff.mp hk).1
        omega
  | Gc k =>
    obtain ⟨ep', nw, prev, h1, rfl, hp, hal, hbars, sub⟩ := gc_alive h
    have hc : st2.epoch.val = ep.val + 1 := by
      rcases he with ⟨-, h⟩ | ⟨h | h, -⟩
      · exact h
      · cases h
      · exact absurd rfl (h _)
    obtain rfl : ep' = ep := UScalar.eq_of_val_eq (by omega)
    intro alv ha x hx
    rw [alive_at_push hal ha] at hx
    obtain ⟨h1, h2⟩ := al prev hp x (sub x hx)
    exact ⟨lt_of_lt_of_le h1 g.1.length_le,
      fun p => h2 (BeamcProofs.CertCheck.PendPin.Pend.of_push hr (by rw [hbars]; exact fun _ hb => hb) p)⟩
  | Branch step cond taken =>
    cases tgt_event_rec R h with
    | same _ _ e1 e2 => subst e2; exact plain (e1.trans (cure (by simp))) rfl rfl
    | lit _ _ _ _ _ e1 _ _ _ e4 e5 => exact plain (e1.trans (cure (by simp))) e5 e4
  | Fails step fails failed =>
    cases tgt_event_rec R h with
    | same _ _ e1 e2 => subst e2; exact plain (e1.trans (cure (by simp))) rfl rfl
    | lit _ _ _ _ _ e1 _ _ _ e4 e5 => exact plain (e1.trans (cure (by simp))) e5 e4
  | End a b =>
    cases tgt_event_rec R h with
    | same _ _ e1 e2 => subst e2; exact plain (e1.trans (cure (by simp))) rfl rfl
    | lit _ _ _ _ _ e1 _ _ _ e4 e5 => exact plain (e1.trans (cure (by simp))) e5 e4
  | Bad a =>
    cases tgt_event_rec R h with
    | same _ _ e1 e2 => subst e2; exact plain (e1.trans (cure (by simp))) rfl rfl
    | lit _ _ _ _ _ e1 _ _ _ e4 e5 => exact plain (e1.trans (cure (by simp))) e5 e4

/-- The epoch the record is in, with its table's nodes in the arena and none pending. -/
theorem aliveIn_walk (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {x0 : WState} {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : WState}
    {ps : certcheck_mach.path_check.P} (w : WalkRun s choices x0 ps0 n y ps) (g : Good y)
    (no : y.1.overflow = false) (rv : ResVal ps0 x0.1) (dj : ResDisj ps0)
    (h0 : x0.2.2.2.2 = true) (al : AliveIn x0.1 ps0 x0.2.1.epoch) :
    ∃ ep : Std.U32, EvEp y ep.val ∧ AliveIn y.1 ps ep := by
  induction w with
  | refl => exact ⟨_, .inr ⟨.inl h0, rfl⟩, al⟩
  | @iter n y z ps hw hi ih =>
    have g1 : Grow (y.1, y.2.1) (z.1, z.2.1) :=
      walkRun_grow R gcG (barGrows gcG) (WalkRun.refl (ps0 := ps) |>.iter hi) g
    obtain ⟨ep, he, ha⟩ := ih (.inl (iter_running hi))
      (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no)
    exact ⟨ep, iter_evEp R hi g he, ha.mono g1.1⟩
  | @event n ar st cur ev ps ar2 st2 ps1 cur2 hw ht ih =>
    have hb : ∀ k, ev = .Bad k → k = opt_verify.VALID := by
      intro k hk
      subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      exact e.1.1
    have g1 : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) ht
    obtain ⟨ep, he, ha⟩ := ih (.inr hb) (BeamcProofs.CertCheck.LiveWalk.ovf_of_grows g1 no)
    refine ⟨st2.epoch, .inr ⟨.inl rfl, rfl⟩, aliveIn_event R gcG.2 ht he (resVal_run R gcG hw (.inr hb) rv)
      ?_ no ha⟩
    unfold ResDisj
    rw [walkRun_barRes hw]
    exact dj

/-- **`AliveIn` along the walk**: at every running state, for its epoch. -/
theorem aliveIn_run (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment}
    {choices : Slice Std.U32} {x0 : WState} {ps0 : certcheck_mach.path_check.P} {n : Nat} {y : WState}
    {ps : certcheck_mach.path_check.P} (w : WalkRun s choices x0 ps0 n y ps) (hr : y.2.2.2.2 = true)
    (no : y.1.overflow = false) (rv : ResVal ps0 x0.1) (dj : ResDisj ps0)
    (h0 : x0.2.2.2.2 = true) (al : AliveIn x0.1 ps0 x0.2.1.epoch) : AliveIn y.1 ps y.2.1.epoch := by
  obtain ⟨ep, he, ha⟩ := aliveIn_walk R gcG w (.inl hr) no rv dj h0 al
  obtain rfl : y.2.1.epoch = ep := UScalar.eq_of_val_eq (he.of_run hr)
  exact ha

end BeamcProofs.CertCheck.AliveStep
