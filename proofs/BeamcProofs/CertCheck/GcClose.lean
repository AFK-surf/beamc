import BeamcProofs.CertCheck.SyncRecord
import BeamcProofs.CertCheck.AliveStep
import BeamcProofs.CertCheck.CutEnvSide

/-!
# The src side of an event that moves no source (EVENT-STEP; LV)

`srcPart_event`: at a branch, a failure test or a collection boundary (a `Gc` step, `B_BIFCMP`) the source
stays where it is; the record gets a literal, or the epoch closes. A closing epoch's clause (`EpochOk`)
comes from the target's valuation before the step (`epochOk_gc`), as at a barrier (`ok_at_barrier`): the
literals and alive nodes the finished record keeps for the epoch are those the walk held there
(`gc_epochs`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.WalkRecord
open BeamcProofs.CertCheck.AliveStep (gc_alive)
open BeamcProofs.CertCheck.PendPin (PendVal Rets)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane)
open BeamcProofs.SsaSym.Ext (absArena Log)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **What the finished record says of the epoch a `Gc` event closes**: its literals and alive nodes are
those the target walk held before the step. -/
theorem gc_epochs (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    st2.epoch.val = y.2.1.epoch.val + 1 ∧ ps'.bars = psT.bars ∧
      ∀ psS, Log psS = Log psS0 →
        (∀ now, certcheck_mach.path_check.lits_at psS y.2.1.epoch = ok now → now.v.val = psT.lits.v.val) ∧
        (∀ stp lit pol, (stp, lit, pol, y.2.1.epoch) ∈ psS.lit_at.val → (lit, pol) ∈ psT.lits.v.val) ∧
        ∀ alv, certcheck_mach.path_check.alive_at psS y.2.1.epoch = ok alv →
          certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv := by
  obtain ⟨_, hpx, _, arE, stE, curE, stp, e, psE, qT, qE, run, hlog, preE, rk, hnb⟩ := tgt_rest R ht hy hs
  have ⟨qT', hz, rest⟩ : ∃ qT',
      Relation.ReflTransGen (MStep X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }) (y, psT, qT)
        ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qT') ∧
      Relation.ReflTransGen (MStep X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] })
        ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qT')
        ((arE, stE, curE, .End stp e, false), psE, qE) := by
    rcases Relation.ReflTransGen.cases_head run with h | ⟨⟨m1, p1, q1⟩, h1, r1⟩
    · have : y.2.2.2.2 = false := congrArg (fun z => z.1.2.2.2.2) h
      rw [hy] at this; cases this
    · cases h1 with
      | iter hi1 =>
        have hdet : m1 = (ar, st, cur, .Gc k, false) :=
          ControlFlow.cont.inj (Result.ok_injective (hi1.symm.trans hi))
        subst hdet
        rcases Relation.ReflTransGen.cases_head r1 with h2 | ⟨⟨m2, p2, q2⟩, h2, r2⟩
        · simp at h2
        · cases h2 with
          | iter hi2 => exact absurd (BeamcProofs.RouteB.Checker.Walk.iter_running hi2) (by simp)
          | event hte2 hsmf2 =>
            have e2 := Result.ok_injective (hte2.symm.trans hte)
            simp only [Prod.mk.injEq] at e2
            obtain ⟨-, rfl, rfl, rfl, rfl⟩ := e2
            obtain ⟨rfl, -⟩ := hsmf2.nonbranch (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
            exact ⟨q2, (Relation.ReflTransGen.single (.iter hi)).tail (.event hte hsmf2), r2⟩
      | event _ _ => cases hy
  have evz := iter_evEp R hi (.inr (fun k hk => by cases hk)) (.inr ⟨.inl hy, rfl⟩)
  have hst : st.epoch.val = y.2.1.epoch.val + 1 := by
    rcases evz with ⟨-, h⟩ | ⟨h | h, -⟩
    · exact h
    · cases h
    · exact absurd rfl (h k)
  obtain ⟨e1, le1, ev1, rk1, -⟩ := run_rec R hz (.inl rfl) (.inr ⟨.inl hy, rfl⟩) rk
  have he1 := ev1.of_run rfl
  simp only at he1
  obtain ⟨ep', nw, prev, q1, rfl, hprev, q4, q5, -⟩ := gc_alive hte
  have hep' : ep' = y.2.1.epoch := UScalar.eq_of_val_eq (by omega)
  subst hep'
  cases tgt_event_rec R hte with
  | same ng _ _ _ => exact absurd rfl (ng _)
  | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
  | gc ep L nw' h1 h2 h3 h4 h5 h6 _ h7 =>
    have hep : ep = y.2.1.epoch := UScalar.eq_of_val_eq (by omega)
    subst hep
    obtain ⟨-, -, -, -, later⟩ := run_rec R rest (.inr (fun k hk => by cases hk)) ev1 rk1
    rw [← he1, hst] at later
    refine ⟨hst, h6, fun psS hl => ⟨?_, ?_, ?_⟩⟩
    · intro now hn
      have hl' := hl.trans hlog
      simp only [Prod.mk.injEq] at hl'
      have sameL : certcheck_mach.path_check.lits_at psS y.2.1.epoch =
          certcheck_mach.path_check.lits_at psE y.2.1.epoch := by
        simp only [certcheck_mach.path_check.lits_at, hl'.2.1, hl'.2.2.2.1]
      rw [sameL] at hn
      exact litsAt_closed rfl h3 h4 later hn
    · intro stp1 lit pol hq
      have hl' := hl.trans hlog
      simp only [Prod.mk.injEq] at hl'
      rw [hl'.2.2.1] at hq
      exact litEp_closed rfl rk h5 later hq
    · intro alv ha
      have hl' := hl.trans hlog
      simp only [Prod.mk.injEq] at hl'
      rw [BeamcProofs.RouteB.Cut.Word.alive_at_congr hl'.2.2.2.2.1] at ha
      rw [aliveAt_closed rfl hst q4 later hprev ha]
      exact hprev

/-- **The clause of an epoch when it closes**, from the target's valuation `coh` in it, at a src sync point:
`rec`, what the finished record keeps of the epoch (`barrier_epochs`, `gc_epochs`). -/
theorem epochOk_close {X : CutCtx World} {ar arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {psT psS : certcheck_mach.path_check.P}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)} {P : WEnv → Prop}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP P Zn RT hv cm ma vn npin psT.lits (ar, st)) (fa : Facts ar)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (pre : ar.nodes.val <+: arS.nodes.val) (okS : ArOK X.linked arS) {Es : Env}
    (side : ∀ E, P E → E.epoch = st.epoch.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena ar)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < ar.nodes.val.length)
    (envT : EnvTyped X.f Es) (link : ValLinkV arS arS vn Es)
    (noDeadVal : ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
      ∀ u, arS.nodes.val[i]? ≠ some (.Val u))
    (typed : BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (rec : (∀ now, certcheck_mach.path_check.lits_at psS st.epoch = ok now → now.v.val = psT.lits.v.val) ∧
      (∀ stp lit pol, (stp, lit, pol, st.epoch) ∈ psS.lit_at.val → (lit, pol) ∈ psT.lits.v.val) ∧
      ∀ alv, certcheck_mach.path_check.alive_at psS st.epoch = ok alv →
        certcheck_mach.path_check.alive_at psT st.epoch = ok alv)
    (gcs : ∀ g ∈ psT.gc_epochs.val, g ∈ psS.gc_epochs.val)
    (ltTuples : LitTuplesOk Es psS)
    (hvt : ∀ (b : certcheck_mach.path_check.Bar) (cond v : Std.U32),
      b ∈ psS.bars.val → b.op = certcheck_mach.path_check.B_PRIM → b.epoch.val ≤ st.epoch.val →
      b.results.val = [cond] →
      (∃ h0 : 0 < b.imm.val.length,
        UScalar.cast .U32 b.imm.val[0] = 2#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 8#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 49#u32) →
      ar.nodes.val[cond.val]? = some (.Val v) →
      X.f.val_types.val[v.val]? = some .Bool) :
    EpochOk X.linked X.f Es arS psS st.epoch := by
  obtain ⟨hnow, hat, hal⟩ := rec
  obtain ⟨nov, bd, fu⟩ := okS
  obtain ⟨kidsS, wfS, -⟩ := fu _ (List.prefix_refl _)
  obtain ⟨-, -, -, lb, E, ρ, φ, hc, -, -, lt, ll, vw, ci, -, -, evn, -, hP⟩ := coh
  obtain ⟨hE, es, hlv⟩ := side E hP
  refine epochOk_of_coh_val pre (fu _ pre).1 kidsS wfS typed envT hc.pv hE ?_ ?_ lt ?_ lb ?_ hat (es.sub gcs)
    (fun alv ha u hu => ⟨aliveLt alv (hal alv ha) u hu, hlv alv (hal alv ha) u hu⟩) hc.fv ci.1 ltTuples
    (primBoolRun_of_valTypes pre hc.pv
      (fun i t v hi hv => by rw [evn] at hv; exact link i t v (Nat.lt_of_lt_of_le hi pre.length_le) hv)
      (fun i t v hd hv u => by rw [evn] at hv; exact noDeadVal i t v hd hv u)
      (fun w v hr => termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr))
      envT hvt)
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

/-- **The src part stays at an event that moves no source**: the pairs stay, and the epochs completed are
the old ones, or one more (`eps`). -/
theorem srcPart_event {X : CutCtx World} {c : Nat} {σs : State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {psT ps' : certcheck_mach.path_check.P}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {ep ep' : Nat}
    {rv rv' : Std.U32 → FullVal → Prop} (h : SrcPart X c σs pi ci ar0 w0 psT vn pw ep rv)
    -- the left result's word stays known while the result is alive
    (stay : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ (arS : BeamcCore.Opt.ssa_sym.sym.Arena)
      (r : Std.U32) v, arS0.nodes.val <+: arS.nodes.val → (∃ k, arS.nodes.val[r.val]? = some (.Fresh k)) →
      AliveNode ps' ep' r → AliveNode psT ep r ∧ (rv r v → rv' r v)) (hr : ps'.bar_res = psT.bar_res)
    (hb : ps'.bars = psT.bars)
    (eps : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ b k arS psS Es,
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS → psS.next_pair.val = psT.bars.val.length →
      EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es →
      ValLinkV arS arS vn Es →
      (∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
        ∀ u, arS.nodes.val[i]? ≠ some (.Val u)) →
      EpsOk X.linked X.f Es arS psS ep → EpsOk X.linked X.f Es arS psS ep')
    -- the same where the source waits at its tail BIF (`SrcLeft`)
    (epsL : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ arS psS Es, ArOK X.linked arS →
      arS0.nodes.val <+: arS.nodes.val → Log psS = Log psS0 → BeamcProofs.SsaSym.TypedOps X.f (absArena arS) →
      EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es →
      ValLinkV arS arS vn Es →
      (∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
        ∀ u, arS.nodes.val[i]? ≠ some (.Val u)) →
      EpsOk X.linked X.f Es arS psS ep → EpsOk X.linked X.f Es arS psS ep')
    (smf : ∀ (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P) (Es : Env),
      BeamcProofs.SsaSym.EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es →
      ValLinkV arS arS vn Es → DeadIsMapGet arS psS psT vn Es →
      EpsOk X.linked X.f Es arS psS ep →
      ∀ (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (psS0 : certcheck_mach.path_check.P) (wS0 : Std.U64),
        SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
        ((∃ b k, SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS) ∨
          (BeamcProofs.RouteB.Cut.Word.ArOK X.linked arS ∧ arS0.nodes.val <+: arS.nodes.val ∧
            BeamcProofs.SsaSym.Ext.Log psS = BeamcProofs.SsaSym.Ext.Log psS0)) →
      SmfForEs X pi ci ar0 w0 psT Es → SmfForEs X pi ci ar0 w0 ps' Es) :
    SrcPart X c σs pi ci ar0 w0 ps' vn pw ep' rv' := by
  intro arS0 psS0 wS0 hs
  rcases h arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, hnd, h10,
    h11, h12, h13⟩ |
    ⟨hpx, bu, sb, arZ, arS, psZ, psS, arm, w, w', rs, r, Es, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
      g12, g13, g15, g16, g17, hnd, g18, g19, g20⟩
  swap
  · exact .inr ⟨hpx, bu, sb, arZ, arS, psZ, psS, arm, w, w', rs, r, Es, g1, g2, g3, g4, by rw [hb]; exact g5,
      g6, by rw [hb]; exact g7, g8, g9, g10, g11, g12, g13.imp fun v g a =>
        have h := stay arS0 psS0 wS0 hs arS r v g9 g12 a
        h.2 (g h.1), g15, g16, g17,
      fun i t v hd hv => by obtain ⟨hm, hl⟩ := hnd i t v hd hv; exact ⟨by unfold IsMapGetRes at hm ⊢; rwa [hb], hl⟩,
      g18.of_push (List.prefix_refl _) hr (fun b hb' => by rw [hb]; exact hb'),
      epsL arS0 psS0 wS0 hs arS psS Es g8 g9 g10 g11 g15 g16 g20.2.1 g17.1
        (fun i t v hd hv u => (hnd i t v hd hv).2 u) g19, ⟨g20.1, g20.2.1, g20.2.2.1, g20.2.2.2.1, smf arS psS Es g15 g16 g20.2.1 g17.1 hnd g19 arS0 psS0 wS0 hs (.inr ⟨g8, g9, g10⟩) g20.2.2.2.2⟩⟩
  exact .inl ⟨b, k, arS, psS, Es, σp, h0, h1, by rw [hb]; exact h2, h3, h4, h5, h6, h7, h8, h9,
    fun i t v hd hv => by obtain ⟨hm, hl⟩ := hnd i t v hd hv; exact ⟨by unfold IsMapGetRes at hm ⊢; rwa [hb], hl⟩,
    h10.of_push (List.prefix_refl _) hr (fun b hb' => by rw [hb]; exact hb'),
    eps arS0 psS0 wS0 hs b k arS psS Es h1 h2 h6 h7 h8 h9.1
      (fun i t v hd hv u => (hnd i t v hd hv).2 u) h11, h12,
    h13.1, smf arS psS Es h6 h7 h8 h9.1 hnd h11 arS0 psS0 wS0 hs (.inl ⟨b, k, h1⟩) h13.2⟩

/-! ## The arenas at a sync point, on any path -/

/-- `block_params` only grows the arena. -/
theorem gt_block_params {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {b : Std.U32} :
    BeamcProofs.RouteB.Checker.ArenaFrame.GT ar (certcheck_mach.path_check.block_params ar f ps b)
      (fun x => x.2) := by
  rintro ⟨out, ar'⟩ h
  unfold certcheck_mach.path_check.block_params at h
  peel_bind h
  peel_bind h as sb
  unfold certcheck_mach.path_check.block_params_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun x : BeamcCore.Opt.ssa_sym.sym.Arena × alloc.vec.Vec Std.U32 × Std.Usize =>
      BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar x.1)
    (fun y : alloc.vec.Vec Std.U32 × BeamcCore.Opt.ssa_sym.sym.Arena =>
      BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar y.2) ?_ ?_ _ _
    (BeamcProofs.RouteB.Checker.ArenaFrame.Fr.refl ar) h
  · rintro ⟨a, o, i⟩ x' hI step
    unfold certcheck_mach.path_check.block_params_loop.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step as vi
      peel_bind step as ⟨i5, a1⟩ with hv
      peel_bind step as o1
      peel_bind step as i6
      ok_inj step; subst step
      exact hI.trans (BeamcProofs.RouteB.Checker.Rule6Args.gt_src_val _ hv)
    · simp at step
  · rintro ⟨a, o, i⟩ y hI step
    unfold certcheck_mach.path_check.block_params_loop.body at step
    dsimp only at step hI
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · peel_bind step as vi
      peel_bind step as ⟨i5, a1⟩
      peel_bind step as o1
      peel_bind step as i6
      simp at step
    · ok_inj step; subst step; exact hI

/-- **The arena and the log at any sync point** of an accepted path, a path without src blocks included. -/
theorem src_sync_arena {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psS : certcheck_mach.path_check.P}
    {wS0 : Std.U64} {b0 b k : Nat} (hA : Accepted X pi ci ar0 w0)
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS)
    (h0 : psS0.next_bar.val = psS0.next_pair.val) :
    ArOK X.linked arS ∧ arS0.nodes.val <+: arS.nodes.val ∧ Log psS = Log psS0 := by
  by_cases he : ∀ hpc : pi.val < X.cert.cut.paths.val.length,
      (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ []
  · obtain ⟨h1, h2, h3, -⟩ := src_sync_facts_of hA hs sy h0 (fun hpc e => absurd e (he hpc))
    exact ⟨h1, h2, h3⟩
  · push_neg at he
    obtain ⟨hpc, he⟩ := he
    obtain ⟨hpc', hpx, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, -, -⟩ := src_walk_of_accepted hA
    obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
    have ok0 := arOK_down (src_walk_empty_fr hwalk he) (fin_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk)
    obtain ⟨_, _, ⟨-, -, -, rfl, rfl⟩ | ⟨arB, psB, wB, out, bi, -, hbk, -⟩⟩ |
      ⟨_, _, _, _, _, _, _, -, -, -, hr, -⟩ := sy
    · exact ⟨ok0, List.prefix_refl _, rfl⟩
    · rw [he] at hbk; simp at hbk
    · exact absurd he hr.ne

/-- The target walk from a state on only grows the arena. -/
theorem rtg_grow (R : Reads) (gcG : GcGrows) {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {cfg : SmfCtx} {a b : RState} (h : Relation.ReflTransGen (MStep s ch cfg) a b) (g : Good b.1) :
    a.1.1.nodes.val <+: b.1.1.nodes.val := by
  induction h with
  | refl => exact List.prefix_refl _
  | tail _ hs ih =>
    cases hs with
    | @iter y z ps q hi =>
      refine (ih (.inl (iter_running hi))).trans ?_
      rcases y with ⟨arY, stY, curY, evY, runY⟩
      rcases z with ⟨arZ, stZ, curZ, evZ, runZ⟩
      have hrun := iter_running hi
      simp only at hrun; subst hrun
      unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      rcases hstp : s.steps.val[curY.step.val]? with _ | stp
      · obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hstp
        exact List.prefix_refl _
      · exact (BeamcProofs.CertCheck.Walk.iter_grows_v R s ch stp hi hstp
          (fun hf k hk => by
            rcases g with h | h
            · exact absurd (h.symm.trans hf) (by decide)
            · exact h k hk)
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)).1
    | @event ar st cur ev ps q ar2 st2 st3 ps1 cur2 q2 ht _ =>
      refine (ih (.inr fun k hk => ?_)).trans (tgt_event_grow (barGrows gcG) ht).1
      simp only at hk
      subst hk
      unfold certcheck_mach.path_check.tgt_event at ht
      have e := Result.ok_injective ht
      simp only [Prod.mk.injEq] at e
      exact e.1.1

/-- A `Gc` event leaves the walk one epoch later. -/
theorem tgt_gc_epoch (R : Reads) {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (hy : y.2.2.2.2 = true)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {psT ps' : certcheck_mach.path_check.P} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s ch y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar s st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    st2.epoch.val = y.2.1.epoch.val + 1 := by
  obtain ⟨-, -, -, -, h2, -⟩ := gc_alive hte
  rw [h2]
  rcases iter_evEp R hi (.inr (fun k hk => by cases hk)) (.inr ⟨.inl hy, rfl⟩) with ⟨-, h⟩ | ⟨h | h, -⟩
  · exact h
  · cases h
  · exact absurd rfl (h k)

/-- **The src part of the invariant across a `Gc` event** (a collection step, `B_BIFCMP`): the source
stays, and the epoch it closes joins the completed ones. `cenv`: what the walk's environment says of the
epoch (`CutEnvSide.cutEnv_side`). -/
theorem srcPart_gc (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {σs : State World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0)
    {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {k}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Gc k, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Gc k) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets}
    {rv rv' : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {npin : Nat → Option (BitVec 64)} {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {Vw : BeamcProofs.Sim.HeapView → Prop} (lk : X.LinkOk) (lf : X.LitFacts)
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts y.1)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    -- a tail BIF's result alive after the event keeps its word
    (left : ∀ (r : Std.U32) v, (∃ f, ar2.nodes.val[r.val]? = some (.Fresh f)) →
      AliveNode ps' st2.epoch.val r → rv r v → rv' r v)
    (smf : ∀ Es, SmfForEs X pi ci ar0 w0 psT Es → SmfForEs X pi ci ar0 w0 ps' Es) :
    SrcPart X c σs pi ci ar0 w0 ps' vn pw st2.epoch.val rv' := by
  -- the clause of the epoch that closes, at any src arena with the record of the walk's start
  have close : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ arS psS Es, ArOK X.linked arS →
      arS0.nodes.val <+: arS.nodes.val → Log psS = Log psS0 → BeamcProofs.SsaSym.TypedOps X.f (absArena arS) →
      EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es →
      ValLinkV arS arS vn Es →
      (∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw arS Es i t v → vn i = some (t, v) →
        ∀ u, arS.nodes.val[i]? ≠ some (.Val u)) →
      EpsOk X.linked X.f Es arS psS y.2.1.epoch.val → EpsOk X.linked X.f Es arS psS st2.epoch.val := by
    intro arS0 psS0 wS0 hs arS psS Es okS preS logS typedS envT hlit hnames link noDeadVal eps
    obtain ⟨hep, -, hrec⟩ := gc_epochs R ht hy hs hpc hsg hi hte
    obtain ⟨_, hpx, _, arE, stE, curE, stp, e, psE, qT, qE, run, -, preE, -, -⟩ := tgt_rest R ht hy hs
    have pre : y.1.nodes.val <+: arS.nodes.val :=
      (rtg_grow R gcG run (.inr fun k hk => by cases hk)).trans (preE.trans preS)
    obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) (Vw := Vw) rfl al
      (List.prefix_refl _) hlit hnames
    obtain ⟨arE, preSE, hvtE⟩ := prim_query_bar_bool_of_accepted hA hs
    have preYE : y.1.nodes.val <+: arE.nodes.val :=
      ((rtg_grow R gcG run (.inr fun k hk => by cases hk)).trans preE).trans preSE
    have cur' : EpochOk X.linked X.f Es arS psS y.2.1.epoch :=
      epochOk_close (psT := psT) coh fa termL pre okS side aliveLt envT link noDeadVal typedS (hrec psS logS)
        (gcs_sub R ht hy hs logS)
        (litTuplesOk_of_facts lf hlit hnames.1 ((congrArg (·.2.2.2.2.2.2) logS).trans (srcStart_litTuples hs)))
        (fun b cond v hb hop _ hres himm hvc =>
          hvtE b cond v (by rwa [← show psS.bars = psS0.bars from congrArg (·.1) logS])
            hop hres himm
            (BeamcProofs.CertCheck.AddSound.prefix_getElem? preYE hvc))
    refine ⟨eps.1, fun s0 lit pol ep hl hlt => ?_⟩
    rw [hep] at hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | he
    · exact eps.2 s0 lit pol ep hl hlt
    · obtain rfl : ep = y.2.1.epoch := UScalar.eq_of_val_eq he
      exact cur'
  have grow : y.1.nodes.val <+: ar2.nodes.val := by
    rcases y with ⟨arY, stY, curY, evY, runY⟩
    simp only at hy; subst hy
    have hgi : arY.nodes.val <+: ar.nodes.val := by
      unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
      rcases hstp : X.segs.val[ci.val].steps.val[curY.step.val]? with _ | stp
      · obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hstp
        exact List.prefix_refl _
      · exact (BeamcProofs.CertCheck.Walk.iter_grows_v R X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) stp hi hstp
          (fun _ k hk => by cases hk)
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)).1
    exact hgi.trans (tgt_event_grow (barGrows gcG) hte).1
  -- a node alive after the event was alive before it, so in the arena there
  have stay : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ (arS : BeamcCore.Opt.ssa_sym.sym.Arena)
      (r : Std.U32) v, arS0.nodes.val <+: arS.nodes.val → (∃ k, arS.nodes.val[r.val]? = some (.Fresh k)) →
      AliveNode ps' st2.epoch.val r → AliveNode psT y.2.1.epoch.val r ∧ (rv r v → rv' r v) := by
    intro arS0 psS0 wS0 hs arS r v preS hf a
    obtain ⟨_, hpx, _, arE, stE, curE, stp, e, psE, qT, qE, run, -, preE, -, -⟩ := tgt_rest R ht hy hs
    have pre : y.1.nodes.val <+: arS.nodes.val :=
      (rtg_grow R gcG run (.inr fun k hk => by cases hk)).trans (preE.trans preS)
    have a1 : ∃ (e : Std.U32) (alv : alloc.vec.Vec Std.U32), e.val = y.2.1.epoch.val ∧
        certcheck_mach.path_check.alive_at psT e = ok alv ∧ r ∈ alv.val := by
      obtain ⟨e, alv, he, ha, hr⟩ := id a
      obtain rfl := UScalar.eq_of_val_eq he
      have he2 := tgt_gc_epoch R hy hi hte
      obtain ⟨ep, nw, prev, h1, h2, hp, hal, -, sub⟩ := gc_alive hte
      rw [BeamcProofs.CertCheck.AliveStep.alive_at_push hal ha] at hr
      exact ⟨ep, prev, by rw [h2] at he2; omega, hp, sub r hr⟩
    refine ⟨a1, left r v ?_ a⟩
    obtain ⟨e, alv, he, ha, hr⟩ := a1
    obtain rfl := UScalar.eq_of_val_eq he
    have hl := (al alv ha r hr).1
    obtain ⟨f, hf⟩ := hf
    refine ⟨f, ?_⟩
    rw [← hf]
    exact (BeamcProofs.CertCheck.AddSound.prefix_getElem? grow (List.getElem?_eq_getElem hl)).trans
      (BeamcProofs.CertCheck.AddSound.prefix_getElem? pre (List.getElem?_eq_getElem hl)).symm
  refine srcPart_event src stay (BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte) ?_ ?_ close
    (fun _ _ Es _ _ _ _ _ _ _ _ _ _ _ h => smf Es h)
  · cases tgt_event_rec R hte with
    | same ng _ _ _ => exact absurd rfl (ng _)
    | lit _ _ _ ng _ _ _ _ _ _ _ => exact absurd rfl (ng _)
    | gc _ _ _ _ _ _ _ _ h _ _ => exact h
  intro arS0 psS0 wS0 hs b k' arS psS Es sy _ envT hlit hnames link noDeadVal eps
  obtain ⟨_, _, _, _, _, _, _, _, _, -, _, -, hnb⟩ := tgt_rest R ht hy hs
  obtain ⟨okS, preS, logS⟩ := src_sync_arena hA hs sy hnb.2.2.2
  exact close arS0 psS0 wS0 hs arS psS Es okS preS logS (typed_of_accepted hA _ _ _ hs _ _ _ _ sy) envT hlit hnames
    link noDeadVal eps

end BeamcProofs.CertCheck.CutWalk
