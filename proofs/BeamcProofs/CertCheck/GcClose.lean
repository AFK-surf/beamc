import BeamcProofs.CertCheck.SyncRecord
import BeamcProofs.CertCheck.AliveStep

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
        (∀ stp lit pol, certcheck_mach.path_check.lit_ep_of psS stp = ok (some (lit, pol, y.2.1.epoch)) →
          (lit, pol) ∈ psT.lits.v.val) ∧
        ∀ alv, certcheck_mach.path_check.alive_at psS y.2.1.epoch = ok alv →
          certcheck_mach.path_check.alive_at psT y.2.1.epoch = ok alv := by
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, run, hlog, preE, rk, hnb⟩ := tgt_rest R ht hy hs
  have hz : Relation.ReflTransGen (MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) (y, psT)
      ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps') :=
    (Relation.ReflTransGen.single (.iter hi)).tail (.event hte)
  have rest := rtg_rest hz run end_stuck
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
      have same : certcheck_mach.path_check.lit_ep_of psS stp1 =
          certcheck_mach.path_check.lit_ep_of psE stp1 := by
        simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
          certcheck_mach.path_check.lit_ep_of_loop.body, hl'.2.2.1]
      rw [same] at hq
      exact litEp_closed rfl rk h5 later hq
    · intro alv ha
      have hl' := hl.trans hlog
      simp only [Prod.mk.injEq] at hl'
      rw [BeamcProofs.RouteB.Cut.Word.alive_at_congr hl'.2.2.2.2] at ha
      rw [aliveAt_closed rfl hst q4 later hprev ha]
      exact hprev

/-- **The clause of an epoch when it closes**, from the target's valuation `coh` in it, at a src sync point:
`rec`, what the finished record keeps of the epoch (`barrier_epochs`, `gc_epochs`). -/
theorem epochOk_close {X : CutCtx World} {ar arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {psT psS : certcheck_mach.path_check.P}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)} {P : WEnv → Prop}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP P Zn RT hv cm ma vn npin psT.lits (ar, st)) (fa : Facts ar)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (pre : ar.nodes.val <+: arS.nodes.val) (okS : ArOK arS) {Es : Env}
    (side : ∀ E, P E → E.epoch = st.epoch.val ∧ EnvSide X.linked Es E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena ar)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < ar.nodes.val.length)
    (envT : EnvTyped X.f Es) (link : ValLinkV arS arS vn Es)
    (typed : BeamcProofs.SsaSym.TypedOps X.f (absArena arS))
    (rec : (∀ now, certcheck_mach.path_check.lits_at psS st.epoch = ok now → now.v.val = psT.lits.v.val) ∧
      (∀ stp lit pol, certcheck_mach.path_check.lit_ep_of psS stp = ok (some (lit, pol, st.epoch)) →
        (lit, pol) ∈ psT.lits.v.val) ∧
      ∀ alv, certcheck_mach.path_check.alive_at psS st.epoch = ok alv →
        certcheck_mach.path_check.alive_at psT st.epoch = ok alv) :
    EpochOk X.linked X.f Es arS psS st.epoch := by
  obtain ⟨hnow, hat, hal⟩ := rec
  obtain ⟨nov, bd, fu⟩ := okS
  obtain ⟨kidsS, wfS⟩ := fu _ (List.prefix_refl _)
  obtain ⟨-, -, -, lb, E, ρ, φ, hc, -, -, lt, ll, vw, -, -, -, evn, -, hP⟩ := coh
  obtain ⟨hE, es, hlv⟩ := side E hP
  refine epochOk_of_coh_val pre (fu _ pre).1 kidsS wfS typed envT hc.pv hE ?_ ?_ lt ?_ lb ?_ hat es
    (fun alv ha u hu => ⟨aliveLt alv (hal alv ha) u hu, hlv alv (hal alv ha) u hu⟩) hc.fv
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
    (h : SrcPart X c σs pi ci ar0 w0 psT vn pw ep) (hr : ps'.bar_res = psT.bar_res)
    (hb : ps'.bars = psT.bars)
    (eps : ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 → ∀ b k arS psS Es,
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS → psS.next_pair.val = psT.bars.val.length →
      EnvTyped X.f Es → Es.literal = X.link.literal → ValLinkV arS arS vn Es →
      EpsOk X.linked X.f Es arS psS ep → EpsOk X.linked X.f Es arS psS ep') :
    SrcPart X c σs pi ci ar0 w0 ps' vn pw ep' := by
  intro arS0 psS0 wS0 hs
  obtain ⟨b, k, arS, psS, Es, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h arS0 psS0 wS0 hs
  exact ⟨b, k, arS, psS, Es, h1, by rw [hb]; exact h2, h3, h4, h5, h6, h7, h8, h9,
    h10.of_push (List.prefix_refl _) hr (fun b hb' => by rw [hb]; exact hb'),
    eps arS0 psS0 wS0 hs b k arS psS Es h1 h2 h6 h7 h9.1 h11, h12, h13⟩

end BeamcProofs.CertCheck.CutWalk
