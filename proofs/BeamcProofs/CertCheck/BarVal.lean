import BeamcProofs.CertCheck.EndWords
import BeamcProofs.CertCheck.MovedRec

/-!
# One valuation of the src walk's arena at a stop (CUT-P-CALLEE, SAME-REQUEST; LV)

Where the target walk stops at a barrier, the src walk has gone on in a later arena, in which it compared the barrier's
argument words. `bar_val` extends the walk's coherence at the stop to that arena: the words the stop's arena has keep
their value, and `wexpand` is sound there for the epoch's literals and values. `endFacts_sync` is what it asks of the
arena, at any point the accepted src walk reaches. The consumers are `CallVals.call_vals` (a compiled function's
arguments, `StepW`'s `.call` clause) and `SameArgs.same_of_pair`'s `sound` and `live`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP)
open BeamcProofs.CertCheck.MovedRec
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState RegHolds)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Cut.Wexpand (SrcFreshNone)
open BeamcProofs.SsaSym (Env EnvTyped valLane)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.Rule6Args (MovedIsSound)

variable {World : Type}

/-- **The arena at any point of an accepted path's src walk** is well formed, in bounds and typed. -/
theorem endFacts_sync {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hA : Accepted X pi ci ar0 w0) {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {b0 b k : Nat} (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS) : EndFacts X.f X.linked arS := by
  obtain ⟨hpc, hpx, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  exact PathGrows.endFacts_down (src_sync_fr (hpc := hpc) (hpx := hpx) sy hwalk nb)
    (end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk)

/-- **What a src walk's record `q` says of the epochs up to a barrier's**, the barrier being taken in state `st`: the
names are the walk's own, and what it says of the barrier's epoch is the state's. The snapshot of that epoch, if the
barrier collects, has the state's writes, and its allocation words or none. -/
structure RecAt (psT : certcheck_mach.path_check.P) (st : certcheck_mach.MState) (q : certcheck_mach.path_check.P) :
    Prop where
  moved : ∀ m ∈ q.moved.val, m.1.val ≤ st.epoch.val → m ∈ st.moved.val
  closed : ∀ p ∈ q.past.val, p.epoch = st.epoch → p.mem.val = st.mem.val ∧
    (p.heap0 = ssa_sym.sym.NONE ∨ (p.heap0 = st.heap0 ∧ p.room = st.room ∧ st.heap_reg ≠ ssa_sym.sym.NONE ∧
      (p.heap = ssa_sym.sym.NONE ∨ ∀ h, RegHolds st st.heap_reg.val h → h = p.heap.val)))
  later : st.epoch.val < q.epoch.val
  seed : q.seed.val = []
  lits : ∀ ls, certcheck_mach.path_check.lits_at q st.epoch = ok ls → ls.v.val = psT.lits.v.val
  alive : ∀ alv, certcheck_mach.path_check.alive_at q st.epoch = ok alv →
    certcheck_mach.path_check.alive_at psT st.epoch = ok alv

/-- **A src walk's record at a barrier.** -/
theorem recAt_barrier (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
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
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (ba : BeamcProofs.CertCheck.SubstState.Below (ar, st)) (nov : arS0.overflow = false)
    {q : certcheck_mach.path_check.P} (hq : BeamcProofs.SsaSym.Ext.Held q = BeamcProofs.SsaSym.Ext.Held psS0) :
    RecAt psT st q := by
  obtain ⟨hep, he2, -, -, -, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlits := hrec q (congrArg Prod.fst hq)
  have hz : Relation.ReflTransGen (MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) (y, psT)
      ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps') :=
    (Relation.ReflTransGen.single (.iter hi)).tail (.event hte)
  obtain ⟨upy, -, ⟨stE, lat, mE, pE, eE⟩, -, ovf⟩ := srcStart_rec R gcG ht hy hs hpc hsg hz (.inl rfl)
  simp only at lat ovf
  have hqe : q.epoch = psS0.epoch := congrArg (fun x => x.2.1) hq
  have hqm : q.moved = psS0.moved := congrArg (fun x => x.2.2.2.2.2.2.1) hq
  have hqp : q.past = psS0.past := congrArg (fun x => x.2.2.2.2.2.2.2.1) hq
  have hqs : q.seed = psS0.seed := congrArg (fun x => x.2.2.2.2.2.2.2.2) hq
  -- the record at the barrier is the last stop's
  have k0 : BeamcProofs.CertCheck.TagsWalk.RecEq y.2.1 st := by
    rcases iter_rec R hi (.inr fun k hk => by cases hk) with ⟨k, -⟩ | ⟨-, e⟩
    · exact k
    · simp only at e; omega
  have ups : UpTo st := (later_of_eq k0 hep.symm.le).2 upy
  have evr := event_rec' R hte
  have l1 : Later st st2 := by
    rcases evr with k | ⟨c, -⟩
    · exact (later_of_eq k (by omega)).1
    · exact (later_of_collected c he2).1
  obtain ⟨le2, ⟨nm, em, fm⟩, -⟩ := l1.trans lat
  obtain ⟨le3, -, np, ep, fp⟩ := lat
  refine ⟨fun m hm hle => ?_, fun p hp he => ?_, ?_, by rw [hqs]; exact srcStart_seed hs, hlits.1, hlits.2.2⟩
  · rw [hqm, mE, em] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · have := fm m hm; omega
  · rw [hqp, pE, ep] at hp
    have hp : p ∈ st2.past.val := by
      rcases List.mem_append.mp hp with hp | hp
      · exact hp
      · have := fp p hp; rw [he] at this; omega
    rcases evr with k | ⟨⟨ar1, st1, regs, roots, hst, g1, bl, ⟨c, ⟨-, c2, c3, c4⟩, ec⟩, -⟩, -⟩
    · rw [k.2] at hp
      have := ups.2 p hp; rw [he] at this; omega
    · have k1 := (BeamcProofs.CertCheck.TagsWalk.step_facts hst).2
      simp only at k1
      rw [ec, k1.2] at hp
      obtain rfl : p = c := by
        rcases List.mem_append.mp hp with hp | hp
        · have := ups.2 p hp; rw [he] at this; omega
        · exact List.mem_singleton.mp hp
      have srt : BeamcProofs.CertCheck.RegFile.Sorted st1.regs.val := by
        refine (bl (fun _ => ba) ?_).1
        cases ho : ar1.overflow with
        | false => rfl
        | true => exact absurd (nov.symm.trans (ovf (g1.2 ho))) Bool.false_ne_true
      have rs := hst.2.2.2.2.2
      have hr1 : st1.heap_reg = st.heap_reg := rs.2.2.2.2.2.2.2.2.2.2.2.1
      have sa := BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step (a := (ar, st)) (b := (ar1, st1)) hst
      refine ⟨by rw [c2]; exact congrArg (·.val) hst.2.2.2.1, ?_⟩
      rcases c4 with ⟨h0, -⟩ | ⟨h0, hr, hn, -⟩
      · exact .inl h0
      · refine .inr ⟨h0.trans sa.1, hr.trans sa.2.1, by rw [← hr1]; exact hn, ?_⟩
        refine c3.imp id fun h h' hh => ?_
        exact BeamcProofs.CertCheck.YoungBelowHeap0.regHolds_unique srt
          (hst.2.1 _ _ (by rw [hr1]; exact hh)) h
  · rw [hqe, eE]; omega

/-- **The src walk's arena, valued at a stop of the target walk.** `coh` is the walk's coherence at the stop `(ar, st)`
and `a` a later arena of the src walk (`endFacts_sync`): there are words `ρ` for `a`'s nodes, those of `ar`'s being
the walk's own (`ρ0`), at which `wexpand` is sound for the epoch's literals and values. -/
theorem bar_val {X : CutCtx World} {Es : Env} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {ar a : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {psT : certcheck_mach.path_check.P}
    {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {npin : Nat → Option (BitVec 64)}
    (coh : CohAtP P Zn RT hv cm ma vn npin psT.lits (ar, st)) (fa : Facts ar) (pre : ar.nodes.val <+: a.nodes.val)
    (fF : EndFacts X.f X.linked a)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (side : ∀ E, P E → E.epoch = st.epoch.val ∧ EnvSide X.linked Es E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena ar)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < ar.nodes.val.length)
    (envT : EnvTyped X.f Es) (src : SrcFreshNone Es) (link : ValLinkV ar a vn Es) :
    ∃ (E Ew : WEnv) (ρ0 ρ : Nat → BitVec 64) (φ : Nat → FlagState), P E ∧
      BeamcProofs.CertCheck.Coh.Coh Zn RT ar st E ρ0 φ ∧ (∀ x, x < ar.nodes.val.length → ρ x = ρ0 x) ∧
      Ew.view.Le hv ∧
      (∀ (alv : alloc.vec.Vec Std.U32) (ls : certcheck_word.Lits),
        certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ls.v.val = psT.lits.v.val →
        WexpandSound Es Ew ρ a ls (alloc.vec.Vec.deref alv) st.epoch ∧
          ∀ u ∈ (alloc.vec.Vec.deref alv).val, Ew.live u.val) ∧
      ∀ q, RecAt psT st q → MovedIsSound Es ρ a q st.epoch hv := by
  obtain ⟨-, -, -, lb, E, ρ, φ, hc, -, -, lt, ll, vw, -, -, -, evn, -, hP⟩ := coh
  obtain ⟨hE, es, hlv⟩ := side E hP
  obtain ⟨kids, -⟩ := finPre_of_facts fa _ (List.prefix_refl _)
  obtain ⟨kids', wf'⟩ := finPre_of_facts fF.1 _ (List.prefix_refl _)
  obtain ⟨E', ρ', pv', hep', vs, es', al', one, old, view', -, -⟩ :=
    coh_extend_val (q := psT) (ep := st.epoch) (lits := psT.lits) pre kids kids' wf' fF.2.2.1 envT hc.pv hE
      (fun j t v hj hv => link j t v hj (by rw [evn] at hv; exact hv))
      (fun w v hr => termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr)) lt
      (fun p hp => ll p hp ar ⟨List.prefix_refl _, id⟩ fa.2.2.1 fa.2.2.2.1 fa.1) lb es
      (fun alv ha u hu => ⟨aliveLt alv ha u hu, hlv alv ha u hu⟩) hc.fv
  refine ⟨E, E', ρ, ρ', φ, hP, hc, old, by rw [view']; exact vw, fun alv ls ha hls => ?_, ?_⟩
  rotate_left
  · sorry -- WIP(MOVED-OK)
  have dv : (alloc.vec.Vec.deref alv).val = alv.val := by
    show (Slice.from alv.val alv.property).val = alv.val
    rw [Slice.from_val]
  refine ⟨?_, fun u hu => (al' alv ha u (dv ▸ hu)).1⟩
  refine BeamcProofs.RouteB.Cut.Wexpand.wexpandSoundThm X.f Es E' ρ' a ls _ st.epoch fF.1.2.2.1 pv' hep' vs
    (fun p hp => (one p (hls ▸ hp)).1) wf' ?_
  exact BeamcProofs.RouteB.Cut.Wexpand.wexpandSideAt_of pv' fF.1.2.2.2.1 fF.1.2.2.1 es' fF.2.2.2.2 src hep'
    (fun p hp => (one p (hls ▸ hp)).2.2.2) _

end BeamcProofs.CertCheck.CutWalk
