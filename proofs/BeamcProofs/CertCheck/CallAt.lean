import BeamcProofs.CertCheck.PendFreeIter
import BeamcProofs.CertCheck.LeftStep
import BeamcProofs.CertCheck.PostBar

/-!
# The invariant after a paired call that returned (SRC-MOVE; LV)

`inv_call` is `inv_step` at one position of a run where the source moves before the path's last step, for the whole
program's `StepW` (its `.rtcall` clause where the call returned): the source runs silently to the call's row, makes the
call (`Q := Moved`) or, at a tail BIF, waits there (`Q σ1 σ'` with `σ' = σ1`), and `Inv` holds at the next index, with
`LeftNone` or `LeftAll`, the same side for every path. Its premise is per accepted run of the step
(`CallRuns`: the target half and the call's row); `opens`, the prophecy `cm` at the slot the call opens, is a fact of
the run alone (`RunProph.slotOpens_run`). No silent step is asked about: every accepted run sees the `Barrier`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.TgtCover (PathOfCut)
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.RouteB.Checker.CutPathsOf (PathsOf)
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- Along a `WalkRun`, if `m ≤ n` and both states are running, then `m`'s arena is a prefix of
`n`'s arena. -/
private theorem walkRun_grow_le (R : Reads) (gcG : GcGrows) (bar : BarGrows)
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32} {f : BeamcCore.Opt.ssa.SsaFunction}
    {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)} {smf_allow : Slice Bool}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P}
    (h0 : x0.2.2.2.2 = true) :
    ∀ {m n : Nat} {ym yn : BeamcProofs.RouteB.Checker.Walk.WState} {psm psn : certcheck_mach.path_check.P},
      WalkRun s choices f bar_cont smf_allow x0 ps0 m ym psm →
      WalkRun s choices f bar_cont smf_allow x0 ps0 n yn psn →
      m ≤ n → ym.2.2.2.2 = true → yn.2.2.2.2 = true →
      ym.1.nodes.val <+: yn.1.nodes.val := by
  intro m n
  induction n with
  | zero =>
    intro ym yn psm psn hm hn hle _ _
    have hme : m = 0 := Nat.le_zero.mp hle
    subst hme
    obtain ⟨rfl, rfl⟩ := WalkRun.zero hm h0
    obtain ⟨rfl, rfl⟩ := WalkRun.zero hn h0
    exact List.prefix_refl _
  | succ n ih =>
    intro ym yn psm psn hm hn hle hym hyn
    by_cases hme : m = n + 1
    · subst hme
      obtain ⟨rfl, _⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 _ _ _ _ _ hm hn hym hyn
      exact List.prefix_refl _
    · have hle' : m ≤ n := by omega
      rcases WalkRun.succ_inv h0 hn with ⟨z, hz, hi⟩ | ⟨z, a, st, c, ev, qs, hz, hi, a2, s2, s3, c2, te, hp, rfl⟩
      · have hzr : z.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
        have p1 := ih hm hz hle' hym hzr
        have p2 : z.1.nodes.val <+: yn.1.nodes.val :=
          (walkRun_grow R gcG bar ((WalkRun.refl (f := f) (bar_cont := bar_cont) (smf_allow := smf_allow) (ps0 := psn)).iter hi) (.inl hyn)).1
        exact p1.trans p2
      · have hzr : z.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
        have p1 := ih hm hz hle' hym hzr
        have p2 : z.1.nodes.val <+: a2.nodes.val := by
          have g1 := (walkRun_grow R gcG bar ((WalkRun.refl (f := f) (bar_cont := bar_cont) (smf_allow := smf_allow) (ps0 := qs)).iter hi)
            (.inr fun k hk => by
              cases ev with
              | Bad k' =>
                simp only [certcheck_mach.Ev.Bad.injEq] at hk; subst hk
                simp [certcheck_mach.path_check.tgt_event] at te
                exact te.1
              | _ => cases hk)).1
          have g2 := (tgt_event_grow bar te).1
          exact g1.trans g2
        exact p1.trans p2

/-- If a `WalkRun` ends with a stopped state `yEnd` at `n + 1`, no running state exists at `m ≥ n + 1`. -/
private theorem walkRun_le_of_stop {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {f : BeamcCore.Opt.ssa.SsaFunction} {bar_cont : Slice (Std.U32 × Std.Usize × Std.Usize)}
    {smf_allow : Slice Bool} {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} (h0 : x0.2.2.2.2 = true)
    {n : Nat} {z : BeamcProofs.RouteB.Checker.Walk.WState} {psZ : certcheck_mach.path_check.P}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hz : WalkRun s choices f bar_cont smf_allow x0 ps0 n z psZ)
    (hiz : Iter s choices z (a, st, cur, certcheck_mach.Ev.End stp e, false)) :
    ∀ {m : Nat} {ym : BeamcProofs.RouteB.Checker.Walk.WState} {psm : certcheck_mach.path_check.P},
      WalkRun s choices f bar_cont smf_allow x0 ps0 m ym psm → ym.2.2.2.2 = true → m ≤ n := by
  intro m
  induction m with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ m ih =>
    intro ym psm hm hym
    rcases WalkRun.succ_inv h0 hm with ⟨u, hu, hiu⟩ | ⟨u, ar1, st1, cur1, ev1, qs1, hu, hiu, ar2, st2, st3, cur2, hte1, _, rfl⟩
    · have hle : m ≤ n := ih hu (BeamcProofs.RouteB.Checker.Walk.iter_running hiu)
      by_cases hme : m = n
      · subst hme
        obtain ⟨rfl, _⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 _ _ _ _ _ hu hz
          (BeamcProofs.RouteB.Checker.Walk.iter_running hiu)
          (BeamcProofs.RouteB.Checker.Walk.iter_running hiz)
        have heq := BeamcProofs.CertCheck.RetWord.iter_det hiu hiz
        rw [← heq] at hym; cases hym
      · omega
    · have hle : m ≤ n := ih hu (BeamcProofs.RouteB.Checker.Walk.iter_running hiu)
      by_cases hme : m = n
      · subst hme
        obtain ⟨rfl, _⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 _ _ _ _ _ hu hz
          (BeamcProofs.RouteB.Checker.Walk.iter_running hiu)
          (BeamcProofs.RouteB.Checker.Walk.iter_running hiz)
        have heq := BeamcProofs.CertCheck.RetWord.iter_det hiu hiz
        have hev : certcheck_mach.Ev.End stp e = ev1 := congrArg (fun x => x.2.2.2.1) heq
        rw [← hev] at hte1
        unfold certcheck_mach.path_check.tgt_event at hte1
        have h := congrArg (fun x => x.1.2) (Result.ok_injective hte1)
        simp at h
      · omega

set_option maxHeartbeats 800000 in
/-- Right after a target `event` step at index `i`, its arena `ar2` is an abstract-arena prefix
of the path's `SrcStart` arena `arS0`. -/
private theorem ar2_absPrefix_arS0 (R0 : Reads) (gcG : GcGrows) {X : CutCtx World}
    {pi ci : Std.Usize} {ar0 arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 wS0 : Std.U64}
    {psS0 : certcheck_mach.path_check.P} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 st3 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {bar_cont : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
    {rd : alloc.vec.Vec Bool} {smf_allow : alloc.vec.Vec Bool}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hs0 : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hbc : certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] = ok bar_cont)
    (hsmf : certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val]
      (alloc.vec.Vec.deref rd) = ok smf_allow)
    (hsr_rd : ∃ w1 ar3 st0 env, StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits)
    (hpost : BeamcProofs.CertCheck.SrcMustFacts.postEv X.f (alloc.vec.Vec.deref bar_cont)
      (alloc.vec.Vec.deref smf_allow) ar2 st st2 ev st3)
    (hovS0 : arS0.overflow = false)
    (hboundS0 : (BeamcProofs.SsaSym.Ext.absArena arS0).length < BeamcProofs.SsaSym.NONE) :
    BeamcProofs.SsaSym.Ext.absArena ar2 <+: BeamcProofs.SsaSym.Ext.absArena arS0 := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st0, stM, env, rd0, ar4, br, bf, trs, al, bc0, sa0, hsr, hal, hpr, htrs, hsm, hbf, hbc0, hsmf0, hw⟩ := ht
  obtain ⟨_, _, _, w1S, ar3S, stS, stMS, envS, rdS, litsS, ar4S, brS, bfS, trsS, ar5S, st3S, psS, curS, tendS, memS,
    ar6S, st4S, heapS, st5S, heap0S, st0S, st6S, roomS, alS, bcS, saS, hsrS, halS, hprS, htrsS, hsmS, hbcS, hsmfS, hbfS, hloopS,
    _, hh1, _, _, _, harS0, _⟩ := hs0
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsrS hsr
  obtain rfl := AliveRun.det halS hal
  rw [hprS] at hpr; simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr
  obtain ⟨rfl, rfl⟩ := hpr
  rw [htrsS] at htrs; simp only [Result.ok.injEq] at htrs; subst htrs
  rw [hsmS] at hsm; simp only [Result.ok.injEq] at hsm; subst hsm
  rw [hbfS] at hbf; simp only [Result.ok.injEq] at hbf; subst hbf
  rw [hbcS] at hbc0; simp only [Result.ok.injEq] at hbc0; subst hbc0
  rw [hsmfS] at hsmf0; simp only [Result.ok.injEq] at hsmf0; subst hsmf0
  rw [hbcS] at hbc; simp only [Result.ok.injEq] at hbc; subst hbc
  obtain ⟨_, _, _, _, hsr_rd_eq⟩ := hsr_rd
  have hrd_eq : rd0 = rd := (BeamcProofs.CertCheck.CutWalk.startRun_det hsrS hsr_rd_eq).2.2.2.2.1.symm
  rw [← hrd_eq] at hsmf
  rw [hsmfS] at hsmf; simp only [Result.ok.injEq] at hsmf; subst saS
  have hpre56 : BeamcProofs.SsaSym.Ext.absArena ar5S <+: BeamcProofs.SsaSym.Ext.absArena arS0 := by
    rw [harS0]
    by_cases hh : X.abi.heap_reg = ssa_sym.sym.NONE
    · simp only [hh, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hh1
      rw [hh1.1]
    · simp only [hh, ↓reduceIte] at hh1
      obtain ⟨⟨i8, ar8, st8⟩, hrg, heq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hh1
      have hfr := BeamcProofs.CertCheck.PathGrows.gt_reg_get (i8, ar8, st8) hrg
      have heq_ar : ar8 = ar6S := congrArg Prod.fst (Result.ok_injective heq)
      have hov6 : ar6S.overflow = false := by rwa [← harS0]
      have hb6 : (BeamcProofs.SsaSym.Ext.absArena ar6S).length < BeamcProofs.SsaSym.NONE := by rwa [← harS0]
      have hres := hfr.2 (by rwa [heq_ar]) (by rwa [heq_ar])
      simpa [heq_ar] using hres
  have hwi : WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
      X.f (alloc.vec.Vec.deref bcS) (alloc.vec.Vec.deref smf_allow)
      (ar4S, stMS, { step := 0#u32, choice := 0#u32 },
        certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
      (startP env rd0 lits bfS brS trsS al X.abi.stack_lo X.abi.stack_hi) (i + 1)
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' :=
    WalkRun.event (hw.iter hi) hte hpost
  obtain ⟨nET, _, _, -, wET⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloopS
  cases nET with
  | zero =>
    have := (WalkRun.zero wET rfl).1
    cases this
  | succ nET' =>
    rcases WalkRun.succ_inv rfl wET with ⟨z, hz, hiz⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hbad⟩
    · have hzr : z.2.2.2.2 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hiz
      have hle : i + 1 ≤ nET' := by
        have hi_le : i ≤ nET' := walkRun_le_of_stop rfl hz hiz hw
          (BeamcProofs.RouteB.Checker.Walk.iter_running hi)
        by_cases he : i = nET'
        · subst he
          obtain ⟨rfl, _⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det rfl _ _ _ _ _ hw hz
            (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hzr
          have heq := BeamcProofs.CertCheck.RetWord.iter_det hi hiz
          have hev : (ar5S, st3S, curS, certcheck_mach.Ev.End _ _, false).2.2.2.1 = ev :=
            congrArg (fun x => x.2.2.2.1) heq
          dsimp only at hev
          rw [← hev] at hte
          unfold certcheck_mach.path_check.tgt_event at hte
          have h := congrArg (fun x => x.1.2) (Result.ok_injective hte)
          simp at h
        · omega
      have hpre2z : ar2.nodes.val <+: z.1.nodes.val :=
        walkRun_grow_le R0 gcG (barGrows gcG) rfl hwi hz (by omega) rfl hzr
      have hprez5 : z.1.nodes.val <+: ar5S.nodes.val :=
        (walkRun_grow R0 gcG (barGrows gcG)
          ((WalkRun.refl (f := X.f) (bar_cont := alloc.vec.Vec.deref bcS)
            (smf_allow := alloc.vec.Vec.deref smf_allow) (ps0 := psS)).iter hiz)
          (.inr fun _ h => by cases h)).1
      exact ((hpre2z.trans hprez5).map BeamcProofs.SsaSym.Ext.absNode).trans hpre56
    · cases hbad

/-- **`InvBody` after a fused barrier/event step with `postEv`.** For non-barrier events `postEv` is
the identity (`invBody_postEv_of_nonbarrier`); for barriers `invBody_event_barrier_w` produces the
post-barrier witness `(Zn', vn', npin')` and `postBar_of_inv_allow_src` closes `postEv`. -/
theorem invBody_event_post (bgc : BarrierGcGrowsP) {X : CutCtx World} {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs σs' : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {i : Nat}
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 st3 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    {bar_cont : alloc.vec.Vec (Std.U32 × Std.Usize × Std.Usize)}
    {rd : alloc.vec.Vec Bool} {smf_allow : alloc.vec.Vec Bool}
    (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (hbc : certcheck_mach.path_check.barrier_conts X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] = ok bar_cont)
    (hsmf : certcheck_mach.path_check.smf_allow_vals X.f X.cert.cut.paths.val[pi.val]
      (alloc.vec.Vec.deref rd) = ok smf_allow)
    (hsr_rd : ∃ w1 ar3 st0 env, StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st0 env rd lits)
    (hpost : BeamcProofs.CertCheck.SrcMustFacts.postEv X.f (alloc.vec.Vec.deref bar_cont)
      (alloc.vec.Vec.deref smf_allow) ar2 st st2 ev st3)
    (fa : Facts ar2)
    (nobad : ∀ k, ev ≠ .Bad k) (nofail : ∀ a b d, ev ≠ .Fails a b d)
    (S : CallStat X) (lk : X.LinkOk) (lf : X.LitFacts)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) .Term w v →
      BeamcProofs.SsaSym.valLane v = .Term)
    (opens : BeamcProofs.CertCheck.CmpProphecyRun.slotOf st2 ≠ BeamcProofs.CertCheck.CmpProphecyRun.slotOf y.2.1 →
      SlotMem (cm pi ar0 w0) st2 σt')
    (br : ∀ a cc t, ev = .Branch a cc t → entryCsr' = entryCsr ∧ BranchPrem X entryCsr pin c (cm pi ar0 w0)
      (ma pi ar0 w0) (pw pi ar0 w0) W pi ci ar0 w0 σs σs' σt σt' X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT cc t)
    (op : (∀ a cc t, ev ≠ .Branch a cc t) → OpenPrem X W pin ci σt σt'
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps')
    (mv : (∀ a cc t, ev ≠ .Branch a cc t) → MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (gc : ∀ k, ev = .Gc k → σs' = σs ∧ GcTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
      X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' y
      (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) psT ps')
    (bar : ∀ step o imm args, ev = .Barrier step o imm args →
      BeamcProofs.CertCheck.Walk.InArena (ar2, st2) ∧
      BeamcProofs.CertCheck.Extend.NoNewVal (BeamcProofs.RouteB.Checker.MachInv.wArena y.1) (BeamcProofs.RouteB.Checker.MachInv.wArena ar) ∧
      BeamcProofs.CertCheck.Extend.NoNewVal (BeamcProofs.RouteB.Checker.MachInv.wArena ar) (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) ∧
      BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
        X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' X.segs.val[ci.val] y
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ar st cur step psT ps' ∧
      ∀ Zn vn npin fz, BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
          (Reads.ofState (seen X W ci σt y).m)
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
          (y.1, y.2.1) →
        BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
        MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
          (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) →
        BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch →
        BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin →
        SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
          (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) →
        SrcPart X c σs' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pw pi ar0 w0) st2.epoch.val
            (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
              (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
                (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m))) ∨
          SrcOff X pi ci ar0 w0 ps' st2.epoch.val
            (barPin ps' npin fz st2 (Reads.ofState (seen X W ci σt'
              (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)))
    (cpb : CallPostBack X entryCsr pin c cm ma pw W σs σs' σt σt' pi ci ar0 w0 y psT ps' st2 cur2 ar2 ev) :
    InvBody X entryCsr' pin c cm ma pw W σs' σt' pi ci ar0 w0
      (ar2, st3, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true) ps' := by
  have R0 : Reads := Reads.ofState σt.m
  rcases event_cases hte nobad nofail with ⟨a, o, im, xs, rfl⟩ | ⟨k, rfl⟩ | ⟨a, cc, t, rfl⟩
  · have sm := opens (event_opens R0 hi hte (.inl ⟨_, _, _, _, rfl⟩))
    obtain ⟨sia, nnv, nnv2, tgt, src⟩ := bar a o im xs rfl
    obtain ⟨pf, al, hctx, tpc⟩ := op (by simp)
    obtain ⟨Zn', vn', npin', hco, hzi, hctx', vnl, hsm, nf2, hmvi, hcp, hpp, hpf, hal, hsrc, htpc,
      Zn0, vn0, npin0, fz0, hco0, hzi0, hmvi0, hal0, hpp0, hsrc0', hvn_eq, hmore⟩ :=
      invBody_event_barrier_w bgc gcG ht hpc hsg hb hi hte fa sia nnv nnv2 tgt src (mv (by simp)) pf al hctx sm tpc
    rcases BeamcProofs.CertCheck.SrcMustFacts.postEv_cases hpost with rfl | ⟨ts, b, k, hev, hne, hlt_ep, hmem, hs⟩
    · exact ⟨Zn', vn', npin', hco, hzi, ⟨hctx', vnl, hsm, .inl nf2, hmvi, hcp⟩, hpp, ⟨hpf, hal⟩, hsrc, htpc⟩
    · have hmem' : (ts, b, k) ∈ bar_cont.val := by simpa [BeamcProofs.Ssa.deref_val] using hmem
      obtain ⟨ss, k0, sb, si, ok_k, hpair, hrow, hblk, hinstr, hno_exc, hbk, hkval⟩ :=
        BeamcProofs.CertCheck.SrcMustFacts.barrier_conts_mem hbc (ts, b, k) hmem'
      have hts_eq : ts = a := by
        simp only [BeamcProofs.CertCheck.SrcMustFacts.ev_barrier_step_val, Option.some.injEq] at hev
        exact hev.symm
      subst ts
      obtain ⟨hsp_cpb, _⟩ :=
        cpb hpc hpx a o im xs rfl Zn0 vn0 npin0 fz0 hco0 hzi0 hmvi0 hal0 hpp0 hsrc0'
          ss b k0 k sb si ok_k hpair hrow hblk hinstr hno_exc hbk hkval
      have hsp_vn : SrcPart X c σs' pi ci ar0 w0 ps' vn' (pw pi ar0 w0) st2.epoch.val
          (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt') npin') := by
        rw [hvn_eq]
        exact hsp_cpb.mono_rv fun _ _ ⟨w, hw, hl⟩ => ⟨w, hmore _ _ hw, hl⟩
      refine postBar_of_inv_allow_src hpc hpx hpost hbc hco hzi hctx' vnl hsm nf2 hmvi hcp hpp hpf hal hsp_vn htpc fa S.stat ?_
      intro ts' b' k' ss' k0' sb' si' ok_k' hev' hne' hlt_ep' hpair' hrow' hblk' hinstr' hno_exc' hbk' hkval' hs'
      obtain ⟨arS0, psS0, wS0, hs0⟩ := srcStart_of_accepted_gen hA
      have hs0' := hs0
      have hts_eq' : ts' = a := by
        simp only [BeamcProofs.CertCheck.SrcMustFacts.ev_barrier_step_val, Option.some.injEq] at hev'
        exact hev'.symm
      subst ts'
      obtain ⟨_, hpost_cpb'⟩ :=
        cpb hpc hpx a o im xs rfl Zn0 vn0 npin0 fz0 hco0 hzi0 hmvi0 hal0 hpp0 hsrc0'
          ss' b' k0' k' sb' si' ok_k' hpair' hrow' hblk' hinstr' hno_exc' hbk' hkval'
      obtain ⟨arS, psS, Es, σp, hrows, _, hmod, hpcσ, hden, envT, hlit, hnames, ⟨hvl, _⟩, hnd, hsafe⟩ :=
        hpost_cpb' arS0 psS0 wS0 hs0
      have ht' := ht
      obtain ⟨_, _, _, w1S, ar3S, stS, stMS, envS, rdS, litsS, ar4S, brS, bfS, trsS, ar5S, st3S, psS0', curS, tendS, memS,
        ar6S, st4S, heapS, st5S, heap0S, st0S, st6S, roomS, alS, bcS, saS, hsrS, halS, hprS, htrsS, hsmS, hbcS, hsmfS, hbfS, hloopS,
        _, _, _, _, _, harS0, hpsS0⟩ := hs0
      have hsr_rd' := hsr_rd
      obtain ⟨_, _, _, envR, hsr_rd_eq⟩ := hsr_rd
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsrS hsr_rd_eq
      rw [hsmfS] at hsmf; simp only [Result.ok.injEq] at hsmf; subst saS
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, v14, _, _, _, _, _, _, _, _, _, _, _,
        henv_res, hv14_res, hmr_res, _⟩ := hsrS
      have hkeep := path_loop1_keep hloopS
      have hke : psS0.env = envR := by rw [hpsS0]; exact hkeep.1
      have hkr : psS0.readable = rd := by rw [hpsS0]; exact hkeep.2
      have hlen_v14 : v14.val.length = X.f.val_types.val.length := by
        rw [BeamcProofs.CertCheck.SegprodGcStub.resize_new_false hv14_res, List.length_replicate]; rfl
      have hlen_rd : rd.val.length = X.f.val_types.val.length :=
        (mark_readable_len hmr_res).trans hlen_v14
      have hnb0 : psS0.next_bar.val = psS0.next_pair.val := by
        obtain ⟨hb, hp, _⟩ := srcStart_zero hs0'; omega
      have hkle : k'.val ≤ sb'.instrs.val.length := by
        have := (List.getElem?_eq_some_iff.mp hinstr').1; omega
      have hne_fb : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
        intro he
        obtain ⟨_, _, ⟨_, _, hk0, _, _⟩ | ⟨_, _, _, _, _, _, hbk', _⟩⟩ := hrows
        · omega
        · rw [he] at hbk'; simp at hbk'
      obtain ⟨harOK, hpreS, _, _, hovS0, _⟩ :=
        src_sync_facts_of hA hs0' (.inl hrows) hnb0
          (fun _ he => absurd he hne_fb)
      have hovS : arS.overflow = false := harOK.1
      have hboundS : (BeamcProofs.SsaSym.Ext.absArena arS).length < BeamcProofs.SsaSym.NONE :=
        Nat.lt_trans (Nat.lt_add_of_pos_right (by decide : 0 < 4)) harOK.2.1
      have hpre0 : BeamcProofs.SsaSym.Ext.absArena arS0 <+: BeamcProofs.SsaSym.Ext.absArena arS :=
        srcRows_absPrefix hrows hovS hboundS
      have hboundS0 : (BeamcProofs.SsaSym.Ext.absArena arS0).length < BeamcProofs.SsaSym.NONE :=
        Nat.lt_of_le_of_lt (by simpa [BeamcProofs.SsaSym.Ext.absArena] using hpreS.length_le) hboundS
      have hpre2 : BeamcProofs.SsaSym.Ext.absArena ar2 <+: BeamcProofs.SsaSym.Ext.absArena arS0 :=
        ar2_absPrefix_arS0 R0 gcG ht' hs0' hpc hpx hsg hi hte hbc hsmfS hsr_rd' hpost hovS0 hboundS0
      have hpre : BeamcProofs.SsaSym.Ext.absArena ar2 <+: BeamcProofs.SsaSym.Ext.absArena arS :=
        hpre2.trans hpre0
      rw [hvn_eq] at vnl ⊢
      refine ⟨σp, Es, arS, hkle, hmod, hpcσ, hsafe, ?_, hpre, envT, hlit, hnames, hvl, ?_⟩
      · intro w ov _ _ _ _ ha hnr
        have hstart := hstart_of_smf_allow (ci := ci) (ar0 := ar0) (w0 := w0) (arS0 := arS0) (wS0 := wS0)
          hpc henv_res hsmfS hke hkr hlen_rd ha
        exact hregs_of_srcRows_allow hrows hpc hsmfS hovS hboundS hpre0 hden ha hnr (.inl hstart)
      · exact hlinkT_of_valLink hpre hvl hnd vnl envT
  · exact invBody_postEv_of_nonbarrier (by simp) hpost
      (invBody_event gcG bgc hA ht hpc hsg hb hi hte fa nobad nofail lk lf termL opens br op mv gc bar)
  · exact invBody_postEv_of_nonbarrier (by simp) hpost
      (invBody_event gcG bgc hA ht hpc hsg hb hi hte fa nobad nofail lk lf termL opens br op mv gc bar)

/-- **`Inv` after a paired call that returned**, before the listed path's last step, with the source's move to it. -/
theorem inv_call (R0 : Reads) (gcG : GcGrows) (bgc : BarrierGcGrowsP) {X : CutCtx World} (S : CallStat X)
    (lk : X.LinkOk) (lf : X.LitFacts) {paths : List CPath} (hP : PathsOf X paths)
    (acc : ∀ x ci, ci < X.segs.val.length → PathOfCut X.cert.cut x ci →
      ∃ (pi ci' : Std.Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64),
        pi.val = x ∧ ci'.val = ci ∧ Accepted X pi ci' ar0 w0)
    {p : CPath} (hp : p ∈ paths) {c : Nat} {π : Nat → Nat} {i : Nat} (hext : Extends p c π i)
    (hlt : i + 1 < p.shape.len) (hsrc : p.shape.src i = true) {entryCsr entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {Q : State World → State World → Prop}
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt)
    (runs : CallRuns X entryCsr entryCsr' pin c cm ma pw W (push π i (p.choice i)) i σs σt σt' Q)
    (opens : SlotOpens X c cm (push π i (p.choice i)) i σt') :
    ∃ σ1 tr1 σ', ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σ1 ∧ Q σ1 σ' ∧ (AtTail X σ1 → LeftAll X c (push π i (p.choice i)) (i + 1)) ∧
      (¬ AtTail X σ1 → LeftNone X c (push π i (p.choice i)) (i + 1)) ∧
      Inv X entryCsr' pin cm ma pw W c (push π i (p.choice i)) (i + 1) σ' σt' := by
  obtain ⟨σ1, tr1, σ', run, er1, pk, hQ, evt⟩ := call_at R0 gcG S hP acc hp hext hlt hsrc hI runs
  have no : ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits y',
      TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' → y'.2.2.2.2 ≠ true := by
    intro pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy'
    obtain ⟨ar', st', cur', ev', run'⟩ := y'
    simp only at hy'
    subst hy'
    cases (barrier_of_move hP hp hext hsrc hr hs ht hi (fun h => by cases h)).1
  obtain ⟨la, ln⟩ := left_call (σ1 := σ1) hP hp hext hsrc
    fun pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hy fa vu hi hte fa2 =>
      (evt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht
        (hI pi ci ar0 w0 tr hr.1 hr.2.1 hr.2.2.1 (by have := hr.2.2.2.1; omega)
          (fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [ite_eq_right (by omega)])) y psT lits ht fa vu hy)
        hi hte fa2).1
  refine ⟨σ1, tr1, σ', run, er1, pk, hQ, la, ln, ?_⟩
  refine inv_step (inv_congr hI fun j hj => by unfold push; rw [ite_eq_right (by omega)]) gcG
    (BeamcProofs.CertCheck.PendFreeIter.pendFree_iter X)
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi _ hy' =>
      absurd hy' (no pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi))
    (fun pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi hy' =>
      absurd hy' (no pi ci ar0 w0 tr hr hpc hs y psT lits y' ht hi)) opens ?_
  · intro pi ci ar0 w0 tr hr hpc hpx hs y psT lits ar st cur ev ps' ar2 st2 st3 cur2 bar_cont rd smf_allow
      ht hb hi hte hbc hsmf hsr_rd hpost fa sm
    obtain ⟨_, e, cpb⟩ := evt pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur ev ps' ar2 st2 cur2 ht hb hi hte fa
    exact invBody_event_post bgc gcG hr.2.1 ht hpc hpx hs hb hi hte hbc hsmf hsr_rd hpost fa e.nobad e.nofail
      S lk lf BeamcProofs.CertCheck.BootShape.termLane sm e.br e.op e.mv e.gc e.bar cpb

end BeamcProofs.CertCheck.CallMove
