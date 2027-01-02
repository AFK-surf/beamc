import BeamcProofs.CertCheck.BarrierStop
import BeamcProofs.CertCheck.ExcVn
import BeamcProofs.CertCheck.NonLeftTvr
import BeamcProofs.CertCheck.PairedStep
import BeamcProofs.CertCheck.SameArgs
import BeamcProofs.CertCheck.StepSrcOf
import BeamcProofs.RouteB.Checker.WalkPos

/-!
# The source's move at a paired call (SRC-MOVE; LV)

At a paired barrier every accepted path of one machine step sees a `Barrier` event, and its source runs silently to
one state `σ1`, the call's row (`BarrierStop.barrier_stop`; one state for every path: `sil_det`). So one step of the
source from `σ1`, the call's, serves them all:

* `ExcVn.lean`'s `pendFree_stop` and `valUniq_next`: what `CallReturned.srcPart_barrier_back` asks of the walk at
  the event;
* `eventPrem_call`: one path's `EventPrem`, from how the call ended (`CallEnd`);
* `call_move`: the source's move of the step, the silent run and the call's step, and every path's `EventPrem` after it.

Named premises: `CallStat` (the function's static facts), `CallPrem` (one path's facts of the event besides its
source side) and `ret` (the call's row: the source's step from `σ1`, its events and its answer).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallMove

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutShape (choiceAt barrierAt srcAt)
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn ValUniq Grow)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym (Env EnvTyped valLane valType valTypeCode)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim (HeapView)

variable {World : Type}

/-- The walk's state after an event restarted it. -/
abbrev restart (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState) (cur2 : certcheck_mach.Cursor) :
    WState :=
  (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)

/-- `tgt_event` preserves `ps.src_projs`. -/
theorem tgtEvent_src_projs {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {seg : opt_verify.seg.Segment} {st st2 : certcheck_mach.MState}
    {ps ps1 : certcheck_mach.path_check.P} {cur cur2 : certcheck_mach.Cursor}
    {ev : certcheck_mach.Ev}
    (h : certcheck_mach.path_check.tgt_event ar seg st ps cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps1, cur2)) :
    ps1.src_projs = ps.src_projs := by
  cases ev with
  | Barrier step op imm args =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as _
    peel_bind h as _
    peel_bind h as _
    peel_bind h as ⟨v, v1, l, v2, vl, v3, i1, i2, i3, i4, i5, v4, v5, i6, i7, i8r, v6, v7', v8', v9g, isLo, isHi, v10a, vmv, vps, vsd, vlt, vsp, vspw, vals⟩ with h0
    have hsp : vsp = ps.src_projs := by
      unfold certcheck_mach.path_check.tgt_event_loop0 at h0
      refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
        (fun out => out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ps.src_projs)
        (fun _ _ _ _ => trivial) ?_ _ _ trivial h0
      intro x y _ step0
      unfold certcheck_mach.path_check.tgt_event_loop0.body at step0
      dsimp only at step0
      split at step0
      · obtain ⟨_, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        obtain ⟨_, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        obtain ⟨_, -, step0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step0
        simp at step0
      · have e := Result.ok_injective step0
        simp only [ControlFlow.done.injEq] at e
        rw [← e]
    change (Std.bind _ _) = _ at h
    peel_bind h as _
    change (Std.bind _ _) = _ at h
    peel_bind h as _
    change (Std.bind _ _) = _ at h
    peel_bind h as _
    change (Std.bind _ _) = _ at h
    peel_bind h as ⟨b, _, _, _⟩
    change (ite _ _ _) = _ at h
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · peel_bind h as _
      peel_bind h as ⟨_, _, ps4⟩ with hasp
      obtain ⟨-, -, -, ⟨ws, hps⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
      peel_bind h as _
      peel_bind h as _
      peel_bind h as _
      peel_bind h as _
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
        (peel_bind h as _; peel_bind h as _; peel_bind h as _; peel_bind h as _
         ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h
         change ps4.src_projs = ps.src_projs
         rw [hps]; exact hsp)
    · ok_inj h
      exact absurd h.1.1 (by unfold certcheck.CC_SYNC opt_verify.VALID; decide)
  | Branch step cond taken =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as _
    peel_bind h as _
    ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | Fails step fails failed =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h as _
    peel_bind h as _
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl)
  | Gc _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    peel_bind h
    ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | End _ _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl
  | Bad _ =>
    unfold certcheck_mach.path_check.tgt_event at h
    simp only at h; ok_inj h; obtain ⟨-, -, -, rfl, -⟩ := h; rfl

/-- `WalkRun` preserves `ps.src_projs`. -/
theorem walkRun_src_projs {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState} {ps0 : certcheck_mach.path_check.P} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    (h : WalkRun s choices x0 ps0 n y ps) : ps.src_projs = ps0.src_projs := by
  induction h with
  | refl => rfl
  | iter _ _ ih => exact ih
  | event _ he ih => exact (tgtEvent_src_projs he).trans ih

/-- At an accepted `Barrier` event, `ps'.bars.val` is a prefix of the source walk's full `psS0.bars.val`. -/
theorem bars_prefix_of_tgt_event (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    ps'.bars.val <+: psS0.bars.val := by
  obtain ⟨_, _, arE, stE, curE, stp, e, psE, run, hlog, -, -, -⟩ :=
    BeamcProofs.CertCheck.CutWalk.tgt_rest R ht (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hs
  have hz : Relation.ReflTransGen (BeamcProofs.CertCheck.WalkRecord.MStep X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)) (y, psT)
      ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps') :=
    (Relation.ReflTransGen.single (.iter hi)).tail (.event hte)
  obtain ⟨C, hC⟩ := BeamcProofs.CertCheck.CutWalk.bars_grow R
    (BeamcProofs.CertCheck.WalkRecord.rtg_rest hz run BeamcProofs.CertCheck.WalkRecord.end_stuck)
  simp only at hC
  rw [show psS0.bars = psE.bars from congrArg (·.1) hlog, hC]
  exact List.prefix_append _ _

/-- A `Barrier` event emitted by `Iter` always has `step ≠ ssa_sym.sym.NONE`. -/
theorem bar_step_ne_none {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y : WState} {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {step op imm args}
    (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false)) :
    step ≠ ssa_sym.sym.NONE := by
  obtain ⟨ar0, st0, cur0, ev0, run0⟩ := y
  have hrun : run0 = true := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  subst hrun
  have hstep_eq : step = cur0.step :=
    (BeamcProofs.CertCheck.CutEndLabel.body_barrier' hi rfl).1.1
  subst hstep_eq
  unfold BeamcProofs.RouteB.Checker.Walk.Iter certcheck_mach.next_event_loop.body at hi
  simp only [↓reduceIte] at hi
  intro hsn
  rw [ite_eq_left hsn] at hi
  have e := Result.ok_injective hi; simp at e

/-- **Discharge `LiftAsp` trivially when `src_projs` emits no projections for `step`**
(including every raising barrier row with `left = true` or `instr_edge.isSome = true` via
`SrcProjSound.src_projs_step_empty_of_exc`). -/
theorem liftAsp_of_empty_step {X : CutCtx World} {entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {W : SegCalls} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {psT ps' : certcheck_mach.path_check.P} {step : Std.U32}
    {ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st2 : certcheck_mach.MState}
    {cur2 : certcheck_mach.Cursor}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin fz mv : Nat → Option (BitVec 64)}
    (hnone : ∀ p ∈ psT.src_projs.val, p.at ≠ step) :
    LiftAsp X entryCsr' pin cm ma W σt' pi ci ar0 w0 psT ps' step ar2 st2 cur2 vn npin fz mv := by
  intro Zn' arB stB psMid psAsp R' npinB npinK hpw0 hpsMid hasp hco0 nfB _ _ _ _ _ _
  have hnone' : ∀ p ∈ psMid.src_projs.val, p.at ≠ step := by rw [hpsMid]; exact hnone
  obtain ⟨rfl, rfl, -⟩ := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_noop hasp hnone'
  exact ⟨npinK, fun _ _ h => h, hco0, nfB⟩

private theorem u32_sat_add_val' (x y : Std.U32) :
    (core.num.U32.saturating_add x y).val = min (x.val + y.val) (2 ^ 32 - 1) := by
  have e : core.num.U32.saturating_add x y =
      ⟨BitVec.ofNat 32 (min (UScalar.max .U32) (x.val + y.val))⟩ := rfl
  rw [e, UScalar.max_U32_eq]
  show (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 400000 in
/-- If `src_row_at f pc ss0 = ok (some (b0, k0, false))` and `ss' ≥ ss0` lies within the same
block's non-failure range (`ss' < step + n` and `ss' ≠ fr`), then
`src_row_at f pc ss' = ok (some (b0, k0 + (ss' - ss0), false))`. -/
theorem src_row_at_in_block {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss0 ss' : Std.U32}
    {b0 k0 : Std.Usize}
    (h0 : certcheck_mach.path_check.src_row_at f pc ss0 = ok (some (b0, k0, false)))
    (hle : ss0.val ≤ ss'.val)
    (hbound : ∀ (bi : Std.Usize) (step : Std.U32) (b : Std.U32) (sb : BeamcCore.Opt.ssa.SsaBlock)
      (arm fr : Std.U32) (n : Std.Usize),
      pc.f_blocks.val[bi.val]? = some b → f.blocks.val[b.val]? = some sb →
      pc.f_arms.val[bi.val]? = some arm → opt_verify.cut.failure_row sb arm = ok fr →
      (if fr != ssa_sym.sym.NONE then do let i5 ← lift (UScalar.cast .Usize fr); i5 + 1#usize
       else ok (alloc.vec.Vec.len sb.instrs)) = ok n →
      b.val = b0.val → step.val ≤ ss0.val → ss0.val < step.val + n.val →
      ss'.val < step.val + n.val ∧ ss'.val - step.val ≠ fr.val) :
    ∃ k' : Std.Usize,
      certcheck_mach.path_check.src_row_at f pc ss' = ok (some (b0, k', false)) ∧
      k'.val = k0.val + (ss'.val - ss0.val) := by
  unfold certcheck_mach.path_check.src_row_at at h0 ⊢
  obtain ⟨⟨r1, bad⟩, hl0, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
  have hbadf : bad = false := by cases bad <;> simp at h0 ⊢
  subst hbadf; simp at h0; subst h0
  unfold certcheck_mach.path_check.src_row_at_loop at hl0
  have hinv :
      ∃ k' : Std.Usize,
        certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize =
          ok (some (b0, k', false), false) ∧
        k'.val = k0.val + (ss'.val - ss0.val) := by
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y =>
        (y.2.2.1 = true → y.2.1 = none) ∧
        (y.2.2.1 = false → y.2.1 = none →
          (y.1.val ≤ ss0.val ∧
            ∀ q, certcheck_mach.path_check.src_row_at_loop f pc ss' y.1 none false y.2.2.2 = ok q →
              certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize = ok q) ∨
          ss0.val < y.1.val) ∧
        (y.2.2.1 = false → ∀ v, y.2.1 = some v →
          v.1 = b0 →
          ∃ k' : Std.Usize,
            certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize =
              ok (some (b0, k', false), false) ∧
            k'.val = v.2.1.val + (ss'.val - ss0.val)))
      (fun r =>
        r = (some (b0, k0, false), false) →
        ∃ k' : Std.Usize,
          certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize =
            ok (some (b0, k', false), false) ∧
          k'.val = k0.val + (ss'.val - ss0.val))
      ?_ ?_ _ _ ⟨(fun h => by cases h), (fun _ _ => .inl ⟨Nat.zero_le _, fun _ h => h⟩), (fun _ _ h => by cases h)⟩ hl0 rfl
    · rintro ⟨step, out, bd, bi⟩ x' ⟨hbad_n, hnone, hsome⟩ stp
      dsimp only at hbad_n hnone hsome
      unfold certcheck_mach.path_check.src_row_at_loop.body at stp; dsimp only at stp
      split at stp
      · rename_i hbilt
        cases out with
        | some v => simp [core.option.Option.is_none] at stp
        | none =>
          cases bd with
          | true => simp [core.option.Option.is_none] at stp
          | false =>
            rcases hnone rfl rfl with ⟨hstep_le, hpre⟩ | hstep_gt
            · simp only [core.option.Option.is_none, ↓reduceIte, Bool.false_eq_true] at stp
              peel_bind stp as b with hb
              obtain ⟨hblt, hbg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
              have hb_get : pc.f_blocks.val[bi.val]? = some b := by rw [hbg]; exact List.getElem?_eq_getElem hblt
              peel_bind stp as b1 with hb1
              have hb1e : UScalar.cast .Usize b = b1 := Result.ok_injective (by simpa [lift] using hb1)
              have hb1v : b1.val = b.val := by
                have := congrArg UScalar.val (Result.ok_injective hb1).symm; simp at this; omega
              peel_bind stp as ⟨step1, out1, bad1⟩ with hbr
              peel_bind stp as bi1 with hbi1
              ok_inj stp; subst stp; dsimp only
              split at hbr
              · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
                exact ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
              · split at hbr
                · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
                  exact ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
                · rename_i hb1lt_n harm_n
                  peel_bind hbr as sb with hsb
                  obtain ⟨hb1lt, hsbg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
                  have hsb_get : f.blocks.val[b.val]? = some sb := by
                    rw [← hb1v, hsbg]; exact List.getElem?_eq_getElem hb1lt
                  peel_bind hbr as arm with harm
                  obtain ⟨harmlt, harmg⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ harm
                  have harm_get : pc.f_arms.val[bi.val]? = some arm := by rw [harmg]; exact List.getElem?_eq_getElem harmlt
                  peel_bind hbr as fr with hfr
                  peel_bind hbr as n with hn
                  peel_bind hbr as out2 with hout2
                  peel_bind hbr as n32 with hn32
                  peel_bind hbr as step2 with hstep2
                  peel_bind hbr as step3 with hstep3
                  ok_inj hbr; obtain ⟨rfl, rfl, rfl⟩ := hbr
                  rw [ite_eq_left (by change step.val ≤ ss0.val; exact hstep_le)] at hout2
                  peel_bind hout2 as i5 with hi5
                  have hi5v : i5.val = ss0.val - step.val := by
                    have h := UScalar.sub_equiv ss0 step; rw [hi5] at h; simp at h; omega
                  peel_bind hout2 as i6 with hi6
                  have hi6v : i6.val = ss0.val - step.val := by
                    have := congrArg UScalar.val (Result.ok_injective hi6).symm; simp [lift] at this; omega
                  have hsub' : ∃ w : Std.U32, ss' - step = ok w ∧ w.val = ss'.val - step.val := by
                    have hle' : step.val ≤ ss'.val := Nat.le_trans hstep_le hle
                    obtain ⟨w, hw, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
                      (UScalar.sub_spec (x := ss') (y := step) hle')
                    exact ⟨w, hw, by omega⟩
                  by_cases hlt0 : i6 < n
                  · rw [if_pos hlt0] at hout2
                    peel_bind hout2 as kv with hkv
                    peel_bind hout2 as kv32 with hkv32
                    ok_inj hout2
                    have hkvv : kv.val = ss0.val - step.val := by
                      have h := congrArg UScalar.val (Result.ok_injective hkv).symm
                      simp [lift] at h
                      omega
                    refine ⟨(fun h => by cases h), (fun _ h => by rw [← hout2] at h; cases h), fun _ v hv hb1_eq => ?_⟩
                    rw [← hout2] at hv; cases hv
                    dsimp only at hb1_eq
                    have hb_eq : b.val = b0.val := by rw [← hb1v, hb1_eq]
                    have ⟨hlt', hne'⟩ := hbound bi step b sb arm fr n hb_get hsb_get harm_get hfr hn
                      hb_eq hstep_le
                      (by have hlt_nat : i6.val < n.val := hlt0; omega)
                    obtain ⟨w', hw', hw'v⟩ := hsub'
                    have hlt_w : ss'.val - step.val < 2 ^ 32 := by scalar_tac
                    have hw'_eq : w' = Std.U32.ofNatCore (ss'.val - step.val) hlt_w :=
                      UScalar.eq_of_val_eq (by simp [hw'v])
                    subst hw'_eq
                    have hlt_usize : ss'.val - step.val < 2 ^ UScalarTy.Usize.numBits :=
                      Nat.lt_trans (Nat.sub_lt_left_of_lt_add (Nat.le_trans hstep_le hle) hlt') n.hBounds
                    have hlt_u : Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize < n := by
                      change ss'.val - step.val < n.val; omega
                    have hne_u : Std.U32.ofNatCore (ss'.val - step.val) hlt_w ≠ fr := fun he =>
                      hne' (by have := congrArg UScalar.val he; simpa using this)
                    refine ⟨Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize, hpre _ ?_, by
                      change ss'.val - step.val = kv.val + (ss'.val - ss0.val)
                      rw [hkvv]; omega⟩
                    have hge' : ss' ≥ step := by change step.val ≤ ss'.val; omega
                    have hbody' : certcheck_mach.path_check.src_row_at_loop.body f pc ss' step none false bi =
                        ok (ControlFlow.cont (step3, some (b1, Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize, false), false, bi1)) := by
                      unfold certcheck_mach.path_check.src_row_at_loop.body
                      rw [if_pos hbilt, show core.option.Option.is_none (none : Option _) = true from rfl,
                        if_pos rfl, if_neg (by decide), hb, bind_ok, hb1, bind_ok]
                      dsimp only
                      rw [if_neg hb1lt_n, if_neg harm_n, hsb, bind_ok, harm, bind_ok, hfr, bind_ok,
                        hn, bind_ok, if_pos hge', hw', bind_ok]
                      rw [show lift (UScalar.cast .Usize (Std.U32.ofNatCore (ss'.val - step.val) hlt_w)) =
                          ok (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize) from by
                        rw [lift]; congr 1; exact UScalar.eq_of_val_eq (by
                          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl)]
                      rw [bind_ok, if_pos hlt_u, bind_ok]
                      rw [show lift (UScalar.cast .U32 (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize)) =
                          ok (Std.U32.ofNatCore (ss'.val - step.val) hlt_w) from by
                        rw [lift]; congr 1; exact UScalar.eq_of_val_eq (by
                          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl)]
                      rw [bind_ok, show decide (Std.U32.ofNatCore (ss'.val - step.val) hlt_w = fr) = false by
                        simp [hne_u], bind_ok, hn32, bind_ok, hstep2, bind_ok, hstep3, bind_ok, hbi1, bind_ok]
                      simp only [bind_ok]; rfl
                    unfold certcheck_mach.path_check.src_row_at_loop
                    rw [loop.eq_1]; dsimp only; rw [hbody', bind_ok]
                    dsimp only
                    rw [loop.eq_1]
                    simp [certcheck_mach.path_check.src_row_at_loop.body, core.option.Option.is_none, hb1_eq]
                  · rw [ite_eq_right hlt0] at hout2
                    have ho2 : out2 = none := (Result.ok_injective hout2).symm
                    subst ho2
                    refine ⟨(fun h => by cases h), fun _ _ => ?_, (fun _ _ h => by cases h)⟩
                    have hge : n.val ≤ ss0.val - step.val := by
                      have h1 : n.val ≤ i6.val := Nat.not_lt.mp hlt0
                      omega
                    have hst2 := Result.ok_injective hstep2
                    have hst2_le : step2.val ≤ step.val + n.val := by
                      have hn32_le : n32.val ≤ n.val := by
                        have h := congrArg UScalar.val (Result.ok_injective hn32).symm
                        simp [lift] at h
                        rw [h]; exact Nat.mod_le _ _
                      rw [← hst2, u32_sat_add_val']
                      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_left hn32_le _)
                    by_cases hle3 : step3.val ≤ ss0.val
                    · refine .inl ⟨hle3, fun q hq => ?_⟩
                      apply hpre
                      unfold certcheck_mach.path_check.src_row_at_loop
                      rw [loop.eq_1]
                      have hge' : ss' ≥ step := by change step.val ≤ ss'.val; omega
                      obtain ⟨w', hw', hw'v⟩ := hsub'
                      have hlt_w : ss'.val - step.val < 2 ^ 32 := by scalar_tac
                      have hw'_eq : w' = Std.U32.ofNatCore (ss'.val - step.val) hlt_w :=
                        UScalar.eq_of_val_eq (by simp [hw'v])
                      subst hw'_eq
                      have hlt_f' : ¬ (Std.Usize.ofNatCore (ss'.val - step.val) (by scalar_tac)) < n := by
                        intro h; have h1 : ss'.val - step.val < n.val := h
                        have h2 : n.val ≤ i6.val := Nat.not_lt.mp hlt0
                        omega
                      have hbody' : certcheck_mach.path_check.src_row_at_loop.body f pc ss' step none false bi =
                          ok (ControlFlow.cont (step3, none, false, bi1)) := by
                        unfold certcheck_mach.path_check.src_row_at_loop.body
                        rw [if_pos hbilt, show core.option.Option.is_none (none : Option _) = true from rfl,
                          if_pos rfl, if_neg (by decide), hb, bind_ok, hb1, bind_ok]
                        dsimp only
                        rw [if_neg hb1lt_n, if_neg harm_n, hsb, bind_ok, harm, bind_ok, hfr, bind_ok,
                          hn, bind_ok, if_pos hge', hw', bind_ok]
                        have hlt_u' : ss'.val - step.val < 2 ^ UScalarTy.Usize.numBits := by
                          have h := ss'.hBounds; change ss'.val < 2 ^ 32 at h
                          have : 32 ≤ UScalarTy.Usize.numBits := by
                            rcases System.Platform.numBits_eq with e | e <;>
                              (change 32 ≤ System.Platform.numBits; omega)
                          exact Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) this)
                        rw [show lift (UScalar.cast .Usize (Std.U32.ofNatCore (ss'.val - step.val) hlt_w)) =
                            ok (Std.Usize.ofNatCore (ss'.val - step.val) hlt_u') from by
                          rw [lift]; congr 1; exact UScalar.eq_of_val_eq (by
                            rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl)]
                        rw [bind_ok, if_neg hlt_f', bind_ok, hn32, bind_ok, hstep2, bind_ok, hstep3, bind_ok, hbi1, bind_ok]
                        simp only [bind_ok]; rfl
                      dsimp only; rw [hbody', bind_ok]
                      exact hq
                    · exact .inr (Nat.lt_of_not_ge hle3)
            · simp only [core.option.Option.is_none, ↓reduceIte, Bool.false_eq_true] at stp
              peel_bind stp as b; peel_bind stp as b1
              peel_bind stp as ⟨step1, out1, bad1⟩ with hbr
              peel_bind stp as bi1
              ok_inj stp; subst stp; dsimp only
              split at hbr
              · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
                exact ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
              · split at hbr
                · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
                  exact ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
                · peel_bind hbr as sb; peel_bind hbr as arm; peel_bind hbr as fr; peel_bind hbr as n
                  peel_bind hbr as out2 with hout2
                  rw [ite_eq_right (show ¬ (ss0 ≥ step) by intro h; have : step.val ≤ ss0.val := h; omega)] at hout2
                  have ho2 : out2 = none := (Result.ok_injective hout2).symm
                  subst ho2
                  peel_bind hbr as n32; peel_bind hbr as step2 with hstep2; peel_bind hbr as step3 with hstep3
                  ok_inj hbr; obtain ⟨rfl, rfl, rfl⟩ := hbr
                  have hge_s : step.val ≤ step3.val := by
                    have h2 : step.val ≤ step2.val := by
                      rw [← Result.ok_injective hstep2, u32_sat_add_val']
                      have := step.hBounds; change step.val < 2 ^ 32 at this; omega
                    split at hstep3
                    · rw [← Result.ok_injective hstep3]; exact h2
                    · rw [← Result.ok_injective hstep3, u32_sat_add_val']
                      have := step2.hBounds; change step2.val < 2 ^ 32 at this; omega
                  exact ⟨(fun h => by cases h), fun _ _ => .inr (Nat.lt_of_lt_of_le hstep_gt hge_s), (fun _ _ h => by cases h)⟩
      · simp at stp
    · rintro ⟨step, out, bd, bi⟩ r ⟨hbad_n, hnone, hsome⟩ stp
      dsimp only at hbad_n hnone hsome
      unfold certcheck_mach.path_check.src_row_at_loop.body at stp
      by_cases hbi_lt : bi < pc.f_blocks.len
      · dsimp only at stp
        rw [if_pos hbi_lt] at stp
        cases out with
        | some v =>
          rw [show core.option.Option.is_none (some v) = false from rfl, if_neg (by decide)] at stp
          ok_inj stp; subst stp
          cases bd with
          | true => intro hr; cases hr
          | false =>
            intro hr
            have hv : v = (b0, k0, false) := by simpa using hr
            subst hv
            exact hsome rfl _ rfl rfl
        | none =>
          rw [show core.option.Option.is_none (none : Option _) = true from rfl, if_pos rfl] at stp
          cases bd with
          | true => rw [if_pos rfl] at stp; ok_inj stp; subst stp; intro hr; cases hr
          | false =>
            rw [if_neg (by decide)] at stp
            peel_bind stp as _; peel_bind stp as _; peel_bind stp as _; peel_bind stp as _
            ok_inj stp
      · dsimp only at stp
        rw [if_neg hbi_lt] at stp
        ok_inj stp; subst stp
        cases bd with
        | true => intro hr; cases hr
        | false =>
          cases out with
          | none => intro h; cases h
          | some v =>
            intro hr
            have hv : v = (b0, k0, false) := by simpa using hr
            subst hv
            exact hsome rfl _ rfl rfl
  obtain ⟨k', hl', hk'⟩ := hinv
  exact ⟨k', by simp [hl'], hk'⟩

/-- Once `ss' < step`, `src_row_at_loop` can never find a row and returns `(none, false)`. -/
private theorem src_row_at_loop_none_of_gt {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss' step : Std.U32} {bi : Std.Usize}
    {q : Option (Std.Usize × Std.Usize × Bool) × Bool}
    (hlt : ss'.val < step.val)
    (hq : certcheck_mach.path_check.src_row_at_loop f pc ss' step none false bi = ok q) :
    q.1 = none := by
  unfold certcheck_mach.path_check.src_row_at_loop at hq
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun y => (y.2.2.1 = false → y.2.1 = none ∧ ss'.val < y.1.val) ∧ (y.2.2.1 = true → y.2.1 = none))
    (fun r => r.1 = none)
    (fun x r ⟨hf, ht⟩ stp => by
      obtain ⟨step0, out0, bd0, bi0⟩ := x; dsimp only at hf ht stp
      cases bd0 with
      | true =>
        have ho := ht rfl; subst ho
        unfold certcheck_mach.path_check.src_row_at_loop.body at stp
        dsimp only at stp
        split at stp
        · rw [show core.option.Option.is_none (none : Option _) = true from rfl,
            ite_eq_left rfl, ite_eq_left rfl] at stp
          ok_inj stp
        · ok_inj stp
      | false =>
        obtain ⟨ho, hgt⟩ := hf rfl; subst ho
        unfold certcheck_mach.path_check.src_row_at_loop.body at stp
        dsimp only at stp
        split at stp
        · rw [show core.option.Option.is_none (none : Option _) = true from rfl,
            ite_eq_left rfl, ite_eq_right (by decide)] at stp
          peel_bind stp as _; peel_bind stp as _
          peel_bind stp as ⟨step1, out1, bad1⟩ with hbr
          peel_bind stp as _
          ok_inj stp; subst stp; dsimp only
          split at hbr
          · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
            exact ⟨(fun h => by cases h), fun _ => rfl⟩
          · split at hbr
            · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
              exact ⟨(fun h => by cases h), fun _ => rfl⟩
            · peel_bind hbr as _; peel_bind hbr as _; peel_bind hbr as fr; peel_bind hbr as n
              peel_bind hbr as out2 with hout2
              rw [ite_eq_right (show ¬ (ss' ≥ step0) by intro h; have : step0.val ≤ ss'.val := h; omega)] at hout2
              have ho2 : out2 = none := (Result.ok_injective hout2).symm
              subst ho2
              peel_bind hbr as _; peel_bind hbr as step2 with hstep2; peel_bind hbr as step3 with hstep3
              ok_inj hbr; obtain ⟨rfl, rfl, rfl⟩ := hbr
              have hge_s : step0.val ≤ step3.val := by
                have h2 : step0.val ≤ step2.val := by
                  rw [← Result.ok_injective hstep2, u32_sat_add_val']
                  have := step0.hBounds; change step0.val < 2 ^ 32 at this; omega
                split at hstep3
                · rw [← Result.ok_injective hstep3]; exact h2
                · rw [← Result.ok_injective hstep3, u32_sat_add_val']
                  have := step2.hBounds; change step2.val < 2 ^ 32 at this; omega
              exact ⟨fun _ => ⟨rfl, Nat.lt_of_lt_of_le hgt hge_s⟩, fun h => by cases h⟩
        · ok_inj stp)
    (fun x r ⟨hf, ht⟩ stp => by
      obtain ⟨step0, out0, bd0, bi0⟩ := x; dsimp only at hf ht stp
      cases bd0 with
      | true =>
        have ho := ht rfl; subst ho
        unfold certcheck_mach.path_check.src_row_at_loop.body at stp
        dsimp only at stp
        split at stp
        · rw [show core.option.Option.is_none (none : Option _) = true from rfl,
            ite_eq_left rfl, ite_eq_left rfl] at stp
          ok_inj stp; subst stp; rfl
        · ok_inj stp; subst stp; rfl
      | false =>
        obtain ⟨ho, _⟩ := hf rfl; subst ho
        unfold certcheck_mach.path_check.src_row_at_loop.body at stp
        dsimp only at stp
        split at stp
        · rw [show core.option.Option.is_none (none : Option _) = true from rfl,
            ite_eq_left rfl, ite_eq_right (by decide)] at stp
          peel_bind stp as _; peel_bind stp as _; peel_bind stp as _; peel_bind stp as _
          ok_inj stp
        · ok_inj stp; subst stp; rfl)
    _ _ ⟨fun _ => ⟨rfl, hlt⟩, fun h => by cases h⟩ hq

set_option maxHeartbeats 400000 in
/-- If `src_row_at f pc ss0 = ok (some (b0, k0, false))` and `src_row_at f pc (ss0 + 1)` also
returns `some (b', k', false)`, then it stays in block `b0` at offset `k0 + 1`. -/
theorem src_row_at_succ_in_block {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss0 ss' : Std.U32}
    {b0 k0 b' k' : Std.Usize}
    (h0 : certcheck_mach.path_check.src_row_at f pc ss0 = ok (some (b0, k0, false)))
    (h1 : certcheck_mach.path_check.src_row_at f pc ss' = ok (some (b', k', false)))
    (hsucc : ss'.val = ss0.val + 1)
    (hss_lt : ss'.val + 1 < 2 ^ 32) :
    b' = b0 ∧ k'.val = k0.val + 1 := by
  unfold certcheck_mach.path_check.src_row_at at h0 h1
  obtain ⟨⟨r1, bad⟩, hl0, h0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h0
  have hbadf : bad = false := by cases bad <;> simp at h0 ⊢
  subst hbadf; simp at h0; subst h0
  obtain ⟨⟨r2, bad2⟩, hl1, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  have hbad2f : bad2 = false := by cases bad2 <;> simp at h1 ⊢
  subst hbad2f; simp at h1; subst h1
  unfold certcheck_mach.path_check.src_row_at_loop at hl0
  have hinv :
      ∃ k'' : Std.Usize,
        certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize =
          ok (some (b0, k'', false), false) ∧
        k''.val = k0.val + 1 := by
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y =>
        (y.2.2.1 = true → y.2.1 = none) ∧
        (y.2.2.1 = false → y.2.1 = none →
          (y.1.val ≤ ss0.val ∧
            ∀ q, certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize = ok q ↔
              certcheck_mach.path_check.src_row_at_loop f pc ss' y.1 none false y.2.2.2 = ok q) ∨
          ss0.val < y.1.val) ∧
        (y.2.2.1 = false → ∀ v, y.2.1 = some v →
          v.1 = b0 → v.2.2 = false →
          ∃ k'' : Std.Usize,
            certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize =
              ok (some (b0, k'', false), false) ∧
            k''.val = v.2.1.val + 1))
      (fun r => r = (some (b0, k0, false), false) →
        ∃ k'' : Std.Usize,
          certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize =
            ok (some (b0, k'', false), false) ∧
          k''.val = k0.val + 1)
      ?_ ?_ _ _ ⟨(fun h => by cases h), (fun _ _ => .inl ⟨Nat.zero_le _, fun _ => Iff.rfl⟩),
        (fun _ _ h => by cases h)⟩ hl0 rfl
    · rintro ⟨step, out, bd, bi⟩ r ⟨hbad_n, hnone, hsome⟩ stp
      dsimp only at hbad_n hnone hsome
      unfold certcheck_mach.path_check.src_row_at_loop.body at stp
      by_cases hbilt : bi < pc.f_blocks.len
      · dsimp only at stp
        rw [if_pos hbilt] at stp
        cases out with
        | some v =>
          rw [show core.option.Option.is_none (some v) = false from rfl, if_neg (by decide)] at stp
          ok_inj stp
        | none =>
          rw [show core.option.Option.is_none (none : Option _) = true from rfl, if_pos rfl] at stp
          cases bd with
          | true => rw [if_pos rfl] at stp; ok_inj stp
          | false =>
            rcases hnone rfl rfl with ⟨hstep_le, hpre⟩ | hstep_gt
            · rw [if_neg (by decide)] at stp
              peel_bind stp as b with hb
              peel_bind stp as b1 with hb1
              have hb1v : b1.val = b.val := by
                have := congrArg UScalar.val (Result.ok_injective hb1).symm
                rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at this
                simpa using this
              peel_bind stp as ⟨step1, out1, bad1⟩ with hbr
              peel_bind stp as bi1 with hbi1
              ok_inj stp; subst stp; dsimp only
              split at hbr
              · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
                exact ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
              · split at hbr
                · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
                  exact ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
                · rename_i hb1lt_n harm_n
                  peel_bind hbr as sb with hsb
                  peel_bind hbr as arm with harm
                  peel_bind hbr as fr with hfr
                  peel_bind hbr as n with hn
                  peel_bind hbr as out2 with hout2
                  peel_bind hbr as n32 with hn32
                  peel_bind hbr as step2 with hstep2
                  peel_bind hbr as step3 with hstep3
                  ok_inj hbr; obtain ⟨rfl, rfl, rfl⟩ := hbr
                  rw [ite_eq_left (by change step.val ≤ ss0.val; exact hstep_le)] at hout2
                  peel_bind hout2 as i5 with hi5
                  have hi5v : i5.val = ss0.val - step.val := by
                    have h := UScalar.sub_equiv ss0 step; rw [hi5] at h; simp at h; omega
                  peel_bind hout2 as i6 with hi6
                  have hi6v : i6.val = ss0.val - step.val := by
                    have := congrArg UScalar.val (Result.ok_injective hi6).symm; simp at this; omega
                  have hsub' : ∃ w : Std.U32, ss' - step = ok w ∧ w.val = ss'.val - step.val := by
                    have hle' : step.val ≤ ss'.val := by omega
                    obtain ⟨w, hw, hv⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).1
                      (UScalar.sub_spec (x := ss') (y := step) hle')
                    exact ⟨w, hw, by omega⟩
                  have hlt_w : ss'.val - step.val < 2 ^ 32 := by scalar_tac
                  have hlt_usize : ss'.val - step.val < 2 ^ UScalarTy.Usize.numBits := by
                    have h := ss'.hBounds; change ss'.val < 2 ^ 32 at h
                    have : 32 ≤ UScalarTy.Usize.numBits := by
                      rcases System.Platform.numBits_eq with e | e <;>
                        (change 32 ≤ System.Platform.numBits; omega)
                    exact Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) this)
                  by_cases hlt0 : i6 < n
                  · rw [if_pos hlt0] at hout2
                    peel_bind hout2 as kv with hkv
                    peel_bind hout2 as kv32 with hkv32
                    ok_inj hout2
                    have hkvv : kv.val = ss0.val - step.val := by
                      have h := congrArg UScalar.val (Result.ok_injective hkv).symm
                      simp at h; omega
                    refine ⟨(fun h => by cases h), (fun _ h => by rw [← hout2] at h; cases h), fun _ v hv hb1_eq hvf => ?_⟩
                    rw [← hout2] at hv; cases hv
                    dsimp only at hb1_eq hvf
                    have hkv_ne_fr : kv.val ≠ fr.val := by
                      have hkv32v : kv32.val = kv.val := by
                        have := congrArg UScalar.val (Result.ok_injective hkv32).symm
                        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at this
                        simpa using this
                      intro heq
                      have : kv32 = fr := UScalar.eq_of_val_eq (by omega)
                      simp [this] at hvf
                    obtain ⟨w', hw', hw'v⟩ := hsub'
                    have hw'_eq : w' = Std.U32.ofNatCore (ss'.val - step.val) hlt_w :=
                      UScalar.eq_of_val_eq (by simp [hw'v])
                    subst hw'_eq
                    have hge' : ss' ≥ step := by change step.val ≤ ss'.val; omega
                    have hst_cast : lift (UScalar.cast .Usize (Std.U32.ofNatCore (ss'.val - step.val) hlt_w)) =
                        ok (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize) := by
                      rw [lift]; congr 1; exact UScalar.eq_of_val_eq (by
                        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl)
                    have hst_cast32 : lift (UScalar.cast .U32 (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize)) =
                        ok (Std.U32.ofNatCore (ss'.val - step.val) hlt_w) := by
                      rw [lift]; congr 1; exact UScalar.eq_of_val_eq (by
                        rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl)
                    by_cases hlt' : ss'.val - step.val < n.val
                    · have hlt_u : Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize < n := by
                        change ss'.val - step.val < n.val; exact hlt'
                      have hbody' : certcheck_mach.path_check.src_row_at_loop.body f pc ss' step none false bi =
                          ok (ControlFlow.cont (step3, some (b1, Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize,
                            decide (Std.U32.ofNatCore (ss'.val - step.val) hlt_w = fr)), false, bi1)) := by
                        unfold certcheck_mach.path_check.src_row_at_loop.body
                        rw [if_pos hbilt, show core.option.Option.is_none (none : Option _) = true from rfl,
                          if_pos rfl, if_neg (by decide), hb, bind_ok, hb1, bind_ok]
                        dsimp only
                        rw [if_neg hb1lt_n, if_neg harm_n, hsb, bind_ok, harm, bind_ok, hfr, bind_ok,
                          hn, bind_ok, if_pos hge', hw', bind_ok, hst_cast, bind_ok,
                          if_pos hlt_u, bind_ok, hst_cast32, bind_ok,
                          hn32, bind_ok, bind_ok, hstep2, bind_ok, hstep3, bind_ok, hbi1, bind_ok]
                        simp only [bind_ok]; rfl
                      have hrun' : certcheck_mach.path_check.src_row_at_loop f pc ss' 0#u32 none false 0#usize =
                          ok (some (b1, Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize,
                            decide (Std.U32.ofNatCore (ss'.val - step.val) hlt_w = fr)), false) := by
                        apply (hpre _).mpr
                        unfold certcheck_mach.path_check.src_row_at_loop
                        rw [loop.eq_1]; dsimp only; rw [hbody', bind_ok]
                        dsimp only; rw [loop.eq_1]
                        simp [certcheck_mach.path_check.src_row_at_loop.body, core.option.Option.is_none]
                      by_cases hfr' : Std.U32.ofNatCore (ss'.val - step.val) hlt_w = fr
                      · exfalso
                        rw [hrun', hfr'] at hl1; simp at hl1
                      · refine ⟨Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize, ?_, ?_⟩
                        · rw [show decide (Std.U32.ofNatCore (ss'.val - step.val) hlt_w = fr) = false by simp [hfr'],
                            hb1_eq] at hrun'
                          exact hrun'
                        · change ss'.val - step.val = kv.val + 1; omega
                    · -- `ss' - step = n`: either `fr ≠ NONE` (contradicts `kv ≠ fr`) or `fr = NONE` (`none`, contradicts `hl1`)
                      exfalso
                      have heq_n : ss'.val - step.val = n.val := by
                        have hlt_nat : i6.val < n.val := hlt0; omega
                      by_cases hfn : fr != ssa_sym.sym.NONE
                      · rw [if_pos hfn] at hn
                        peel_bind hn as fr_u with hfu
                        have hfv : fr_u.val = fr.val := by
                          have := congrArg UScalar.val (Result.ok_injective hfu).symm
                          rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)] at this
                          simpa using this
                        have hnv : n.val = fr_u.val + 1 := by
                          have h := UScalar.add_equiv fr_u 1#usize
                          rw [hn] at h; simp at h; omega
                        exact hkv_ne_fr (by omega)
                      · have hlt_f' : ¬ (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize) < n := by
                          intro h; have : ss'.val - step.val < n.val := h; omega
                        have hstep3_gt : ss'.val < step3.val := by
                          have hfn' : fr = ssa_sym.sym.NONE := UScalar.eq_of_val_eq (by simpa using hfn)
                          have hn32v : n32.val = n.val := by
                            have h := congrArg UScalar.val (Result.ok_injective hn32).symm
                            simp at h; rw [h]
                            exact Nat.mod_eq_of_lt (by omega)
                          have hst2v : step2.val = step.val + n.val := by
                            rw [← Result.ok_injective hstep2, u32_sat_add_val']; omega
                          have hst3 : step3 = core.num.U32.saturating_add step2 1#u32 := by
                            rw [if_neg (by simpa [hfn'])] at hstep3
                            exact (Result.ok_injective hstep3).symm
                          rw [hst3, u32_sat_add_val']
                          exact Nat.lt_min.mpr ⟨by change ss'.val < step2.val + 1; omega, by omega⟩
                        have hbody' : certcheck_mach.path_check.src_row_at_loop.body f pc ss' step none false bi =
                            ok (ControlFlow.cont (step3, none, false, bi1)) := by
                          unfold certcheck_mach.path_check.src_row_at_loop.body
                          rw [if_pos hbilt, show core.option.Option.is_none (none : Option _) = true from rfl,
                            if_pos rfl, if_neg (by decide), hb, bind_ok, hb1, bind_ok]
                          dsimp only
                          rw [if_neg hb1lt_n, if_neg harm_n, hsb, bind_ok, harm, bind_ok, hfr, bind_ok,
                            hn, bind_ok, if_pos hge', hw', bind_ok, hst_cast, bind_ok,
                            if_neg hlt_f', bind_ok, hn32, bind_ok, hstep2, bind_ok, hstep3, bind_ok, hbi1, bind_ok]
                          simp only [bind_ok]; rfl
                        have hq : certcheck_mach.path_check.src_row_at_loop f pc ss' step3 none false bi1 =
                            ok (some (b', k', false), false) := by
                          have h1' := (hpre _).mp hl1
                          unfold certcheck_mach.path_check.src_row_at_loop at h1'
                          rw [loop.eq_1] at h1'; dsimp only at h1'; rw [hbody', bind_ok] at h1'
                          exact h1'
                        have hq_none := src_row_at_loop_none_of_gt hstep3_gt hq
                        cases hq_none
                  · rw [ite_eq_right hlt0] at hout2
                    have ho2 : out2 = none := (Result.ok_injective hout2).symm
                    subst ho2
                    refine ⟨(fun h => by cases h), fun _ _ => ?_, (fun _ _ h => by cases h)⟩
                    have hge : n.val ≤ ss0.val - step.val := by
                      have h1 : n.val ≤ i6.val := Nat.not_lt.mp hlt0; omega
                    by_cases hle3 : step3.val ≤ ss0.val
                    · refine .inl ⟨hle3, fun q => (hpre q).trans ?_⟩
                      constructor <;> intro hq
                      · unfold certcheck_mach.path_check.src_row_at_loop at hq
                        rw [loop.eq_1] at hq
                        have hge' : ss' ≥ step := by change step.val ≤ ss'.val; omega
                        obtain ⟨w', hw', hw'v⟩ := hsub'
                        have hw'_eq : w' = Std.U32.ofNatCore (ss'.val - step.val) hlt_w :=
                          UScalar.eq_of_val_eq (by simp [hw'v])
                        subst hw'_eq
                        have hlt_f' : ¬ (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize) < n := by
                          intro h; have : ss'.val - step.val < n.val := h; omega
                        have hbody' : certcheck_mach.path_check.src_row_at_loop.body f pc ss' step none false bi =
                            ok (ControlFlow.cont (step3, none, false, bi1)) := by
                          unfold certcheck_mach.path_check.src_row_at_loop.body
                          rw [if_pos hbilt, show core.option.Option.is_none (none : Option _) = true from rfl,
                            if_pos rfl, if_neg (by decide), hb, bind_ok, hb1, bind_ok]
                          dsimp only
                          rw [if_neg hb1lt_n, if_neg harm_n, hsb, bind_ok, harm, bind_ok, hfr, bind_ok,
                            hn, bind_ok, if_pos hge', hw', bind_ok]
                          rw [show lift (UScalar.cast .Usize (Std.U32.ofNatCore (ss'.val - step.val) hlt_w)) =
                              ok (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize) from by
                            rw [lift]; congr 1; exact UScalar.eq_of_val_eq (by
                              rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl)]
                          rw [bind_ok, if_neg hlt_f', bind_ok, hn32, bind_ok, hstep2, bind_ok, hstep3, bind_ok, hbi1, bind_ok]
                          simp only [bind_ok]; rfl
                        dsimp only at hq; rw [hbody', bind_ok] at hq
                        exact hq
                      · unfold certcheck_mach.path_check.src_row_at_loop
                        rw [loop.eq_1]
                        have hge' : ss' ≥ step := by change step.val ≤ ss'.val; omega
                        obtain ⟨w', hw', hw'v⟩ := hsub'
                        have hw'_eq : w' = Std.U32.ofNatCore (ss'.val - step.val) hlt_w :=
                          UScalar.eq_of_val_eq (by simp [hw'v])
                        subst hw'_eq
                        have hlt_f' : ¬ (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize) < n := by
                          intro h; have : ss'.val - step.val < n.val := h; omega
                        have hbody' : certcheck_mach.path_check.src_row_at_loop.body f pc ss' step none false bi =
                            ok (ControlFlow.cont (step3, none, false, bi1)) := by
                          unfold certcheck_mach.path_check.src_row_at_loop.body
                          rw [if_pos hbilt, show core.option.Option.is_none (none : Option _) = true from rfl,
                            if_pos rfl, if_neg (by decide), hb, bind_ok, hb1, bind_ok]
                          dsimp only
                          rw [if_neg hb1lt_n, if_neg harm_n, hsb, bind_ok, harm, bind_ok, hfr, bind_ok,
                            hn, bind_ok, if_pos hge', hw', bind_ok]
                          rw [show lift (UScalar.cast .Usize (Std.U32.ofNatCore (ss'.val - step.val) hlt_w)) =
                              ok (Std.Usize.ofNatCore (ss'.val - step.val) hlt_usize) from by
                            rw [lift]; congr 1; exact UScalar.eq_of_val_eq (by
                              rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)]; rfl)]
                          rw [bind_ok, if_neg hlt_f', bind_ok, hn32, bind_ok, hstep2, bind_ok, hstep3, bind_ok, hbi1, bind_ok]
                          simp only [bind_ok]; rfl
                        dsimp only; rw [hbody', bind_ok]; exact hq
                    · exact .inr (Nat.lt_of_not_ge hle3)
            · simp only [core.option.Option.is_none, ↓reduceIte, Bool.false_eq_true] at stp
              peel_bind stp as b; peel_bind stp as b1
              peel_bind stp as ⟨step1, out1, bad1⟩ with hbr
              peel_bind stp as bi1
              ok_inj stp; subst stp; dsimp only
              split at hbr
              · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
                exact ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
              · split at hbr
                · ok_inj hbr; obtain ⟨-, rfl, rfl⟩ := hbr
                  exact ⟨fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
                · peel_bind hbr as sb; peel_bind hbr as arm; peel_bind hbr as fr; peel_bind hbr as n
                  peel_bind hbr as out2 with hout2
                  rw [ite_eq_right (show ¬ (ss0 ≥ step) by intro h; have : step.val ≤ ss0.val := h; omega)] at hout2
                  have ho2 : out2 = none := (Result.ok_injective hout2).symm
                  subst ho2
                  peel_bind hbr as n32; peel_bind hbr as step2 with hstep2; peel_bind hbr as step3 with hstep3
                  ok_inj hbr; obtain ⟨rfl, rfl, rfl⟩ := hbr
                  have hge_s : step.val ≤ step3.val := by
                    have h2 : step.val ≤ step2.val := by
                      rw [← Result.ok_injective hstep2, u32_sat_add_val']
                      have := step.hBounds; change step.val < 2 ^ 32 at this; omega
                    split at hstep3
                    · rw [← Result.ok_injective hstep3]; exact h2
                    · rw [← Result.ok_injective hstep3, u32_sat_add_val']
                      have := step2.hBounds; change step2.val < 2 ^ 32 at this; omega
                  exact ⟨(fun h => by cases h), fun _ _ => .inr (Nat.lt_of_lt_of_le hstep_gt hge_s), (fun _ _ h => by cases h)⟩
      · dsimp only at stp; rw [if_neg hbilt] at stp; simp at stp
    · rintro ⟨step, out, bd, bi⟩ r ⟨hbad_n, hnone, hsome⟩ stp
      dsimp only at hbad_n hnone hsome
      unfold certcheck_mach.path_check.src_row_at_loop.body at stp
      by_cases hbi_lt : bi < pc.f_blocks.len
      · dsimp only at stp
        rw [if_pos hbi_lt] at stp
        cases out with
        | some v =>
          rw [show core.option.Option.is_none (some v) = false from rfl, if_neg (by decide)] at stp
          ok_inj stp; subst stp
          cases bd with
          | true => intro hr; cases hr
          | false =>
            intro hr
            have hv : v = (b0, k0, false) := by simpa using hr
            subst hv
            exact hsome rfl _ rfl rfl rfl
        | none =>
          rw [show core.option.Option.is_none (none : Option _) = true from rfl, if_pos rfl] at stp
          cases bd with
          | true => rw [if_pos rfl] at stp; ok_inj stp; subst stp; intro hr; cases hr
          | false =>
            rw [if_neg (by decide)] at stp
            peel_bind stp as _; peel_bind stp as _; peel_bind stp as _; peel_bind stp as _
            ok_inj stp
      · dsimp only at stp
        rw [if_neg hbi_lt] at stp
        ok_inj stp; subst stp
        cases bd with
        | true => intro hr; cases hr
        | false =>
          cases out with
          | none => intro h; cases h
          | some v =>
            intro hr
            have hv : v = (b0, k0, false) := by simpa using hr
            subst hv
            exact hsome rfl _ rfl rfl rfl
  obtain ⟨k'', hl'', hk''⟩ := hinv
  rw [hl''] at hl1; simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hl1
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hl1
  exact ⟨rfl, hk''⟩

/-- Every row inside an open `src_projs` window `(ss0, m)` stays in the opening block `b0`
at sequential instruction offset `(k0 + 1) + (ss' - (ss0 + 1))`. -/
theorem hrow_blk_of_open {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss0 : Std.U32}
    {b0 k0 : Std.Usize}
    (h0 : certcheck_mach.path_check.src_row_at f pc ss0 = ok (some (b0, k0, false)))
    {ss' : Nat} (hss' : ss' + 1 < 2 ^ 32) (hgt : ss0.val < ss')
    (hopen : ∀ r, ss0.val < r → r < ss' → ∀ (hr : r < 2 ^ 32), ∃ rb rk rsb rins,
      certcheck_mach.path_check.src_row_at f pc (Std.U32.ofNatCore r hr) = ok (some (rb, rk, false)) ∧
      f.blocks.val[rb.val]? = some rsb ∧ rsb.instrs.val[rk.val]? = some rins ∧
      certcheck_mach.path_check.row_closes_proj rins = ok false)
    {b k : Std.Usize}
    (hrow : certcheck_mach.path_check.src_row_at f pc (Std.U32.ofNatCore ss' (Nat.lt_of_succ_lt hss')) = ok (some (b, k, false))) :
    b.val = b0.val ∧ k.val = (k0.val + 1) + (ss' - (ss0.val + 1)) := by
  have hind : ∀ d (hd : ss0.val + 1 + d ≤ ss'),
      ∀ (bd kd : Std.Usize),
        certcheck_mach.path_check.src_row_at f pc
            (Std.U32.ofNatCore (ss0.val + 1 + d) (Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ hd) hss'))) =
          ok (some (bd, kd, false)) →
        bd = b0 ∧ kd.val = k0.val + 1 + d := by
    intro d
    induction d with
    | zero =>
      intro hd bd kd hbd
      have := src_row_at_succ_in_block h0 hbd (by simp) (by simp; omega)
      exact ⟨this.1, by simpa using this.2⟩
    | succ d ih =>
      intro hd bd kd hbd
      obtain ⟨rb, rk, -, -, hrb, -, -, -⟩ := hopen (ss0.val + 1 + d) (by omega) (by omega) (by omega)
      have ⟨hrb_eq, hrk_eq⟩ := ih (by omega) rb rk hrb
      have ⟨hbd_eq, hkd_eq⟩ := src_row_at_succ_in_block hrb hbd (by simp; omega) (by simp; omega)
      exact ⟨hbd_eq.trans hrb_eq, by omega⟩
  have heq : ss0.val + 1 + (ss' - (ss0.val + 1)) = ss' := by omega
  have hres := hind (ss' - (ss0.val + 1)) (by omega) b k (by
    convert hrow using 2; exact UScalar.eq_of_val_eq (by simp [heq]))
  exact ⟨congrArg UScalar.val hres.1, hres.2⟩

/-- **One leaf per value in the arena an event leaves**, before the path's last step. -/
theorem valUniq_next {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ev : certcheck_mach.Ev} {ps' : certcheck_mach.path_check.P}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, ev, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur ev =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) : ValUniq ar2 := by
  obtain ⟨y', ps1, lits1, ht', hr', -, vu'⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ct (i + 1) hlt
  obtain ⟨x0, ps0, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht ht'
  obtain ⟨rfl, -⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 (i + 1) _ _ _ _ ((w.iter hi).event hte) w' rfl hr'
  exact vu'

/-- **The function's static facts** the source's move at a call reads. `raised`: SRC-OFF, a fact of
the checker. -/
structure CallStat (X : CutCtx World) : Prop where
  lk : X.LinkOk
  lf : X.LitFacts
  fwd : ∀ (ci : Nat) (h : ci < X.segs.val.length), SegFwd X.segs.val[ci]
  stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es
  /-- The function's block ids are below `NONE`. -/
  small : X.f.blocks.val.length < 2 ^ 32
  raised : RaisedOff X
  uniq : BeamcProofs.Opt.Extracted.SinkLayout.UniqueDefs X.f

/-- **What one accepted path gives at a paired barrier, besides the source's side** (`EventPrem`'s target half). -/
structure CallPrem (X : CutCtx World) (entryCsr entryCsr' : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt σt' : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64) (s : opt_verify.seg.Segment)
    (y : WState) (psT ps' : certcheck_mach.path_check.P) (ar : BeamcCore.Opt.ssa_sym.sym.Arena)
    (st : certcheck_mach.MState) (cur : certcheck_mach.Cursor) (step : Std.U32)
    (ar2 : BeamcCore.Opt.ssa_sym.sym.Arena) (st2 : certcheck_mach.MState) (cur2 : certcheck_mach.Cursor) : Prop where
  op : OpenPrem X W pin ci σt σt' (restart ar2 st2 cur2) ps'
  mv : MovedCross X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 y (restart ar2 st2 cur2) psT ps'
  sia : BeamcProofs.CertCheck.Walk.InArena (ar2, st2)
  nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)
  nnv2 : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar2)
  tgt : BarTgt (ValOf X c σs (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) pi ci ar0 w0 (pw pi ar0 w0) y psT)
    X entryCsr entryCsr' pin W ci (cm pi ar0 w0) (ma pi ar0 w0) σt σt' s y (restart ar2 st2 cur2) ar st cur step psT ps'

/-- **No accepted run of the step stops at an arithmetic barrier.** There the paths of one machine step pair with the
same row of the source, the row it stands at (`sil_det`); an arithmetic call has its own rule (`ArithRuns`). -/
def NoArithAt (X : CutCtx World) (c : Nat) (π' : Nat → Nat) (i : Nat) : Prop :=
  ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur step op imm
      args, TgtAt X pi ci ar0 w0 i y psT lits →
    Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false) →
    ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op ∧ op ≠ mach_verify.segprod.B_MUL ∧
      ¬ BeamcProofs.CertCheck.CutWalk.IsFunArity op imm

/-- Reusable `LiftAsp` producer for `CallMove`, `ArithMove`, and `RtOutFunArity`:
discharges `LiftAsp` via `liftAsp_of_empty_step` + `src_projs_step_empty_of_exc` on any
raising/`left` barrier row, and via `CallReturned.liftAsp_of_barrier` + `hrow_blk_of_open`
when the barrier opens a non-exceptional `src_projs` window. -/
theorem liftAsp_of_barrier_row (R0 : Reads) {X : CutCtx World} (S : CallStat X)
    {entryCsr' : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {W : SegCalls} {σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr)
    {i : Nat} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (fa2 : Facts ar2)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin fz mv : Nat → Option (BitVec 64)}
    {ss0 : Std.U32} {b0 k0 : Std.Usize} {left0 : Bool}
    (hne_fb : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [])
    (hmem : (step, ss0) ∈ X.cert.paths.val[pi.val].pairs.val)
    (hrow0 : certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss0 = ok (some (b0, k0, left0)))
    (hpost : left0 = false →
      (∀ sb ins e, X.f.blocks.val[b0.val]? = some sb → sb.instrs.val[k0.val]? = some ins →
        BeamcCore.CertCheck.ssa.verify.instr_edge ins ≠ ok (some e)) →
      ∃ (sb0 : BeamcCore.Opt.ssa.SsaBlock) (σ0 : State World) (Es : Env),
        X.f.blocks.val[b0.val]? = some sb0 ∧
        EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
        σ0.currentModule = X.m ∧
        σ0.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b0.val + (k0.val + 1) ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ0 ∧
        (X.cert.cut.paths.val[pi.val].f_blocks.val.Nodup →
          ∀ {arB stB psMid psAsp},
          certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) →
          ∀ w v x, w ∈ stB.terms.val → arB.nodes.val[w.val]? = some (.Val v) →
            excVn psT ps' npin vn w.val = some (.Term, x) →
            (∃ q ∈ psT.src_projs.val, q.at = step ∧ q.obj = v) →
            σ0.frame.regs (BeamcProofs.Opt.Extracted.CoreToFullSsa.slot X.entry v) = some x)) :
    LiftAsp X entryCsr' pin cm ma W σt' pi ci ar0 w0 psT ps' step ar2 st2 cur2 vn npin fz mv := by
  have ht_copy := ht
  obtain ⟨_, _, _, w1, ar3, st0, stM, env0, rd0, ar4, br0, bf0, trs0, sp0, ar4s, st2s, ps0, al0,
    -, -, -, -, -, -, hsp_src, hasp0, hw0⟩ := ht
  obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
  have hpsT : psT.src_projs = sp0 := (walkRun_src_projs hw0).trans (congrArg (·.src_projs) hps0)
  have hstep_ne : step ≠ ssa_sym.sym.NONE := bar_step_ne_none hi
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs0, -⟩ := src_walk_of_accepted hA
  have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
    obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ :=
      BeamcProofs.CertCheck.CutWalk.tgt_rest R0 ht_copy (BeamcProofs.RouteB.Checker.Walk.iter_running hi) hs0
    obtain ⟨nET, wET⟩ := BeamcProofs.CertCheck.CutWalk.walkRun_append_mstep runT hw0
    obtain ⟨_, _, crun⟩ := ct
    have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
    rw [show psS0.bars = psET.bars from congrArg (·.1) hlogT]
    exact BeamcProofs.CertCheck.CutWalk.bars_pairwise_lt (S.fwd _ hsg) wET rfl cr0
      (by simp [CutWalk.startP, hps0])
  have huniq : ∀ pr ∈ X.cert.paths.val[pi.val].pairs.val, pr.1 = step → pr.2 = ss0 := by
    rintro ⟨p1, p2⟩ hprm hpr1
    dsimp only at hpr1 ⊢; subst p1
    obtain ⟨j1, h1⟩ := List.mem_iff_getElem?.mp hprm
    obtain ⟨j2, h2⟩ := List.mem_iff_getElem?.mp hmem
    exact BeamcProofs.CertCheck.CutWalk.step_pairs_uniq (step := step) hA hs0 hpc hpx hne_fb hpwS
      j1 j2 p2 ss0 h1 h2
  by_cases hexc : left0 = true ∨ ∃ sb ins e, X.f.blocks.val[b0.val]? = some sb ∧
      sb.instrs.val[k0.val]? = some ins ∧ BeamcCore.CertCheck.ssa.verify.instr_edge ins = ok (some e)
  · exact liftAsp_of_empty_step (by
      rw [hpsT]
      exact BeamcProofs.CertCheck.SrcProjSound.src_projs_step_empty_of_exc
        hsp_src hstep_ne huniq (.inr (.inr ⟨b0, k0, left0, hrow0, hexc⟩)))
  · push_neg at hexc
    have hl0f : left0 = false := by cases left0 <;> simp_all
    subst hl0f
    obtain ⟨sb0, σ0, Es, hb0, envT, hlit, hnames, hmod, hpc_s, hsafe, hVal⟩ :=
      hpost rfl (fun sb ins e hsb hins => hexc.2 sb ins e hsb hins)
    have hb0_lt : b0.val < X.f.blocks.val.length := (List.getElem?_eq_some_iff.mp hb0).1
    have hrows_at := (S.stat Es envT hlit hnames).rows b0.val hb0_lt
    exact BeamcProofs.CertCheck.CutWalk.liftAsp_of_barrier
      hsp_src hstep_ne huniq hrows_at hb0
      (fun ss' hss' hgt hopen b k sb ins hrow _ _ =>
        hrow_blk_of_open hrow0 hss' hgt hopen hrow)
      hmod hpc_s hsafe fa2 hpsT
      (fun hnd {_ _ _ _} hasp w v x hwm hw4 hvn hq => hVal hnd hasp w v x hwm hw4 hvn (by rwa [hpsT]))

/-- A silent run that lands at `RowAt`/`PairsAt` with `SrcAtPos` is at a barrier (`AtBarrier`). -/
private theorem atBarrier_of_pairsAt {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hA : Accepted X pi ci ar0 w0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs0 : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {bu : Std.Usize} {fr : Std.U32} {z : BState}
    {Es : Env} {σ1 : State World} {op : Std.U32} {imm : alloc.vec.Vec Std.U64}
    {bar : certcheck_mach.path_check.Bar}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
      X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (h5 : PairsAt X.f X.cert.paths.val[pi.val] sb bu fr z)
    (at1 : BeamcProofs.RouteB.Cut.Word.SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b'
      z.2.2.2.1.val z.1 z.2.1 σ1)
    (hbar : z.2.1.bars.val[z.2.1.next_bar.val]? = some bar)
    (hop : bar.op = op) (himm : bar.imm = imm)
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (nf : ¬ BeamcProofs.CertCheck.CutWalk.IsFunArity op imm) :
    AtBarrier X.f X.base σ1 := by
  refine ⟨b', sb, h2.hsb, ?_⟩
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, _, _, _, _, _, hterm, -, -⟩ | hrais
  · obtain ⟨arz, ps, w, k', left⟩ := z
    have hleft0 := h2.left; simp only at hleft0; subst hleft0
    obtain ⟨hklt, -, takes, r, ar1, ps1, w1, left1, st1', k1, -, hrow, hleft, -, -, rfl⟩ := blk_cont hstep
    simp only at hl; subst hl
    have hr := row_left_none hleft; subst hr
    cases takes with
    | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
    | false =>
      obtain ⟨blk', ins, _, _, _, hblk', hins', _, _, _, _, hbr⟩ :=
        BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply hrow (by
          have hq' := hq; dsimp only at hq'; exact fun e => by rw [e] at hq'; omega)
      rw [h2.hbu] at hblk'
      have eblk : blk' = sb := Option.some.inj (hblk'.symm.trans h2.hsb)
      subst eblk
      have key_not_addSub : ∀ {ins' : BeamcCore.Opt.ssa.SsaInstr} {key'} {ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena}
          {ps ps1 : certcheck_mach.path_check.P} {w w1 : Std.U64} {r : alloc.vec.Vec Std.U32},
          certcheck_mach.path_check.barrier_key ins' = ok (some key') →
          certcheck_mach.path_check.pair_barrier ar2 X.f X.cert.paths.val[pi.val] ps key' w = ok (some r, ar3, ps1, w1) →
          ps.bars.val[ps.next_bar.val]? = some bar →
          BeamcProofs.SsaSym.Ext.addSub ins' = false := by
        intro ins' key' ar2 ar3 ps ps1 w w1 r hk' hp' hb'
        obtain ⟨bar', hb'', eo, -⟩ := BeamcProofs.CertCheck.CutWalk.pair_bar_op_imm hp'
        rw [hb'] at hb''; cases hb''
        cases ins' <;> simp only [BeamcProofs.SsaSym.Ext.addSub]
        · unfold certcheck_mach.path_check.barrier_key at hk'
          obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
          have := congrArg Prod.fst (Option.some.inj (Result.ok_injective hk'))
          exact False.elim (na (Or.inl (by simpa [certcheck_mach.path_check.B_ADD, mach_verify.segprod.B_ADD] using hop.symm.trans (eo.trans this.symm))))
        · unfold certcheck_mach.path_check.barrier_key at hk'
          obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
          have := congrArg Prod.fst (Option.some.inj (Result.ok_injective hk'))
          exact False.elim (na (Or.inr (by simpa [certcheck_mach.path_check.B_SUB, mach_verify.segprod.B_SUB] using hop.symm.trans (eo.trans this.symm))))
        · unfold certcheck_mach.path_check.barrier_key at hk'
          obtain ⟨_, -, hk'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hk'
          have := congrArg Prod.fst (Option.some.inj (Result.ok_injective hk'))
          exact False.elim (nm (by simpa [certcheck_mach.path_check.B_MUL, mach_verify.segprod.B_MUL] using hop.symm.trans (eo.trans this.symm)))
      rcases hbr with ⟨-, s3, arb, -, -, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, hins_eq, -, -, hexc, -⟩
      · rcases hbn with ⟨-, key, _, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, key, _, _, _, _, _, hkey, hpb, -⟩
        · have hnas := key_not_addSub hkey hpb hbar
          have hnfs : BeamcProofs.SsaSym.Ext.funArityPrim ins = false :=
            BeamcProofs.CertCheck.CutWalk.pair_notFunArity hpb hkey hbar (by rwa [hop, himm])
          exact .inl ⟨k'.val, ins, key, hins', at1.pc, hkey, hnas, hnfs⟩
        · have hnas := key_not_addSub hkey hpb hbar
          have hnfs : BeamcProofs.SsaSym.Ext.funArityPrim ins = false :=
            BeamcProofs.CertCheck.CutWalk.pair_notFunArity hpb hkey hbar (by rwa [hop, himm])
          exact .inl ⟨k'.val, ins, key, hins', at1.pc, hkey, hnas, hnfs⟩
      · subst hins_eq
        have hbk : ∃ key, certcheck_mach.path_check.barrier_key (.CallBif dst m fn bargs exc) = ok (some key) := by
          unfold certcheck_mach.path_check.barrier_key
          simp only [hexc, bind_ok]
          have hv : ∃ v, mach_verify.segprod.bif_imm m fn (ssa_sym.sym.NONE != ssa_sym.sym.NONE) = ok v := by
            unfold mach_verify.segprod.bif_imm
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
            unfold mach_verify.segprod.two
            have h1 : 1 ≤ U32.max ∨ 1 ≤ Usize.max := Or.inl (by simp [U32.max, U32.numBits])
            have h2 : 1 < U32.max ∨ 1 < Usize.max := Or.inl (by simp [U32.max, U32.numBits])
            exact ⟨_, by simp [alloc.vec.Vec.new, alloc.vec.Vec.push, lift, h1, h2]; rfl⟩
          obtain ⟨v, hv⟩ := hv
          rw [hv]; simp only [bind_ok]
          rw [BeamcProofs.CertCheck.BootRun.vec_clone_id (fun _ => rfl) bargs]; simp only [bind_ok]
          exact ⟨_, rfl⟩
        obtain ⟨key, hkey⟩ := hbk
        exact .inl ⟨k'.val, .CallBif dst m fn bargs exc, key, hins', at1.pc, hkey, rfl, rfl⟩
  · exact .inr ⟨by rw [at1.pc, hidx], hterm⟩
  · obtain ⟨_, _, _, _, _, ins, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ :=
      BeamcProofs.CertCheck.CutWalk.raisedAt_exc h2 hrais
    rcases tk with ⟨_, _, key, _, _, _, _, _, hkey, hpb, -⟩ |
      ⟨_, _, key, _, _, _, _, hkey, hpb, -⟩
    · have hnas : BeamcProofs.SsaSym.Ext.addSub ins = false := by
        obtain ⟨bar', hb'', eo, -⟩ := BeamcProofs.CertCheck.CutWalk.pair_bar_op_imm hpb
        rw [hbar] at hb''; cases hb''
        cases ins <;> simp only [BeamcProofs.SsaSym.Ext.addSub] <;>
          (unfold certcheck_mach.path_check.barrier_key at hkey;
           obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey;
           have := congrArg Prod.fst (Option.some.inj (Result.ok_injective hkey));
           first
           | exact False.elim (na (Or.inl (by simpa [certcheck_mach.path_check.B_ADD, mach_verify.segprod.B_ADD] using hop.symm.trans (eo.trans this.symm))))
           | exact False.elim (na (Or.inr (by simpa [certcheck_mach.path_check.B_SUB, mach_verify.segprod.B_SUB] using hop.symm.trans (eo.trans this.symm))))
           | exact False.elim (nm (by simpa [certcheck_mach.path_check.B_MUL, mach_verify.segprod.B_MUL] using hop.symm.trans (eo.trans this.symm))))
      have hnfs : BeamcProofs.SsaSym.Ext.funArityPrim ins = false :=
        BeamcProofs.CertCheck.CutWalk.pair_notFunArity hpb hkey hbar (by rwa [hop, himm])
      exact .inl ⟨z.2.2.2.1.val, ins, key, hins, at1.pc, hkey, hnas, hnfs⟩
    · have hnas : BeamcProofs.SsaSym.Ext.addSub ins = false := by
        obtain ⟨bar', hb'', eo, -⟩ := BeamcProofs.CertCheck.CutWalk.pair_bar_op_imm hpb
        rw [hbar] at hb''; cases hb''
        cases ins <;> simp only [BeamcProofs.SsaSym.Ext.addSub] <;>
          (unfold certcheck_mach.path_check.barrier_key at hkey;
           obtain ⟨_, -, hkey⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey;
           have := congrArg Prod.fst (Option.some.inj (Result.ok_injective hkey));
           first
           | exact False.elim (na (Or.inl (by simpa [certcheck_mach.path_check.B_ADD, mach_verify.segprod.B_ADD] using hop.symm.trans (eo.trans this.symm))))
           | exact False.elim (na (Or.inr (by simpa [certcheck_mach.path_check.B_SUB, mach_verify.segprod.B_SUB] using hop.symm.trans (eo.trans this.symm))))
           | exact False.elim (nm (by simpa [certcheck_mach.path_check.B_MUL, mach_verify.segprod.B_MUL] using hop.symm.trans (eo.trans this.symm))))
      have hnfs : BeamcProofs.SsaSym.Ext.funArityPrim ins = false :=
        BeamcProofs.CertCheck.CutWalk.pair_notFunArity hpb hkey hbar (by rwa [hop, himm])
      exact .inl ⟨z.2.2.2.1.val, ins, key, hins, at1.pc, hkey, hnas, hnfs⟩

/-- On a taken barrier row, `results_named ... true = ok true` guarantees every result slot is
`Fresh`, never `.Val v`. -/
private theorem results_named_taken_no_val {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)} {r : Slice Std.U32}
    (h : certcheck_mach.path_check.results_named ar defs r true = ok true) :
    ∀ x ∈ r.val, ∀ v, ar.nodes.val[x.val]? ≠ some (.Val v) := by
  intro x hx v hv
  unfold certcheck_mach.path_check.results_named at h
  simp only [↓reduceIte] at h
  obtain ⟨k, hk⟩ := BeamcProofs.CertCheck.CutWalk.all_fresh_spec h x hx
  rw [hk] at hv; cases hv

/-- `clear_defs` only mutates `env` and `readable`, leaving `bars` and `next_bar` unchanged. -/
private theorem clear_defs_bars_next_bar {ps ps' : certcheck_mach.path_check.P}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)}
    (h : certcheck_mach.path_check.clear_defs ps defs = ok ps') :
    ps'.bars = ps.bars ∧ ps'.next_bar = ps.next_bar := by
  unfold certcheck_mach.path_check.clear_defs certcheck_mach.path_check.clear_defs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : certcheck_mach.path_check.P × Std.Usize) =>
      st.1.bars = ps.bars ∧ st.1.next_bar = ps.next_bar)
    (fun r => r.bars = ps.bars ∧ r.next_bar = ps.next_bar)
    (fun st st' hI hs => ?_) (fun st y hI hs => ?_) _ _ ⟨rfl, rfl⟩ h
  · obtain ⟨p, d⟩ := st
    unfold certcheck_mach.path_check.clear_defs_loop.body at hs
    by_cases hlt : d < Slice.len defs
    · replace hs := BeamcProofs.SsaSym.Ext.iteP_t hlt hs
      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨⟨v, v1⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      have e := Result.ok_injective hs
      simp only [ControlFlow.cont.injEq] at e
      rw [← e]; exact hI
    · replace hs := BeamcProofs.SsaSym.Ext.iteP_f hlt hs
      simp at hs
  · obtain ⟨p, d⟩ := st
    unfold certcheck_mach.path_check.clear_defs_loop.body at hs
    by_cases hlt : d < Slice.len defs
    · replace hs := BeamcProofs.SsaSym.Ext.iteP_t hlt hs
      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨⟨v, v1⟩, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      obtain ⟨_, -, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
      simp at hs
    · replace hs := BeamcProofs.SsaSym.Ext.iteP_f hlt hs
      have e := Result.ok_injective hs
      simp only [ControlFlow.done.injEq] at e
      rw [← e]; exact hI

/-- `prim_bo_row` on a taken branch only runs `next_dec` and `clear_defs`, so it frames
`envOf` outside `defs` and keeps `bars` and `next_bar` unchanged. -/
private theorem prim_bo_row_taken_frame {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)} {r : Slice Std.U32}
    {t1 : Std.U32} {w w' : Std.U64} {v : Nat}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs r t1 true w =
      ok (.Left t1 (alloc.vec.Vec.new Std.U32), ar', ps', w')) :
    ((∀ d ∈ defs.val, d.1.val ≠ v) →
      (BeamcProofs.SsaSym.Ext.envOf ps')[v]? = (BeamcProofs.SsaSym.Ext.envOf ps)[v]?) ∧
    ps'.bars = ps.bars ∧ ps'.next_bar = ps.next_bar := by
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hc : (Slice.len r != i2)
  · replace h := BeamcProofs.SsaSym.Ext.iteB_f hc h
    obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hov2 : ar2.overflow
    · replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
      obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases o with
      | none => simp at h
      | some x =>
        obtain ⟨n_nd, hps1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
        obtain ⟨bc, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        cases bc
        · simp at h
        · replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
          obtain ⟨⟨just, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          cases hov3 : ar3.overflow
          · replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
            cases just
            · simp at h
            · replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
              simp only [↓reduceIte] at h
              obtain ⟨sl, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              obtain ⟨af, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
              cases af
              · simp at h
              · replace h := BeamcProofs.SsaSym.Ext.iteB_t rfl h
                obtain ⟨ps2, hcd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
                have e := Result.ok_injective h
                simp only [Prod.mk.injEq] at e
                have hps_eq : ps' = ps2 := e.2.2.1.symm
                subst hps_eq
                obtain ⟨hb, hn⟩ := clear_defs_bars_next_bar hcd
                refine ⟨fun hnot => ?_, ?_, ?_⟩
                · rw [(BeamcProofs.CertCheck.CutWalk.clear_defs_env_readable_frame hcd hnot).1, hps1]
                  rfl
                · rw [hb, hps1]
                · rw [hn, hps1]
          · replace h := BeamcProofs.SsaSym.Ext.iteB_t hov3 h; simp at h
    · replace h := BeamcProofs.SsaSym.Ext.iteB_t hov2 h; simp at h
  · replace h := BeamcProofs.SsaSym.Ext.iteB_t hc h; simp at h

/-- A `blkBody` step only grows the arena when its output has not overflowed and fits below `NONE`. -/
private theorem blkBody_step_prefix {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {a c : BeamcProofs.CertCheck.CutWalk.BState}
    (h : BeamcProofs.CertCheck.CutWalk.ContStep
      (BeamcProofs.CertCheck.CutWalk.blkBody f px b fr n) a c)
    (hno : c.1.overflow = false)
    (hbd : c.1.nodes.val.length < BeamcProofs.SsaSym.NONE) :
    a.1.nodes.val <+: c.1.nodes.val := by
  obtain ⟨_, -, _, _, ar1, ps1, w1, _, _, _, -, hrow, -, -, -, heq⟩ :=
    BeamcProofs.CertCheck.CutWalk.blk_cont h
  subst heq
  have hfr := BeamcProofs.RouteB.Checker.SrcFrame.gt_src_row _ hrow
  have hbd' : (BeamcProofs.SsaSym.Ext.absArena ar1).length < BeamcProofs.SsaSym.NONE := by
    simpa [BeamcProofs.SsaSym.Ext.absArena] using hbd
  exact BeamcProofs.SsaSym.Ext.ext_prefix (hfr.2 hno hbd')

/-- A `src_term` edge exit only grows the arena when its output has not overflowed and fits below `NONE`. -/
private theorem src_term_edge_prefix {ar1 ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps1 ps3 : certcheck_mach.path_check.P} {b : Std.Usize} {i2 : Std.U32}
    {w1 w2 : Std.U64} {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_term ar1 f px ps1 b i2 w1 =
      ok (.Edge t a, ar2, ps3, w2))
    (hno : ar2.overflow = false)
    (hbd : ar2.nodes.val.length < BeamcProofs.SsaSym.NONE) :
    ar1.nodes.val <+: ar2.nodes.val := by
  have hfr := BeamcProofs.RouteB.Checker.SrcFrame.gt_src_term _ h
  have hbd' : (BeamcProofs.SsaSym.Ext.absArena ar2).length < BeamcProofs.SsaSym.NONE := by
    simpa [BeamcProofs.SsaSym.Ext.absArena] using hbd
  exact BeamcProofs.SsaSym.Ext.ext_prefix (hfr.2 hno hbd')

/-- `ContStep` is deterministic because the loop body returns a single `ControlFlow`. -/
private theorem contStep_det {α β : Type} {f : α → Result (ControlFlow α β)} {a b1 b2 : α}
    (h1 : ContStep f a b1) (h2 : ContStep f a b2) : b1 = b2 :=
  ControlFlow.cont.inj (Result.ok_injective (h1.symm.trans h2))

/-- Any two states reachable from a common start by deterministic `ContStep` are comparable. -/
private theorem rtg_contStep_total {α β : Type} {f : α → Result (ControlFlow α β)} {x0 a b : α}
    (ha : Relation.ReflTransGen (ContStep f) x0 a)
    (hb : Relation.ReflTransGen (ContStep f) x0 b) :
    Relation.ReflTransGen (ContStep f) a b ∨ Relation.ReflTransGen (ContStep f) b a := by
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl hb
  | @head x y hxy rest ih =>
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨y', hxy', hb'⟩
    · exact .inr (Relation.ReflTransGen.head hxy rest)
    · have := contStep_det hxy hxy'; subst this; exact ih hb'

/-- `prim_bo_row` returning `Next` preserves `next_pair`. -/
private theorem prim_bo_row_next_pair_eq {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)} {r : Slice Std.U32}
    {t1 : Std.U32} {w w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs r t1 false w = ok (.Next, ar', ps', w')) :
    ps'.next_pair = ps.next_pair :=
  BeamcProofs.SsaSym.Ext.prim_bo_row_next_pair h

/-- Every `src_row` step with `takes = false` returning `Next` never decreases `next_pair`. -/
private theorem src_row_next_next_pair_le {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w')) :
    ps.next_pair.val ≤ ps'.next_pair.val := by
  by_cases hne : ps'.next_pair ≠ ps.next_pair
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hbr⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply h hne
    rcases hbr with ⟨-, _, _, -, -, hbn⟩ | ⟨_, _, _, _, _, _, -, -, -, -, hcb⟩
    · rcases hbn with ⟨-, _, ps1, _, _, _, ps2, _, -, hpb, hov3, -, hex, hb⟩ |
        ⟨-, _, ps1, _, _, _, _, -, hpb, -, -, -, hbo⟩
      · obtain ⟨hnp1, _⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
        obtain ⟨⟨_, hp2⟩, -⟩ := hex.shape hov3
        have hnp2 : ps2.next_pair = ps1.next_pair := by rw [hp2]
        have hnp3 : ps'.next_pair = ps2.next_pair := by rw [hb.binds.2]
        have hnp1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
        rw [hnp3, hnp2]; omega
      · have hnp1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
        have hnp2 := prim_bo_row_next_pair_eq hbo
        rw [hnp2]; omega
    · obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, hnp⟩ :=
        BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_meta hcb
      omega
  · rw [not_not] at hne; rw [hne]

/-- On a `ContStep (blkBody ...)` returning `left = none`, `next_pair` never decreases. -/
private theorem blkBody_np_le {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {a c : BeamcProofs.CertCheck.CutWalk.BState}
    (h : BeamcProofs.CertCheck.CutWalk.ContStep
      (BeamcProofs.CertCheck.CutWalk.blkBody f px b fr n) a c)
    (hl : c.2.2.2.2 = none) :
    a.2.1.next_pair.val ≤ c.2.1.next_pair.val := by
  obtain ⟨_, -, takes, r, ar1, ps1, w1, left1, st1', k1, -, hrow, hleft, -, -, rfl⟩ :=
    BeamcProofs.CertCheck.CutWalk.blk_cont h
  simp only at hl; subst hl
  have hr := BeamcProofs.CertCheck.CutWalk.row_left_none hleft
  subst hr
  cases takes
  · dsimp only; exact src_row_next_next_pair_le hrow
  · exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next

/-- A `ReflTransGen` of `blkBody` steps ending at `left = none` never decreases `next_pair`. -/
private theorem blkBody_rtg_np_le {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {b : Std.Usize} {fr : Std.U32} {n : Std.Usize}
    {a c : BeamcProofs.CertCheck.CutWalk.BState}
    (ch : Relation.ReflTransGen (BeamcProofs.CertCheck.CutWalk.ContStep
      (BeamcProofs.CertCheck.CutWalk.blkBody f px b fr n)) a c)
    (hl : c.2.2.2.2 = none) :
    a.2.1.next_pair.val ≤ c.2.1.next_pair.val := by
  induction ch using Relation.ReflTransGen.head_induction_on with
  | refl => exact Nat.le_refl _
  | @head x y hs rest ih =>
    have hly : y.2.2.2.2 = none := by
      rcases Relation.ReflTransGen.cases_head rest with rfl | ⟨z, hsz, -⟩
      · exact hl
      · exact (BeamcProofs.CertCheck.CutWalk.blk_cont hsz).2.1
    exact Nat.le_trans (blkBody_np_le hs hly) ih

/-- Every `src_row` step with `takes = true` returning `Left` never decreases `next_pair`. -/
private theorem src_row_taken_next_pair_le {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' : Std.U64}
    {t : Std.U32} {a : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.src_row ar f px ps b k true w = ok (.Left t a, ar', ps', w')) :
    ps.next_pair.val ≤ ps'.next_pair.val := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, _, _, -, -, htkn, -⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_taken h
  rcases htkn with ⟨-, _, _, _, ps1, -, hnd, -, -, -, _, -, hps'⟩ | ht2 | ⟨-, -, _, _, _, ps1, _, -, hpb, -, -, hbo⟩
  · obtain ⟨_, hps1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    rw [hps', hps1]
  · have := BeamcProofs.SsaSym.Ext.takenExc_next ht2; omega
  · have hnp1 := BeamcProofs.SsaSym.Ext.pair_barrier_next hpb
    have hnp2 := BeamcProofs.SsaSym.Ext.prim_bo_row_next_pair hbo
    rw [hnp2]; omega

/-- Every `walkBody` continuation step with `more = true` never decreases `next_pair`. -/
private theorem walkBody_np_le {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {a c : BeamcProofs.CertCheck.CutWalk.WSt}
    (h : BeamcProofs.CertCheck.CutWalk.ContStep (BeamcProofs.CertCheck.CutWalk.walkBody f px pc) a c)
    (hmore : c.2.2.2.2.2 = true)
    (nb : ∀ e, c.2.2.2.1 ≠ .Bad e) :
    a.2.1.next_pair.val ≤ c.2.1.next_pair.val := by
  obtain ⟨_, -, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont h
  simp only at hmore; subst hmore
  have hnb_o : ∀ e, o ≠ .Bad e := fun e he => nb e (by simpa [he])
  obtain ⟨b, ps2, body, tail⟩ := BeamcProofs.CertCheck.CutWalk.src_block_spec hblk hnb_o
  rcases tail with ⟨t, aa, ho_eq, ⟨-, -, -, hbind⟩ | ⟨hfalse, -⟩⟩ | ⟨-, hfalse, -⟩
  swap
  · cases hfalse
  swap
  · cases hfalse
  obtain ⟨hbi_lt, arm, sb, fr, nfail, arM1, psM1, wM1, left, k1, hbv, -, hsb, hfr_eq, -, chain, -, hmid⟩ := body
  have hchain_le : a.2.1.next_pair.val ≤ psM1.next_pair.val := by
    rcases Relation.ReflTransGen.cases_tail chain with e | ⟨mid, hinit, hlast⟩
    · simp only [Prod.mk.injEq] at e
      rw [e.2.1]
    · have hlm : mid.2.2.2.2 = none :=
        (BeamcProofs.CertCheck.CutWalk.blk_cont hlast).2.1
      have h1 := blkBody_rtg_np_le hinit hlm
      have h2 : mid.2.1.next_pair.val ≤ psM1.next_pair.val := by
        obtain ⟨_, -, takes, r, arR, psR, wR, leftR, stR, kR, -, hrow, hleft, -, -, heq⟩ :=
          BeamcProofs.CertCheck.CutWalk.blk_cont hlast
        simp only [Prod.mk.injEq] at heq
        obtain ⟨-, rfl, -, -, rfl⟩ := heq
        cases hl_eq : left
        · rw [hl_eq] at hleft
          have hr := BeamcProofs.CertCheck.CutWalk.row_left_none hleft
          subst hr
          cases takes
          · dsimp only; exact src_row_next_next_pair_le hrow
          · exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
        · rename_i o'
          rcases hmid with ⟨hl, -, -, -⟩ | ⟨hln, -, -⟩
          · rw [hl_eq] at hl; simp only [Option.some.injEq] at hl; subst hl
            rw [hl_eq] at hleft
            cases takes
            · cases r with
              | Next => simp [certcheck_mach.path_check.row_left] at hleft
              | Bad e => rw [certcheck_mach.path_check.row_left, ho_eq] at hleft; exact absurd (Option.some.inj (Result.ok_injective hleft)) (by simp)
              | Left t' a' => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrow).elim
            · cases r with
              | Next => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
              | Bad e => rw [certcheck_mach.path_check.row_left, ho_eq] at hleft; exact absurd (Option.some.inj (Result.ok_injective hleft)) (by simp)
              | Left t' a' => dsimp only; exact src_row_taken_next_pair_le hrow
          · rw [hl_eq] at hln; cases hln
      exact Nat.le_trans h1 h2
  have hmid_le : psM1.next_pair.val ≤ ps2.next_pair.val := by
    rcases hmid with ⟨_, -, hps_eq, -⟩ | ⟨_, -, ps3, st3, ⟨i2, -, hterm⟩, -, hps_eq⟩
    · exact Nat.le_of_eq (by rw [hps_eq])
    · have hterm_edge : certcheck_mach.path_check.src_term arM1 f px psM1 b i2 wM1 = ok (.Edge t aa, ar1, ps3, w1) := by
        rwa [ho_eq] at hterm
      have hkept := (BeamcProofs.SsaSym.Ext.src_term_edge hterm_edge hsb).1
      have hnp3 : ps3.next_pair = psM1.next_pair := congrArg (·.1) hkept
      rw [hps_eq, hnp3]
  have hnp2 : ps1.next_pair = ps2.next_pair := BeamcProofs.CertCheck.CutWalk.bind_params_pair hbind
  dsimp only
  rw [hnp2]; omega

/-- If `z` is in block `x` and `PairsAt` holds at `z`, then any `walkBody` continuation step out
of `x` with `more = true` exits with `next_pair ≥ z.next_pair + 1`. -/
private theorem walkBody_exit_after_pair {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {x x1 : BeamcProofs.CertCheck.CutWalk.WSt} {b : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {bu : Std.Usize} {fr : Std.U32} {z : BeamcProofs.CertCheck.CutWalk.BState}
    (hs : BeamcProofs.CertCheck.CutWalk.ContStep (BeamcProofs.CertCheck.CutWalk.walkBody f px pc) x x1)
    (hmore : x1.2.2.2.2.2 = true)
    (nb : ∀ e, x1.2.2.2.1 ≠ .Bad e)
    (hrow : BeamcProofs.CertCheck.CutWalk.RowAt f px pc x b sb bu fr z)
    (hpair : BeamcProofs.CertCheck.CutWalk.PairsAt f px sb bu fr z) :
    z.2.1.next_pair.val + 1 ≤ x1.2.1.next_pair.val := by
  obtain ⟨_, -, o, more, ar1, ps1, w1, bi1, hblk, hbi1, rfl⟩ := walk_cont hs
  simp only at hmore; subst hmore
  have hnb_o : ∀ e, o ≠ .Bad e := fun e he => nb e (by simpa [he])
  obtain ⟨b2, ps2, body, tail⟩ := BeamcProofs.CertCheck.CutWalk.src_block_spec hblk hnb_o
  rcases tail with ⟨t, aa, ho_eq, ⟨-, -, -, hbind⟩ | ⟨hfalse, -⟩⟩ | ⟨-, hfalse, -⟩
  swap
  · cases hfalse
  swap
  · cases hfalse
  obtain ⟨hbi_lt, arm2, sb2, fr2, nfail2, arM1, psM1, wM1, left, k1, hbv, harm2, hsb2, hfr2, -, chain, hstop_l, hmid⟩ := body
  have hb_eq : b2.val = b := by
    have := hrow.blk; simp only [Option.map_eq_some_iff] at this
    obtain ⟨bv, hbv', rfl⟩ := this
    rw [List.getElem?_eq_getElem hbi_lt] at hbv'
    have hbv_eq : bv = pc.f_blocks.val[x.2.2.2.2.1.val]'hbi_lt := (Option.some.inj hbv').symm
    rw [hbv_eq, hbv]
  have hbu_eq : b2 = bu := UScalar.eq_of_val_eq (hb_eq.trans hrow.hbu.symm)
  subst hbu_eq
  have hsb_eq : sb2 = sb := by
    have h1 := hsb2; rw [hb_eq] at h1
    exact Option.some.inj (h1.symm.trans hrow.hsb)
  subst hsb_eq
  obtain ⟨armR, harmR, hfrR⟩ := hrow.harm
  have harm_eq : arm2 = armR := Option.some.inj (harm2.symm.trans harmR)
  subst harm_eq
  have hfr_eq : fr2 = fr := Result.ok_injective (hfr2.symm.trans hfrR)
  subst hfr_eq
  have hmid_le : psM1.next_pair.val ≤ ps2.next_pair.val := by
    rcases hmid with ⟨_, -, hps_eq, -⟩ | ⟨_, -, ps3, st3, ⟨i2, -, hterm⟩, -, hps_eq⟩
    · exact Nat.le_of_eq (by rw [hps_eq])
    · have hterm_edge : certcheck_mach.path_check.src_term arM1 f px psM1 b2 i2 wM1 = ok (.Edge t aa, ar1, ps3, w1) := by
        rwa [ho_eq] at hterm
      have hkept := (BeamcProofs.SsaSym.Ext.src_term_edge hterm_edge hsb2).1
      have hnp3 : ps3.next_pair = psM1.next_pair := congrArg (·.1) hkept
      rw [hps_eq, hnp3]
  have hnp2 : ps1.next_pair = ps2.next_pair := BeamcProofs.CertCheck.CutWalk.bind_params_pair hbind
  have hstep_and_tail : z.2.1.next_pair.val + 1 ≤ psM1.next_pair.val := by
    rcases hmid with ⟨hl, -⟩ | ⟨hl, -, ps3, st3, ⟨i2, -, hterm⟩, -, -⟩
    · have hleft_some : left.isSome = true := by rw [hl]; rfl
      have hrest : Relation.ReflTransGen (BeamcProofs.CertCheck.CutWalk.ContStep
          (BeamcProofs.CertCheck.CutWalk.blkBody f px b2 fr2 (alloc.vec.Vec.len sb2.instrs))) z
          (arM1, psM1, wM1, k1, left) := by
        rcases rtg_contStep_total hrow.rows chain with h | h
        · exact h
        · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z1, hs1, -⟩
          · exfalso; have hz0 := hrow.left; dsimp only at hz0; rw [hz0] at hleft_some; cases hleft_some
          · exfalso
            obtain ⟨_, hl_none, -⟩ := BeamcProofs.CertCheck.CutWalk.blk_cont hs1
            rw [hl_none] at hleft_some; cases hleft_some
      rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨z1, hs1, hrest1⟩
      · exfalso; have hz0 := hrow.left; dsimp only at hz0; rw [hz0] at hleft_some; cases hleft_some
      have hstep_np : z.2.1.next_pair.val + 1 ≤ z1.2.1.next_pair.val := by
        rcases hpair with ⟨z', hs', -, hnp'⟩ | ⟨hklen, -⟩ | ⟨z', -, -, hs'', -, hnp'⟩
        · have := contStep_det hs' hs1; subst this; omega
        · exfalso
          obtain ⟨hklt, -⟩ := BeamcProofs.CertCheck.CutWalk.blk_cont hs1
          have : z.2.2.2.1.val < sb2.instrs.val.length := hklt
          omega
        · have := contStep_det hs'' hs1; cases this; omega
      have htail_le : z1.2.1.next_pair.val ≤ psM1.next_pair.val := by
        rcases Relation.ReflTransGen.cases_tail hrest1 with e | ⟨mid, hinit, hlast⟩
        · cases e; rfl
        · have hlm : mid.2.2.2.2 = none :=
            (BeamcProofs.CertCheck.CutWalk.blk_cont hlast).2.1
          have h1 := blkBody_rtg_np_le hinit hlm
          have h2 : mid.2.1.next_pair.val ≤ psM1.next_pair.val := by
            obtain ⟨_, -, takes, r, arR, psR, wR, leftR, stR, kR, -, hrowR, hleftR, -, -, heq⟩ :=
              BeamcProofs.CertCheck.CutWalk.blk_cont hlast
            simp only [Prod.mk.injEq] at heq
            obtain ⟨-, rfl, -, -, rfl⟩ := heq
            rw [hl] at hleftR
            cases takes
            · cases r with
              | Next => simp [certcheck_mach.path_check.row_left] at hleftR
              | Bad e => rw [certcheck_mach.path_check.row_left, ho_eq] at hleftR; exact absurd (Option.some.inj (Result.ok_injective hleftR)) (by simp)
              | Left t' a' => exact (BeamcProofs.SsaSym.Ext.src_row_not_left hrowR).elim
            · cases r with
              | Next => exact absurd hrowR BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
              | Bad e => rw [certcheck_mach.path_check.row_left, ho_eq] at hleftR; exact absurd (Option.some.inj (Result.ok_injective hleftR)) (by simp)
              | Left t' a' => dsimp only; exact src_row_taken_next_pair_le hrowR
          exact Nat.le_trans h1 h2
      omega
    · have hk1_ge : sb2.instrs.val.length ≤ k1.val := by
        have := hstop_l.resolve_right (by rw [hl]; simp)
        exact this
      have hrest : Relation.ReflTransGen (BeamcProofs.CertCheck.CutWalk.ContStep
          (BeamcProofs.CertCheck.CutWalk.blkBody f px b2 fr2 (alloc.vec.Vec.len sb2.instrs))) z
          (arM1, psM1, wM1, k1, left) := by
        rcases rtg_contStep_total hrow.rows chain with h | h
        · exact h
        · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z1, hs1, -⟩
          · exact Relation.ReflTransGen.refl
          · exfalso
            obtain ⟨hklt, -⟩ := BeamcProofs.CertCheck.CutWalk.blk_cont hs1
            have : k1.val < sb2.instrs.val.length := hklt
            omega
      rcases Relation.ReflTransGen.cases_head hrest with heq_z | ⟨z1, hs1, hrest1⟩
      · rcases hpair with ⟨z', hs', -, -⟩ | ⟨-, arm', ts', ar'', ps'', w'', hlt_t, hterm', -⟩ | ⟨z', -, -, hs'', -, -⟩
        · exfalso
          rw [heq_z] at hs'
          obtain ⟨hklt, -⟩ := BeamcProofs.CertCheck.CutWalk.blk_cont hs'
          have : k1.val < sb2.instrs.val.length := hklt
          omega
        · exfalso
          rcases (BeamcProofs.SsaSym.Ext.src_term_edge (ho_eq ▸ hterm) hsb2).2 with
            (⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩) | ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩
          all_goals rcases hlt_t with ⟨_, _, _, ht⟩ | ⟨_, _, _, ht⟩ | ⟨_, _, ht⟩ <;> rw [h] at ht <;> cases ht
        · exfalso
          rw [heq_z] at hs''
          obtain ⟨hklt, -⟩ := BeamcProofs.CertCheck.CutWalk.blk_cont hs''
          have : k1.val < sb2.instrs.val.length := hklt
          omega
      · have hstep_np : z.2.1.next_pair.val + 1 ≤ z1.2.1.next_pair.val := by
          rcases hpair with ⟨z', hs', -, hnp'⟩ | ⟨hklen, -⟩ | ⟨z', t', a', hs'', hzl, -⟩
          · have := contStep_det hs' hs1; subst this; omega
          · exfalso
            obtain ⟨hklt, -⟩ := BeamcProofs.CertCheck.CutWalk.blk_cont hs1
            have : z.2.2.2.1.val < sb2.instrs.val.length := hklt
            omega
          · have hd := contStep_det hs'' hs1
            have hz1l : z1.2.2.2.2 = some (.Edge t' a') := hd ▸ hzl
            rcases Relation.ReflTransGen.cases_head hrest1 with heq1 | ⟨z2, hs2, -⟩
            · exfalso; rw [heq1] at hz1l; simp [hl] at hz1l
            · exfalso
              have hl2 := (BeamcProofs.CertCheck.CutWalk.blk_cont hs2).2.1
              rw [hl2] at hz1l; cases hz1l
        have htail_le := blkBody_rtg_np_le hrest1 hl
        dsimp only at htail_le ⊢
        omega
  dsimp only
  rw [hnp2]; omega

/-- Two `RowAt` positions in the same walk with the same `next_pair` where both have `PairsAt`
must be at the exact same block and instruction index. -/
private theorem rowAt_pairsAt_eq {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : BeamcCore.Opt.certfmt.PathExt} {pc : BeamcCore.Opt.opt_verify.cut.PathCert}
    {x0 x1 x2 : BeamcProofs.CertCheck.CutWalk.WSt}
    {b1 b2 : Nat} {sb1 sb2 : BeamcCore.Opt.ssa.SsaBlock}
    {bu1 bu2 : Std.Usize} {fr1 fr2 : Std.U32}
    {z1 z2 : BeamcProofs.CertCheck.CutWalk.BState}
    (ch1 : Relation.ReflTransGen (BeamcProofs.CertCheck.CutWalk.ContStep
      (BeamcProofs.CertCheck.CutWalk.walkBody f px pc)) x0 x1)
    (ch2 : Relation.ReflTransGen (BeamcProofs.CertCheck.CutWalk.ContStep
      (BeamcProofs.CertCheck.CutWalk.walkBody f px pc)) x0 x2)
    (nb1 : ∀ y, BeamcProofs.CertCheck.CutWalk.ContStep
      (BeamcProofs.CertCheck.CutWalk.walkBody f px pc) y x1 → ∀ e, x1.2.2.2.1 ≠ .Bad e)
    (nb2 : ∀ y, BeamcProofs.CertCheck.CutWalk.ContStep
      (BeamcProofs.CertCheck.CutWalk.walkBody f px pc) y x2 → ∀ e, x2.2.2.2.1 ≠ .Bad e)
    (hrow1 : BeamcProofs.CertCheck.CutWalk.RowAt f px pc x1 b1 sb1 bu1 fr1 z1)
    (hrow2 : BeamcProofs.CertCheck.CutWalk.RowAt f px pc x2 b2 sb2 bu2 fr2 z2)
    (hpair1 : BeamcProofs.CertCheck.CutWalk.PairsAt f px sb1 bu1 fr1 z1)
    (hpair2 : BeamcProofs.CertCheck.CutWalk.PairsAt f px sb2 bu2 fr2 z2)
    (hnp_eq : z1.2.1.next_pair.val = z2.2.1.next_pair.val) :
    x1 = x2 ∧ b1 = b2 ∧ sb1 = sb2 ∧ z1.2.2.2.1.val = z2.2.2.2.1.val := by
  have walk_np_le : ∀ {a c},
      Relation.ReflTransGen (BeamcProofs.CertCheck.CutWalk.ContStep
        (BeamcProofs.CertCheck.CutWalk.walkBody f px pc)) a c →
      c.2.2.2.2.2 = true →
      (∀ y, BeamcProofs.CertCheck.CutWalk.ContStep
        (BeamcProofs.CertCheck.CutWalk.walkBody f px pc) y c → ∀ e, c.2.2.2.1 ≠ .Bad e) →
      a.2.1.next_pair.val ≤ c.2.1.next_pair.val := by
    intro a c ch hc_more nbc
    induction ch using Relation.ReflTransGen.head_induction_on with
    | refl => exact Nat.le_refl _
    | @head a m hs rest ih =>
      have hm_more : m.2.2.2.2.2 = true := by
        rcases Relation.ReflTransGen.cases_head rest with rfl | ⟨u, hsu, -⟩
        · exact hc_more
        · exact (walk_cont hsu).1
      have nbm : ∀ e, m.2.2.2.1 ≠ .Bad e := by
        rcases Relation.ReflTransGen.cases_head rest with rfl | ⟨u, hsu, rest'⟩
        · exact nbc a hs
        · rcases Relation.ReflTransGen.cases_tail rest' with rfl | ⟨v, _, hsv⟩
          · exact fun e he => by
              obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hs
              have hg := (walk_cont hsu).1; subst hg
              obtain ⟨t, aa, ho⟩ := BeamcProofs.CertCheck.CutWalk.src_block_more hblk
              rw [ho] at he; cases he
          · exact BeamcProofs.CertCheck.CutWalk.step_nb hs rest (nbc v hsv)
      exact Nat.le_trans (walkBody_np_le hs hm_more nbm) ih
  have same_blk : ∀ (hx : x1 = x2), b1 = b2 ∧ sb1 = sb2 ∧ z1.2.2.2.1.val = z2.2.2.2.1.val := by
    intro hx; subst hx
    have hb_eq : b1 = b2 := Option.some.inj (hrow1.blk.symm.trans hrow2.blk)
    subst hb_eq
    have hbu_eq : bu1 = bu2 := UScalar.eq_of_val_eq (hrow1.hbu.trans hrow2.hbu.symm)
    subst hbu_eq
    have hsb_eq : sb1 = sb2 := Option.some.inj (hrow1.hsb.symm.trans hrow2.hsb)
    subst hsb_eq
    obtain ⟨a1, ha1, hf1⟩ := hrow1.harm
    obtain ⟨a2, ha2, hf2⟩ := hrow2.harm
    have ha_eq : a1 = a2 := Option.some.inj (ha1.symm.trans ha2)
    subst ha_eq
    have hfr_eq : fr1 = fr2 := Result.ok_injective (hf1.symm.trans hf2)
    subst hfr_eq
    have hz_eq : z1 = z2 := by
      rcases rtg_contStep_total hrow1.rows hrow2.rows with h | h
      · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z', hs', hrest⟩
        · rfl
        · exfalso
          have h1 : z1.2.1.next_pair.val + 1 ≤ z'.2.1.next_pair.val := by
            rcases hpair1 with ⟨z'', hs'', -, hnp''⟩ | ⟨hklen, -⟩ | ⟨z'', -, -, hs'', -, hnp''⟩
            · have := contStep_det hs'' hs'; subst this; omega
            · exfalso; obtain ⟨hklt, -⟩ := BeamcProofs.CertCheck.CutWalk.blk_cont hs'
              have : z1.2.2.2.1.val < sb1.instrs.val.length := hklt; omega
            · have := contStep_det hs'' hs'; subst this; omega
          have h2 := blkBody_rtg_np_le hrest hrow2.left
          omega
      · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z', hs', hrest⟩
        · rfl
        · exfalso
          have h1 : z2.2.1.next_pair.val + 1 ≤ z'.2.1.next_pair.val := by
            rcases hpair2 with ⟨z'', hs'', -, hnp''⟩ | ⟨hklen, -⟩ | ⟨z'', -, -, hs'', -, hnp''⟩
            · have := contStep_det hs'' hs'; subst this; omega
            · exfalso; obtain ⟨hklt, -⟩ := BeamcProofs.CertCheck.CutWalk.blk_cont hs'
              have : z2.2.2.2.1.val < sb1.instrs.val.length := hklt; omega
            · have := contStep_det hs'' hs'; subst this; omega
          have h2 := blkBody_rtg_np_le hrest hrow1.left
          omega
    exact ⟨rfl, rfl, congrArg (fun z => z.2.2.2.1.val) hz_eq⟩
  rcases rtg_contStep_total ch1 ch2 with h | h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨xm, hsm, hrest⟩
    · exact ⟨rfl, same_blk rfl⟩
    · exfalso
      have hm_more : xm.2.2.2.2.2 = true := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨u, hsu, -⟩
        · exact hrow2.going
        · exact (walk_cont hsu).1
      have nbm : ∀ e, xm.2.2.2.1 ≠ .Bad e := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨u, hsu, rest'⟩
        · exact nb2 x1 hsm
        · rcases Relation.ReflTransGen.cases_tail rest' with rfl | ⟨v, _, hsv⟩
          · exact fun e he => by
              obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hsm
              have hg := (walk_cont hsu).1; subst hg
              obtain ⟨t, aa, ho⟩ := BeamcProofs.CertCheck.CutWalk.src_block_more hblk
              rw [ho] at he; cases he
          · exact BeamcProofs.CertCheck.CutWalk.step_nb hsm hrest (nb2 v hsv)
      have h1 := walkBody_exit_after_pair hsm hm_more nbm hrow1 hpair1
      have h2 := walk_np_le hrest hrow2.going nb2
      have h3 := blkBody_rtg_np_le hrow2.rows hrow2.left
      dsimp only at h3
      omega
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨xm, hsm, hrest⟩
    · exact ⟨rfl, same_blk rfl⟩
    · exfalso
      have hm_more : xm.2.2.2.2.2 = true := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨u, hsu, -⟩
        · exact hrow1.going
        · exact (walk_cont hsu).1
      have nbm : ∀ e, xm.2.2.2.1 ≠ .Bad e := by
        rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨u, hsu, rest'⟩
        · exact nb1 x2 hsm
        · rcases Relation.ReflTransGen.cases_tail rest' with rfl | ⟨v, _, hsv⟩
          · exact fun e he => by
              obtain ⟨-, -, o, more, ar1, ps1, w1, bi1, hblk, -, rfl⟩ := walk_cont hsm
              have hg := (walk_cont hsu).1; subst hg
              obtain ⟨t, aa, ho⟩ := BeamcProofs.CertCheck.CutWalk.src_block_more hblk
              rw [ho] at he; cases he
          · exact BeamcProofs.CertCheck.CutWalk.step_nb hsm hrest (nb1 v hsv)
      have h1 := walkBody_exit_after_pair hsm hm_more nbm hrow2 hpair2
      have h2 := walk_np_le hrest hrow1.going nb1
      have h3 := blkBody_rtg_np_le hrow1.rows hrow1.left
      dsimp only at h3
      omega

private theorem src_projs_at_empty_of_last_instr {X : CutCtx World} {pi : Std.Usize}
    {out : alloc.vec.Vec certcheck_mach.path_check.SrcProj}
    {step ss0 : Std.U32} {b0 k0 : Std.Usize} {sb : BeamcCore.Opt.ssa.SsaBlock}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsp_src : certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok out)
    (hstep : step ≠ ssa_sym.sym.NONE)
    (huniq : ∀ pr ∈ X.cert.paths.val[pi.val].pairs.val, pr.1 = step → pr.2 = ss0)
    (hsr0 : certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss0 = ok (some (b0, k0, false)))
    (hsb0 : X.f.blocks.val[b0.val]? = some sb)
    (hlast : ¬ k0.val + 1 < sb.instrs.val.length) :
    ∀ q ∈ out.val, q.at ≠ step := by
  intro q hq hqa
  obtain ⟨-, n, m, rows, hm, hopen, -, hr_b, hlen, -, -⟩ :=
    BeamcProofs.CertCheck.SrcProjSound.src_projs_step_seq hsp_src hstep huniq
  have hmem_f : q ∈ out.val.filter (fun p => p.at == step) :=
    List.mem_filter.mpr ⟨hq, by simp [hqa]⟩
  have hpos : 0 < rows.length := by
    rw [← hlen]; exact List.length_pos_of_mem hmem_f
  obtain ⟨hl, hr⟩ := hr_b (rows[0]'hpos) (List.getElem_mem hpos)
  have hlt_m : ss0.val + 1 < m := by omega
  have hlt_n : n.val < 2 ^ 32 := n.hBounds
  obtain ⟨b1, k1, sb1, ins1, hsr1, hsb1, hins1, -⟩ :=
    hopen (ss0.val + 1) (by omega) hlt_m (by omega)
  have ⟨eb, ek⟩ := src_row_at_succ_in_block hsr0 hsr1 rfl
    (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt_m) (Nat.lt_of_le_of_lt hm hlt_n))
  subst eb
  rw [hsb0] at hsb1; cases hsb1
  have hklt := (List.getElem?_eq_some_iff.mp hins1).1
  omega

/-- **One path's `EventPrem` when the paired call has returned** (`back`): `srcPart_barrier_back` gives the source's
half, whatever the valuation. `pwE`: the run's prophecy is the one read off the target's run. -/
theorem eventPrem_call (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} (S : CallStat X)
    {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs σ1 σ' : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) {y : WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (nf : ¬ BeamcProofs.CertCheck.CutWalk.IsFunArity op imm) (fa2 : Facts ar2)
    (P : CallPrem X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur
      step
      ar2 st2 cur2)
    {RR : BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → Nat → Reads} {H : Nat → HeapView}
    (pwE : pw pi = pwOf X RR H ci pi) (hH : H (i + 1) = BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
    (hR : RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m)
    {trs : BeamcProofs.Spec.Trace} (run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs trs σ1)
    (stop : AtBarrier X.f X.base σ1)
    (back : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      CallEnd X (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
        (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ') :
    EventPrem X entryCsr entryCsr' pin c cm ma pw W σs σ' σt σt' pi ci ar0 w0 X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ar st cur (.Barrier step op imm args)
      ar2 st2 cur2 where
  nobad := fun _ h => by cases h
  nofail := fun _ _ _ h => by cases h
  br := fun _ _ _ h => by cases h
  op := fun _ => P.op
  mv := fun _ => P.mv
  gc := fun _ h => by cases h
  bar := by
    intro step' o' imm' args' e
    simp only [certcheck_mach.Ev.Barrier.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    refine ⟨P.sia, P.nnv, P.nnv2, P.tgt, ?_⟩
    intro Zn vn npin fz mv coh _ _ al pp src
    have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
    have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
    have coh' := stop_coh (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) hi fa P.nnv coh
    have pf : PendFree psT psT.lits (y.1, y.2.1) := by
      obtain ⟨_, _, _, -, -, -, -, ⟨h, -⟩, -⟩ := hb
      exact h
    rw [← hH] at back
    rw [← hR] at back
    rw [pwE] at src pp
    have pre : y.1.nodes.val <+: ar.nodes.val :=
      rtg_grow R0 gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
        (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
    have key := srcPart_barrier_back R0 gcG hA ht hpc hsg (S.fwd _ hsg) ct hi hte na nm nf fa2
      (valUniq_next hA ct hlt ht hpc hsg hi hte) coh'.1 (pendFree_stop R0 hi coh.1 pf) P.op.pf src coh fa S.lk S.lf
      al P.nnv (BeamcProofs.CertCheck.BootShape.termLane) S.stat
      (fz := fz) run stop back (mv := mv) S.raised S.small
    rw [hH, hR] at key
    rw [pwE]
    refine ⟨?_, key.imp (fun ⟨hP, _hS⟩ => ⟨hP, ?_⟩) (fun h => h.1)⟩
    swap
    · -- `NonLeftTvr` from `SrcBarrierSync` (wired after `LiftAsp` verifies cleanly)
      intro hnl hpc_nlt hnd_fb w v x hwm hwv hvn hnr hq
      obtain ⟨_, _, arS0, psS0, wS0, -, -, -, -, hs0, -⟩ := src_walk_of_accepted hA
      obtain ⟨bS, kS, arS, psS, Es, syS, hpreS, hbarsS, hnbS, hdenS, posS, henvS⟩ :=
        _hS hnl arS0 psS0 wS0 hs0
      have hwS : arS.nodes.val[w.val]? = some (.Val v) :=
        BeamcProofs.CertCheck.AddSound.prefix_getElem? hpreS hwv
      have hd := hdenS w v x hwS hvn
      have hbars_pre : ps'.bars.val <+: psS0.bars.val :=
        bars_prefix_of_tgt_event R0 ht hpc hsg hi hte hs0
      have htie : BeamcProofs.CertCheck.CutWalk.TermsInEnv X pi ps'.src_projs.val ar2 st2 psS := by
        intro _ _ w' v' hw' hv' hq'
        sorry
      exact BeamcProofs.CertCheck.CutWalk.termValRegs_of_envDenote hpreS htie henvS hdenS
        hpc_nlt hnd_fb w v x hwm hwv hvn hnr hq
    have ht_copy := ht
    obtain ⟨_, _, arS0, psS0, wS0, -, -, -, -, hs0, -⟩ := src_walk_of_accepted hA
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    obtain ⟨-, -, ⟨-, pre2⟩, hnb0, ⟨resB, hbarB⟩, -⟩ := barrier_epochs R0 gcG ht hy hs0 hpc hsg hi hte
    rcases src arS0 psS0 wS0 hs0 with ⟨b, k, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
      ⟨link, vin⟩, hnd, pend, eps, reach, safe⟩ |
      ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
    swap
    · exfalso
      have hltB := (List.getElem?_eq_some_iff.mp hbarB).1
      have hbars' : psS.bars = psS0.bars := congrArg (·.1) g10
      rw [hbars'] at g6
      omega
    obtain ⟨hpx, wS, x', b', sb, bu, fr, z, h1, h2, h3, hn, h5, ⟨resB', hbarB'⟩⟩ :=
      BeamcProofs.CertCheck.CutWalk.src_bar_at_step R0 gcG hA ht hpc hsg hi hte hs0 sy hnp
    have hne_fb : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
      intro he; have := h2.blk; rw [he] at this; simp at this
    have hpr : ∃ ar3' rd' out' ar4', certcheck_mach.path_check.paired_results ar3' X.f
        X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] rd' = ok (some out', ar4') := by
      obtain ⟨_, _, _, _, ar3', _, _, _, rd', _, _, _, _, _, _, _, _, _, -, -, hpr, -⟩ := id ht_copy
      exact ⟨_, _, _, _, hpr⟩
    have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hasp0, hw0⟩ := id ht_copy
      obtain ⟨_, _, arET, stET, curET, stpET, eET, psET, runT, hlogT, -, -, -⟩ :=
        BeamcProofs.CertCheck.CutWalk.tgt_rest R0 ht_copy hy hs0
      obtain ⟨nET, wET⟩ := BeamcProofs.CertCheck.CutWalk.walkRun_append_mstep runT hw0
      obtain ⟨_, _, crun⟩ := ct
      have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
          { step := 0#u32, choice := 0#u32 } tr := by
        unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
      obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
      rw [show psS0.bars = psET.bars from congrArg (·.1) hlogT]
      exact BeamcProofs.CertCheck.CutWalk.bars_pairwise_lt (S.fwd _ hsg) wET rfl cr0 (by simp [CutWalk.startP, hps0])
    have h5_keep := h5
    rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, ar', ps1, w', hterm, hst, hnp1⟩ | hrais
    · obtain ⟨arz, ps, w, k', left⟩ := z
      have hleft0 := h2.left; simp only at hleft0; subst hleft0
      obtain ⟨hklt, -, takes, r, ar1, ps1, w1, left1, st1', k1, -, hrow, hleft, -, -, rfl⟩ := blk_cont hstep
      simp only at hl; subst hl
      have hr := row_left_none hleft; subst hr
      obtain ⟨ar3', rd', out', ar4', hpr'⟩ := hpr
      have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' k'.val arz ps :=
        srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
      obtain ⟨-, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs0 syZ hnb0 (fun _ he => absurd he hne_fb)
      obtain ⟨_, resB2, hbarS, -, -⟩ := tgt_bar_pend R0 gcG ht hs0 hpc hsg (S.fwd _ hsg) ct hi hte fa2.2.2.1
        (by obtain ⟨_, _, ⟨_, pre2⟩, -, -, -⟩ := barrier_epochs R0 gcG ht hy hs0 hpc hsg hi hte; exact pre2)
      have hbq_eq : ∀ bar_pb, ps.bars.val[ps.next_bar.val]? = some bar_pb →
          bar_pb.step = step := fun bar_pb hb_pb => by
        rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarS] at hb_pb
        exact congrArg (·.step) (Option.some.inj hb_pb.symm)
      have hmem : (step, ps.step) ∈ X.cert.paths.val[pi.val].pairs.val := by
        cases takes with
        | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
        | false =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, -, hbr⟩ :=
            BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply hrow (by
              have hq' := hq; dsimp only at hq'; exact fun e => by rw [e] at hq'; omega)
          rcases hbr with ⟨-, s3, arb, -, -, hbn⟩ | ⟨dst, m, fn, bargs, exc, b2, hins', hb2, hb2op, hexc, hcb⟩
          · rcases hbn with ⟨-, _, _, _, _, _, _, _, _, hpb, -⟩ | ⟨-, _, _, _, _, _, _, _, hpb, -⟩
            · obtain ⟨bar_pb, hb_pb, hq_pb, -⟩ := pair_barrier_pairs hpb
              rw [← hbq_eq bar_pb hb_pb]; exact List.mem_of_getElem? hq_pb
            · obtain ⟨bar_pb, hb_pb, hq_pb, -⟩ := pair_barrier_pairs hpb
              rw [← hbq_eq bar_pb hb_pb]; exact List.mem_of_getElem? hq_pb
          · obtain ⟨ts, ss, b', res', -, -, hq_pb, hb_pb, hts, hss, -⟩ :=
              BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_full hcb
            rw [← hss, ← hbq_eq b' hb_pb, ← hts]; exact List.mem_of_getElem? hq_pb
      obtain ⟨o_sr, ho_sr⟩ := BeamcProofs.CertCheck.CutWalk.paired_results_src_row_ok hpr' hmem
      obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs0 hpc hpx hne_fb
      have rest := rtg_to_last h1 chE last
      obtain ⟨s0, p0, q0⟩ := srcStart_zero hs0
      have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
        rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
      obtain ⟨cnt, -⟩ := walk_count h1 nb c0 ⟨by dsimp only; omega, fun jj hjj => by dsimp only at hjj; rw [p0] at hjj; simp at hjj⟩ rest h2.going
      obtain ⟨arm, harm, hfr⟩ := h2.harm
      obtain ⟨r1, r2, -, -⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
      have runs : fr ≠ ssa_sym.sym.NONE → k'.val ≤ fr.val := fun hneF =>
        Nat.le_of_not_lt fun hlt => r2 h2.left fr.val (Nat.zero_le _) hlt ⟨hneF, rfl⟩
      obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
      obtain ⟨b0, k0, l0, e_sr, eb0, ek0, hl0⟩ :=
        BeamcProofs.CertCheck.CutWalk.src_row_at_row_left cnt hiw (by rw [hbw]; exact h2.hsb) harm hfr
          (by simpa using r1) hklt runs ho_sr
      exact liftAsp_of_barrier_row R0 S hA ct ht hpc hpx hsg hi fa2 hne_fb hmem (by rw [ho_sr, e_sr])
        (fun hl0f hnoEdge => by
          rcases key with ⟨keyP, keyS⟩ | ⟨_, hexOrR⟩
          · obtain ⟨side, aliveLt⟩ := cutEnv_side S.lk S.lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi ar0 w0)
              (by
                have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R0 hi (.inr fun k hk => by cases hk)
                  (.inr ⟨.inl hy, rfl⟩)
                rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
                · cases hk
                · exact UScalar.eq_of_val_eq h) al pre hlit hnames
            obtain ⟨ok0, -⟩ := ok_at_barrier R0 gcG hA ht hy hs0 hpc hsg hi hte coh' fa
              BeamcProofs.CertCheck.BootShape.termLane sy hnp side aliveLt envT link
              (fun i t v hd hv u => (hnd i t v hd hv).2 u) eps
              (typed_of_accepted hA _ _ _ hs0 _ _ _ _ sy)
              (fun _ h => litTuplesOk_of_facts S.lf hlit hnames.1 h)
            obtain ⟨σ1', tr1', st1', er1', at1', pk1'⟩ :=
              BeamcProofs.RouteB.Cut.Word.sil_quiet (S.stat Es envT hlit hnames) h3 σp ⟨hmod, hpcσ, env, reach, ok0, safe⟩
            obtain ⟨tr1', st1', -, -⟩ := sil.1.andThen st1' er1' pk1'
            have hat1' := atBarrier_of_pairsAt hA hpc hpx hs0 h1 h2 h5_keep at1'
              (by
                have hbq := congrArg (·.1) logZ
                dsimp only at hbq
                rw [hbq, curZ, hn, hbarS]) rfl rfl na nm nf
            obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run st1' stop hat1'
            have hsb0 : X.f.blocks.val[b0.val]? = some sb := by rw [eb0, hbw]; exact h2.hsb
            have hpc_1 : σ1.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b0.val + k0.val := by
              rw [eb0, hbw, ek0]; exact at1'.pc
            obtain ⟨bar_t, hbar_t⟩ : ∃ bar_t, ps'.bars.val[psT.bars.val.length]? = some bar_t := by
              obtain ⟨_, _, _, _, -, -, -, hbars'⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
              have hlt_b : psT.bars.val.length < ps'.bars.val.length := by
                rw [hbars', List.length_append, List.length_singleton]; omega
              exact ⟨ps'.bars.val[psT.bars.val.length]'hlt_b, List.getElem?_eq_getElem hlt_b⟩
            have ⟨hmod_s', hpc_s', hsafe_s'⟩ : σ'.currentModule = X.m ∧
                σ'.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b0.val + (k0.val + 1) ∧
                BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' := by
              rcases back bar_t hbar_t with ⟨⟨cb, -⟩ | cr, -⟩ | ce | cmg
              · obtain ⟨b_t, sb_t, hsb_t, hr⟩ := hat1'
                rcases hr with ⟨k_r, ins_r, key_r, hrk, hrpc, hkey_r, -, -⟩ | ⟨hrpc, hterm⟩
                · rcases cb _ k_r _ ins_r key_r hsb_t hrk hkey_r hrpc with ⟨retI, -⟩ | ⟨_, L, -⟩
                  · exact ⟨retI.md.trans at1'.md, by rw [retI.pc, hpc_1]; omega, retI.safe⟩
                  · exact ⟨L.md.trans at1'.md, by rw [L.pc, hpc_1]; omega, L.safe⟩
                · exfalso
                  have ⟨eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hsb0 hsb_t
                    (Nat.le_of_lt (by rw [ek0]; exact hklt)) (Nat.le_refl _) (hpc_1.symm.trans hrpc)
                  rw [eb, ek0] at ek
                  have hklt' : k'.val < sb.instrs.val.length := hklt
                  exact Nat.lt_irrefl _ (ek.symm ▸ hklt')
              · exfalso
                rcases cr.row with ⟨bR, kR, sbR, dR, mR, fnR, xsR, tR, -, -, -, -, -, hRb, hRk, hRpc, -⟩ |
                  ⟨bR, kR, sbR, dsR, fnR, xsR, tR, -, hRb, hRk, hRpc, -⟩
                · obtain ⟨eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hsb0 hRb
                    (Nat.le_of_lt (by rw [ek0]; exact hklt)) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hRk).1)
                    (hpc_1.symm.trans hRpc)
                  exact hnoEdge sb (.CallBif dR mR fnR xsR (some tR)) tR hsb0 (by rwa [← eb, ← ek]) rfl
                · obtain ⟨eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hsb0 hRb
                    (Nat.le_of_lt (by rw [ek0]; exact hklt)) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hRk).1)
                    (hpc_1.symm.trans hRpc)
                  exact hnoEdge sb (.CallDirect dsR fnR xsR (some tR)) tR hsb0 (by rwa [← eb, ← ek]) rfl
              · obtain ⟨bE, kE, sbE, insE, keyE, hEb, hEk, -, hEpc, ⟨_, L, -⟩, -⟩ := ce
                exact ⟨L.md.trans at1'.md, by rw [L.pc, hpc_1]; omega, L.safe⟩
              · exfalso
                obtain ⟨bM, kM, sbM, dsM, paM, tM, -, -, hMb, hMk, -, hMpc, -⟩ := cmg
                obtain ⟨eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hsb0 hMb
                  (Nat.le_of_lt (by rw [ek0]; exact hklt)) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hMk).1)
                  (hpc_1.symm.trans hMpc)
                exact hnoEdge sb (.Prim dsM .MapGetElements paM (some tM)) tM hsb0 (by rwa [← eb, ← ek]) rfl
            rcases keyP arS0 psS0 wS0 hs0 with ⟨b1, k1', arS1, psS1, Es1, σp1, lag1, sy1, hnp1', hmod1, hpc1, env1, envT1, hlit1, hnames1, ⟨link1, vin1⟩, hnd1, pend1, eps1, reach1, safe1⟩ |
              ⟨_, bu, sbL, arZ, arS1, psZ, psS1, arm, wL, wL', rs, rL, Es1, hbu, ⟨hrowsL, hlt_termL, -⟩, htermL, hrsL,
                g5, g6, -, -, -, g10, -, -, -, envT1, hlit1, ⟨link1, vin1⟩, hnd1, pend1, eps1, safe1, hnames1, hpcL, -⟩
            · refine ⟨sb, σ', Es1, hsb0, envT1, hlit1, hnames1, hmod_s', hpc_s', hsafe_s', ?_⟩
              · intro hnd
                change ∀ {arB stB psMid psAsp},
                  certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) → _
                intro arB stB psMid psAsp hasp w v x hwm hw4 hvn hq
                have hnl : ¬ BeamcProofs.CertCheck.CutWalk.AtLeftTerm X σ' := by
                  rintro ⟨bL, sbL, hbL, htL, hpcL⟩
                  by_cases hlt_s : k0.val + 1 < sb.instrs.val.length
                  · obtain ⟨eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hsb0 hbL
                      (Nat.le_of_lt hlt_s) (Nat.le_refl _) (hpc_s'.symm.trans hpcL)
                    subst eb; omega
                  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hsp_src0, hasp0, hw0⟩ := id ht_copy
                    obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                    have hpsT : psT.src_projs = _ :=
                      (walkRun_src_projs hw0).trans (congrArg (·.src_projs) hps0)
                    have huniq : ∀ pr ∈ X.cert.paths.val[pi.val].pairs.val, pr.1 = step → pr.2 = ps.step := by
                      rintro ⟨p1, p2⟩ hprm hpr1
                      dsimp only at hpr1 ⊢; subst p1
                      obtain ⟨j1, h1'⟩ := List.mem_iff_getElem?.mp hprm
                      obtain ⟨j2, h2'⟩ := List.mem_iff_getElem?.mp hmem
                      exact BeamcProofs.CertCheck.CutWalk.step_pairs_uniq (step := step) hA hs0 hpc hpx hne_fb hpwS
                        j1 j2 p2 ps.step h1' h2'
                    obtain ⟨q, hq_mem, hq_at, -⟩ := hq
                    rw [hpsT] at hq_mem
                    exact src_projs_at_empty_of_last_instr hpc hpx hsp_src0 (bar_step_ne_none hi) huniq
                      (by rw [ho_sr, e_sr, hl0f]) hsb0 hlt_s q hq_mem hq_at
                obtain ⟨bS, kS, arS, psS, EsS, syS, hpreS, hbarsS, hnbS, hdenS, posS, henvS⟩ :=
                  keyS hnl arS0 psS0 wS0 hs0
                obtain ⟨hpreB, -, -, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
                have hnr : ¬ BeamcProofs.SsaSym.Ext.RawId X.f v := by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hsp_src0, hasp0, hw0⟩ := id ht_copy
                  obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                  have hpsT : psT.src_projs = _ :=
                    (walkRun_src_projs hw0).trans (congrArg (·.src_projs) hps0)
                  obtain ⟨q, hq_mem, hq_at, hq_obj⟩ := hq
                  rw [hpsT] at hq_mem
                  have huniq : ∀ pr ∈ X.cert.paths.val[pi.val].pairs.val, pr.1 = step → pr.2 = ps.step := by
                    rintro ⟨p1, p2⟩ hprm hpr1
                    dsimp only at hpr1 ⊢; subst p1
                    obtain ⟨j1, h1'⟩ := List.mem_iff_getElem?.mp hprm
                    obtain ⟨j2, h2'⟩ := List.mem_iff_getElem?.mp hmem
                    exact BeamcProofs.CertCheck.CutWalk.step_pairs_uniq (step := step) hA hs0 hpc hpx hne_fb hpwS
                      j1 j2 p2 ps.step h1' h2'
                  rw [← hq_obj]
                  exact BeamcProofs.CertCheck.CutWalk.src_projs_obj_not_raw hsp_src0
                    (bar_step_ne_none hi) huniq (S.stat Es1 envT1 hlit1 hnames1).raw hq_mem hq_at
                have htie : BeamcProofs.CertCheck.CutWalk.TermsInEnv X pi ps'.src_projs.val ar2 st2 psS := by
                  intro _ _ w' v' hw' hv' hq'
                  sorry
                have hq_sp : ∃ q ∈ ps'.src_projs.val, q.at ≠ ssa_sym.sym.NONE ∧ q.obj = v := by
                  obtain ⟨q, hqm, hqa, hqo⟩ := hq
                  have hps_eq : ps'.src_projs = psT.src_projs := tgtEvent_src_projs hte
                  exact ⟨q, by rwa [hps_eq], by rw [hqa]; exact bar_step_ne_none hi, hqo⟩
                exact BeamcProofs.CertCheck.CutWalk.termValRegs_of_envDenote hpreS htie henvS hdenS
                  hpc hnd w v x ((BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts_sub hasp).1 w hwm)
                  (BeamcProofs.CertCheck.AddSound.prefix_getElem? hpreB hw4) hvn hnr hq_sp
            · refine ⟨sb, σ', Es1, hsb0, envT1, hlit1, hnames1, hmod_s', hpc_s', safe1, ?_⟩
              intro hnd _ _ _ _ hasp w v x _ _ _ hq
              by_cases hlt_s : k0.val + 1 < sb.instrs.val.length
              · exfalso
                obtain ⟨eb, ek⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hsb0 hbu
                  (Nat.le_of_lt hlt_s) (Nat.le_refl _) (hpc_s'.symm.trans hpcL)
                subst eb; omega
              · exfalso
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hsp_src0, hasp0, hw0⟩ := id ht_copy
                obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
                have hpsT : psT.src_projs = _ :=
                  (walkRun_src_projs hw0).trans (congrArg (·.src_projs) hps0)
                have huniq : ∀ pr ∈ X.cert.paths.val[pi.val].pairs.val, pr.1 = step → pr.2 = ps.step := by
                  rintro ⟨p1, p2⟩ hprm hpr1
                  dsimp only at hpr1 ⊢; subst p1
                  obtain ⟨j1, h1'⟩ := List.mem_iff_getElem?.mp hprm
                  obtain ⟨j2, h2'⟩ := List.mem_iff_getElem?.mp hmem
                  exact BeamcProofs.CertCheck.CutWalk.step_pairs_uniq (step := step) hA hs0 hpc hpx hne_fb hpwS
                    j1 j2 p2 ps.step h1' h2'
                obtain ⟨q, hq_mem, hq_at, -⟩ := hq
                rw [hpsT] at hq_mem
                exact src_projs_at_empty_of_last_instr hpc hpx hsp_src0 (bar_step_ne_none hi) huniq
                  (by rw [ho_sr, e_sr, hl0f]) hsb0 hlt_s q hq_mem hq_at
          · exfalso
            obtain ⟨side, aliveLt⟩ := cutEnv_side S.lk S.lf (entryCsr := entryCsr) (pin := pin) (ma := ma pi ar0 w0)
              (by
                have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R0 hi (.inr fun k hk => by cases hk)
                  (.inr ⟨.inl hy, rfl⟩)
                rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
                · cases hk
                · exact UScalar.eq_of_val_eq h) al pre hlit hnames
            obtain ⟨ok0, -⟩ := ok_at_barrier R0 gcG hA ht hy hs0 hpc hsg hi hte coh' fa
              BeamcProofs.CertCheck.BootShape.termLane sy hnp side aliveLt envT link
              (fun i t v hd hv u => (hnd i t v hd hv).2 u) eps
              (typed_of_accepted hA _ _ _ hs0 _ _ _ _ sy)
              (fun _ h => litTuplesOk_of_facts S.lf hlit hnames.1 h)
            obtain ⟨σ1', tr1', st1', er1', at1', pk1'⟩ :=
              BeamcProofs.RouteB.Cut.Word.sil_quiet (S.stat Es envT hlit hnames) h3 σp ⟨hmod, hpcσ, env, reach, ok0, safe⟩
            obtain ⟨tr1', st1', -, -⟩ := sil.1.andThen st1' er1' pk1'
            have hat1' := atBarrier_of_pairsAt hA hpc hpx hs0 h1 h2 h5_keep at1'
              (by
                have hbq := congrArg (·.1) logZ
                dsimp only at hbq
                rw [hbq, curZ, hn, hbarS]) rfl rfl na nm nf
            obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run st1' stop hat1'
            have hsb0 : X.f.blocks.val[b0.val]? = some sb := by rw [eb0, hbw]; exact h2.hsb
            rcases hexOrR with ⟨bM, kM, sbM, insM, eM, hMb, hMk, hMe, hMpc⟩ |
              ⟨arSR, psSR, wSR, hsR, hpxR, xR, bR, sbR, buR, frR, zR, h1R, h2R, hraisR, hnR⟩
            · have hpc_eq : BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b0.val + k0.val =
                  BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base bM + kM := by
                rw [eb0, hbw, ek0]
                exact at1'.pc.symm.trans hMpc
              obtain ⟨hb_eq, hk_eq⟩ := BeamcProofs.CertCheck.CutWalk.pos_uniq hsb0 hMb
                (Nat.le_of_lt (by rw [ek0]; exact hklt)) (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hMk).1) hpc_eq
              exact hnoEdge sb insM eM hsb0 (by rwa [← hb_eq, ← hk_eq]) hMe
            · obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hsR hs0
              have hrcR := BeamcProofs.CertCheck.CutWalk.raised_call_exc (hpc := hpc) (hpx := hpx) hA hs0 h1R h2R hraisR
              obtain ⟨xeR, yeR, chER, lastR, nbR⟩ := walk_last_of hA hs0 hpc hpx hne_fb
              have rest1 := rtg_to_last h1 chER lastR
              have rest2 := rtg_to_last h1R chER lastR
              have nb1_w : ∀ y, BeamcProofs.CertCheck.CutWalk.ContStep
                  (BeamcProofs.CertCheck.CutWalk.walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val])
                  y x' → ∀ e, x'.2.2.2.1 ≠ .Bad e := fun y hy =>
                BeamcProofs.CertCheck.CutWalk.step_nb hy rest1 nbR
              have nb2_w : ∀ y, BeamcProofs.CertCheck.CutWalk.ContStep
                  (BeamcProofs.CertCheck.CutWalk.walkBody X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val])
                  y xR → ∀ e, xR.2.2.2.1 ≠ .Bad e := fun y hy =>
                BeamcProofs.CertCheck.CutWalk.step_nb hy rest2 nbR
              obtain ⟨-, ebR, esbR, ezR⟩ :=
                rowAt_pairsAt_eq h1 h1R nb1_w nb2_w h2 h2R h5_keep (.inr (.inr hraisR)) (hn.trans hnR.symm)
              subst esbR
              have hk0_eqR : k0.val = zR.2.2.2.1.val := by rw [ek0, ← ezR]
              rcases hrcR with ⟨d, m, fn, xs, t, hcb⟩ | ⟨ds, fn, xs, t, hcd, -⟩ | ⟨ds, pa, t, hprR⟩
              · exact hnoEdge sb (.CallBif d m fn xs t) t hsb0 (by rwa [hk0_eqR]) rfl
              · exact hnoEdge sb (.CallDirect ds fn xs (some t)) t hsb0 (by rwa [hk0_eqR]) rfl
              · exact hnoEdge sb (.Prim ds .MapGetElements pa (some t)) t hsb0 (by rwa [hk0_eqR]) rfl)
    · -- `LeftTerm`: `src_row_at = ok none`
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sp0, _, _, _, _, -, -, -, -, -, -, hsp_src, hasp0, hw0⟩ := id ht_copy
      obtain ⟨-, -, -, ⟨_, hps0⟩⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp0
      have hpsT : psT.src_projs = sp0 := (walkRun_src_projs hw0).trans (congrArg (·.src_projs) hps0)
      have hstep_ne : step ≠ ssa_sym.sym.NONE := bar_step_ne_none hi
      obtain ⟨ar3', rd', out', ar4', hpr'⟩ := hpr
      have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
        srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
      obtain ⟨-, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs0 syZ hnb0 (fun _ he => absurd he hne_fb)
      obtain ⟨_, resB2, hbarS, -, -⟩ := tgt_bar_pend R0 gcG ht hs0 hpc hsg (S.fwd _ hsg) ct hi hte fa2.2.2.1
        (by obtain ⟨_, _, ⟨_, pre2⟩, -, -, -⟩ := barrier_epochs R0 gcG ht hy hs0 hpc hsg hi hte; exact pre2)
      obtain ⟨_, _, _, _, _, _, hpb, -⟩ := BeamcProofs.SsaSym.Ext.src_term_left hst (by rw [h2.hbu]; exact h2.hsb) hterm
      obtain ⟨bar_pb, hb_pb, hq_pb, -⟩ := pair_barrier_pairs hpb
      have hmem : (step, z.2.1.step) ∈ X.cert.paths.val[pi.val].pairs.val := by
        rw [← (by
          rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarS] at hb_pb
          exact congrArg (·.step) (Option.some.inj hb_pb.symm) : bar_pb.step = step)]
        exact List.mem_of_getElem? hq_pb
      have huniq : ∀ pr ∈ X.cert.paths.val[pi.val].pairs.val, pr.1 = step → pr.2 = z.2.1.step := by
        rintro ⟨p1, p2⟩ hprm hpr1; dsimp only at hpr1 ⊢; subst p1
        obtain ⟨j1, h1'⟩ := List.mem_iff_getElem?.mp hprm
        obtain ⟨j2, h2'⟩ := List.mem_iff_getElem?.mp hmem
        exact BeamcProofs.CertCheck.CutWalk.step_pairs_uniq (step := step) hA hs0 hpc hpx hne_fb hpwS
          j1 j2 p2 z.2.1.step h1' h2'
      obtain ⟨o_sr, ho_sr⟩ := BeamcProofs.CertCheck.CutWalk.paired_results_src_row_ok hpr' hmem
      obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs0 hpc hpx hne_fb
      have rest := rtg_to_last h1 chE last
      obtain ⟨s0, p0, q0⟩ := srcStart_zero hs0
      have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
        rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
      obtain ⟨cnt, -⟩ := walk_count h1 nb c0 ⟨by dsimp only; omega, fun jj hjj => by dsimp only at hjj; rw [p0] at hjj; simp at hjj⟩ rest h2.going
      obtain ⟨arm', harm', hfr'⟩ := h2.harm
      obtain ⟨r1, r2, -, -⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
      have hfrN : fr = ssa_sym.sym.NONE := by
        by_contra hneF
        have hlt := r2 h2.left fr.val (Nat.zero_le _) (by
          rw [hidx]; exact (BeamcProofs.CertCheck.CutWalk.failure_row_lt hfr').resolve_left hneF) ⟨hneF, rfl⟩
        exact hlt
      obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
      exact liftAsp_of_empty_step (by
        rw [hpsT]
        by_cases hfit : z.2.1.step.val + 1 < 4294967296
        · have ho_none : o_sr = none :=
            BeamcProofs.CertCheck.CutWalk.src_row_at_term cnt hiw (by rw [hbw]; exact h2.hsb) harm'
              (hfrN ▸ hfr') (by simpa [hidx] using r1) hfit ho_sr
          exact BeamcProofs.CertCheck.SrcProjSound.src_projs_step_empty_of_exc
            hsp_src hstep_ne huniq (.inr (.inl (by rw [ho_sr, ho_none])))
        · have hmax : z.2.1.step.val = 4294967295 := by
            have hnb : z.2.1.step.val < 2 ^ 32 := z.2.1.step.hBounds
            omega
          exact BeamcProofs.CertCheck.SrcProjSound.src_projs_step_empty_of_exc
            hsp_src hstep_ne huniq (.inl hmax))
    · -- `Raised` (`RaisedAt`)
      have hrc := BeamcProofs.CertCheck.CutWalk.raised_call_exc (hpc := hpc) (hpx := hpx) hA hs0 h1 h2 hrais
      obtain ⟨z', t', a', hstep, hedg, hnp'⟩ := hrais
      obtain ⟨arz, ps, w, k', left⟩ := z
      have hleft0 := h2.left; simp only at hleft0; subst hleft0
      obtain ⟨hklt, -, takes, r, ar1, ps1, w1, left1, st1', k1, -, hrow, hleft, -, -, rfl⟩ := blk_cont hstep
      simp only at hedg; subst hedg
      obtain ⟨rfl, rfl, rfl⟩ : r = .Left t' a' := by
        unfold certcheck_mach.path_check.row_left at hleft
        cases r with
        | Next => simp at hleft
        | Left t'' a'' =>
          have h := Result.ok_injective hleft
          cases h; exact rfl
        | Bad e => simp at hleft
      obtain ⟨ar3', rd', out', ar4', hpr'⟩ := hpr
      have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' k'.val arz ps :=
        srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
      obtain ⟨-, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs0 syZ hnb0 (fun _ he => absurd he hne_fb)
      obtain ⟨_, resB2, hbarS, -, -⟩ := tgt_bar_pend R0 gcG ht hs0 hpc hsg (S.fwd _ hsg) ct hi hte fa2.2.2.1
        (by obtain ⟨_, _, ⟨_, pre2⟩, -, -, -⟩ := barrier_epochs R0 gcG ht hy hs0 hpc hsg hi hte; exact pre2)
      have hbq_eq : ∀ bar_pb, ps.bars.val[ps.next_bar.val]? = some bar_pb →
          bar_pb.step = step := fun bar_pb hb_pb => by
        rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarS] at hb_pb
        exact congrArg (·.step) (Option.some.inj hb_pb.symm)
      have hmem : (step, ps.step) ∈ X.cert.paths.val[pi.val].pairs.val := by
        cases takes with
        | false => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_not_left
        | true =>
          obtain ⟨blk, ins, _, _, _, hb', hi', -, -, -, -, -, s3, _, his', -, htkn, -⟩ :=
            BeamcProofs.SsaSym.Ext.src_row_taken hrow
          rcases htkn with ht1 | ht1 | ht1
          · exfalso
            rcases ht1 with ⟨hk, -⟩
            rw [h2.hbu, h2.hsb] at hb'; cases hb'
            rcases hrc with ⟨d, m, fn, xs, t, hcb⟩ | ⟨ds, fn, xs, t, hcd, -⟩ | ⟨ds, pa, t, hpr'⟩
            · dsimp only at hcb; rw [hcb] at hi'; cases hi'
              rcases hk with hkf | ⟨-, hadd⟩
              · exfalso
                unfold certcheck_mach.path_check.instr_sym at his'
                simp only [Std.bind_ok] at his'
                obtain ⟨b1, -, his'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp his'
                cases b1
                · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective his')
                  cases hkf
              · cases hadd
            · dsimp only at hcd; rw [hcd] at hi'; cases hi'
              rcases hk with hkf | ⟨-, hadd⟩
              · exfalso
                unfold certcheck_mach.path_check.instr_sym at his'
                simp only [Std.bind_ok] at his'
                unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at his'
                simp [core.option.Option.is_some, ssa_sym.ssa.other] at his'
                split at his'
                · obtain ⟨_, -, his'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp his'
                  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective his'); cases hkf
                · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective his'); cases hkf
              · cases hadd
            · dsimp only at hpr'; rw [hpr'] at hi'; cases hi'
              rcases hk with hkf | ⟨-, hadd⟩
              · exfalso
                unfold certcheck_mach.path_check.instr_sym at his'
                simp only [Std.bind_ok] at his'
                obtain ⟨b1, -, his'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp his'
                cases b1
                · rw [if_neg Bool.false_ne_true] at his'
                  unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at his'
                  simp [core.option.Option.is_some, ssa_sym.ssa.other] at his'
                  rw [← his'.1] at hkf; cases hkf
                · rw [if_pos rfl] at his'
                  obtain ⟨b2, -, his'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp his'
                  cases b2
                  · rw [if_neg Bool.false_ne_true] at his'
                    unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at his'
                    simp [core.option.Option.is_some, ssa_sym.ssa.other] at his'
                    rw [← his'.1] at hkf; cases hkf
                  · rw [if_pos rfl] at his'
                    obtain ⟨v, -, his'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp his'
                    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective his')
                    cases hkf
              · cases hadd
          · obtain ⟨_, _, _, _, _, _, _, hpb, -⟩ := ht1.2.2
            obtain ⟨bar_pb, hb_pb, hq_pb, -⟩ := pair_barrier_pairs hpb
            rw [← hbq_eq bar_pb hb_pb]; exact List.mem_of_getElem? hq_pb
          · obtain ⟨_, _, _, _, _, _, hpb, -⟩ := ht1.2.2
            obtain ⟨bar_pb, hb_pb, hq_pb, -⟩ := pair_barrier_pairs hpb
            rw [← hbq_eq bar_pb hb_pb]; exact List.mem_of_getElem? hq_pb
      obtain ⟨o_sr, ho_sr⟩ := BeamcProofs.CertCheck.CutWalk.paired_results_src_row_ok hpr' hmem
      obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs0 hpc hpx hne_fb
      have rest := rtg_to_last h1 chE last
      obtain ⟨s0, p0, q0⟩ := srcStart_zero hs0
      have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
        rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
      obtain ⟨cnt, -⟩ := walk_count h1 nb c0 ⟨by dsimp only; omega, fun jj hjj => by dsimp only at hjj; rw [p0] at hjj; simp at hjj⟩ rest h2.going
      obtain ⟨arm, harm, hfr⟩ := h2.harm
      obtain ⟨r1, r2, -, -⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
      have runs : fr ≠ ssa_sym.sym.NONE → k'.val ≤ fr.val := fun hneF =>
        Nat.le_of_not_lt fun hlt => r2 h2.left fr.val (Nat.zero_le _) hlt ⟨hneF, rfl⟩
      obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
      obtain ⟨b0, k0, l0, e_sr, eb0, ek0, hl0⟩ :=
        BeamcProofs.CertCheck.CutWalk.src_row_at_row_left cnt hiw (by rw [hbw]; exact h2.hsb) harm hfr
          (by simpa using r1) hklt runs ho_sr
      exact liftAsp_of_barrier_row R0 S hA ct ht hpc hpx hsg hi fa2 hne_fb hmem (by rw [ho_sr, e_sr])
        (fun _ hnoEdge => by
          exfalso
          rcases hrc with ⟨d, m, fn, xs, t, hcb⟩ | ⟨ds, fn, xs, t, hcd, -⟩ | ⟨ds, pa, t, hpr'⟩
          · exact hnoEdge sb (.CallBif d m fn xs t) t (by rw [eb0, hbw]; exact h2.hsb) (by rw [ek0]; exact hcb) rfl
          · exact hnoEdge sb (.CallDirect ds fn xs (some t)) t (by rw [eb0, hbw]; exact h2.hsb) (by rw [ek0]; exact hcd) rfl
          · exact hnoEdge sb (.Prim ds .MapGetElements pa (some t)) t (by rw [eb0, hbw]; exact h2.hsb) (by rw [ek0]; exact hpr') rfl)

/-- **The path at `i` is at a paired call when its source moves there**: the walk's step is a barrier event. -/
theorem barrier_of_src {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {tr : List (Nat × Nat)} (hA : Accepted X pi ci ar0 w0) (ct : PathTrace X pi ci tr) {i : Nat}
    (hlt : i + 1 < tr.length) (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {moves : Bool} (hsrc : srcAt X.segs.val[ci.val] tr moves i = true) :
    ∃ y psT lits ar st cur step op imm args ar2 st2 cur2 ps', TgtAt X pi ci ar0 w0 i y psT lits ∧
      y.2.2.2.2 = true ∧ Facts y.1 ∧ ValUniq y.1 ∧
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) ∧
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) ∧ Facts ar2 := by
  obtain ⟨y, psT, lits, ht, hr, fa, vu⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ct i (by omega)
  obtain ⟨y', ps1, lits1, ht', hr', fa', -⟩ := BeamcProofs.RouteB.Checker.WalkPos.tgtAt_facts hA ct (i + 1) hlt
  obtain ⟨x0, ps0, h0, w, w'⟩ := BeamcProofs.CertCheck.RetWord.tgtAt_same hpc hsg ht ht'
  rcases WalkRun.succ_inv h0 w' with ⟨z, hz, hit⟩ | ⟨z, ar, st, cur, ev, q, hz, hit, ar2, st2, cur2, hte, rfl⟩ <;>
    obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.RetWord.walkRun_det h0 i _ _ _ _ w hz hr
      (BeamcProofs.RouteB.Checker.Walk.iter_running hit)
  · obtain ⟨ar', st', cur', ev', run'⟩ := y'
    simp only at hr'
    subst hr'
    have := (srcAt_iff ct ht hsg hit (fun h => by cases h) (by omega) moves).mp hsrc
    cases this.1
  · have nb := nobad_of_event ct ht hpc hsg hit hte
    obtain ⟨-, a, b, d, e, rfl⟩ := (srcAt_iff ct ht hsg hit (fun _ => nb) (by omega) moves).mp hsrc
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, hr, fa, vu, hit, hte, fa'⟩

/-- **The source has made the call's step** (a call with a next row): one step past the row `σ1`, its events the
machine step's up to internal ones, the target's world some fetches ahead of it after the call. -/
def Moved (X : CutCtx World) (σt' : BeamcProofs.Sim.MachEv.State World) (ev : BeamcProofs.Spec.Trace)
    (σ1 σ' : State World) : Prop :=
  ∃ e, BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ1 = .next e σ' ∧
    eraseInternalEvents e = eraseInternalEvents ev ∧ AheadX X σ' σt'

/-- **The source's move at a paired call.** One accepted path at the call (`hsrc`) gives the source's silent run to
the call's row `σ1`. `ret` says where the source is when the call has returned: `Q σ1 σ'`, a step past the row
(`Moved`), or still at a tail BIF's, its step owed (`σ' = σ1`). Every path's event premises hold there, and every path
agrees with the source on whether the barrier is a tail BIF's. -/
theorem call_move (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} (S : CallStat X)
    {entryCsr entryCsr' : Nat → BitVec 64}
    {pin : EntryPin} {c : Nat} {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls} {σs : State World}
    {σt σt' : BeamcProofs.Sim.MachEv.State World} {π π' : Nat → Nat} {i : Nat}
    {Q : State World → State World → Prop}
    (hI : Inv X entryCsr pin cm ma pw W c π i σs σt) (same : ∀ j < i, π' j = π j) (na : NoArithAt X c π' i)
    -- one accepted path that is at the call
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {tr : List (Nat × Nat)}
    (hr : RunAt X c π' i pi ci ar0 w0 tr) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {moves : Bool} (hsrc : srcAt X.segs.val[ci.val] tr moves i = true)
    -- the target's half, at every path
    (prem : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
        step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
      InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
      CallPrem X entryCsr entryCsr' pin c cm ma pw W σs σt σt' pi ci ar0 w0 X.segs.val[ci.val] y psT ps' ar st cur step
        ar2 st2 cur2 ∧
      ∃ RR H, pw pi = pwOf X RR H ci pi ∧ H (i + 1) = BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt' ∧
        RR ar0 w0 (i + 1) = Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m)
    -- the call's row
    (ret : ∀ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 → AtBarrier X.f X.base σ1 → ProcKeep σs σ1 →
      ∃ σ', Q σ1 σ' ∧
        ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
          ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
            step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
          Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
            (ar, st, cur, .Barrier step op imm args, false) →
          certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
            ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) →
          ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
            CallEnd X (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
              (Reads.ofState (seen X W ci σt' (restart ar2 st2 cur2)).m) st2 bar.results.val σ1 σ') :
    ∃ σ1 tr1 σ', ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
      ProcKeep σs σ1 ∧ Q σ1 σ' ∧
      ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
          step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
        InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
        Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
          (ar, st, cur, .Barrier step op imm args, false) →
        certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
          ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
        (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 ps'.bars.val.length) ∧
        EventPrem X entryCsr entryCsr' pin c cm ma pw W σs σ' σt σt' pi ci ar0 w0 X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y psT ps' ar st cur (.Barrier step op imm args)
          ar2 st2 cur2 := by
  -- every path stops at its barrier's row
  have stops : ∀ pi ci ar0 w0 tr, RunAt X c π' i pi ci ar0 w0 tr →
      ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length) y psT lits ar st cur
        step op imm args ps' ar2 st2 cur2, TgtAt X pi ci ar0 w0 i y psT lits →
      InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT →
      Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
        (ar, st, cur, .Barrier step op imm args, false) →
      certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
        ok ((opt_verify.VALID, none), ar2, st2, ps', cur2) → Facts ar2 →
      ∃ σ1 tr1, ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧
        AtBarrier X.f X.base σ1 ∧ ProcKeep σs σ1 ∧ (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 ps'.bars.val.length) := by
    intro pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hb hi hte fa2
    obtain ⟨Zn, vn, npin, coh, -, -, -, ⟨-, al⟩, src, -⟩ := id hb
    replace src := srcPart_of_stop R0 ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) (src.imp_left And.left)
    have P := (prem pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hb hi
      hte fa2).1
    have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
    have faR : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2
    obtain ⟨_, _, _, _, -, -, -, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
    rw [hbars, List.length_append, List.length_singleton]
    exact barrier_stop R0 gcG hr.2.1 ht hpc hsg hi hte
      (na pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ht hi).1
      (na pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ht hi).2.1
      (na pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args ht hi).2.2
      src coh faR S.lk S.lf al
      P.nnv (BeamcProofs.CertCheck.BootShape.termLane) S.stat
  obtain ⟨hci, hA, ct, hlt, hpre⟩ := id hr
  obtain ⟨y, psT, lits, ar, st, cur, step, op, imm, args, ar2, st2, cur2, ps', ht, hrun, fa, vu, hi, hte, fa2⟩ :=
    barrier_of_src hA ct hlt hpc hsg hsrc
  have hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT :=
    hI pi ci ar0 w0 tr hci hA ct (by omega) (fun j hj => (hpre j (by omega)).trans (same j hj)) y psT lits ht fa vu
      hrun
  obtain ⟨σ1, tr1, run, er1, stop, pk, -⟩ := stops pi ci ar0 w0 tr hr hpc hsg y psT lits ar st cur step op imm args
    ps' ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨σ', hQ, back⟩ := ret σ1 tr1 run stop pk
  refine ⟨σ1, tr1, σ', run, er1, pk, hQ, ?_⟩
  intro pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨P, RR, H, pwE, hH, hR⟩ := prem pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps'
    ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨σ2, tr2, run2, -, stop2, -, side⟩ := stops pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args
    ps' ar2 st2 cur2 ht hb hi hte fa2
  obtain ⟨rfl, -⟩ := BeamcProofs.RouteB.Cut.Word.sil_det run2 run stop2 stop
  exact ⟨side, eventPrem_call R0 gcG S hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hb hi hte
    (na pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi).1
    (na pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi).2.1
    (na pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ht hi).2.2
    fa2 P pwE hH hR run stop
    (back pi ci ar0 w0 tr hr hpc hs y psT lits ar st cur step op imm args ps' ar2 st2 cur2 ht hi hte)⟩

/-- **A silent run and one more step is a move of the source** (`SrcPlus`). -/
theorem srcPlus_of {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi} {B : Nat → Prop}
    {E : Nat → Nat} {Q : State World → Prop} {s s1 s' : State World} {tr e : BeamcProofs.Spec.Trace}
    (run : ResVia Q X.runtime X.code s tr s1)
    (h : BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) s1 = .next e s') :
    (semOfTrace X mabi T B E).SrcPlus s (List.append tr e) s' := by
  induction run with
  | refl s => exact ⟨s', e, [], h, .refl _, (List.append_nil e).symm⟩
  | step _ h1 _ ih => exact ⟨_, _, _, h1, (ih h).steps, List.append_assoc _ _ _⟩

end BeamcProofs.CertCheck.CallMove
