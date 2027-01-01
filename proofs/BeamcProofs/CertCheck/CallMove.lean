import BeamcProofs.CertCheck.BarrierStop
import BeamcProofs.CertCheck.ExcVn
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
        (∀ {arB stB psMid psAsp},
          certcheck_mach.path_check.apply_src_projs arB stB psMid step = ok (ar2, st2, psAsp) →
          ∀ w v x, w ∈ stB.terms.val → arB.nodes.val[w.val]? = some (.Val v) →
            excVn psT ps' npin vn w.val = some (.Term, x) →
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
    dsimp only at hpr1 ⊢; subst hpr1
    obtain ⟨j1, hj1, h1⟩ := List.getElem?_of_mem hprm
    obtain ⟨j2, hj2, h2⟩ := List.getElem?_of_mem hmem
    exact BeamcProofs.CertCheck.CutWalk.step_pairs_uniq (step := step) hA hs0 hpc hpx hne_fb hpwS
      j1 j2 p2 ss0 h1 h2
  by_cases hexc : left0 = true ∨ ∃ sb ins e, X.f.blocks.val[b0.val]? = some sb ∧
      sb.instrs.val[k0.val]? = some ins ∧ BeamcCore.CertCheck.ssa.verify.instr_edge ins = ok (some e)
  · exact liftAsp_of_empty_step (by
      rw [hpsT]
      exact BeamcProofs.CertCheck.SrcProjSound.src_projs_step_empty_of_exc
        hsp_src hstep_ne huniq hrow0 hexc)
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
      hmod hpc_s hsafe fa2 hpsT hVal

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
    exact key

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
    replace src := srcPart_of_stop R0 ht hpc hsg hi (.inr (.inr ⟨_, _, _, _, rfl⟩)) src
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
