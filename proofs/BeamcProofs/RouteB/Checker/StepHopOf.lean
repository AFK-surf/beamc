import BeamcProofs.CertCheck.CutHopTgt
import BeamcProofs.CertCheck.CovIter
import BeamcProofs.CertCheck.HopZones
import BeamcProofs.CertCheck.FrameCoh

/-!
# `CUT-P-STEP-HOP` from the machine half of each silent step (V2)

`StepHop` (`CutChecked.lean`) asks, for a target step from `Inv` at `(c, π, i)`, a listed path the
step follows on the machine's arm and, for every accepted run of it, a `Hop` (`CutInvStep.lean`) for
walk step `i`. Everything `Hop` asks but the BIF key is asked of a **silent** step (`y'` running).

A silent iteration is a write step (`Float` without a failure, `Stutter`, `Join`; `iter_run_kind`)
and does exactly `apply_writes` of its step (`silent_writes`). So a collection, the `B_BIFCMP`
boundary, a branch and a taken failure, which stop the walk with an event, ask nothing here, and the
valuation is carried by `cohAtP_write'` with the zones and **every** pin kept (`hop_of_hopMach`).

What is still owed is `HopMach`, the machine half of one silent step:

* `sia`, `swf`, `nnv`: the step's static facts (STATE-IN-ARENA; `check_segment`; NO-NEW-VALUE, LV);
* `eff`: the machine does the step's writes, under every coherent valuation of the activation
  (`WalkEnv`, EFF-ENV-FIXED; E2 `segprod_sound`, owner P1), at the position `TgtPc` gives, both states
  read as the walk reads them (`seen`: a tail resolver's result in the return register). SP and
  `ctx` are left out (`StepEffectPin`): a `FrameEnter` / `FrameExit` moves SP and no write says so;
* `nw`, `free`: no write names SP or `ctx`, and the state after the step holds no node in them
  (owner P4: both from acceptance, `checkMach_segWrites` / `regsIn_checkMach`, once
  `segprod::reg_roles` no longer lists the two, FRAME-STEP-PIN), so the valuation does
  not read them (`FrameCoh.CohAtP.unpin`);
* `cmp`: a step that writes a term comparison (`TermCmp`) meets the path's prophecy of it (`CmpAt`,
  CMPMEM-PROPHECY, owner LV: `CmpProphecyRun.cmpProphecy_of_run`, on P2's SLOT-MONO / SLOT-MEM-SAME);
  of any other step it asks nothing;
* `vle`: the machine's heap view only grows (VIEW-PIN, STORE-REGION, owner RC);
* `quiet`: the hop is a run of machine steps at no runtime call that keep the `ctx.heap_limit` word
  (`HopZones.QuietStep`; `limit_kept`, K2), which gives the zones and the `ctx` address;
* `bifKey` (V5, `CUTCTX-LINK`): of a barrier step, not a silent one.

and `HopSel`, the path half (P4): the path the step follows, on the machine's arm (`OnArm`,
`CutArmSel.onArm_select`), no cut point before its end, and the machine position (`TgtSel`; a call
with its return is no silent step).
-/

namespace BeamcProofs.RouteB.Checker.StepHopOf

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Extend (NoNewVal)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (Iter)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.RouteB.CutRank
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- An outcome that stops the walk is no silent iteration. -/
local macro "stops" h:ident : tactic =>
  `(tactic| (have e := Result.ok_injective $h:ident
             simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
             exact absurd e.2.2.2.2 (by simp)))

/-- **A silent iteration is its step's writes**: the walk's state after it is `apply_writes` of the
step at the cursor, accepted. -/
theorem silent_writes (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor} {ev ev' : certcheck_mach.Ev} (stp : opt_verify.seg.SymStep)
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', true)))
    (hstp : s.steps.val[cur.step.val]? = some stp) :
    certcheck_mach.apply_writes ar st (alloc.vec.Vec.deref stp.writes) = ok (true, ar', st') := by
  have rk := BeamcProofs.CertCheck.CovIter.iter_run_kind s choices stp h hstp
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · stops h
  split at h
  · stops h
  obtain ⟨stp', hidx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est] at h
  split at h
  case h_1 hk =>
    -- `Float`: a fallible one stops with its event
    split at h
    · exfalso
      split at h
      · stops h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      split at h
      · stops h
      obtain ⟨i8, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      obtain ⟨⟨p, ar1, st1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if p = ssa_sym.sym.NONE then _ else _) =
        ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
      split at h
      · stops h
      by_cases h81 : i8 = 1#u32
      · simp only [h81, ↓reduceIte] at h
        stops h
      · simp only [h81, ↓reduceIte] at h
        obtain ⟨⟨b, ar2, st2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
        split at h
        · try simp only [h81, ↓reduceIte] at h
          stops h
        · stops h
    · obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
      split at h
      · have e := Result.ok_injective h
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, -, -, -⟩ := e
        obtain rfl : b = true := by assumption
        exact hw
      · stops h
  case h_2 hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact hw
    · stops h
  case h_6 hk =>
    obtain ⟨⟨b, ar1, st1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if b = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', true)) at h
    split at h
    · have e := Result.ok_injective h
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, -, -, -⟩ := e
      obtain rfl : b = true := by assumption
      exact hw
    · stops h
  all_goals (rename_i hk; exact absurd rk (by rw [hk]; simp))

/-- **The machine half of one walk step** (named sub-premises, owners in the module doc): of a silent
step, and the BIF key of a barrier. -/
structure HopMach (X : CutCtx World) (W : SegCalls) (ci : Std.Usize)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory)
    (σt σt' : BeamcProofs.Sim.MachEv.State World) (s : opt_verify.seg.Segment)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop where
  silent : y'.2.2.2.2 = true → ∃ stp : opt_verify.seg.SymStep,
    s.steps.val[y.2.2.1.step.val]? = some stp ∧
    -- `sia`, `swf`, `nnv`
    BeamcProofs.CertCheck.Walk.InArena (y'.1, y'.2.1) ∧
    SegWF (wArena y.1) (alloc.vec.Vec.deref stp.writes) ∧
    NoNewVal (wArena y.1) (wArena y'.1) ∧
    -- `nw`, `free`: SP (`spR`) and `ctx` (`ctxR`) are neither written nor held
    ∃ spR ctxR : Nat,
    (∀ r : Std.U32, r.val = spR ∨ r.val = ctxR →
      NoWrite (alloc.vec.Vec.deref stp.writes).val (.Reg r)) ∧
    BeamcProofs.CertCheck.RegsIn.RegsIn (fun r => r ≠ spR ∧ r ≠ ctxR) y'.2.1 ∧
    -- `eff`
    (∀ entryCsr (pin : EntryPin), TgtPc X W pin ci σt y →
      ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} E ρ φ,
        Coh Zn (Reads.ofState (seen X W ci σt y).m) y.1 y.2.1 E ρ φ → WalkEnv entryCsr pin.sp pin.ctx X.syms E →
        BeamcProofs.CertCheck.SegprodSound.StepEffectPin (wArena y.1) E
          (Reads.ofState (seen X W ci σt y).m) (Reads.ofState (seen X W ci σt' y').m) (alloc.vec.Vec.deref stp.writes).val spR ctxR) ∧
    -- `cmp`
    (BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena y.1) (alloc.vec.Vec.deref stp.writes).val →
      BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm (Reads.ofState (seen X W ci σt y).m) y.2.1) ∧
    -- `vle`
    (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).Le
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
  quiet : y'.2.2.2.2 = true → ∃ k tr, BeamcProofs.Top.RelSeg (QuietStep X) σt k tr σt'
  bifKey : ∀ (stp : opt_verify.seg.SymStep)
    (op : Std.U32) (imm : alloc.vec.Vec Std.U64) (args : alloc.vec.Vec Std.U32) roots,
    s.steps.val[y.2.2.1.step.val]? = some stp → stp.kind = .Barrier op imm args roots →
    op = certcheck_mach.path_check.B_CALL_BIF →
    X.tbl.calleeAt X.prog σt.func σt.m.pc = some (.thunk .bifDirect) →
    ∃ ma fa : Std.U64, imm.val = [ma, fa] ∧
      X.prog.bifOfKey (X.arch.arg σt.m 1).toNat = some (ma.val, fa.val, args.val.length)

/-- **`Hop` from the machine half of the step** (WALK-COH): a silent step's writes carry the coherent
valuation (`cohAtP_write'`), over the same zones and with every pin kept. -/
theorem hop_of_hopMach {X : CutCtx World} {W : SegCalls} {ci : Std.Usize}
    {σt σt' : BeamcProofs.Sim.MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {lits : certcheck_word.Lits}
    {psT : certcheck_mach.path_check.P}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState}
    (h : Iter s choices y y') (fa : Facts y'.1)
    (tgt : ∀ pin, y'.2.2.2.2 = true → TgtPc X W pin ci σt y → TgtPc X W pin ci σt' y')
    (m : HopMach X W ci cm σt σt' s y y') :
    Hop X W ci σt σt' Zn lits psT cm ma s choices y y' := by
  have hrun := BeamcProofs.RouteB.Checker.Walk.iter_running h
  refine ⟨fun hr => ?_, fun vn npin entryCsr pin P hP hW hr tp c z => ?_, fun hr => ?_, tgt, m.bifKey⟩
  · obtain ⟨stp, hstp, -, swf, -, _, _, -, -, -, -, vle⟩ := m.silent hr
    refine ⟨stp, hstp, swf, fun cond th el hk => ?_, vle⟩
    obtain ⟨ar, st, cur, ev, run⟩ := y
    obtain ⟨ar', st', cur', ev', run'⟩ := y'
    dsimp only at hrun hr hstp
    subst hrun hr
    have rk := BeamcProofs.CertCheck.CovIter.iter_run_kind s choices stp h hstp
    rw [hk] at rk
    simp at rk
  · obtain ⟨stp, hstp, sia, swf, nnv, spR, ctxR, nw, free, eff, cmp, vle⟩ := m.silent hr
    obtain ⟨k, tr, path⟩ := m.quiet hr
    obtain ⟨ar, st, cur, ev, run⟩ := y
    obtain ⟨ar', st', cur', ev', run'⟩ := y'
    dsimp only at hrun hr hstp sia swf nnv free eff cmp c fa ⊢
    subst hrun hr
    have hw := silent_writes s choices stp h hstp
    exact ⟨npin, (CohAtP.unpin (cohAtP_write' hP _ _ hw c fa nnv sia
      (fun E ρ φ hc hp => (eff entryCsr pin tp E ρ φ hc (hW E hp)).pinned nw) swf cmp) free).viewMono vle,
      quiet_zonesIn path z, fun _ => rfl⟩
  · obtain ⟨k, tr, path⟩ := m.quiet hr
    exact quiet_ctxAddr path

/-- **P4's half of `StepHop`** (SEGPROD): the listed path the target step follows, on the machine's
arm, no cut point before the path's end and the walk's place in its call there (`EmptyPos`), the run's
prophecy right at a slot the step opens (`SlotOpens`, from LV), and for walk step `i` of every accepted
run with the path's choice at `i` the machine position (`TgtSel`; a call with its return stops the walk) and the
machine half. -/
def HopSel (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B : Nat → Prop) (Cut : Nat × Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (paths : List CPath) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k', T.ATrav B Cut E k0 i k → EmptyPos X W Cut c π i k →
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) →
    (∃ p ∈ paths, Extends p c π i) →
    (semOfTrace X mabi T B E).tgtStep k ev k' →
    ∃ p ∈ paths, Extends p c π i ∧
      (i + 1 < p.shape.len → ¬ Cut k' ∧ EmptyPos X W Cut c (push π i (p.choice i)) (i + 1) k') ∧
      OnArm X entryCsr pin c π i p (T.st k.1) ∧
      SlotOpens X c (cm k0) (push π i (p.choice i)) i (T.st k'.1) ∧
      ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
          y psT lits y',
        TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
        Facts y'.1 →
          (∀ pin, TgtSel X W T E pin ci k k' y y') ∧
          ((∃ kr, T.Returns B E k kr ∧ k' = (kr, 0)) → y'.2.2.2.2 ≠ true) ∧
          HopMach X W ci (cm k0 pi ar0 w0) (T.st k.1) (T.st k'.1) X.segs.val[ci.val] y y'

/-- **`CUT-P-STEP-HOP` from P4's selection and each step's machine half.** -/
theorem stepHop_of {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi}
    {B : Nat → Prop} {Cut : Nat × Nat → Prop} {E : Nat → Nat} {W : SegCalls}
    {cm : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Nat → Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {paths : List CPath}
    (sel : HopSel X mabi T B Cut E W cm ma pw paths) :
    StepHop X mabi T B Cut E W cm ma pw paths := by
  intro k0 entryCsr pin c π i σs k ev k' htr hpos hI hex hstep
  have hh : T.astep B E k ev k' := hstep
  obtain ⟨p, hp, hext, hcut, harm, hslot, hm⟩ := sel k0 entryCsr pin c π i σs k ev k' htr hpos hI hex hstep
  refine ⟨p, hp, hext, hcut, harm, hslot, fun pi ci ar0 w0 tr hrun hpc hs y psT lits y' ht hi fa Zn => ?_⟩
  obtain ⟨ts, nc, mach⟩ := hm pi ci ar0 w0 tr hrun hpc hs y psT lits y' ht hi fa
  exact hop_of_hopMach hi fa (fun pin' hr => astep_tgt hh ts pin' hr nc) mach

end BeamcProofs.RouteB.Checker.StepHopOf
