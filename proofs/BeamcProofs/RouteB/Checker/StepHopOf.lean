import BeamcProofs.CertCheck.CutHopTgt

/-!
# `CUT-P-STEP-HOP` from the machine half of each walk step (V2, WALK-COH)

`StepHop` (`CutChecked.lean`) asks, for a target step from `Inv` at `(c, π, i)`, a listed path the
step follows and, for every accepted run of it, a `Hop` (`CutInvStep.lean`) for walk step `i`:
the step's premises (`prem`), the walk invariant carried as `CohAtF` with the pins of the pending
paired results kept (`coh`), the machine position (`tgt`) and the BIF key (`bifKey`).

This file proves `Hop` from **`HopMach`**, the machine half of one walk step, which names exactly
what is still owned elsewhere:

* `stepPrem` (E2 `segprod_sound`, STORE-REGION RC, L1 rows; the `StepPrem` fields, rows under
  CUT-P-STEP-HOP / CUT-P-SEGPROD): for this traversal's prophecy `ma` (a parameter, as in `Hop`: an
  epoch-opening step needs `ma` of the new epoch, reviewer B P1 on #1994) and every pin `pin`, the step's premises, the
  pins kept outside a collection and dropped by one (`cohAtP_applyGc` re-pins from nothing);
* `gcPend` (P1, BAR-RES-REPR `*_keepPend`): a collection keeps `CohAtF` with the pins of the
  pending results of this walk's record;
* `bifcmp` (P1, BIFCMP-WALK with NONCOLLECT-FRAME-CARRY): the `B_BIFCMP` boundary keeps `CohAtF`;
* `bifKey` (V5, `CUTCTX-LINK`). `Hop.tgt` is not a field of `HopMach`: it is P4's `CutWalk.hop_tgt`
  from the hop `T.hop B E k ev k'` and `TgtSel` (a stay on an empty step, a move and a call landing
  on a macro step), which `HopSel` carries per run.

**WALK-COH** is the coherence half: `cohAtP_iter`, one iteration of the target walk keeps
`CohAtP P` for every frame-stable `P` (`cohAtP_step` from the step's premises), so in particular
`CohAtF` (`frameStable_frame`); `hop_of_hopMach` uses it for every step but a collection.
`stepHop_of` lifts the per-hop lemma to `StepHop`: the path selection and the no-cut clause stay
P4's (`HopSel`, SEGPROD).
-/

namespace BeamcProofs.RouteB.Checker.StepHopOf

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (Iter StepPrem)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.RouteB.CutRank
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- **WALK-COH, one iteration**: the target walk keeps `CohAtP P` for a frame-stable `P`, given
the step's premises and, for a collection and the `B_BIFCMP` boundary, what they keep. -/
theorem cohAtP_iter {P : WEnv → Prop} (hP : FrameStable P)
    {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {R R' : Reads} {hv hv' : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin pin' : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {s : opt_verify.seg.Segment} {choices : Slice U32}
    {x x' : BeamcProofs.RouteB.Checker.Walk.WState} {stp : opt_verify.seg.SymStep}
    (h : Iter s choices x x') (p : StepPrem Zn Zn' R R' hv hv' ma pin pin' lits s x x' stp)
    (fa : Facts x'.1)
    (gc : ∀ k ro ke rm, stp.kind = .Gc k ro ke rm →
      CohAtP P Zn' R' hv' cm ma vn pin' lits (x'.1, x'.2.1))
    (hbif : ∀ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
      CohAtP P Zn R' hv cm ma vn pin lits (x'.1, x'.2.1))
    (c : CohAtP P Zn R hv cm ma vn pin lits (x.1, x.2.1)) :
    CohAtP P Zn' R' hv' cm ma vn pin' lits (x'.1, x'.2.1) := by
  obtain ⟨ar, st, cur, ev, run⟩ := x
  obtain ⟨ar', st', cur', ev', run'⟩ := x'
  have hr : run = true := BeamcProofs.RouteB.Checker.Walk.iter_running h
  subst hr
  exact cohAtP_step hP R R' s choices stp h p.hstp c fa p.sia p.nnv p.nobad p.eff p.swf p.keep
    p.failR p.branch gc hbif p.zn p.vle
    (fun _ y w hy => by
      rcases p.pins y w hy with ⟨-, ho⟩ | hf
      · exact .inl ho
      · exact .inr hf) p.bmt

/-- The step is a collection. -/
def IsGc (stp : opt_verify.seg.SymStep) : Prop := ∃ k ro ke rm, stp.kind = .Gc k ro ke rm

/-- **The machine half of one walk step** (named sub-premises, owners in the module doc). -/
def HopMach (X : CutCtx World) (σt σt' : BeamcProofs.Sim.MachEv.State World)
    (Zn : BeamcProofs.CertCheck.Region.Zones) (lits : certcheck_word.Lits)
    (psT : certcheck_mach.path_check.P)
    (cm : Nat → Nat → Option BeamcProofs.Sim.Memory) (ma : Nat → Option BeamcProofs.Sim.Memory)
    (s : opt_verify.seg.Segment) (choices : Slice Std.U32)
    (y y' : BeamcProofs.RouteB.Checker.Walk.WState) : Prop :=
  ∃ stp : opt_verify.seg.SymStep, s.steps.val[y.2.2.1.step.val]? = some stp ∧
    -- `stepPrem` (E2 / RC / L1): the step's premises, pins kept outside a collection
    (¬ IsGc stp → ∀ pin, ∃ Zn', StepPrem Zn Zn' (Reads.ofState σt.m) (Reads.ofState σt'.m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
      ma pin pin lits s y y' stp) ∧
    -- `stepPrem` at a collection (the pins dropped)
    (IsGc stp → ∀ pin, ∃ Zn', StepPrem Zn Zn' (Reads.ofState σt.m) (Reads.ofState σt'.m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
      ma pin (fun _ => none) lits s y y' stp) ∧
    -- `gcPend` (P1, BAR-RES-REPR): a collection keeps `CohAtF` and the pending results' pins
    (IsGc stp → ∀ vn npin entryCsr sp ctx,
      CohAtF Zn (Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin
        lits entryCsr sp ctx (y.1, y.2.1) →
      ∃ Zn' npin', CohAtF Zn' (Reads.ofState σt'.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt')
        cm ma vn npin' lits entryCsr sp ctx (y'.1, y'.2.1) ∧
        ∀ x, BeamcProofs.CertCheck.PendPin.Pend psT x → npin' x = npin x) ∧
    -- `bifcmp` (P1, BIFCMP-WALK): the `B_BIFCMP` boundary keeps `CohAtF`
    (∀ imm args ro, stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro →
      ∀ vn npin entryCsr sp ctx,
      CohAtF Zn (Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin
        lits entryCsr sp ctx (y.1, y.2.1) →
      CohAtF Zn (Reads.ofState σt'.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin
        lits entryCsr sp ctx (y'.1, y'.2.1)) ∧
    -- `bifKey` (V5, CUTCTX-LINK)
    (∀ (stp : opt_verify.seg.SymStep)
      (op : Std.U32) (imm : alloc.vec.Vec Std.U64) (args : alloc.vec.Vec Std.U32) roots,
      s.steps.val[y.2.2.1.step.val]? = some stp → stp.kind = .Barrier op imm args roots →
      op = certcheck_mach.path_check.B_CALL_BIF →
      X.tbl.calleeAt X.prog σt.func σt.m.pc = some (.thunk .bifDirect) →
      ∃ ma fa : Std.U64, imm.val = [ma, fa] ∧
        X.prog.bifOfKey (X.arch.arg σt.m 1).toNat = some (ma.val, fa.val, args.val.length))

/-- **`Hop` from the machine half of the step** (WALK-COH for every step but a collection). -/
theorem hop_of_hopMach {X : CutCtx World} {σt σt' : BeamcProofs.Sim.MachEv.State World}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {lits : certcheck_word.Lits}
    {psT : certcheck_mach.path_check.P}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {s : opt_verify.seg.Segment} {choices : Slice Std.U32}
    {y y' : BeamcProofs.RouteB.Checker.Walk.WState} {W : SegCalls}
    (h : Iter s choices y y') (fa : Facts y'.1)
    {ci : Std.Usize}
    (tgt : ∀ pin, y'.2.2.2.2 = true → TgtPc X W pin ci σt y → TgtPc X W pin ci σt' y')
    (m : HopMach X σt σt' Zn lits psT cm ma s choices y y') :
    Hop X W ci σt σt' Zn lits psT cm ma s choices y y' := by
  obtain ⟨stp, hstp, ngcP, gcP, gcPend, hbif, bifKey⟩ := m
  refine ⟨?_, ?_, tgt, bifKey⟩
  · by_cases hg : IsGc stp
    · obtain ⟨Zn', p⟩ := gcP hg (fun _ => none)
      exact ⟨Zn', stp, _, _, _, p, p.vle⟩
    · obtain ⟨Zn', p⟩ := ngcP hg (fun _ => none)
      exact ⟨Zn', stp, _, _, _, p, p.vle⟩
  · intro vn npin entryCsr sp ctx c
    by_cases hg : IsGc stp
    · exact gcPend hg vn npin entryCsr sp ctx c
    · obtain ⟨Zn', p⟩ := ngcP hg npin
      refine ⟨Zn', npin, ?_, fun _ _ => rfl⟩
      exact cohAtP_iter (frameStable_frame entryCsr sp ctx) h p fa
        (fun k ro ke rm hk => absurd ⟨k, ro, ke, rm, hk⟩ hg)
        (fun imm args ro hk => hbif imm args ro hk vn npin entryCsr sp ctx c) c

/-- **P4's half of `StepHop`** (SEGPROD): the path the target step follows, no cut point before
the path's end, and the machine half of walk step `i` of every accepted run with the path's
choice at `i`. -/
def HopSel (X : CutCtx World) (mabi : BeamcProofs.Sim.MachEv.Abi) (T : MTrace X mabi)
    (B Cut : Nat → Prop) (E : Nat → Nat) (W : SegCalls)
    (cm : Nat → Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory)
    (ma : Nat → Std.Usize → Nat → Option BeamcProofs.Sim.Memory)
    (pw : Nat → Std.Usize → Nat → Option (BitVec 64)) (paths : List CPath) : Prop :=
  ∀ k0 entryCsr pin c π i σs k ev k', T.Trav B Cut E k0 i k →
    Inv X entryCsr pin (cm k0) (ma k0) (pw k0) W c π i σs (T.st k.1) →
    (∃ p ∈ paths, Extends p c π i) →
    (semOfTrace X mabi T B E).tgtStep k ev k' →
    ∃ p ∈ paths, Extends p c π i ∧
      (i + 1 < p.shape.len → k.1 < k'.1 → ¬ Cut k'.1) ∧
      ∀ pi ci ar0 w0 tr, RunAt X c (push π i (p.choice i)) i pi ci ar0 w0 tr →
        ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hs : ci.val < X.segs.val.length)
          y psT lits y',
        TgtAt X pi ci ar0 w0 i y psT lits → Iter X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y' →
        Facts y'.1 → (∀ pin, BeamcProofs.CertCheck.CutWalk.TgtSel X W T E pin ci k k' y y') ∧
          ∀ Zn, HopMach X (T.st k.1) (T.st k'.1) Zn lits psT (cm k0 pi) (ma k0 pi) X.segs.val[ci.val]
            (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y y'

/-- **`CUT-P-STEP-HOP` from P4's selection and each step's machine half.** -/
theorem stepHop_of {X : CutCtx World} {mabi : BeamcProofs.Sim.MachEv.Abi} {T : MTrace X mabi}
    {B Cut : Nat → Prop} {E : Nat → Nat} {W : SegCalls} {cm : Nat → Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Nat → Std.Usize → Nat → Option (BitVec 64)} {paths : List CPath}
    (sel : HopSel X mabi T B Cut E W cm ma pw paths) : StepHop X mabi T B Cut E W cm ma pw paths := by
  intro k0 entryCsr pin c π i σs k ev k' htr hI hex hstep
  have hh : T.hop B E k ev k' := hstep
  obtain ⟨p, hp, hext, hcut, hm⟩ := sel k0 entryCsr pin c π i σs k ev k' htr hI hex hstep
  exact ⟨p, hp, hext, hcut, fun pi ci ar0 w0 tr hrun hpc hs y psT lits y' ht hi fa Zn =>
    have hm' := hm pi ci ar0 w0 tr hrun hpc hs y psT lits y' ht hi fa
    hop_of_hopMach hi fa (fun pin' hr => BeamcProofs.CertCheck.CutWalk.hop_tgt hh hm'.1 pin' hr)
      (hm'.2 Zn)⟩

end BeamcProofs.RouteB.Checker.StepHopOf
