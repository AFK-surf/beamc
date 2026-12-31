import BeamcProofs.CertCheck.BifCmpWalk
import BeamcProofs.CertCheck.SlotStep

/-!
# `MEMAT-PROPHECY` at a `B_BIFCMP` opening (P1, 12-21)

The memory half of `BifCmpWalk.cohAt_bifcmp`'s premise `memOpen`: `ma st'.epoch = some R'.mem`. The `B_BIFCMP`
boundary raises the epoch (`new_epoch`: `epoch + 1`, after `resolve_all` and `apply_writes`, which
keep it: `SlotStep`), so the point after it opens its epoch (`MemAtProphecy.Opening`), and the path's
prophecy `memAtOf` is that point's memory there (`memAtOf_open`, given `SLOT-MONO` along the run).

* `bifcmp_epoch_lt`: the epoch after an accepted `B_BIFCMP` iteration is above the one before.
* `memOpen_bifcmp`: `memOpen` for the prophecy `memAtOf Rs sts i`, at a run point `j` whose
  predecessor is the state before the boundary and which is the state after it.
-/

namespace BeamcProofs.CertCheck.BifCmpOpen

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.TermCmpSubst
open BeamcProofs.CertCheck.Extend (OpqFree NoNewVal)
open BeamcProofs.CertCheck.CmpProphecyRun (SlotMono)
open BeamcProofs.CertCheck.MemAtProphecy (memAtOf memAtOf_open Opening)
open BeamcProofs.Ssa (bind_eq_ok)

variable {Zn : BeamcProofs.CertCheck.Region.Zones}
variable {hv : BeamcProofs.Sim.HeapView}
variable {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
variable {ma : BeamcProofs.SsaSym.W.Openings}
variable {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
variable {pin : Nat → Option (BitVec 64)}
variable {lits : certcheck_word.Lits}

set_option maxHeartbeats 3000000 in
/-- **A `B_BIFCMP` iteration raises the epoch.** -/
theorem bifcmp_epoch_lt {P : WEnv → Prop} (hP : FrameStable P) (R : Reads) (s : opt_verify.seg.Segment)
    (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (c : CohAtP P Zn R hv cm ma vn pin lits (ar, st)) (fa : Facts ar')
    (nnv : NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    st.epoch.val < st'.epoch.val := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨stp', hidx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at h
  simp only [↓reduceIte] at h
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
  simp only [decide_eq_true_eq, ↓reduceIte] at h
  obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  -- CMP-OPERANDS: both operands are terms
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  obtain ⟨⟨b1, ar2, st2⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if b1 = true then _ else _) = ok (ControlFlow.cont (ar', st', cur', ev', run')) at h
  split at h
  swap
  · (have e := Result.ok_injective h; simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e; exact absurd e.2.2.2.1.symm (nobad e.2.2.2.2.symm _))
  rename_i hb1
  subst hb1
  obtain ⟨carry, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st3, hst3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st4, hst4, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -, -, -⟩ := e
  have g2 := applyWrites_grows R hw
  have fa2 : Facts ar2 := fa
  have fa1 : Facts ar1 := facts_back' (a := (ar1, st1)) (b := (ar2, st2)) g2 fa2
  have ch := chain_resolveAll (lits := lits) R hr
  have nv := nnv.split (wArena_prefix ch.1.1.1) (wArena_prefix g2.1)
  have c1 := ch.2.2 fa1 nv.1 hP c
  have e01 : st1.epoch = st.epoch := ch.1.2.2.2.2.1
  have s12 := BeamcProofs.CertCheck.SlotStep.slotStep_applyWrites R c1.1 fa2.2.2.1 hw
  have le12 : st1.epoch.val ≤ st2.epoch.val := by
    rcases s12 with ⟨he, -⟩ | hl
    · omega
    · omega
  obtain ⟨Tnk, -, hst3_eq⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hst3
  have e23 : st3.epoch = st2.epoch := by rw [hst3_eq]
  obtain ⟨ie, ve, hie, -, est4⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst4
  have hiv : ie.val = st3.epoch.val + 1 := by
    have := UScalar.add_equiv st3.epoch 1#u32
    rw [hie] at this; simp at this; simpa using this.2.1
  rw [est4]
  show st.epoch.val < ie.val
  rw [hiv, e23, ← e01]
  omega

/-- **`memOpen` at a `B_BIFCMP` opening**: on a run with `SLOT-MONO`, the point `j` after a
boundary that raised the epoch opens it, so the prophecy is that point's memory. -/
theorem memOpen_bifcmp {Rs : Nat → Reads} {sts : Nat → MState} {i j : Nat}
    (mono : SlotMono sts i) (hj : j ≤ i) (hpos : 0 < j) {st st' : MState}
    (hprev : sts (j - 1) = st) (hcur : sts j = st') (lt : st.epoch.val < st'.epoch.val) :
    memAtOf Rs sts i st'.epoch.val = some (Rs j).mem := by
  have op : Opening sts j := .inr ⟨hpos, by rw [hprev, hcur]; exact lt⟩
  have := memAtOf_open (R := Rs) mono hj op
  rwa [hcur] at this

end BeamcProofs.CertCheck.BifCmpOpen
