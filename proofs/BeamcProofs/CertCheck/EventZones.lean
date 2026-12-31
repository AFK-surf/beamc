import BeamcProofs.CertCheck.BifCmpOpen
import BeamcProofs.CertCheck.ZonesDrop
import BeamcProofs.CertCheck.ZonesIn

/-!
# The walk's zones across an event (EVENT-STEP, ZONES-IN; LV)

* a collecting barrier or a `Gc` step: the new zones are the machine's after the call
  (`ZonesIn.zonesIn_collect_row`);
* `B_BIFCMP` (`bifcmp_zones`): a runtime call that does not collect and may write
  `ctx.heap_limit`. The boundary opens an epoch without room (`bifcmp_room`, from `new_epoch`'s
  equation), so the walk drops its allocation zone there (K2's `cohAtP_dropAlloc`), after P1's
  `cohAtP_bifcmp` and before the walk invariant is rebuilt; the stack and `ctx` zones are the
  machine's still, and what is left of the heap limit is `Separated` of the state after the call.
-/

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.Extend (OpqFree NoNewVal)
open BeamcProofs.CertCheck.CmpProphecyRun (SlotMono)
open BeamcProofs.CertCheck.MemAtProphecy (memAtOf memAtOf_open Opening)
open BeamcProofs.Ssa (bind_eq_ok)

namespace BeamcProofs.CertCheck.EventZones

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Region (Zones)
open BeamcProofs.CertCheck.ZonesIn (ZonesIn)
open BeamcProofs.CertCheck.ZonesDrop (dropAlloc cohAtP_dropAlloc)
open BeamcProofs.CertCheck.Walk (CohAtP)
open BeamcProofs.SsaSym.W
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

set_option maxHeartbeats 3000000 in
/-- **A `B_BIFCMP` boundary**: the resolution and the writes it accepted, and the epoch it opens has the terms of the
state after them and no room. Its event names the step. -/
theorem bifcmp_shape (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    ∃ a A0 S0 S1 st3, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) ∧
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, ar', S1) ∧
      certcheck_mach.name_known ar' { S1 with flags := ssa_sym.sym.NONE } = ok st3 ∧
      st'.terms = st3.terms ∧ ¬ st'.room > 0#i64 ∧ ev' = .Gc cur.step := by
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
  obtain ⟨rfl, rfl, -, e4, -⟩ := e
  obtain ⟨_, _, _, _, est4⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst4
  refine ⟨a, ar1, st1, st2, st3, hr, hw, hst3, ?_, ?_, e4.symm⟩
  · rw [est4]
  · rw [est4]
    show ¬ ((0#i64 : I64) > 0#i64)
    decide

/-- `bifcmp_shape`, also exposing `st'.tags = st3.tags ∧ st'.sizes = st3.sizes`. -/
theorem bifcmp_shape_full (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    ∃ a A0 S0 S1 st3, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) ∧
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, ar', S1) ∧
      certcheck_mach.name_known ar' { S1 with flags := ssa_sym.sym.NONE } = ok st3 ∧
      st'.terms = st3.terms ∧ st'.tags = st3.tags ∧ st'.sizes = st3.sizes ∧
      ¬ st'.room > 0#i64 ∧ ev' = .Gc cur.step := by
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
  obtain ⟨rfl, rfl, -, e4, -⟩ := e
  obtain ⟨_, _, _, _, est4⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst4
  refine ⟨a, ar1, st1, st2, st3, hr, hw, hst3, by rw [est4], by rw [est4], by rw [est4], ?_, e4.symm⟩
  rw [est4]
  show ¬ ((0#i64 : I64) > 0#i64)
  decide

/-- **A `B_BIFCMP` boundary leaves no room.** -/
theorem bifcmp_room (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) :
    ¬ st'.room > 0#i64 := by
  obtain ⟨_, _, _, _, _, -, -, -, -, h, -⟩ := bifcmp_shape s choices stp h hstp hk nobad
  exact h

/-- **The walk's zones after a `B_BIFCMP`**: the coherent valuation P1's `cohAtP_bifcmp` gives over
the old zones, with the allocation zone dropped, and the machine's zones after the call. -/
theorem bifcmp_zones {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : Prog}
    {runtime : BeamcProofs.Spec.Runtime W} {signals} {row : AbiRow} {σ σ' : State W}
    {tr : BeamcProofs.Spec.Trace} {P : WEnv → Prop} {Zn : Zones} {R : Reads} {hv : HeapView}
    {cm : Nat → Nat → Option Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena × certcheck_mach.MState}
    (room : ¬ a.2.room > 0#i64) (coh : CohAtP P Zn R hv cm ma vn pin lits a)
    (hrow : RowSat arch abi prog runtime signals row σ tr σ') (z : ZonesIn abi σ Zn)
    (sep' : Separated arch abi σ')
    (hcur : ∀ a w, Zn.cursor a w → 0 < w ∧ σ'.proc.youngLo.toNat ≤ a ∧
      a + w ≤ (ctxWord abi σ' .heapLimit).toNat ∧
      ∀ x, a ≤ x → x < a + w → σ'.proc.ctxAddrs x = true) :
    CohAtP P (dropAlloc Zn) R hv cm ma vn pin lits a ∧ ZonesIn abi σ' (dropAlloc Zn) ∧
      σ'.proc.ctxAddr = σ.proc.ctxAddr := by
  unfold RowSat at hrow
  obtain ⟨-, -, top, lo, -, -, -, -, ca, -⟩ := hrow
  refine ⟨cohAtP_dropAlloc room coh, ⟨?_, ?_, ⟨_, le_rfl, le_trans sep'.2.2.2.1 sep'.1,
    fun _ _ hz => hz.elim⟩, hcur⟩, ca⟩
  · show Zn.stack = _
    rw [z.stack]; funext x w; simp only [ZonesOf.stackZ, lo, top]
  · show Zn.ctx = _
    rw [z.ctx]; funext x w; simp only [ZonesOf.ctxZ, ZonesOf.ctxA, ca]

end BeamcProofs.CertCheck.EventZones
