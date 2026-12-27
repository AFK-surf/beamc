import BeamcProofs.Sim.BeamToSsa.LiftNarrowCall

/-!
# Handler-tolerant direct-call and closure emitters

`DirectRow` / `DirectTerm` (`LiftNarrowCall`) hold across the direct-call and closure emitters
(`call` 4, `call_last` 5, `call_only` 6, `call_ext` 7, `call_ext_last` 8, `call_ext_only` 78,
`make_fun3` 171) regardless of whether an exception handler is open on `hstack`.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftNarrowCall

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok push_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Post)
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows (Frame new_val_shape call_target_direct import_row)

variable {direct made : ssa.FuncId → Nat → Prop}

/-- `DirectRowsOk` plus a block-count lower bound (blocks are only appended). -/
def DGood (direct made : ssa.FuncId → Nat → Prop) (s : FnLift) : Prop :=
  DirectRowsOk direct made s.blocks.val

theorem new_val_direct (s : FnLift) (ty : ssa.ValType) (good : DGood direct made s) :
    Post (FnLift.new_val s ty) (fun out => DGood direct made out.2 ∧ Frame s out.2) := by
  rintro ⟨id, after⟩ run
  have shape := new_val_shape s ty (id, after) run
  dsimp only at shape
  refine ⟨?_, ?_⟩
  · change DirectRowsOk direct made after.blocks.val
    rw [shape]
    exact good
  · rw [shape]; exact Frame.refl _

theorem emit_constant_direct (s : FnLift) (c : ssa.lift.TermConstant) (good : DGood direct made s) :
    Post (FnLift.emit_constant s c) (fun out => DGood direct made out.2 ∧ Frame s out.2) := by
  rintro ⟨d, after⟩ run
  unfold FnLift.emit_constant at run
  obtain ⟨⟨d', s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ok1, f1⟩ := new_val_direct s _ good _ valRun
  obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨ok2, f2⟩ := emit_direct s1 si (by
    cases c <;> obtain rfl := Result.ok_injective siRun <;> trivial) ok1 _ emitRun
  exact ⟨ok2, f1.trans f2⟩

theorem const_atom_g_direct (s : FnLift) (tag : U32) (good : DGood direct made s) :
    Post (FnLift.const_atom_g s tag) (fun out => DGood direct made out.2 ∧ Frame s out.2) := by
  rintro ⟨d, after⟩ run
  unfold FnLift.const_atom_g at run
  exact emit_constant_direct s _ good _ run

theorem call_target_direct_ok (s : FnLift) (c : ssa.program.Callee) (good : DGood direct made s) :
    Post (FnLift.call_target s c)
      (fun out => DGood direct made out.2 ∧ Frame s out.2 ∧ ∀ f, out.1 ≠ .Closure f) := by
  intro out run
  unfold FnLift.call_target at run
  cases c with
  | Direct _ =>
    obtain rfl := Result.ok_injective run
    exact ⟨good, Frame.refl _, fun _ => nofun⟩
  | Bif _ _ =>
    obtain rfl := Result.ok_injective run
    exact ⟨good, Frame.refl _, fun _ => nofun⟩
  | Apply _ _ =>
    obtain ⟨⟨_, s1⟩, firstRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ok1, f1⟩ := const_atom_g_direct s _ good _ firstRun
    obtain ⟨⟨_, s2⟩, secondRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ok2, f2⟩ := const_atom_g_direct s1 _ ok1 _ secondRun
    obtain rfl := Result.ok_injective run
    exact ⟨ok2, f1.trans f2, fun _ => nofun⟩

/-- Local non-tail call (`call`, 4) succeeds under `DGood` with any handler stack. -/
theorem lift_local_call_direct (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : DGood direct made s) (fits : s.blocks.val.length < 2 ^ 32)
    (calls : ∀ (a0 a1 : beam.BeamArg) (n : U64) (l : U32) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.label_of a1 = ok l →
      FnLift.local_callee st input l j = ok (.Ok c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    ∀ (u : Unit) (after : FnLift),
      FnLift.lift_named_call s input a 4#u16 idx = ok (.Ok u, after) →
      DGood direct made after := by
  intro u after run
  unfold FnLift.lift_named_call at run
  obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n32, n32Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a1, a1Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l, lRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
    obtain ⟨r1, h, run⟩ := (bind_eq_ok _ _ _).mp run
    have heq := (Prod.mk.inj (Result.ok_injective run)).1
    rw [heq] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨r1, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
      obtain ⟨r2, h, run⟩ := (bind_eq_ok _ _ _).mp run
      have heq := (Prod.mk.inj (Result.ok_injective run)).1
      rw [heq] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | Ok args =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      obtain ⟨⟨r2, s1⟩, edgeRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨r3, h3, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r2 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at h3
        obtain rfl := Result.ok_injective h3
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨r4, h, run⟩ := (bind_eq_ok _ _ _).mp run
        have heq := (Prod.mk.inj (Result.ok_injective run)).1
        rw [heq] at h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
      | Ok exc =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at h3
        obtain rfl := Result.ok_injective h3
        obtain ⟨ok1, -, -, -⟩ := exc_edge_direct edgeRun good fits
        obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨ok2, -⟩ := new_val_direct s1 _ ok1 _ valRun
        obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
        unfold ssa.lift.call_instr at siRun
        obtain ⟨dsts, pushed, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
        obtain rfl := Result.ok_injective siRun
        have at0 : a.val[0]? = some a0 := by
          obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0Run; rw [e]; simp
        have at1 : a.val[1]? = some a1 := by
          obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a1Run; rw [e]; simp
        have n32Eq : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
        have row : DirectRow direct made (.CallDirect dsts c args exc) := by
          refine ⟨?_, calls a0 a1 n l c s idx args at0 nRun at1 lRun cRun (by rw [n32Eq]; exact xRun)⟩
          have := push_ok _ _ _ pushed
          simp [this, alloc.vec.Vec.with_capacity]
        obtain ⟨s3, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨ok3, -⟩ := emit_direct s2 _ row ok2 _ emitRun
        obtain ⟨s4, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨clobShape, _⟩ := LiftFrame.clobber_x_fields clobRun
        obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        rw [clobShape]; exact ok3

/-- Helper: `terminate_block` preserves `DGood` for any terminator meeting `DirectTerm`. -/
theorem terminate_block_direct {s : FnLift} {s1 : Slice ssa.SsaBlock} {o : Option U32}
    {t : ssa.SsaTerm} (good : DGood direct made s) (allowed : DirectTerm direct t)
    (run : ssa.lift.terminate_block (alloc.vec.Vec.deref_mut s.blocks).1 s.cur t = ok (s1, o)) :
    DirectRowsOk direct made s1.val := by
  cases hc : s.cur with
  | none =>
    rw [hc] at run
    simp only [ssa.lift.terminate_block] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact good
  | some c =>
    rw [hc] at run
    by_cases inside : c.val < s.blocks.slice.val.length
    · obtain ⟨actual, done, shape⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s.blocks.slice c t inside
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans run))
      rw [shape]
      exact rows_set_term good (List.getElem?_eq_getElem inside) allowed
    · simp only [ssa.lift.terminate_block, lift, bind_ok] at run
      obtain ⟨⟨_, _⟩, read, _⟩ := (bind_eq_ok _ _ _).mp run
      unfold Slice.index_mut_usize at read
      obtain ⟨_, atIndex, _⟩ := (bind_eq_ok _ _ _).mp read
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ atIndex
      rw [BeamcProofs.Ssa.cast_usize] at bound
      exact (inside bound).elim

/-- Remote non-tail call (`call_ext`, 7) preserves `DGood` with any handler stack. -/
theorem lift_ext_call_direct (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (idx : Usize) (good : DGood direct made s) (fits : s.blocks.val.length < 2 ^ 32)
    (calls : ∀ (a0 a1 : beam.BeamArg) (n k : U64) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.uval a1 = ok k →
      input.mc.imports.val[(UScalar.cast .Usize k).val]? = some (.Direct c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    ∀ (u : Unit) (after : FnLift),
      FnLift.lift_named_call s input a 7#u16 idx = ok (.Ok u, after) →
      DGood direct made after := by
  intro u after run
  unfold FnLift.lift_named_call at run
  obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨n32, n32Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨r, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
  cases r with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok] at run
    obtain ⟨r1, h, run⟩ := (bind_eq_ok _ _ _).mp run
    have heq := (Prod.mk.inj (Result.ok_injective run)).1
    rw [heq] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | Ok args =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨⟨r1, s1⟩, edgeRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
      obtain ⟨r2, h, run⟩ := (bind_eq_ok _ _ _).mp run
      have heq := (Prod.mk.inj (Result.ok_injective run)).1
      rw [heq] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | Ok exc =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
      obtain rfl := Result.ok_injective cf1Run
      obtain ⟨ok1, -, -, -⟩ := exc_edge_direct edgeRun good fits
      obtain ⟨⟨d, s2⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ok2, -⟩ := new_val_direct s1 _ ok1 _ valRun
      obtain ⟨a1, a1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨c, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨target, s3⟩, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ok3, -, notClosure⟩ := call_target_direct_ok s2 c ok2 _ targetRun
      obtain ⟨si, siRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have row : DirectRow direct made si := by
        unfold ssa.lift.call_instr at siRun
        cases target with
        | Direct fid =>
          obtain ⟨dsts, pushed, siRun⟩ := (bind_eq_ok _ _ _).mp siRun
          obtain rfl := Result.ok_injective siRun
          obtain rfl := call_target_direct targetRun
          obtain ⟨k, kRun, imported⟩ := import_row cRun
          have n32Eq : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
          have at0 : a.val[0]? = some a0 := by
            obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0Run; rw [e]; simp
          have at1 : a.val[1]? = some a1 := by
            obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a1Run; rw [e]; simp
          refine ⟨?_, calls a0 a1 n k fid s idx args at0 nRun at1 kRun imported (by rw [n32Eq]; exact xRun)⟩
          have := push_ok _ _ _ pushed
          simp [this, alloc.vec.Vec.with_capacity]
        | Import _ _ => obtain rfl := Result.ok_injective siRun; trivial
        | Apply _ _ => obtain rfl := Result.ok_injective siRun; trivial
        | Closure f => exact absurd rfl (notClosure f)
      obtain ⟨s4, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ok4, -⟩ := emit_direct s3 _ row ok3 _ emitRun
      obtain ⟨s5, clobRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨clobShape, _⟩ := LiftFrame.clobber_x_fields clobRun
      obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [clobShape]; exact ok4

/-- Local tail call (`call_last` 5, `call_only` 6) preserves `DGood`. -/
theorem lift_local_tail_direct (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (isLocal : op = 5#u16 ∨ op = 6#u16) (idx : Usize) (good : DGood direct made s)
    (calls : ∀ (a0 a1 : beam.BeamArg) (n : U64) (l : U32) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.label_of a1 = ok l →
      FnLift.local_callee st input l j = ok (.Ok c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    ∀ (u : Unit) (after : FnLift),
      FnLift.lift_named_call s input a op idx = ok (.Ok u, after) →
      DGood direct made after := by
  intro u after run
  unfold FnLift.lift_named_call at run
  rcases isLocal with rfl | rfl <;>
  · obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases empty
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    simp only [↓reduceIte] at run
    obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n32, n32Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a1, a1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨l, lRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨r, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
      obtain ⟨r1, h, run⟩ := (bind_eq_ok _ _ _).mp run
      have heq := (Prod.mk.inj (Result.ok_injective run)).1
      rw [heq] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | Ok c =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨r1, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf1, cf1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at run
        obtain ⟨r2, h, run⟩ := (bind_eq_ok _ _ _).mp run
        have heq := (Prod.mk.inj (Result.ok_injective run)).1
        rw [heq] at h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        cases Result.ok_injective h
      | Ok args =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf1Run
        obtain rfl := Result.ok_injective cf1Run
        simp only [lift, bind_ok] at run
        obtain ⟨⟨s1, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        unfold ssa.lift.finish_tail_call at finRun
        obtain ⟨term, termRun, finRun⟩ := (bind_eq_ok _ _ _).mp finRun
        obtain rfl := Result.ok_injective termRun
        have n32Eq : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
        have at0 : a.val[0]? = some a0 := by
          obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0Run; rw [e]; simp
        have at1 : a.val[1]? = some a1 := by
          obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a1Run; rw [e]; simp
        exact terminate_block_direct good (t := .TailCallDirect c args)
          (calls a0 a1 n l c s idx args at0 nRun at1 lRun cRun (by rw [n32Eq]; exact xRun)) finRun

/-- Remote tail call (`call_ext_last` 8, `call_ext_only` 78) preserves `DGood`. -/
theorem lift_ext_tail_direct (s : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    {op : U16} (opIs : op = 8#u16 ∨ op = 78#u16) (idx : Usize) (good : DGood direct made s)
    (calls : ∀ (a0 a1 : beam.BeamArg) (n k : U64) (c : ssa.FuncId) (st : FnLift) (j : Usize)
      (args : alloc.vec.Vec ssa.ValId),
      a.val[0]? = some a0 → ssa.lift.uval a0 = ok n → a.val[1]? = some a1 → ssa.lift.uval a1 = ok k →
      input.mc.imports.val[(UScalar.cast .Usize k).val]? = some (.Direct c) →
      FnLift.x_args st input (UScalar.cast .U32 n) j = ok (.Ok args) → direct c args.val.length) :
    ∀ (u : Unit) (after : FnLift),
      FnLift.lift_named_call s input a op idx = ok (.Ok u, after) →
      DGood direct made after := by
  intro u after run
  unfold FnLift.lift_named_call at run
  rcases opIs with rfl | rfl <;>
  · obtain ⟨empty, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases empty
    case false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    simp only [↓reduceIte] at run
    obtain ⟨a0, a0Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n, nRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨n32, n32Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨r, xRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at run
      obtain ⟨r1, h, run⟩ := (bind_eq_ok _ _ _).mp run
      have heq := (Prod.mk.inj (Result.ok_injective run)).1
      rw [heq] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    | Ok args =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨a1, a1Run, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨c, cRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨target, s1⟩, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ok1, -, notClosure⟩ := call_target_direct_ok s c good _ targetRun
      simp only [lift, bind_ok] at run
      obtain ⟨⟨s2, o⟩, finRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      unfold ssa.lift.finish_tail_call at finRun
      obtain ⟨term, termRun, finRun⟩ := (bind_eq_ok _ _ _).mp finRun
      have allowed : DirectTerm direct term := by
        cases target with
        | Direct fid =>
          obtain rfl := Result.ok_injective termRun
          obtain rfl := call_target_direct targetRun
          obtain ⟨k, kRun, imported⟩ := import_row cRun
          have n32Eq : UScalar.cast .U32 n = n32 := Result.ok_injective n32Run
          have at0 : a.val[0]? = some a0 := by
            obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a0Run; rw [e]; simp
          have at1 : a.val[1]? = some a1 := by
            obtain ⟨hi, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ a1Run; rw [e]; simp
          exact calls a0 a1 n k fid s idx args at0 nRun at1 kRun imported (by rw [n32Eq]; exact xRun)
        | Import _ _ => obtain rfl := Result.ok_injective termRun; trivial
        | Apply _ _ => obtain rfl := Result.ok_injective termRun; trivial
        | Closure f => exact absurd rfl (notClosure f)
      exact terminate_block_direct ok1 allowed finRun

end BeamcProofs.Sim.BeamToSsa.LiftNarrowCall
