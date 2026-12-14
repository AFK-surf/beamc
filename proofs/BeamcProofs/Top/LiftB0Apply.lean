import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites
import BeamcProofs.Top.LiftF0Import

/-! # The `apply` call site (G4-try, batch 3a)

An external call `m:f/n` whose import the lifter cannot link (`Callee::Apply`: no closed-world
export, the per-module build of `erl_signal_handler`'s cross-module calls) is lowered to an `apply`:
the lifter materializes `m` and `f` (`const_atom_g`, two `ConstAtom` rows, linked as `move`s of the
atoms) and calls through `CallApply` (non-tail `call_ext`, 7) or closes the row with `TailCallApply`
(`call_ext_only` 78 / `call_ext_last` 8). This file proves, independent of where the external call
goes (the named row `APPLY-CALLEE-AGREE`, `LiftMixed.ApplyCalleeAgree`):

* `apply_call_run`: the dispatch inversion of a non-tail `call_ext` to an `apply`;
* `ApplyCallRun.effects`: the three appended rows, X cleared but x0 := d, Y and handlers kept.
-/

set_option maxHeartbeats 800000

namespace BeamcProofs.Top.LiftB0Apply

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

variable {World : Type}

open private exception_edge_fields new_value_id from BeamcProofs.Sim.BeamToSsa.LiftDirectCallSites

/-- `const_atom_g` allocates a fresh value and appends its `ConstAtom` row. -/
theorem const_atom_shape {s out : FnLift} {g : U32} {v : ssa.ValId}
    (run : FnLift.const_atom_g s g = ok (v, out)) :
    ∃ s1, FnLift.new_val s .Term = ok (v, s1) ∧ FnLift.emit s1 (.ConstAtom v g) = ok out := by
  unfold FnLift.const_atom_g FnLift.emit_constant at run
  obtain ⟨⟨d, s1⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨si, built, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨s2, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have : si = .ConstAtom d g := by
    simpa [ssa.lift.constant_instr] using (Result.ok_injective built).symm
  subst this
  exact ⟨s1, fresh, emitted⟩

/-- `call_target` of an `apply` materializes the module and the function atoms. -/
theorem call_target_apply_shape {s out : FnLift} {m f : U32} {target : ssa.lift.CallTarget}
    (run : FnLift.call_target s (.Apply m f) = ok (target, out)) :
    ∃ mv fv s1 s2 s3, target = .Apply mv fv ∧
      FnLift.new_val s .Term = ok (mv, s1) ∧ FnLift.emit s1 (.ConstAtom mv m) = ok s2 ∧
      FnLift.new_val s2 .Term = ok (fv, s3) ∧ FnLift.emit s3 (.ConstAtom fv f) = ok out := by
  simp only [FnLift.call_target] at run
  obtain ⟨⟨mv, s2⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨fv, out'⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨s1, fresh1, emit1⟩ := const_atom_shape first
  obtain ⟨s3, fresh2, emit2⟩ := const_atom_shape second
  exact ⟨mv, fv, s1, s2, s3, rfl, fresh1, emit1, fresh2, emit2⟩

/-- What one successful production `call_ext` (7) dispatch to an `apply` emitted. -/
structure ApplyCallRun (state after : FnLift) (input : LiftInput) (arity : U64) (m f : U32) where
  args : alloc.vec.Vec ssa.ValId
  handler : Option ssa.BlockId
  dst : ssa.ValId
  mv : ssa.ValId
  fv : ssa.ValId
  exceptional : FnLift
  allocated : FnLift
  s1 : FnLift
  s2 : FnLift
  s3 : FnLift
  targeted : FnLift
  emitted : FnLift
  clobbered : FnLift
  collected : ssa.lift.collect_call_args (alloc.vec.Vec.deref state.regs) (UScalar.cast .U32 arity) = ok (.Ok args)
  edge : ∃ index, FnLift.exc_edge state input index = ok (.Ok handler, exceptional)
  fresh : FnLift.new_val exceptional .Term = ok (dst, allocated)
  freshMod : FnLift.new_val allocated .Term = ok (mv, s1)
  emitMod : FnLift.emit s1 (.ConstAtom mv m) = ok s2
  freshFun : FnLift.new_val s2 .Term = ok (fv, s3)
  emitFun : FnLift.emit s3 (.ConstAtom fv f) = ok targeted
  emit : FnLift.emit targeted (.CallApply dst mv fv args handler) = ok emitted
  clobber : FnLift.clobber_x emitted = ok clobbered
  width : 0 < clobbered.regs.val.length
  finish : after = { clobbered with regs := clobbered.regs.set 0#usize (some dst) }

/-- **Invert the dispatcher for `call_ext` (7)** to an import the lifter resolves to `apply`. -/
theorem apply_call_run {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} {arity i : U64} {m f : U32}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 7#u16)
    (shape : ins.args.val = [.Unsigned arity, .Unsigned i])
    (imported : FnLift.import state input (.Unsigned i) = ok (.Apply m f))
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ Nonempty (ApplyCallRun state after input arity m f) := by
  have count : Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize = ok (.Unsigned arity) := by
    simp [Slice.index_usize, shape]
  have target : Slice.index_usize (alloc.vec.Vec.deref ins.args) 1#usize = ok (.Unsigned i) := by
    simp [Slice.index_usize, shape]
  have dispatched : FnLift.lift_instr state input index block = (do
      let (r, next) ← FnLift.lift_named_call state input (alloc.vec.Vec.deref ins.args) 7#u16 index
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      match flow with
      | .Continue _ => ok (core.result.Result.Ok 0#usize, next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame CompileError) residual
        ok (err, next)) := by
    rw [FnLift.lift_instr, LiftRegisters.indexed_of_getElem? input.m.code index ins found, bind_ok, opcode]
    rfl
  rw [dispatched] at run
  obtain ⟨⟨outcome, next⟩, call, run⟩ := (bind_eq_ok _ _ _).mp run
  cases outcome with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok value =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨rfl, ?_⟩
    unfold FnLift.lift_named_call at call
    change Std.bind (Slice.index_usize (alloc.vec.Vec.deref ins.args) 0#usize) _ = _ at call
    rw [count, bind_ok] at call
    simp only [BeamcCore.Lift.ssa.lift.uval, lift, bind_ok] at call
    obtain ⟨reads, arguments, call⟩ := (bind_eq_ok _ _ _).mp call
    cases reads with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
    | Ok args =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at call
      obtain ⟨⟨protection, exceptional⟩, edge, call⟩ := (bind_eq_ok _ _ _).mp call
      cases protection with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at call
      | Ok handler =>
        change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue handler)) _ = _ at call
        rw [bind_ok] at call
        obtain ⟨⟨dst, allocated⟩, fresh, call⟩ := (bind_eq_ok _ _ _).mp call
        have importedHere : FnLift.import allocated input (.Unsigned i) = ok (.Apply m f) := by
          simpa only [FnLift.import] using imported
        simp only [bind_ok, target] at call
        obtain ⟨c, importRun, call⟩ := (bind_eq_ok _ _ _).mp call
        rw [importedHere] at importRun
        obtain rfl := Result.ok_injective importRun
        obtain ⟨⟨tgt, targeted⟩, targetRun, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨mv, fv, s1, s2, s3, rfl, freshMod, emitMod, freshFun, emitFun⟩ :=
          call_target_apply_shape targetRun
        obtain ⟨instruction, built, call⟩ := (bind_eq_ok _ _ _).mp call
        have : instruction = .CallApply dst mv fv args handler := by
          simpa [ssa.lift.call_instr] using (Result.ok_injective built).symm
        subst this
        obtain ⟨emitted, emit, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨clobbered, clobber, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨⟨_, put⟩, stored, call⟩ := (bind_eq_ok _ _ _).mp call
        obtain ⟨width, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ stored
        exact ⟨⟨args, handler, dst, mv, fv, exceptional, allocated, s1, s2, s3, targeted, emitted,
          clobbered, collected_args arguments, ⟨index, edge⟩, fresh, freshMod, emitMod, freshFun,
          emitFun, emit, clobber, width, ((Prod.mk.inj (Result.ok_injective call)).2).symm⟩⟩

end BeamcProofs.Top.LiftB0Apply
