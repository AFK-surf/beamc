import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (spec_iff_ok)

/-- The extracted clone copies the vector's list without changing its values. -/
theorem clone_vector {α : Type} (inst : core.clone.Clone α)
    (identity : ∀ item, inst.clone item = ok item) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, copied, same⟩ := (spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun item _ => identity item))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [copied, bind_ok]

private theorem clone_option {α : Type} (inst : core.clone.Clone α)
    (identity : ∀ item, inst.clone item = ok item) (item : Option α) :
    core.option.Option.Insts.CoreCloneClone.clone inst item = ok item := by
  cases item <;> simp only [core.option.Option.Insts.CoreCloneClone.clone, identity, bind_ok]

private theorem clone_val_ids (items : alloc.vec.Vec ssa.ValId) :
    alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone items = ok items :=
  clone_vector _ (fun _ => rfl) items

private theorem clone_primitive (op : ssa.PrimOp) :
    ssa.PrimOp.Insts.CoreCloneClone.clone op = ok op := by
  have cloneWords := clone_vector core.clone.CloneU32 (fun _ => rfl)
  have cloneBytes := clone_vector core.clone.CloneU8 (fun _ => rfl)
  have cloneRecord := clone_option ssa.RecordRef.Insts.CoreCloneClone (fun _ => rfl)
  have cloneSegments := clone_vector ssa.BsSegment.Insts.CoreCloneClone (fun item => by
    cases item
    simp only [ssa.BsSegment.Insts.CoreCloneClone.clone, cloneBytes,
      ssa.BsKind.Insts.CoreCloneClone.clone, lift, bind_ok])
  cases op <;> simp only [ssa.PrimOp.Insts.CoreCloneClone.clone, cloneWords, cloneBytes,
    cloneRecord, cloneSegments, ssa.TypeTest.Insts.CoreCloneClone.clone,
    ssa.RecordRef.Insts.CoreCloneClone.clone, ssa.CmpOp.Insts.CoreCloneClone.clone,
    ssa.FloatOp.Insts.CoreCloneClone.clone, ssa.IntBitOp.Insts.CoreCloneClone.clone,
    ssa.InlineBif.Insts.CoreCloneClone.clone,
    ssa.BsKind.Insts.CoreCloneClone.clone, lift, bind_ok]

theorem clone_instruction (instruction : ssa.SsaInstr) :
    ssa.SsaInstr.Insts.CoreCloneClone.clone instruction = ok instruction := by
  have cloneExit := clone_option ssa.BlockId.Insts.CoreCloneClone (fun _ => rfl)
  have cloneValue := clone_option ssa.ValId.Insts.CoreCloneClone (fun _ => rfl)
  cases instruction <;> simp only [ssa.SsaInstr.Insts.CoreCloneClone.clone, clone_primitive,
    ssa.ValId.Insts.CoreCloneClone.clone, ssa.BlockId.Insts.CoreCloneClone.clone,
    ssa.FuncId.Insts.CoreCloneClone.clone, cloneExit, cloneValue, clone_val_ids, lift, bind_ok]

theorem clone_terminator (term : ssa.SsaTerm) :
    ssa.SsaTerm.Insts.CoreCloneClone.clone term = ok term := by
  have cloneCases := clone_vector ssa.SwitchCase.Insts.CoreCloneClone (fun item => by
    cases item
    simp only [ssa.SwitchCase.Insts.CoreCloneClone.clone,
      ssa.SwitchKey.Insts.CoreCloneClone.clone, ssa.BlockId.Insts.CoreCloneClone.clone,
      clone_val_ids, bind_ok])
  cases term <;> simp only [ssa.SsaTerm.Insts.CoreCloneClone.clone, cloneCases,
    ssa.ValId.Insts.CoreCloneClone.clone, ssa.BlockId.Insts.CoreCloneClone.clone,
    ssa.FuncId.Insts.CoreCloneClone.clone, ssa.SwitchKind.Insts.CoreCloneClone.clone,
    clone_val_ids, lift, bind_ok]

end BeamcProofs.Opt.FullPassSound.Fold
