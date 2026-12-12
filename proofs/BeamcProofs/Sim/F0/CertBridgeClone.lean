/-
# Clones in the `mach_verify` slice are the identity

`check_func_cert` clones the SSA function, the machine function and the certificate into its `Fx`.
The proofs follow `Opt/Extracted/MergeBlocks.lean` (the `opt` slice's clones), on the
`mach_verify` slice's own clone functions.
-/
import BeamcProofs.Sim.F0.CertBridge

namespace BeamcProofs.Sim.F0.CertBridge

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Ssa (spec_iff_ok)

theorem mv_clone_vec {α : Type} (inst : core.clone.Clone α)
    (identity : ∀ x : α, inst.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, copied, same⟩ := (spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => identity x))
  subst s
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [copied, bind_ok]

theorem mv_clone_vals (v : alloc.vec.Vec ssa.ValId) :
    alloc.vec.CloneVec.clone BeamcCore.MachVerify.ssa.ValId.Insts.CoreCloneClone v = ok v :=
  mv_clone_vec _ (fun _ => rfl) v

theorem mv_clone_switch_row (row : ssa.SwitchCase) :
    BeamcCore.MachVerify.ssa.SwitchCase.Insts.CoreCloneClone.clone row = ok row := by
  cases row
  simp [BeamcCore.MachVerify.ssa.SwitchCase.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.BlockId.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.SwitchKey.Insts.CoreCloneClone.clone, mv_clone_vals, bind_ok]

theorem mv_clone_term (term : ssa.SsaTerm) :
    BeamcCore.MachVerify.ssa.SsaTerm.Insts.CoreCloneClone.clone term = ok term := by
  have casesCopy := mv_clone_vec BeamcCore.MachVerify.ssa.SwitchCase.Insts.CoreCloneClone mv_clone_switch_row
  cases term <;> simp [BeamcCore.MachVerify.ssa.SsaTerm.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.BlockId.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.ValId.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.FuncId.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.SwitchKind.Insts.CoreCloneClone.clone,
    mv_clone_vals, casesCopy, core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone,
    lift, bind_ok]

theorem mv_clone_segment (segment : ssa.BsSegment) :
    BeamcCore.MachVerify.ssa.BsSegment.Insts.CoreCloneClone.clone segment = ok segment := by
  have bytes := mv_clone_vec core.clone.CloneU8 (fun _ => rfl)
  cases segment
  simp [BeamcCore.MachVerify.ssa.BsSegment.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.BsKind.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU32.clone, bytes, lift, bind_ok]

theorem mv_clone_opt {α : Type} (inst : core.clone.Clone α)
    (identity : ∀ v : α, inst.clone v = ok v) (value : Option α) :
    BeamcCore.MachVerify.core.option.Option.Insts.CoreCloneClone.clone inst value = ok value := by
  cases value <;> simp [BeamcCore.MachVerify.core.option.Option.Insts.CoreCloneClone.clone,
    BeamcCore.Opt.core.option.Option.Insts.CoreCloneClone.clone, identity, bind_ok]

theorem mv_clone_prim (op : ssa.PrimOp) : BeamcCore.MachVerify.ssa.PrimOp.Insts.CoreCloneClone.clone op = ok op := by
  have bytes := mv_clone_vec core.clone.CloneU8 (fun _ => rfl)
  have segments := mv_clone_vec BeamcCore.MachVerify.ssa.BsSegment.Insts.CoreCloneClone mv_clone_segment
  have indices := mv_clone_vec core.clone.CloneU32 (fun _ => rfl)
  cases op <;> simp [BeamcCore.MachVerify.ssa.PrimOp.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.FloatOp.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.CmpOp.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.BsKind.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.IntBitOp.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.InlineBif.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.TypeTest.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneBool.clone,
    BeamcCore.MachVerify.ssa.RecordRef.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.RecordName.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.RecordScope.Insts.CoreCloneClone.clone, bytes, segments, indices, lift, bind_ok]

/-- Production cloning preserves every SSA instruction, including the
nested operands and metadata copied by code motion. -/
theorem mv_clone_instr (instr : ssa.SsaInstr) :
    BeamcCore.MachVerify.ssa.SsaInstr.Insts.CoreCloneClone.clone instr = ok instr := by
  have blocks := mv_clone_opt BeamcCore.MachVerify.ssa.BlockId.Insts.CoreCloneClone (fun _ => rfl)
  have vals := mv_clone_opt BeamcCore.MachVerify.ssa.ValId.Insts.CoreCloneClone (fun _ => rfl)
  cases instr <;> simp [BeamcCore.MachVerify.ssa.SsaInstr.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.BlockId.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.ValId.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.FuncId.Insts.CoreCloneClone.clone, mv_clone_prim, mv_clone_vals,
    core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneI64.clone, core.clone.impls.CloneBool.clone, blocks, vals, lift, bind_ok]

theorem mv_clone_block (block : ssa.SsaBlock) :
    BeamcCore.MachVerify.ssa.SsaBlock.Insts.CoreCloneClone.clone block = ok block := by
  have copiedInstrs := mv_clone_vec BeamcCore.MachVerify.ssa.SsaInstr.Insts.CoreCloneClone mv_clone_instr
  cases block
  simp [BeamcCore.MachVerify.ssa.SsaBlock.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.BlockId.Insts.CoreCloneClone.clone,
    mv_clone_vals, copiedInstrs, mv_clone_term, bind_ok]

theorem mv_clone_function (f : ssa.SsaFunction) :
    BeamcCore.MachVerify.ssa.SsaFunction.Insts.CoreCloneClone.clone f = ok f := by
  have types := mv_clone_vec BeamcCore.MachVerify.ssa.ValType.Insts.CoreCloneClone (fun ty => by cases ty <;> rfl)
  have blocks := mv_clone_vec BeamcCore.MachVerify.ssa.SsaBlock.Insts.CoreCloneClone mv_clone_block
  cases f
  simp [BeamcCore.MachVerify.ssa.SsaFunction.Insts.CoreCloneClone.clone, BeamcCore.MachVerify.ssa.FuncId.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.CallConv.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
    core.clone.impls.CloneU16.clone, types, blocks, lift, bind_ok]

theorem mv_clone_physfn (mf : BeamcCore.Mach.mach.PhysMachFunction) :
    BeamcCore.MachVerify.mach.PhysMachFunction.Insts.CoreCloneClone.clone mf = ok mf := by
  have ops := mv_clone_vec BeamcCore.MachVerify.mach.MachOp.Insts.CoreCloneClone cloneOp
  have jt := mv_clone_vec BeamcCore.MachVerify.mach.JumpTable.Insts.CoreCloneClone (fun t => by
    have k := mv_clone_vec core.clone.CloneU32 (fun _ => rfl)
    have k64 := mv_clone_vec core.clone.CloneU64 (fun _ => rfl)
    cases t
    simp [BeamcCore.MachVerify.mach.JumpTable.Insts.CoreCloneClone.clone,
      BeamcCore.MachVerify.mach.SwitchTableKind.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU32.clone, k, k64, lift, bind_ok])
  have sp := mv_clone_vec BeamcCore.MachVerify.mach.MachSafepoint.Insts.CoreCloneClone (fun s => by
    have r := mv_clone_vec BeamcCore.MachVerify.abi.StackMapRoot.Insts.CoreCloneClone (fun _ => rfl)
    cases s
    simp [BeamcCore.MachVerify.mach.MachSafepoint.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneU32.clone, r, lift, bind_ok])
  have prims := mv_clone_vec BeamcCore.MachVerify.ssa.PrimOp.Insts.CoreCloneClone mv_clone_prim
  have ra : ∀ w : BeamcCore.Opt.witness.FuncRegAllocWitness,
      BeamcCore.MachVerify.witness.FuncRegAllocWitness.Insts.CoreCloneClone.clone w = ok w := by
    intro w
    have asg := mv_clone_vec (BuiltinClone (BeamcCore.Opt.ssa.ValId × BeamcCore.Opt.witness.PhysLoc))
      (fun _ => rfl)
    cases w
    simp [BeamcCore.MachVerify.witness.FuncRegAllocWitness.Insts.CoreCloneClone.clone,
      BeamcCore.MachVerify.ssa.FuncId.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
      asg, lift, bind_ok]
  cases mf
  simp [BeamcCore.MachVerify.mach.PhysMachFunction.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.ssa.FuncId.Insts.CoreCloneClone.clone,
    BeamcCore.MachVerify.mach.RegAllocSource.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneU32.clone, core.clone.impls.CloneU16.clone, core.clone.impls.CloneU8.clone,
    ops, jt, sp, prims, ra, lift, bind_ok]

theorem mv_clone_cert (c : BeamcCore.MachVerify.mach_verify.cert.FuncCert) :
    BeamcCore.MachVerify.mach_verify.cert.FuncCert.Insts.CoreCloneClone.clone c = ok c := by
  have rows := mv_clone_vec BeamcCore.MachVerify.mach_verify.cert.RowCert.Insts.CoreCloneClone cloneRow
  cases c
  simp [BeamcCore.MachVerify.mach_verify.cert.FuncCert.Insts.CoreCloneClone.clone, rows, bind_ok]

end BeamcProofs.Sim.F0.CertBridge
