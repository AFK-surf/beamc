import BeamcProofs.Sim.SsaToMach.MachLowerFrame
import BeamcProofs.Sim.SsaToMach.MachLowerLocations
import BeamcProofs.Sim.SsaToMach.MachLowerParallel
import BeamcProofs.Sim.SsaToMach.MachLowerEncode
import BeamcProofs.Sim.SsaToMach.MachLowerA64Moves

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveOperands

open Aeneas Aeneas.Std Result
open BeamcCore.Mach
open BeamcCore.Opt
open beamc_core BeamcProofs.Spec.Mach
open BeamcCore.Opt.RegProofs (allowed)
open MachLowerFrame MachLowerLocations MachLowerMoveEffects MachLowerMoves
open MachLowerMoveValues MachLowerParallel PhysMachRegAlloc MachLowerA64Moves
open BeamcProofs.A64 (ScaledOff)

private def dataRegister : Target → Nat → Prop
  | .LinuxX86_64 => X86Tracked
  | .LinuxAArch64 | .MacOSAArch64 => MoveTracked

private def baseRegister : Target → Nat → Prop
  | .LinuxX86_64 => (· < 16)
  | .LinuxAArch64 | .MacOSAArch64 => MoveBase

private theorem data_register_executable {t : Target} {r : U8} (h : dataRegister t r.val) :
    IsGpr r ∨ IsFpr r := by
  cases t <;> simp only [dataRegister, X86Tracked, X86Fpr, MoveTracked, MoveGpr, A64Fpr] at h <;>
    rcases h with gpr | fpr <;> simp only [IsGpr, IsFpr] <;> omega

private theorem base_register_executable {t : Target} {r : U8} (h : baseRegister t r.val) :
    IsGpr r := by
  cases t <;> simp only [baseRegister, MoveBase, MoveGpr] at h <;> simp only [IsGpr]
  · omega
  · rcases h with gpr | sp <;> omega
  · rcases h with gpr | sp <;> omega

private theorem data_register_base {t : Target} {r : U8}
    (reg : dataRegister t r.val) (gpr : ¬ mach.FPR_BASE ≤ r) : baseRegister t r.val := by
  have below : r.val < 32 := by
    change ¬ (mach.FPR_BASE : U8).val ≤ r.val at gpr
    rw [show (mach.FPR_BASE : U8).val = 32 by simp [mach.FPR_BASE]] at gpr
    omega
  cases t <;> simp only [dataRegister, X86Tracked, MoveTracked, X86Fpr, A64Fpr] at reg <;>
    rcases reg with gpr | fpr
  all_goals first | exact gpr | exact Or.inl gpr | omega

private def EncodableOperands (target : Target) : beamc_core.mach.MachOp → Prop
  | .MovRR d s => dataRegister target d.val ∧ dataRegister target s.val
  | .Load d b off | .Store d b off =>
    dataRegister target d.val ∧ baseRegister target b.val ∧ ScaledOff off
  | _ => False

private theorem executable {t : Target} {op : beamc_core.mach.MachOp}
    (h : EncodableOperands t op) : MoveExecutable op := by
  cases op <;> try contradiction
  case MovRR => exact ⟨data_register_executable h.1, data_register_executable h.2⟩
  case Load | Store => exact ⟨data_register_executable h.1, base_register_executable h.2.1⟩

private theorem encoding_registers {t : Target} {ri : beamc_core.mach.RegInfo} {regs : mach.MoveRegs}
    (target : mach.reg_info t = ok ri) (move : mach.MoveRegs.new ri = ok regs) :
    baseRegister t regs.sp.val ∧ baseRegister t regs.ctx.val ∧
      (dataRegister t regs.s0.val ∧ baseRegister t regs.s0.val) ∧
      (dataRegister t regs.s1.val ∧ baseRegister t regs.s1.val) := by
  cases t <;> simp only [mach.reg_info] at target <;> cases Result.ok_injective target <;>
    cases Result.ok_injective move <;> norm_num [mach.MoveRegs.new, beamc_core.mach.X86_REGS,
      beamc_core.mach.A64_REGS, dataRegister, baseRegister, X86Tracked, X86Fpr, MoveTracked,
      MoveBase, MoveGpr, A64Fpr]

/-- These are the operand sources of the production mover: the accepted
assignment table, the BEAM register banks, and their ABI overflow slots. -/
inductive MoveLocation (ri : beamc_core.mach.RegInfo)
    (locs : alloc.vec.Vec (Option witness.PhysLoc)) : mach.MLoc → Prop where
  | allocatedReg {i : Nat} {r : U8} (atIndex : locs.val[i]? = some (some (.Reg r))) :
      MoveLocation ri locs (.Reg r)
  | allocatedSlot {i : Nat} {off : I32} (atIndex : locs.val[i]? = some (some (.SpillSlot off))) :
      MoveLocation ri locs (.Slot off)
  | argument {r : U8} (inBank : r ∈ ri.args.val) : MoveLocation ri locs (.Reg r)
  | result {r : U8} (inBank : r ∈ ri.rets.val) : MoveLocation ri locs (.Reg r)
  | overflow {loc : mach.MLoc} {delta : Nat} (slot : AbiOverflowLoc delta loc) : MoveLocation ri locs loc

/-- The argument mover consumes the actual ABI register or overflow slot. -/
theorem argument_move_location {ri : beamc_core.mach.RegInfo} {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    {i : Usize} {loc : mach.MLoc} (inAbi : i.val < ri.args.val.length + abi.CTX_X_MAX_ARGS.val)
    (run : mach.arg_loc ri i = ok (.Ok loc)) : MoveLocation ri locs loc := by
  by_cases hardware : i.val < ri.args.val.length
  · rw [arg_loc_register ri i _ (List.getElem?_eq_getElem hardware)] at run
    cases core.result.Result.Ok.inj (Result.ok_injective run)
    exact .argument (List.getElem_mem hardware)
  · have overflow := (overflow_locations ri i).1 (by omega) (by omega)
    rw [run, WP.spec_ok] at overflow
    obtain ⟨_, located, slot⟩ := overflow
    cases core.result.Result.Ok.inj located
    exact .overflow slot

/-- The return mover uses the independent return register bank and the
same ABI overflow layout. -/
theorem return_move_location {ri : beamc_core.mach.RegInfo} {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    {i : Usize} {loc : mach.MLoc} (inAbi : i.val < ri.rets.val.length + abi.CTX_X_MAX_ARGS.val)
    (run : mach.ret_loc ri i = ok (.Ok loc)) : MoveLocation ri locs loc := by
  by_cases hardware : i.val < ri.rets.val.length
  · rw [ret_loc_register ri i _ (List.getElem?_eq_getElem hardware)] at run
    cases core.result.Result.Ok.inj (Result.ok_injective run)
    exact .result (List.getElem_mem hardware)
  · have overflow := (overflow_locations ri i).2 (by omega) (by omega)
    rw [run, WP.spec_ok] at overflow
    obtain ⟨_, located, slot⟩ := overflow
    cases core.result.Result.Ok.inj located
    exact .overflow slot

private def LocationFits (t : Target) : mach.MLoc → Prop
  | .Reg r => dataRegister t r.val
  | .Slot off | .Ctx off | .XExtra off => ScaledOff off

private theorem overflow_scaled {delta : Nat} {off : I32}
    (source : AbiOverflowLoc delta (.Ctx off) ∨ AbiOverflowLoc delta (.XExtra off)) :
    ScaledOff off := by
  have inlineLimit : abi.CTX_X_REG_COUNT.val = 16 := by simp [abi.CTX_X_REG_COUNT]
  have extraLimit : abi.CTX_X_MAX_ARGS.val = 256 := by simp [abi.CTX_X_MAX_ARGS]
  have contextStart : abi.CTX_OFF_X_REGS.val = 104 := by simp [abi.CTX_OFF_X_REGS]
  simp only [AbiOverflowLoc, inlineLimit, extraLimit, contextStart] at source
  rcases source with ⟨size, offset⟩ | ⟨atLeast, size, offset⟩ <;> simp only [ScaledOff] <;> omega

private theorem allocated_register {t : Target} {ty : ssa.ValType} {frame : U32} {r : U8}
    (valid : MachLocOK t ty frame (.Reg r)) : dataRegister t r.val := by
  have bank : r.val ∈ allowed t false ∨ r.val ∈ allowed t true := by
    simp only [MachLocOK] at valid
    split at valid
    · exact .inl valid
    · exact .inr valid.2
  cases t <;> simp [allowed] at bank <;>
    simp only [dataRegister, MoveTracked, MoveGpr, A64Fpr, X86Tracked, X86Fpr] <;> omega

private theorem abi_register {t : Target} {ri : beamc_core.mach.RegInfo} {r : U8}
    (regInfo : mach.reg_info t = ok ri) (inBank : r ∈ ri.args.val ∨ r ∈ ri.rets.val) :
    dataRegister t r.val := by
  have inValues : r.val ∈ ri.args.val.map (·.val) ∨ r.val ∈ ri.rets.val.map (·.val) :=
    inBank.imp (fun h => List.mem_map_of_mem h) (fun h => List.mem_map_of_mem h)
  cases t <;> simp only [mach.reg_info] at regInfo <;>
    cases Result.ok_injective regInfo <;>
    simp [beamc_core.mach.X86_REGS, beamc_core.mach.A64_REGS, beamc_core.mach.X86_ARGS,
      beamc_core.mach.X86_RETS, beamc_core.mach.A64_ARGS, Array.make, Array.to_slice] at inValues <;>
    simp only [dataRegister, MoveTracked, MoveGpr, A64Fpr, X86Tracked, X86Fpr] <;> omega

private theorem location_fits {t : Target} {ri : beamc_core.mach.RegInfo}
    {spill frame : U32} {types : alloc.vec.Vec ssa.ValType}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    (regInfo : mach.reg_info t = ok ri) (locations : LocationsOK t spill types locs)
    (spillFits : spill ≤ frame) (frameFits : frame ≤ mach.MAX_FRAME_BYTES)
    {loc : mach.MLoc} (source : MoveLocation ri locs loc) : LocationFits t loc := by
  cases source with
  | allocatedReg atIndex =>
    obtain ⟨_, _, valid⟩ := locations _ _ atIndex
    exact allocated_register valid
  | @allocatedSlot i off atIndex =>
    obtain ⟨_, _, valid⟩ := locations _ _ atIndex
    simp only [MachLocOK] at valid
    change spill.val ≤ frame.val at spillFits
    have limit : (spill.val : Int) ≤ frame.val := by exact_mod_cast spillFits
    have bound := valid.2.2
    have maxFrame : frame.val ≤ 32752 := by simpa [mach.MAX_FRAME_BYTES] using frameFits
    exact ⟨valid.1, valid.2.1, by omega⟩
  | argument inBank => exact abi_register regInfo (.inl inBank)
  | result inBank => exact abi_register regInfo (.inr inBank)
  | overflow slot =>
    cases loc with
    | Reg _ | Slot _ => exact slot.elim
    | Ctx _ => exact overflow_scaled (.inl slot)
    | XExtra _ => exact overflow_scaled (.inr slot)

private theorem move_operands {t : Target} {regs : mach.MoveRegs}
    (sp : baseRegister t regs.sp.val) (ctx : baseRegister t regs.ctx.val)
    (s0 : dataRegister t regs.s0.val ∧ baseRegister t regs.s0.val)
    (s1 : dataRegister t regs.s1.val ∧ baseRegister t regs.s1.val)
    {src dst : mach.MLoc} (source : LocationFits t src) (dest : LocationFits t dst)
    {op : beamc_core.mach.MachOp} (emitted : op ∈ moveOps regs src dst) :
    EncodableOperands t op := by
  have extraPtr : ScaledOff 232#i32 := by norm_num [ScaledOff]
  cases src <;> cases dst <;>
    simp only [moveOps, loadMove, putMove, extraAddress, LocationFits] at source dest emitted
  case Reg.Reg a b =>
    split at emitted
    · simp at emitted
    · obtain rfl : op = .MovRR b a := by simpa using emitted
      exact ⟨dest, source⟩
  case XExtra.Reg off out =>
    by_cases fp : mach.FPR_BASE ≤ out
    · simp only [ite_eq_left fp, List.mem_cons, List.not_mem_nil, or_false] at emitted
      rcases emitted with rfl | rfl
      · exact ⟨s0.1, ctx, extraPtr⟩
      · exact ⟨dest, s0.2, source⟩
    · simp only [ite_eq_right fp, List.mem_cons, List.not_mem_nil, or_false] at emitted
      rcases emitted with rfl | rfl
      · exact ⟨dest, ctx, extraPtr⟩
      · exact ⟨dest, data_register_base dest fp, source⟩
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at emitted
    rcases emitted with rfl | rfl | rfl | rfl <;>
      simp only [EncodableOperands] <;> tauto

private theorem suffix_operands {t : Target} {ri : beamc_core.mach.RegInfo} {regs : mach.MoveRegs}
    {spill frame : U32} {types : alloc.vec.Vec ssa.ValType}
    {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    {base : MoveBases} {srcs dsts : List mach.MLoc} {m : MState} {before after : Ops}
    (regInfo : mach.reg_info t = ok ri) (move : mach.MoveRegs.new ri = ok regs)
    (locations : LocationsOK t spill types locs) (spillFits : spill ≤ frame)
    (frameFits : frame ≤ mach.MAX_FRAME_BYTES)
    (inputs : ∀ loc ∈ srcs ++ dsts, MoveLocation ri locs loc)
    (sound : SimultaneousMove regs base srcs dsts m before after) :
    ∀ op ∈ after.val.drop before.val.length, EncodableOperands t op := by
  obtain ⟨sp, ctx, s0, s1⟩ := encoding_registers regInfo move
  have fits (loc : mach.MLoc) (member : loc ∈ srcs ++ dsts ++ [.Reg regs.s1]) :
      LocationFits t loc := by
    rcases List.mem_append.mp member with input | scratch
    · exact location_fits regInfo locations spillFits frameFits (inputs loc input)
    · obtain rfl := List.mem_singleton.mp scratch
      exact s1.1
  intro op member
  obtain ⟨src, source, dst, dest, emitted⟩ := sound.operands op member
  exact move_operands sp ctx s0 s1 (fits src source)
    (fits dst (by rw [List.append_assoc]; exact List.mem_append_right _ dest)) emitted

private theorem move_labels {ops : List beamc_core.mach.MachOp}
    (moves : ∀ op ∈ ops, MoveExecutable op) (labels : Nat) : LocalLabels ops labels := by
  have noLabel (i : Nat) (l : U32) (atLabel : LabelAt ops l i) : False :=
    moves _ (List.mem_of_getElem? atLabel)
  refine ⟨fun i l h => (noLabel i l h).elim, fun i _ l h _ => (noLabel i l h).elim, ?_⟩
  intro i cc l atBranch
  have branch := moves _ (List.mem_of_getElem? atBranch)
  cases cc <;> exact branch.elim

/-- Operand and label premises for the actual x86 operation suffix. -/
theorem x86_parallel_operands {ri : beamc_core.mach.RegInfo} {regs : mach.MoveRegs}
    {spill frame : U32} {types : alloc.vec.Vec ssa.ValType} {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    {base : MoveBases} {srcs dsts : List mach.MLoc} {m : MState} {before after : Ops}
    (regInfo : mach.reg_info .LinuxX86_64 = ok ri) (move : mach.MoveRegs.new ri = ok regs)
    (locations : LocationsOK .LinuxX86_64 spill types locs) (spillFits : spill ≤ frame)
    (frameFits : frame ≤ mach.MAX_FRAME_BYTES)
    (inputs : ∀ loc ∈ srcs ++ dsts, MoveLocation ri locs loc)
    (sound : SimultaneousMove regs base srcs dsts m before after) (labels : Nat) :
    let ops := after.val.drop before.val.length
    (∀ (i : Nat) op, ops[i]? = some op → FragX86 op) ∧
      (∀ op ∈ ops, MoveExecutable op) ∧ LocalLabels ops labels := by
  have operands := suffix_operands regInfo move locations spillFits frameFits inputs sound
  have moves := fun op member => executable (operands op member)
  refine ⟨?_, moves, move_labels moves labels⟩
  intro i op atOp
  have valid := operands op (List.mem_of_getElem? atOp)
  cases op <;> try contradiction
  case MovRR => exact valid
  case Load | Store => exact ⟨valid.1, valid.2.1⟩

/-- Operand and label premises for the actual AArch64 operation suffix. -/
theorem a64_parallel_operands {t : Target} {ri : beamc_core.mach.RegInfo} {regs : mach.MoveRegs}
    {spill frame : U32} {types : alloc.vec.Vec ssa.ValType} {locs : alloc.vec.Vec (Option witness.PhysLoc)}
    {base : MoveBases} {srcs dsts : List mach.MLoc} {m : MState} {before after : Ops}
    (arch : t ≠ .LinuxX86_64) (regInfo : mach.reg_info t = ok ri) (move : mach.MoveRegs.new ri = ok regs)
    (locations : LocationsOK t spill types locs) (spillFits : spill ≤ frame)
    (frameFits : frame ≤ mach.MAX_FRAME_BYTES)
    (inputs : ∀ loc ∈ srcs ++ dsts, MoveLocation ri locs loc)
    (sound : SimultaneousMove regs base srcs dsts m before after) (labels : Nat) :
    let ops := after.val.drop before.val.length
    (∀ (i : Nat) op, ops[i]? = some op → MoveFragment op) ∧
      (∀ op ∈ ops, MoveExecutable op) ∧ LocalLabels ops labels := by
  have operands := suffix_operands regInfo move locations spillFits frameFits inputs sound
  have moves := fun op member => executable (operands op member)
  refine ⟨?_, moves, move_labels moves labels⟩
  intro i op atOp
  have valid := operands op (List.mem_of_getElem? atOp)
  cases t
  · exact (arch rfl).elim
  all_goals cases op <;> exact valid

end BeamcProofs.Sim.SsaToMach.MachLowerMoveOperands
