import BeamcCore.Mach.Funs
import BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Sim.SsaToMach.MachLowerFrame

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP
open BeamcCore.Opt (Target)
open BeamcCore.Mach
open beamc_core
open beamc_core.mach (RegInfo)
open BeamcProofs.Ssa (spec_iff_ok)
open BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc

/-- The x86 return address contributes eight bytes to alignment. The
AArch64 frame includes the saved link register and is 16-byte aligned. -/
def frameAlignment : Target → Nat
  | .LinuxX86_64 => 8
  | .LinuxAArch64 | .MacOSAArch64 => 0

theorem arg_loc_register (regs : RegInfo) (index : Usize) (reg : U8)
    (atIndex : regs.args.val[index.val]? = some reg) :
    mach.arg_loc regs index = ok (.Ok (.Reg reg)) := by
  have within : index < regs.args.len := by
    change index.val < regs.args.val.length
    exact (List.getElem?_eq_some_iff.mp atIndex).1
  have read : regs.args[index]? = some reg := atIndex
  simp only [mach.arg_loc, ite_eq_left within, Slice.index_usize, read, bind_ok]

theorem ret_loc_register (regs : RegInfo) (index : Usize) (reg : U8)
    (atIndex : regs.rets.val[index.val]? = some reg) :
    mach.ret_loc regs index = ok (.Ok (.Reg reg)) := by
  have within : index < regs.rets.len := by
    change index.val < regs.rets.val.length
    exact (List.getElem?_eq_some_iff.mp atIndex).1
  have read : regs.rets[index]? = some reg := atIndex
  simp only [mach.ret_loc, ite_eq_left within, Slice.index_usize, read, bind_ok]

/-- Positions beyond the hardware argument or return bank use the inline
context slots first and then the XExtra overflow area. -/
def AbiOverflowLoc (delta : Nat) : mach.MLoc → Prop
  | .Ctx offset =>
    delta < abi.CTX_X_REG_COUNT.val ∧
      offset.val = abi.CTX_OFF_X_REGS.val + 8 * (delta : Int)
  | .XExtra offset =>
    abi.CTX_X_REG_COUNT.val ≤ delta ∧ delta < abi.CTX_X_MAX_ARGS.val ∧
      offset.val = 8 * ((delta - abi.CTX_X_REG_COUNT.val : Nat) : Int)
  | _ => False

theorem overflow_locations (regs : RegInfo) (index : Usize) :
    (regs.args.val.length ≤ index.val →
      index.val - regs.args.val.length < abi.CTX_X_MAX_ARGS.val →
      mach.arg_loc regs index ⦃ r => ∃ loc, r = .Ok loc ∧
        AbiOverflowLoc (index.val - regs.args.val.length) loc ⦄) ∧
    (regs.rets.val.length ≤ index.val →
      index.val - regs.rets.val.length < abi.CTX_X_MAX_ARGS.val →
      mach.ret_loc regs index ⦃ r => ∃ loc, r = .Ok loc ∧
        AbiOverflowLoc (index.val - regs.rets.val.length) loc ⦄) := by
  have inlineLimit : abi.CTX_X_REG_COUNT.val = 16 := by simp [abi.CTX_X_REG_COUNT]
  have extraLimit : abi.CTX_X_MAX_ARGS.val = 256 := by simp [abi.CTX_X_MAX_ARGS]
  have contextBase : abi.CTX_OFF_X_REGS.val = 104 := by simp [abi.CTX_OFF_X_REGS]
  have castSmall (i : Usize) (bound : i.val < 256) :
      (UScalar.hcast .I32 i).val = i.val := by
    rw [UScalar.hcast_val_eq, IScalarTy.I32_numBits_eq]
    apply Int.bmod_eq_of_le <;> norm_num
    omega
  constructor <;> intro overflow inBounds
  · change regs.args.len.val ≤ index.val at overflow
    change index.val - regs.args.len.val < abi.CTX_X_MAX_ARGS.val at inBounds
    change mach.arg_loc regs index ⦃ r => ∃ loc, r = .Ok loc ∧
      AbiOverflowLoc (index.val - regs.args.len.val) loc ⦄
    simp only [mach.arg_loc, ite_eq_right (not_lt_of_ge (show regs.args.len ≤ index from overflow))]
    step*
    all_goals
      refine ⟨_, rfl, ?_⟩
      simp only [AbiOverflowLoc]
      simp only [UScalar.lt_equiv, inlineLimit, extraLimit, contextBase] at *
      subst_vars
      simp (config := { failIfUnchanged := false }) (disch := scalar_tac) only [castSmall] at *
      scalar_tac
  · change regs.rets.len.val ≤ index.val at overflow
    change index.val - regs.rets.len.val < abi.CTX_X_MAX_ARGS.val at inBounds
    change mach.ret_loc regs index ⦃ r => ∃ loc, r = .Ok loc ∧
      AbiOverflowLoc (index.val - regs.rets.len.val) loc ⦄
    simp only [mach.ret_loc, ite_eq_right (not_lt_of_ge (show regs.rets.len ≤ index from overflow))]
    step*
    all_goals
      refine ⟨_, rfl, ?_⟩
      simp only [AbiOverflowLoc]
      simp only [UScalar.lt_equiv, inlineLimit, extraLimit, contextBase] at *
      subst_vars
      simp (config := { failIfUnchanged := false }) (disch := scalar_tac) only [castSmall] at *
      scalar_tac

private theorem countOnesZero : core.num.U8.count_ones 0#u8 = ok 0#u32 := by rfl

private theorem zeroCsrBytes : (0#u32 : U32) * 8#u32 = ok (0#u32 : U32) := by rfl

/-- AArch64 reserves at least 16 bytes beyond the frame contents. -/
theorem a64_frame_size_for_spec (target : Target) (content : U32)
    (arch : target ≠ .LinuxX86_64) (fits : content.val + 31 ≤ U32.max) :
    mach.frame_size_for target content ⦃ frame =>
      content.val + 16 ≤ frame.val ∧ frame.val % 16 = 0 ⦄ := by
  cases target
  · exact (arch rfl).elim
  all_goals
    simp only [mach.frame_size_for, mach.frame_size_for_csr, countOnesZero, zeroCsrBytes,
      bind_ok, ite_true]
    step*
    omega

theorem frame_size_for_spec (target : Target) (content : U32)
    (fits : content.val + 31 ≤ U32.max) :
    mach.frame_size_for target content ⦃ frame =>
      content.val ≤ frame.val ∧ frame.val % 16 = frameAlignment target ⦄ := by
  cases target <;>
    simp only [mach.frame_size_for, mach.frame_size_for_csr, countOnesZero, zeroCsrBytes,
      bind_ok, ite_true, frameAlignment] <;> step*
  all_goals omega

/-- The production frame covers the spill, save, stack object and match-state areas. -/
theorem frame_size_for_layout (target : Target) (content : U32)
    (spillBytes saveBytes stackAllocBytes webCount : Nat)
    (contentSize : content.val = spillBytes + saveBytes + stackAllocBytes + 32 * webCount)
    (fits : content.val + 31 ≤ U32.max) :
    ∃ frame : U32, mach.frame_size_for target content = ok frame ∧
      ∃ layout : MachFrameLayout, layout.spillBytes = spillBytes ∧ layout.saveBytes = saveBytes ∧
        layout.stackAllocBytes = stackAllocBytes ∧ layout.webCount = webCount ∧
        layout.totalFrame = frame.val ∧ frame.val % 16 = frameAlignment target := by
  obtain ⟨frame, result, contains, aligned⟩ :=
    (spec_iff_ok _ _).mp (frame_size_for_spec target content fits)
  have layoutFits : spillBytes + saveBytes + stackAllocBytes + 32 * webCount ≤ frame.val :=
    contentSize ▸ contains
  exact ⟨frame, result, ⟨_, _, _, _, _, layoutFits⟩, rfl, rfl, rfl, rfl, rfl, aligned⟩

/-- Ordered half-open frame intervals for spills, saved registers, stack
allocations, and binary-match webs. An earlier interval ends at or before
the start of every later interval. -/
theorem frame_regions_ordered (layout : MachFrameLayout) :
    ([(0, layout.spillBytes), (layout.spillBytes, layout.stackBase),
      (layout.stackBase, layout.webBase),
      (layout.webBase, layout.webBase + 32 * layout.webCount)] :
        List (Nat × Nat)).Pairwise (fun a b => a.2 ≤ b.1) := by
  simp [MachFrameLayout.webBase, MachFrameLayout.stackBase]
  omega

/-- Nonnegative entries of the production save table name aligned words in
the save region. Two register indices cannot name the same save word. -/
structure RegisterSaveArea (layout : MachFrameLayout) (saved : Slice I32) : Prop where
  fits : ∀ (i : Nat) (off : I32), saved.val[i]? = some off → 0 ≤ off.val →
    (layout.spillBytes : Int) ≤ off.val ∧ off.val + 8 ≤ layout.stackBase ∧ off.val % 8 = 0
  unique : ∀ (i j : Nat) (off : I32), saved.val[i]? = some off → saved.val[j]? = some off →
    0 ≤ off.val → i = j

/-- Accepted registers are below 64, so the stack-map lookup and the cold
stub's direct register-index lookup select the same table entry. -/
theorem saved_register_index {reg : U8} (valid : reg.val < 64) :
    (UScalar.cast .Usize (reg &&& 63#u8)).val = reg.val := by
  have masked : reg &&& 63#u8 = reg := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, show (63#u8 : U8).val = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt valid
  rw [masked]
  simp

end BeamcProofs.Sim.SsaToMach.MachLowerFrame
