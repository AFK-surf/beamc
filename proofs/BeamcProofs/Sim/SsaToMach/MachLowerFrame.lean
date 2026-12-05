import BeamcCore.Mach.Funs
import BeamcProofs.Sim.SsaToMach.PhysMachRegAlloc
import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Sim.SsaToMach.MachLowerFrame

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP
open BeamcCore.Opt (Target)
open BeamcCore.Mach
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

theorem frame_size_for_spec (target : Target) (content : U32)
    (fits : content.val + 31 ≤ U32.max) :
    mach.frame_size_for target content ⦃ frame =>
      content.val ≤ frame.val ∧ frame.val % 16 = frameAlignment target ⦄ := by
  cases target <;> simp only [mach.frame_size_for, frameAlignment] <;> step*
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

end BeamcProofs.Sim.SsaToMach.MachLowerFrame
