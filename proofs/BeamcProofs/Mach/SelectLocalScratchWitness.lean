import BeamcProofs.Mach.SelectLocalScratchEval
import BeamcProofs.Mach.SelectLocalPeephole

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open ScratchWitness

private theorem scratch_dead : ¬ AbiExitRegister .LinuxX86_64 mach.X86_REGS.sp 10 := by
  have retRegs : mach.X86_REGS.rets.val = [0#u8, 2#u8, 1#u8, 6#u8, 7#u8, 8#u8] := by
    rw [mach.X86_REGS, mach.X86_RETS]
    rfl
  unfold AbiExitRegister
  dsimp only
  rw [retRegs]
  simp [mach.X86_REGS]

/-- A real local peephole run drops the x86 scratch write before the return.
    The successful compiler test also certifies the corresponding local
    emission step for any state with the same empty label table. -/
theorem local_scratch_write_before_ret :
    (∀ state : mach.peephole.LocalPeephole, state.label_pos.deref = noLabels →
      mach.peephole.peephole_local_step state scratchInput 0#usize scratchRegs .LinuxX86_64 =
        ok (1#usize, state)) ∧
    ∃ out, mach.peephole.peephole_local scratchInput noTables 0#u32 mach.X86_REGS .LinuxX86_64 =
        ok out ∧
      out.val = [.Ret] ∧
      CfgRefines .LinuxX86_64 mach.X86_REGS.sp scratchInput.val out.val := by
  constructor
  · intro state labels
    apply local_step_drops_dead_write
    rw [labels]
    exact deadGuard
  · refine ⟨scratchOutput, localRun, rfl, ?_⟩
    have run := localRun
    apply peephole_local_terminal_write_refines run
      (dst := 10#u8) (word := 99#u64) (op := .Ret) rfl
    · rw [run, bind_tc_eq, bind_ok]
      rfl
    · exact .ret
    · exact scratch_dead

end BeamcProofs.Mach.SelectRefinement
