import BeamcProofs.Mach.SelectFixtureEval

namespace BeamcProofs.Mach.SelectRefinement.ScratchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

def scratchInput : Slice mach.MachOp :=
  Slice.from [.MovRI 10#u8 99#u64, .Ret] (by scalar_tac)

def noTables : Slice mach.JumpTable := Slice.from [] (by scalar_tac)

def scratchRegs : mach.peephole.PeepholeRegs :=
  ⟨4#u8, 15#u8, 13#u8, 10#u8, 11#u8, 7#u8⟩

def noLabels : Slice Usize := Slice.from [] (by scalar_tac)

set_option maxRecDepth 4096 in
set_option cbv.maxSteps 2000000 in
theorem deadGuard :
    mach.peephole.dead_pure_write scratchInput 0#usize scratchRegs noLabels = ok true := by
  selector_eval

def scratchOutput : alloc.vec.Vec mach.MachOp :=
  alloc.vec.Vec.from [.Ret] (by scalar_tac)

set_option maxRecDepth 4096 in
set_option cbv.maxSteps 2000000 in
theorem localRun :
    mach.peephole.peephole_local scratchInput noTables 0#u32 mach.X86_REGS .LinuxX86_64 =
      ok scratchOutput := by
  selector_eval

end BeamcProofs.Mach.SelectRefinement.ScratchWitness
