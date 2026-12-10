import BeamcProofs.Mach.SelectBranchWitnessContext

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

structure BlockOutput where
  hot : alloc.vec.Vec mach.MachOp
  cold : alloc.vec.Vec mach.MachOp
  propagation : Bool
  propagationLabel : U32
  skipped : alloc.vec.Vec U32
  rejoin : alloc.vec.Vec (U32 × U64)
  tables : alloc.vec.Vec mach.JumpTable
  labels : U32
  primitives : alloc.vec.Vec ssa.PrimOp
  owners : alloc.vec.Vec U64

def readOutput (s : mach.Sel) : BlockOutput :=
  ⟨s.ops, s.cold, s.propagate_used, s.propagate, s.skipped_safepoints,
    s.rejoin, s.jump_tables, s.next_label, s.prims, s.sp_owner⟩

def rawWithStackCheck : List mach.MachOp :=
  stackCheckRows ++ mergedRows

def blockOutput : BlockOutput :=
  ⟨vec rawWithStackCheck (by unfold rawWithStackCheck stackCheckRows mergedRows; scalar_tac),
    vec prologueColdRows (by unfold prologueColdRows; scalar_tac),
    false, 3#u32, vec [], vec [], vec [], 6#u32, vec [], vec []⟩

def selectBlockOutput (start : mach.Sel) : Result BlockOutput := do
  let result ← mach.select_function_blocks start subtractLive offsets 0#usize
  match result with
  | .Err _ => fail .panic
  | .Ok selected => ok (readOutput selected)

end BeamcProofs.Mach.SelectRefinement.BranchWitness
