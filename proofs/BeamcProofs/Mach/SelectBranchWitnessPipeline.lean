import BeamcProofs.Mach.SelectBranchWitnessCfgRuns
import BeamcProofs.Mach.SelectBranchWitnessLocalRun
import BeamcProofs.Mach.SelectBranchWitnessTailRun

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

private theorem copyRaw :
    alloc.slice.Slice.to_vec mach.MachOp.Insts.CoreCloneClone raw.deref = ok raw := by
  selector_eval

/-- Combine the extracted pass receipts to evaluate both bounded CFG
    loops, the local pass, and tail merging on these rows. -/
theorem actual_peephole :
    mach.peephole.run raw.deref tables 6#u32 mach.X86_REGS .LinuxX86_64 =
      ok (clean, tables, 6#u32) := by
  unfold mach.peephole.run
  rw [copyRaw, bind_ok, firstCfg, bind_ok]
  change (do
    let cur ← mach.peephole.peephole_local_twice clean.deref tables 6#u32 mach.X86_REGS .LinuxX86_64
    let (cfg, cfgTables) ← mach.peephole.simplify_cfg_fixpoint cur tables 6#u32
    let ((ops, labels), newTables) ← mach.peephole.merge_tail_fixpoint cfg cfgTables 6#u32 .LinuxX86_64
    ok (ops, newTables, labels)) = _
  simp only [bind_tc_eq, localCleanTwice, bind_ok, secondCfg]
  change (do
    let ((ops, labels), newTables) ← mach.peephole.merge_tail_fixpoint clean tables 6#u32 .LinuxX86_64
    ok (ops, newTables, labels)) = _
  simp only [bind_tc_eq, tailsDone, bind_ok]

end BeamcProofs.Mach.SelectRefinement.BranchWitness
