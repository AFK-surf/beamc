import BeamcProofs.Mach.SelectLocalWitnessCfgRuns
import BeamcProofs.Mach.SelectLocalWitnessPassRuns
import BeamcProofs.Mach.SelectLocalWitnessTailRuns

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option cbv.maxSteps 2000000

private theorem copyRaw :
    alloc.slice.Slice.to_vec mach.MachOp.Insts.CoreCloneClone raw.deref = ok raw := by
  selector_eval

private abbrev cfgBody (x : alloc.vec.Vec mach.MachOp × Slice mach.JumpTable × Usize) :=
  mach.peephole.simplify_cfg_fixpoint_loop.body 4#u32 x.1 x.2.1 x.2.2

private theorem cfgRoundRaw :
    cfgBody (raw, tables, 0#usize) = ok (cont (clean, tables, 1#usize)) := by
  selector_eval

private theorem cfgRoundClean (i : Usize) (start : i = 0#usize ∨ i = 1#usize) :
    cfgBody (clean, tables, i) = ok (done (clean, tables)) := by
  rcases start with rfl | rfl <;> selector_eval

private theorem firstCfg :
    mach.peephole.simplify_cfg_fixpoint raw tables 4#u32 = ok (clean, tables) := by
  change loop cfgBody (raw, tables, 0#usize) = _
  rw [loop.eq_1, cfgRoundRaw, bind_ok]
  change loop cfgBody (clean, tables, 1#usize) = _
  rw [loop.eq_1, cfgRoundClean _ (.inr rfl), bind_ok]

private theorem secondCfg :
    mach.peephole.simplify_cfg_fixpoint clean tables 4#u32 = ok (clean, tables) := by
  change loop cfgBody (clean, tables, 0#usize) = _
  rw [loop.eq_1, cfgRoundClean _ (.inl rfl), bind_ok]

private theorem localCleanTwice :
    mach.peephole.peephole_local_twice clean.deref tables 4#u32 mach.X86_REGS .LinuxX86_64 =
      ok clean := by
  unfold mach.peephole.peephole_local_twice
  rw [localClean, bind_ok]
  change (if clean.len < clean.len then _ else _) = _
  rw [ite_eq_right (lt_irrefl _)]

private theorem tailsDone :
    mach.peephole.merge_tail_fixpoint clean tables 4#u32 .LinuxX86_64 =
      ok ((clean, 4#u32), tables) := by
  let body := fun (x : alloc.vec.Vec mach.MachOp × Slice mach.JumpTable × U32 × I32) =>
    mach.peephole.merge_tail_fixpoint_loop.body Target.LinuxX86_64 x.1 x.2.1 x.2.2.1 x.2.2.2
  have round : body (clean, tables, 4#u32, 0#i32) = ok (done (clean, tables, 4#u32)) := by
    change mach.peephole.merge_tail_fixpoint_loop.body .LinuxX86_64 clean tables 4#u32 0#i32 = _
    have bound : (0#i32 : I32) < 6#i32 := by scalar_tac
    rw [mach.peephole.merge_tail_fixpoint_loop.body, ite_eq_left bound]
    have merged : mach.peephole.merge_tail_round clean tables 4#u32 .LinuxX86_64 =
        ok ((clean, 4#u32, false), tables) := by
      unfold mach.peephole.merge_tail_round
      change Std.bind (mach.peephole.merge_tails clean.deref tables 4#u32 .LinuxX86_64) _ = _
      rw [tailsClean, bind_ok]
      rfl
    rw [merged, bind_ok]
    rfl
  change Std.bind (loop body (clean, tables, 4#u32, 0#i32)) _ = _
  rw [loop.eq_1, round, bind_ok, bind_ok]
  rfl

/-- Combine the extracted pass receipts to evaluate both bounded CFG
    loops, the local pass, and tail merging on these rows. -/
theorem actual_peephole :
    mach.peephole.run raw.deref tables 4#u32 mach.X86_REGS .LinuxX86_64 =
      ok (clean, tables, 4#u32) := by
  unfold mach.peephole.run
  rw [copyRaw, bind_ok, firstCfg, bind_ok]
  change (do
    let cur ← mach.peephole.peephole_local_twice clean.deref tables 4#u32 mach.X86_REGS .LinuxX86_64
    let (cfg, cfgTables) ← mach.peephole.simplify_cfg_fixpoint cur tables 4#u32
    let ((ops, labels), newTables) ← mach.peephole.merge_tail_fixpoint cfg cfgTables 4#u32 .LinuxX86_64
    ok (ops, newTables, labels)) = _
  simp only [bind_tc_eq, localCleanTwice, bind_ok, secondCfg]
  change (do
    let ((ops, labels), newTables) ← mach.peephole.merge_tail_fixpoint clean tables 4#u32 .LinuxX86_64
    ok (ops, newTables, labels)) = _
  simp only [bind_tc_eq, tailsDone, bind_ok]

end BeamcProofs.Mach.SelectRefinement.LocalWitness
