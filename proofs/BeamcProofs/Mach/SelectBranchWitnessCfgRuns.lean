import BeamcProofs.Mach.SelectFixtureEval
import BeamcProofs.Mach.SelectBranchWitnessCode

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Mach BeamcCore.Opt beamc_core
open scoped BeamcProofs.Mach.SelectRefinement.SelectorEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 2500000

private abbrev cfgBody (state : alloc.vec.Vec mach.MachOp × Slice mach.JumpTable × Usize) :=
  mach.peephole.simplify_cfg_fixpoint_loop.body 6#u32 state.1 state.2.1 state.2.2

private theorem cfgRoundRaw :
    cfgBody (raw, tables, 0#usize) = ok (cont (clean, tables, 1#usize)) := by
  selector_eval

private theorem cfgRoundClean (i : Usize) (start : i = 0#usize ∨ i = 1#usize) :
    cfgBody (clean, tables, i) = ok (done (clean, tables)) := by
  rcases start with rfl | rfl <;> selector_eval

theorem firstCfg :
    mach.peephole.simplify_cfg_fixpoint raw tables 6#u32 = ok (clean, tables) := by
  change loop cfgBody (raw, tables, 0#usize) = _
  rw [loop.eq_1, cfgRoundRaw, bind_ok]
  change loop cfgBody (clean, tables, 1#usize) = _
  rw [loop.eq_1, cfgRoundClean _ (.inr rfl), bind_ok]

theorem secondCfg :
    mach.peephole.simplify_cfg_fixpoint clean tables 6#u32 = ok (clean, tables) := by
  change loop cfgBody (clean, tables, 0#usize) = _
  rw [loop.eq_1, cfgRoundClean _ (.inl rfl), bind_ok]

end BeamcProofs.Mach.SelectRefinement.BranchWitness
