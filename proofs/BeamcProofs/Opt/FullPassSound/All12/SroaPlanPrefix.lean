import BeamcProofs.Opt.FullPassSound.All12.SroaPlanReplay

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample
open scoped BeamcProofs.Opt.FullPassSound.SroaPlanExample
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted

theorem fold_function : opt.fold.fold_function input 0#usize begun.fx true = ok (input, folded.fx) := by
  replay_sroa_example

theorem cleanup_source :
    opt.rewrite.cleanup_then_schedule sourceFunction effects = ok (sourceFunction, effects) := by
  replay_sroa_example

theorem cleanup_core_source : opt.rewrite.cleanup sourceFunction = ok sourceFunction := by
  replay_sroa_example

theorem schedule_source :
    opt.rewrite.schedule_coalesce_adjacent_arith sourceFunction = ok (0#u32, sourceFunction) := by
  replay_sroa_example

theorem fold_one : opt.fold_one input begun.fx 0#usize effects = ok (input, folded.fx, effects) := by
  have fold := fold_function
  have cleanup := cleanup_source
  replay_sroa_example

theorem fold_run : opt.opt_fold begun = ok folded := by
  have row := fold_one
  replay_sroa_example

theorem tco_run : opt.tco.tco input 0#usize folded.fx = ok (0#u32, input, folded.fx) := by
  replay_sroa_example

theorem hoist_run : opt.bsm.hoist_starts sourceFunction folded.fx 0#usize = ok (0#u32, sourceFunction, folded.fx) := by
  replay_sroa_example

theorem resume_run : opt.bsm.resume_known_starts sourceFunction = ok (0#u32, sourceFunction) := by
  replay_sroa_example

theorem tco_one : opt.tco_one input folded.fx 0#usize folded.st = ok (input, folded.fx, folded.st) := by
  have resume := resume_run
  have convert := tco_run
  have hoist := hoist_run
  replay_sroa_example

theorem inline_run : opt.opt_inline_tco folded = ok folded := by
  have row := tco_one
  replay_sroa_example

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
