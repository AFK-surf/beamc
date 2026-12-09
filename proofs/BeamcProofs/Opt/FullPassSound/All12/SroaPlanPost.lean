import BeamcProofs.Opt.FullPassSound.All12.SroaPlanReplay

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample
open scoped BeamcProofs.Opt.FullPassSound.SroaPlanExample
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted

theorem post_wrapper : opt.scalar_post output prepared.fx 0#usize prepared.st = ok (output, prepared.fx, prepared.st) := by
  replay_sroa_example

theorem post_worker : opt.scalar_post output prepared.fx 1#usize prepared.st = ok (output, prepared.fx, prepared.st) := by
  replay_sroa_example

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
