import BeamcProofs.Opt.FullPassSound.All12.SroaPlanReplay

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open scoped BeamcProofs.Opt.FullPassSound.SroaPlanExample
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted

theorem sroa_run : opt.opt_sroa_dualabi folded plan = ok replaced := by
  replay_sroa_example


end BeamcProofs.Opt.FullPassSound.SroaPlanExample
