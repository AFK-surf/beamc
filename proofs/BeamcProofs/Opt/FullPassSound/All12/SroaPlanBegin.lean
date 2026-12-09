import BeamcProofs.Opt.FullPassSound.All12.SroaPlanReplay

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample
open scoped BeamcProofs.Opt.FullPassSound.SroaPlanExample
open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted

theorem begin_run : opt.opt_begin_checked input plan = ok begun := by
  replay_sroa_example

theorem prepare_run : opt.opt_prepare_rounds replaced = ok prepared := by
  replay_sroa_example

theorem rounds_enabled : opt.rounds_enabled prepared = ok true := by
  have skip : opt.skip prepared = ok false := rfl
  simp only [opt.rounds_enabled, skip, bind_ok]
  rfl

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
