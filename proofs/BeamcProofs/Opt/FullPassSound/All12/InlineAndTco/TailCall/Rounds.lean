import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.DriverSteps
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Epilogue
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Pre
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.PreStable
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Post
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Spec

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.OptimizerFixture (threeRounds singleStableRound)

theorem firstRound : opt.scalar_round prepared 0#u32 = ok stable := by
  have readyOne : prepared.p.functions.length = 1 := rfl
  have inside : (0#usize : Usize) < prepared.p.functions.len := by scalar_tac
  have settledOne : stable.p.functions.length = 1 := rfl
  have outside : ¬(1#usize : Usize) < stable.p.functions.len := by scalar_tac
  have step : opt.scalar_round_loop.body 0#u32 prepared 0#usize = ok (.cont (stable, 1#usize)) :=
    scalarStep (pre := stable) (middle := stable) inside preFirst rfl
      (ite_eq_right (by scalar_tac)) postStable rfl scalarNextZero
  exact scalarRoundFromEnd (scalarLoopNext step) outside (endStable 0#u32)

theorem roundsEval : opt.optimize_program_with_verify_loop prepared 0#u32 = ok stable := by
  have settled (round : U32) : opt.scalar_round stable round = ok stable :=
    singleStableRound _ _ rfl preStable (fun _ => specStable) postStable (endStable round)
  exact threeRounds firstRound (settled 1#u32) (settled 2#u32)

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
