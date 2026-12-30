import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.DriverSteps
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Epilogue
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PreFirst
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PreMain
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PreHelperFirst
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PreHelper
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PostFirst
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PostHelperFirst
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PostStable
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.PostHelperStable
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.Spec

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.OptimizerFixture (threeRounds)

private theorem positions (run : opt.OptRun) (two : run.p.functions.length = 2) :
    (0#usize : Usize) < run.p.functions.len ∧ (1#usize : Usize) < run.p.functions.len ∧
      ¬(2#usize : Usize) < run.p.functions.len := by
  exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

private theorem roundZero : opt.scalar_round prepared 0#u32 = ok collapsed := by
  have first : opt.scalar_round_loop.body 0#u32 prepared 0#usize = ok (.cont (collapsed, 1#usize)) :=
    scalarStep (pre := collapsed) (middle := collapsed)
      (positions prepared rfl).1 preFirst rfl (ite_eq_right (by scalar_tac))
      postMainFirst rfl scalarNextZero
  have second : opt.scalar_round_loop.body 0#u32 collapsed 1#usize = ok (.cont (collapsed, 2#usize)) :=
    scalarStep (pre := collapsed) (middle := collapsed)
      (positions collapsed rfl).2.1 preHelperFirst rfl (ite_eq_right (by scalar_tac))
      postHelperFirst rfl scalarNextOne
  exact scalarRoundFromEnd ((scalarLoopNext first).trans (scalarLoopNext second))
    (positions collapsed rfl).2.2 endFirst

private theorem roundOne : opt.scalar_round collapsed 1#u32 = ok stable := by
  have first : opt.scalar_round_loop.body 1#u32 collapsed 0#usize = ok (.cont (stable, 1#usize)) :=
    scalarStep (pre := stable) (middle := stable)
      (positions collapsed rfl).1 preMainNext rfl (by simpa only [ite_eq_left rfl, ite_true] using specMain)
      postMainStable rfl scalarNextZero
  have second : opt.scalar_round_loop.body 1#u32 stable 1#usize = ok (.cont (stable, 2#usize)) :=
    scalarStep (pre := stable) (middle := stable)
      (positions stable rfl).2.1 preHelperStable rfl (by simpa only [ite_eq_left rfl, ite_true] using specHelper)
      postHelperStable rfl scalarNextOne
  exact scalarRoundFromEnd ((scalarLoopNext first).trans (scalarLoopNext second))
    (positions stable rfl).2.2 (endStable 1#u32)

private theorem roundTwo : opt.scalar_round stable 2#u32 = ok stable := by
  have first : opt.scalar_round_loop.body 2#u32 stable 0#usize = ok (.cont (stable, 1#usize)) :=
    scalarStep (pre := stable) (middle := stable)
      (positions stable rfl).1 preMainStable rfl (ite_eq_right (by scalar_tac))
      postMainStable rfl scalarNextZero
  have second : opt.scalar_round_loop.body 2#u32 stable 1#usize = ok (.cont (stable, 2#usize)) :=
    scalarStep (pre := stable) (middle := stable)
      (positions stable rfl).2.1 preHelperStable rfl (ite_eq_right (by scalar_tac))
      postHelperStable rfl scalarNextOne
  exact scalarRoundFromEnd ((scalarLoopNext first).trans (scalarLoopNext second))
    (positions stable rfl).2.2 (endStable 2#u32)

theorem roundsEval : opt.optimize_program_with_verify_loop prepared 0#u32 = ok stable :=
  threeRounds roundZero roundOne roundTwo

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
