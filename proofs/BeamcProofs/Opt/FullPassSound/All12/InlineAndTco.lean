import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Decoder.DecodeFixtures
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Encoding
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.Setup
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.Fold
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.Apply
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.Prepared
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.Rounds
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Inline.Finish
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Setup
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Apply
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Prepared
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Rounds
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.TailCall.Finish
import BeamcProofs.Frontend.DecodeTables

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Frontend (Linkage)
open BeamcProofs.Opt.FullPassSound.OptimizerFixture
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (emptyProgramWitness)

/-- Link `m:main/1` and `m:helper/1` at the fixture's atom indices. -/
def inlineLinkage : Linkage :=
  { names := inlineAtomTable.val
    builtin := fun _ _ _ => false }

/-- Link the self-tail-recursive `m:loop/1` at the fixture's atom indices. -/
def tcoLinkage : Linkage :=
  { names := tcoAtomTable.val
    builtin := fun _ _ _ => false }

/-- The production optimizer inlines `m:helper/1` and returns the exact adoption counters. -/
theorem inlineOpt_withStats_eval :
    opt.optimize_program_with_stats inlineBeforeProg inlineWitness =
      ok (core.result.Result.Ok (inlineAfterProg, inlineExpectedStats)) := by
  have foldCheck : opt.opt_checkpoint Inline.folded = ok Inline.folded :=
    checkpointOfCheck Inline.checkInput
  have inlineCheck : opt.opt_checkpoint Inline.inlined = ok Inline.inlined :=
    checkpointOfCheck Inline.checkInlined
  have active : opt.rounds_enabled Inline.prepared = ok true := by
    have skip : opt.skip Inline.prepared = ok false := rfl
    simp [opt.rounds_enabled, skip, bind_ok]
  exact optimizeProgramOfStages Inline.checkInput Inline.beginEval Inline.foldEval foldCheck
    Inline.inlineEval inlineCheck Inline.replaceEval inlineCheck Inline.prepareEval
    active Inline.roundsEval Inline.finishEval

theorem inlineOpt_eval : opt.optimize_program inlineBeforeProg inlineWitness =
    ok (core.result.Result.Ok inlineAfterProg) := by
  simp [opt.optimize_program, inlineOpt_withStats_eval, bind_ok]

/-- The production optimizer converts the self-tail call and returns the exact adoption counters. -/
theorem tcoOpt_withStats_eval :
    opt.optimize_program_with_stats tcoBeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (tcoAfterProg, tcoExpectedStats)) := by
  have foldCheck : opt.opt_checkpoint TailCall.folded = ok TailCall.folded :=
    checkpointOfCheck TailCall.checkInput
  have tcoCheck : opt.opt_checkpoint TailCall.converted = ok TailCall.converted :=
    checkpointOfCheck TailCall.checkConverted
  have active : opt.rounds_enabled TailCall.prepared = ok true := by
    have skip : opt.skip TailCall.prepared = ok false := rfl
    simp [opt.rounds_enabled, skip, bind_ok]
  exact optimizeProgramOfStages TailCall.checkInput TailCall.beginEval TailCall.foldEval foldCheck
    TailCall.tcoEval tcoCheck TailCall.replaceEval tcoCheck TailCall.prepareEval
    active TailCall.roundsEval TailCall.finishEval

theorem tcoOpt_eval : opt.optimize_program tcoBeforeProg emptyProgramWitness =
    ok (core.result.Result.Ok tcoAfterProg) := by
  simp [opt.optimize_program, tcoOpt_withStats_eval, bind_ok]

end BeamcProofs.Opt.FullPassSound.InlineAndTco
