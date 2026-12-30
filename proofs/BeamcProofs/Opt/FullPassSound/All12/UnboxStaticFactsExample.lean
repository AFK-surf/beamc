import BeamcProofs.Opt.Extracted.UnboxIntsWitness
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval

namespace BeamcProofs.Opt.FullPassSound.UnboxStaticExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.Extracted.UnboxScalar
open scoped OptimizerFixture.Evaluation

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option cbv.maxSteps 1000000

private def vector (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α := alloc.vec.Vec.from xs fits

def witnesses : Slice witness.FuncFactsWitness := (vector []).deref

def initialFacts : opt.facts.Facts :=
  { intPhiFacts with
    rets := vector [vector [.Any]]
    exec := vector [⟨vector [3#u64]⟩]
    accepted := ⟨vector [0#u64]⟩ }

def updatedFacts : opt.facts.Facts := { initialFacts with vals := intPhiNextFacts.vals }

theorem checked_facts : opt.facts.check intPhiProg witnesses = ok initialFacts := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem before_verified : ssa.verify.verify_code intPhiFn = ok 0#u8 := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

theorem program_verified : opt.wf.check_program intPhiProg = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv

end BeamcProofs.Opt.FullPassSound.UnboxStaticExample
