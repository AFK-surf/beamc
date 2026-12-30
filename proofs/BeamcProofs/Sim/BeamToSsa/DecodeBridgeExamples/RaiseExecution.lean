import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.Execution
import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.Reraise

namespace BeamcProofs.Sim.BeamToSsa

open Aeneas Aeneas.Std Result
open BeamcProofs.Frontend BeamcProofs.Opt.FullPassSound Spec FullMachine
open DecodeBridgeFixtures

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option maxRecDepth 4096

private def reraiseSource : FullBeam.Program :=
  (projectModule linkage reraiseModule []).get (by with_unfolding_all rfl)

private theorem reraiseProjection :
    projectModule linkage reraiseModule [] = some reraiseSource :=
  (Option.some_get _).symm

private def raiseFixture (atom : Nat) : Option (Trace × Option (Final ⊕ State Unit)) :=
  let optimized := optimize [foldPass, selfCopyPass, localTailCallPass, forwardBranchPass]
    (FullTrace.compile reraiseSource)
  runAtExport optimized 45 atom 32 ⟨pid, 10, #[], {}, ()⟩ [.int 42]

private def expectedRaise : Option (Trace × Option (Final ⊕ State Unit)) :=
  let reason := FullVal.int 42
  let exc : Exception := ⟨.throw, reason, .cons (.int 17) .nil⟩
  some ([.evBif none 27 22 [reason] (.raised exc), .evExit exc], some (.inl (.exited exc)))

private theorem dynamicRaise : raiseFixture 46 = expectedRaise := by with_unfolding_all rfl

private theorem rawRaise : raiseFixture 47 = expectedRaise := by with_unfolding_all rfl

/-- Both bytecode paths rethrow the original class, reason and trace handed
back by the runtime environment when it handles `erlang:throw/1`. -/
theorem reraise_bytes_end_to_end :
    let reason := FullVal.int 42
    let exc : Exception := ⟨.throw, reason, .cons (.int 17) .nil⟩
    let expected : Option (Trace × Option (Final ⊕ State Unit)) :=
      some ([.evBif none 27 22 [reason] (.raised exc), .evExit exc], some (.inl (.exited exc)))
    runOptimizedExports reraiseBytes 45 [46, 47] reason = ok [expected, expected] := by
  simp only [runOptimizedExports, decodeToOptFullSsa, decodeToFullSsa, decodeToFullBeam,
    reraiseDecode, noLiterals reraiseModule rfl, reraiseProjection, bind_ok, Option.map_some]
  change ok [raiseFixture 46, raiseFixture 47] = ok [expectedRaise, expectedRaise]
  rw [dynamicRaise, rawRaise]

end BeamcProofs.Sim.BeamToSsa
