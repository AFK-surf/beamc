import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.Execution
import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.LocalCalls

namespace BeamcProofs.Sim.BeamToSsa

open Aeneas Aeneas.Std Result
open BeamcProofs.Frontend BeamcProofs.Opt.FullPassSound Spec FullMachine
open DecodeBridgeFixtures

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option maxRecDepth 4096
-- The fixtures evaluate `+`, whose term-size check compares against `2 ^ (64 * 65535)`.
set_option exponentiation.threshold 4194240

private def localCallsSource : FullBeam.Program :=
  (projectModule linkage localCallsModule []).get (by with_unfolding_all rfl)

private theorem localCallsProjection :
    projectModule linkage localCallsModule [] = some localCallsSource :=
  (Option.some_get _).symm

private def callFixture (atom : Nat) : Option (Trace × Option (Final ⊕ State Unit)) :=
  let optimized := optimize [foldPass, selfCopyPass, localTailCallPass, forwardBranchPass]
    (FullTrace.compile localCallsSource)
  runAtExport optimized 38 atom 32 ⟨pid, 10, #[], {}, ()⟩ [.int 40]

private def returnsInt (value : Int) : Option (Trace × Option (Final ⊕ State Unit)) :=
  some ([.evReturn (.int value)], some (.inl (.returned (.int value))))

private theorem ordinaryCall : callFixture 39 = returnsInt 43 := by with_unfolding_all rfl

private theorem tailCall : callFixture 40 = returnsInt 41 := by with_unfolding_all rfl

private theorem framedTailCall : callFixture 41 = returnsInt 42 := by with_unfolding_all rfl

/-- All three direct call opcodes reach the unexported function. The ordinary
call resumes at its return point and the tail calls use the optimized re-entry. -/
theorem local_calls_bytes_end_to_end :
    runOptimizedExports localCallsBytes 38 [39, 40, 41] (.int 40) =
      ok ([(43 : Int), 41, 42].map fun n =>
        some ([.evReturn (.int n)], some (.inl (.returned (.int n))))) := by
  simp only [runOptimizedExports, decodeToOptFullSsa, decodeToFullSsa, decodeToFullBeam,
    localCallsDecode, noLiterals localCallsModule rfl, localCallsProjection, bind_ok, Option.map_some]
  change ok [callFixture 39, callFixture 40, callFixture 41] =
    ok [returnsInt 43, returnsInt 41, returnsInt 42]
  rw [ordinaryCall, tailCall, framedTailCall]

end BeamcProofs.Sim.BeamToSsa
