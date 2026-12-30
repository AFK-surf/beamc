import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.CallExecution
import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.RaiseExecution
import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.Arith
import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.Recv

namespace BeamcProofs.Sim.BeamToSsa

open Aeneas Aeneas.Std Result
open BeamcProofs.Frontend Spec FullMachine
open DecodeBridgeFixtures

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option maxRecDepth 4096
-- The fixtures evaluate `+`, whose term-size check compares against `2 ^ (64 * 65535)`.
set_option exponentiation.threshold 4194240

/-- The 148-byte OTP 29 module exports `arith:sum/2`. Its code contains
`gc_bif2` with `ImpT[0] = erlang:'+'/2`. -/
theorem arithmetic_bytes_end_to_end :
    runExport arithBytes 25 26 3 ⟨pid, 0, #[], {}, ()⟩ [.int 20, .int 22] =
      ok (some ([.evReturn (.int 42)], some (.inl (.returned (.int 42))))) := by
  simp only [runExport, decodeToFullSsa, decodeToFullBeam, arithDecode, noLiterals arithModule rfl, bind_ok]
  with_unfolding_all rfl

/-- The 148-byte OTP 29 module exports `recv:take/0`. Its loop skips the
first message, takes the second, and charges the backward edge. -/
theorem receive_bytes_end_to_end :
    let mailbox := (({} : Mailbox).enqueue false (.atom 32)).enqueue false (.atom 31)
    runExport recvBytes 29 30 16 ⟨pid, 0, #[], mailbox, ()⟩ [] =
      ok (some ([.evYield, .evRecv pid (.atom 31), .evReturn (.atom 31)],
        some (.inl (.returned (.atom 31))))) := by
  simp only [runExport, decodeToFullSsa, decodeToFullBeam, recvDecode, noLiterals recvModule rfl, bind_ok]
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa
