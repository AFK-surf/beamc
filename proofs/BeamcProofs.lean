/-
Root of the `beamc-core` correctness proofs (Phase 2). Every module imported here is built by
`lake build` and audited by `scripts/audit.sh` (no `sorry`, only the standard axioms).
-/
import BeamcProofs.ScalarEval
import BeamcProofs.BitDecode
import BeamcProofs.EmitCommon
import BeamcProofs.Abi
import BeamcProofs.EncodeAArch64
import BeamcProofs.EncodeAArch64.Emitter
import BeamcProofs.EncodeAArch64.Bitmask
import BeamcProofs.EncodeAArch64.MovImm
import BeamcProofs.EncodeAArch64.LeaAlu
import BeamcProofs.EncodeAArch64.Float
import BeamcProofs.EncodeX86
import BeamcProofs.EncodeX86.Emitter
import BeamcProofs.EncodeX86.Complete
import BeamcProofs.EncodeX86.Float
import BeamcProofs.EncodePatch
import BeamcProofs.Opt.NothrowSound
import BeamcProofs.Opt.FactsSound
import BeamcProofs.Opt.FactsCheckSound
import BeamcProofs.Opt.RegCheckSound
import BeamcProofs.Opt.RegCheckInterf
import BeamcProofs.Opt.RegCheckLiveness
import BeamcProofs.Opt.EscapeNoEscape
import BeamcProofs.Opt.EscapeReuse
import BeamcProofs.Opt.EscapeUnique
import BeamcProofs.Spec.Value
import BeamcProofs.Spec.BeamSpec
import BeamcProofs.Spec.SsaSpec
import BeamcProofs.Spec.MachSpec
import BeamcProofs.Sim.SsaToMach
import BeamcProofs.Frontend
import BeamcProofs.Frontend.DecodeParserFacts
import BeamcProofs.Frontend.DecodeSoundness
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.Ssa.VerifyReds
import BeamcProofs.Ssa.VerifyCert
import BeamcProofs.Ssa.VerifyEdges
import BeamcProofs.Ssa.VerifyWF
import BeamcProofs.Ssa.VerifyDom
-- Full BEAM reference translation and its forward simulation.
import BeamcProofs.Sim.BeamToSsa
import BeamcProofs.Sim.BeamToSsa.FullPreemption
import BeamcProofs.Sim.BeamToSsa.FullTraceExamples
import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples
import BeamcProofs.Sim.BeamToSsa.LegacyTrace
import BeamcProofs.Sim.MachToIsa.A64Program
import BeamcProofs.Sim.MachToIsa.X86Program
import BeamcProofs.Sim.MachToIsa.RedsBridge
import BeamcProofs.Sim.EndToEnd
import BeamcProofs.Opt.PassSound
import BeamcProofs.Opt.FullPassSound
