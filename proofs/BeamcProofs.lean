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
import BeamcProofs.EncodeX86
import BeamcProofs.EncodeX86.Emitter
import BeamcProofs.Opt.NothrowSound
import BeamcProofs.Opt.FactsSound
import BeamcProofs.Opt.RegCheckSound
import BeamcProofs.Opt.RegCheckInterf
import BeamcProofs.Spec.Value
import BeamcProofs.Spec.BeamSpec
import BeamcProofs.Spec.SsaSpec
import BeamcProofs.Spec.MachSpec
import BeamcProofs.Frontend
