import BeamcProofs.Top.Rt.DecodeChunks

/-!
# The lift hop's witness: the external terms of `rt.beam`

Its `Meta`, `CInf` and `Attr` chunks are well-formed terms, and the attributes name no `on_load` and no `nifs`.
-/

namespace BeamcProofs.Top.Rt.Decode

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Top.Rt.Data (decoded)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxRecDepth 8192
set_option pp.maxSteps 500

private theorem metaTerm32 (bits : System.Platform.numBits = 32) :
    ∃ t, beam.etf.decode_etf decoded.meta_chunk.deref = ok (.Ok t) := ⟨_, by conv_lhs => cbv⟩

private theorem metaTerm64 (bits : System.Platform.numBits = 64) :
    ∃ t, beam.etf.decode_etf decoded.meta_chunk.deref = ok (.Ok t) := ⟨_, by conv_lhs => cbv⟩

theorem metaTerm : ∃ t, beam.etf.decode_etf decoded.meta_chunk.deref = ok (.Ok t) :=
  System.Platform.numBits_eq.elim metaTerm32 metaTerm64

private theorem cinfTerm32 (bits : System.Platform.numBits = 32) :
    ∃ t, beam.etf.decode_etf decoded.cinf_chunk.deref = ok (.Ok t) := ⟨_, by conv_lhs => cbv⟩

private theorem cinfTerm64 (bits : System.Platform.numBits = 64) :
    ∃ t, beam.etf.decode_etf decoded.cinf_chunk.deref = ok (.Ok t) := ⟨_, by conv_lhs => cbv⟩

theorem cinfTerm : ∃ t, beam.etf.decode_etf decoded.cinf_chunk.deref = ok (.Ok t) :=
  System.Platform.numBits_eq.elim cinfTerm32 cinfTerm64

theorem attributes :
    beam.scan_attributes decoded.attr_chunk.deref decoded.atoms.deref = ok (.Ok (none, decoded.nifs)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem noOnLoad : beam.code_on_load decoded.code.deref = ok decoded.on_load := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Top.Rt.Decode
