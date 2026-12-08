import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Decoder.InlineChunks
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Decoder.Opcodes

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096
open scoped BeamcProofs.Opt.FullPassSound.InlineAndTco.Evaluation

theorem codeEval :
    beam.parse_code codeChunk false =
      ok (.Ok (inlineBeamModule.code, inlineBeamModule.max_opcode,
        inlineBeamModule.label_count, inlineBeamModule.function_count,
        inlineBeamModule.code_format)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem moduleValid : beam.validate.validate_module inlineBeamModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
