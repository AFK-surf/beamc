import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Decoder.TcoChunks
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Decoder.Opcodes

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 4000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096
open scoped BeamcProofs.Opt.FullPassSound.InlineAndTco.Evaluation

theorem codeEval :
    beam.parse_code codeChunk false =
      ok (.Ok (tcoBeamModule.code, tcoBeamModule.max_opcode,
        tcoBeamModule.label_count, tcoBeamModule.function_count,
        tcoBeamModule.code_format)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem moduleValid : beam.validate.validate_module tcoBeamModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.TailCall
