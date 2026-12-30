import BeamcProofs.Opt.FullPassSound.All12.ArithmeticDecodeChunks
import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode

namespace BeamcProofs.Opt.FullPassSound.ProductionDriverStages

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
open scoped BeamcProofs.Opt.FullPassSound.WitnessDecode

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

theorem arithConstCodeEval :
    beam.parse_code arithConstCodeChunk false =
      ok (.Ok (arithConstBeamModule.code, arithConstBeamModule.max_opcode,
        arithConstBeamModule.label_count, arithConstBeamModule.function_count,
        arithConstBeamModule.code_format)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem arithConstModuleValid : beam.validate.validate_module arithConstBeamModule = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.ProductionDriverStages
