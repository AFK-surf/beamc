import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.BeamFixtures
import BeamcProofs.Opt.FullPassSound.All12.AeneasFixtureEval
import BeamcCore.Beam.Funs

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

theorem chunksEval : beam.split_chunks inlineBeamBytes = ok (.Ok chunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem atomsEval :
    beam.parse_atoms inlineBeamBytes chunks = ok (.Ok inlineBeamModule.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readCode :
    beam.chunk_data inlineBeamBytes chunks.code = ok (some codeChunk) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readExport :
    beam.chunk_data inlineBeamBytes chunks.expt = ok (some exportChunk) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem parseExports :
    beam.parse_exports (some exportChunk) inlineBeamModule.atoms.deref =
      ok (.Ok inlineBeamModule.exports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readImport :
    beam.chunk_data inlineBeamBytes chunks.impt = ok (some importChunk) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem parseImports :
    beam.parse_imports (some importChunk) inlineBeamModule.atoms.deref =
      ok (.Ok inlineBeamModule.imports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco.Inline
