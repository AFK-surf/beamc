import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Decoder.InlineCode
import BeamcProofs.Opt.FullPassSound.All12.InlineAndTco.Decoder.TcoCode

namespace BeamcProofs.Opt.FullPassSound.InlineAndTco

open Aeneas Aeneas.Std Result beamc_core
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation

set_option maxHeartbeats 3000000
set_option cbv.maxSteps 4000000
set_option maxRecDepth 4096

attribute [local cbv_opaque] beam.validate.validate_module inlineBeamBytes tcoBeamBytes

open Lean Meta in
local cbv_simproc ↓ validateFixtureModule (beam.validate.validate_module _) := fun e => do
  for equation in [``Inline.moduleValid, ``TailCall.moduleValid] do
    let proof := mkConst equation
    let some (_, lhs, rhs) := (← inferType proof).eq? | continue
    if ← withTransparency .all (isDefEq lhs.appArg! e.appArg!) then
      return .step rhs proof
  return .rfl

/-- Decode the exact inline fixture by composing its chunk reads, code parser and validator. -/
theorem inlineBeamBytes_decode : beam.decode_module inlineBeamBytes = ok (.Ok inlineBeamModule) := by
  have hasImports : core.option.Option.is_none Inline.chunks.impt = false := rfl
  have hasExports : core.option.Option.is_none Inline.chunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some Inline.chunks.line = false := rfl
  have noLocals : beam.chunk_data inlineBeamBytes Inline.chunks.loct = ok none := rfl
  have parseLocals : beam.parse_exports none inlineBeamModule.atoms.deref =
      ok (.Ok inlineBeamModule.locals) := rfl
  simp only [beam.decode_module, beam.decode_module_raw, Inline.chunksEval, Inline.atomsEval, Inline.readCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false, Inline.codeEval,
    Inline.readExport, Inline.parseExports, noLocals, parseLocals, Inline.readImport, Inline.parseImports,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h
  all_goals
    cbv
    -- Reduce the successful validator continuation.
    cbv

/-- Decode the exact tco fixture by composing its chunk reads, code parser and validator. -/
theorem tcoBeamBytes_decode : beam.decode_module tcoBeamBytes = ok (.Ok tcoBeamModule) := by
  have hasImports : core.option.Option.is_none TailCall.chunks.impt = false := rfl
  have hasExports : core.option.Option.is_none TailCall.chunks.expt = false := rfl
  have noLineTable : core.option.Option.is_some TailCall.chunks.line = false := rfl
  have noLocals : beam.chunk_data tcoBeamBytes TailCall.chunks.loct = ok none := rfl
  have parseLocals : beam.parse_exports none tcoBeamModule.atoms.deref =
      ok (.Ok tcoBeamModule.locals) := rfl
  simp only [beam.decode_module, beam.decode_module_raw, TailCall.chunksEval, TailCall.atomsEval, TailCall.readCode,
    hasImports, hasExports, noLineTable, Bool.false_eq_true, ite_false, TailCall.codeEval,
    TailCall.readExport, TailCall.parseExports, noLocals, parseLocals, TailCall.readImport, TailCall.parseImports,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rcases System.Platform.numBits_eq with h | h
  all_goals
    cbv
    -- Reduce the successful validator continuation.
    cbv

end BeamcProofs.Opt.FullPassSound.InlineAndTco
