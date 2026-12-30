import BeamcProofs.Sim.BeamToSsa.DecodeBridgeExamples.FixtureDecode
import BeamcProofs.Top.Rt.Data

/-!
# The lift hop's witness: the chunks of `rt.beam`

Every chunk read and table parse of `beam::decode_module_raw` on the bytes of `rt.beam`, but the code
(`Top/Rt/DecodeCode.lean`).
-/

namespace BeamcProofs.Top.Rt.Decode

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Top.Rt.Data (raw decoded)
open BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures (fixtureSlice)
open scoped BeamcProofs.Opt.FullPassSound.OptimizerFixture.Evaluation
  BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures
  BeamcProofs.Sim.BeamToSsa.DecodeBridgeFixtures.ReadByte

set_option maxHeartbeats 3000000
set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxRecDepth 8192
set_option pp.maxSteps 500
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

def chunks : beam.RawChunks where
  atu8 := some (20#usize, 51#usize)
  atom := none
  code := some (80#usize, 125#usize)
  impt := some (224#usize, 28#usize)
  expt := some (260#usize, 40#usize)
  loct := some (364#usize, 16#usize)
  funt := none
  strt := some (216#usize, 0#usize)
  litt := none
  line := some (548#usize, 23#usize)
  recs := none
  «meta» := some (308#usize, 45#usize)
  attr := some (388#usize, 39#usize)
  cinf := some (436#usize, 27#usize)
  type_ := some (580#usize, 10#usize)

/-- `rt`. -/
def rtName : Str := Slice.from [114#u8, 116#u8] (by scalar_tac)

theorem split : beam.split_chunks raw = ok (.Ok chunks) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem atoms : beam.parse_atoms raw chunks = ok (.Ok decoded.atoms) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-! ## The chunk reads -/

theorem readCode : beam.chunk_data raw chunks.code = ok (some (fixtureSlice raw 80 125)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readExports : beam.chunk_data raw chunks.expt = ok (some (fixtureSlice raw 260 40)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readLocals : beam.chunk_data raw chunks.loct = ok (some (fixtureSlice raw 364 16)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readImports : beam.chunk_data raw chunks.impt = ok (some (fixtureSlice raw 224 28)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readLines : beam.chunk_data raw chunks.line = ok (some (fixtureSlice raw 548 23)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readMeta : beam.chunk_data raw chunks.meta = ok (some (fixtureSlice raw 308 45)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readAttr : beam.chunk_data raw chunks.attr = ok (some (fixtureSlice raw 388 39)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readCinf : beam.chunk_data raw chunks.cinf = ok (some (fixtureSlice raw 436 27)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readTypes : beam.chunk_data raw chunks.type_ = ok (some (fixtureSlice raw 580 10)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readStrings : beam.chunk_data raw chunks.strt = ok (some (fixtureSlice raw 216 0)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem readFuns : beam.chunk_data raw chunks.funt = ok none := rfl

theorem readLiterals : beam.chunk_data raw chunks.litt = ok none := rfl

theorem readRecords : beam.chunk_data raw chunks.recs = ok none := rfl

/-! ## The tables -/

theorem parseExports :
    beam.parse_exports (some (fixtureSlice raw 260 40)) decoded.atoms.deref = ok (.Ok decoded.exports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem parseLocals :
    beam.parse_exports (some (fixtureSlice raw 364 16)) decoded.atoms.deref = ok (.Ok decoded.locals) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem parseImports :
    beam.parse_imports (some (fixtureSlice raw 224 28)) decoded.atoms.deref = ok (.Ok decoded.imports) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem parseFuns : beam.parse_funs none decoded.atoms.deref = ok (.Ok decoded.funs) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem parseLiterals : beam.parse_literals none = ok (.Ok decoded.literals) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem parseRecords : beam.parse_records none decoded.atoms.deref = ok (.Ok decoded.records) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem nameAt :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice String) decoded.atoms 0#usize = ok decoded.name := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem nameText : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref decoded.name = ok rtName := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem nameCopy : alloc.string.String.Insts.CoreCloneClone.clone decoded.name = ok decoded.name := rfl

theorem parseLines :
    beam.parse_lines (some (fixtureSlice raw 548 23)) rtName = ok (.Ok (decoded.lines, decoded.line_files)) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-! ## The chunks kept as bytes -/

theorem metaBytes : beam.to_vec (some (fixtureSlice raw 308 45)) = ok decoded.meta_chunk := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem attrBytes : beam.to_vec (some (fixtureSlice raw 388 39)) = ok decoded.attr_chunk := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem cinfBytes : beam.to_vec (some (fixtureSlice raw 436 27)) = ok decoded.cinf_chunk := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem typeBytes : beam.to_vec (some (fixtureSlice raw 580 10)) = ok decoded.type_chunk := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem stringBytes : beam.to_vec (some (fixtureSlice raw 216 0)) = ok decoded.strings := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem metaSome : alloc.vec.Vec.is_empty decoded.meta_chunk = ok false := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

theorem cinfSome : alloc.vec.Vec.is_empty decoded.cinf_chunk = ok false := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end BeamcProofs.Top.Rt.Decode
