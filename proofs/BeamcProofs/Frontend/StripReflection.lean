/-
`META-REFLECT`: `compile_program` (`crates/beamc-core/src/lib.rs`) changes a decoded module only
through the extracted `beam::take_reflection_chunks` (`reflect` slice; module reflection then reads the module,
`ModuleReflection::from_parts(&module, ..)`). Its effect is exactly to empty the `Attr` and `CInf`
chunks and return their contents; `Top.take_reflection_chunks_strip` identifies it with
`Top.stripReflection`.
-/
import BeamcCore.Reflect.Funs

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Frontend
open beamc_core

theorem take_reflection_chunks_eq (m : beam.BeamModule) :
    BeamcCore.Reflect.beam.take_reflection_chunks m =
      ok ((m.attr_chunk, m.cinf_chunk),
        { m with attr_chunk := alloc.vec.Vec.new Std.U8, cinf_chunk := alloc.vec.Vec.new Std.U8 }) := by
  simp [BeamcCore.Reflect.beam.take_reflection_chunks, core.mem.replace]

end BeamcProofs.Frontend
