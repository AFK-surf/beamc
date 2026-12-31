-- The production encoder's emitter state types that the validator's opaque items pass around
-- (see `FunsExternal.lean`): Lean `opaque` types, nothing is assumed about them.
module
public import Aeneas
public import BeamcCore.Beam.TypesExternal
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-- [beamc_core::encode::aarch64::cold_moves::Sites] -/
opaque encode.aarch64.cold_moves.Sites : Type

/-- [beamc_core::encode::native::cold_copies::Sites] -/
opaque encode.native.cold_copies.Sites : Type

namespace BeamcCore.Verify

/-- [alloc::string::FromUtf8Error] (`encode::verify::objfile::elf_name`'s `String::from_utf8`):
the Beam slice's model, so both slices name one type. -/
abbrev alloc.string.FromUtf8Error := _root_.alloc.string.FromUtf8Error

end BeamcCore.Verify
