-- The production encoder's emitter state types that the validator's opaque items pass around
-- (see `FunsExternal.lean`): Lean `opaque` types, nothing is assumed about them.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-- [beamc_core::encode::aarch64::cold_moves::Sites] -/
opaque encode.aarch64.cold_moves.Sites : Type

/-- [beamc_core::encode::native::cold_copies::Sites] -/
opaque encode.native.cold_copies.Sites : Type

/-- [beamc_core::encode::native::flow::Flow] -/
opaque encode.native.flow.Flow : Type
