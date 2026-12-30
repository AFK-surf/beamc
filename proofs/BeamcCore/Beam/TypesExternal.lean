-- Models of the Rust standard-library types used by the extracted `beamc_core::beam` slice
-- that the Aeneas standard library does not model yet. These are *definitions* (no axioms).
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-- [alloc::string::FromUtf8Error]: the rejected bytes (Rust also keeps the `Utf8Error`
position, which `beamc-core` never inspects). -/
@[rust_type "alloc::string::FromUtf8Error"]
structure alloc.string.FromUtf8Error where
  bytes : alloc.vec.Vec Std.U8
