-- Use the same byte-wise string equality model as the extracted BEAM frontend.
module
public import BeamcCore.Beam.FunsExternal
@[expose] public section

open Aeneas.Std

namespace BeamcCore.Opt

def alloc.string.String.Insts.CoreCmpPartialEqStr.eq (text : String) (literal : Str) :
    Result Bool :=
  _root_.alloc.string.String.Insts.CoreCmpPartialEqStr.eq text literal

def alloc.string.String.Insts.CoreCmpPartialEqStr.ne (text : String) (literal : Str) :
    Result Bool :=
  Result.ok (!(beamc_core.utf8Bytes text == literal.val))

/-- Rust's bool inequality. -/
def Bool.Insts.CoreCmpPartialEqBool.ne (x y : Bool) : Result Bool :=
  Result.ok (x != y)

end BeamcCore.Opt
