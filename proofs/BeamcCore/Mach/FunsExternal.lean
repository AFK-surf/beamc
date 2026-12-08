module
public import Aeneas
@[expose] public section

open Aeneas.Std Result

/-- Rust's `Ord<bool>::cmp` orders `false` before `true`. -/
def Bool.Insts.CoreCmpOrd.cmp (left right : Bool) : Result Ordering :=
  ok (compare left right)

/-- Rust's `From<u8> for i32` zero-extends an unsigned byte into a signed 32-bit integer. -/
def I32.Insts.CoreConvertFromU8.from (b : U8) : Result I32 :=
  ok (UScalar.hcast .I32 b)

namespace BeamcCore.Mach

/-- Check all boolean inputs against the signed difference used by Rust's implementation. -/
theorem boolOrdMatchesRust (left right : Bool) :
    Bool.Insts.CoreCmpOrd.cmp left right =
      ok (compare (Int.ofNat left.toNat - Int.ofNat right.toNat) 0) := by
  cases left <;> cases right <;> rfl

end BeamcCore.Mach
