module
public import Aeneas
@[expose] public section

open Aeneas.Std Result

/-- Rust's `Ord<bool>::cmp` orders `false` before `true`. -/
def Bool.Insts.CoreCmpOrd.cmp (left right : Bool) : Result Ordering :=
  ok (compare left right)

namespace BeamcCore.Mach

/-- Check all boolean inputs against the signed difference used by Rust's implementation. -/
theorem boolOrdMatchesRust (left right : Bool) :
    Bool.Insts.CoreCmpOrd.cmp left right =
      ok (compare (Int.ofNat left.toNat - Int.ofNat right.toNat) 0) := by
  cases left <;> cases right <;> rfl

end BeamcCore.Mach
