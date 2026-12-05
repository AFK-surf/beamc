module
public import Aeneas

@[expose] public section

namespace BeamcCore.LowerRt

open Aeneas.Std

/-- Aeneas uses Lean's Option for Rust's Option. The extracted equality
reads the logical discriminant of the right operand in the None branch. -/
scoped instance {α : Type u} : Discriminant (Option α) Isize where
  read_discriminant
    | none => 0#isize
    | some _ => 1#isize

end BeamcCore.LowerRt
