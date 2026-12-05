module
public import Aeneas
public import Init.Data.Order.Ord

@[expose] public section

namespace BeamcCore.LowerRt.LiteralPlacementModel

open Aeneas.Std Result

attribute [local instance] lexOrd

abbrev Move := Usize × Usize × U32 × U32

/-- The planner clears a scratch vector of scalar SSA value IDs. -/
def clearUses (_ : alloc.vec.Vec U32) : Result (alloc.vec.Vec U32) :=
  ok (alloc.vec.Vec.new U32)

/-- Iterating a shared vector visits the same slice as its shared iterator. -/
def iterVec (v : alloc.vec.Vec α) : Result (core.slice.iter.Iter α) :=
  core.slice.Slice.iter v.deref

def moveKey (move : Move) : Nat × Nat × Nat × Nat :=
  (move.1.val, move.2.1.val, move.2.2.1.val, move.2.2.2.val)

def moveLE (a b : Move) : Bool :=
  (compare (moveKey a) (moveKey b)).isLE

/-- The planner sorts unsigned tuples by Rust's lexicographic Ord. Sorting
stability makes no difference because tuples with the same key are equal. -/
def sortMoves (slice : Slice Move) : Result (Slice Move) :=
  ok (Slice.from (slice.val.mergeSort moveLE)
    (by rw [List.length_mergeSort]; exact slice.property))

theorem sortMoves_permutation {input output : Slice Move}
    (run : sortMoves input = ok output) : output.val.Perm input.val := by
  cases Result.ok_injective run
  rw [Slice.from_val]
  exact List.mergeSort_perm _ _

theorem sortMoves_ordered {input output : Slice Move}
    (run : sortMoves input = ok output) :
    output.val.Pairwise (fun a b => moveLE a b) := by
  cases Result.ok_injective run
  rw [Slice.from_val]
  apply List.pairwise_mergeSort
  · intro a b c ab bc
    exact Std.TransOrd.isLE_trans (a := moveKey a) (b := moveKey b) (c := moveKey c) ab bc
  · intro a b
    unfold moveLE
    rw [← Std.OrientedCmp.isGE_eq_isLE (cmp := compare) (a := moveKey a) (b := moveKey b)]
    cases compare (moveKey a) (moveKey b) <;> rfl

end BeamcCore.LowerRt.LiteralPlacementModel
