import BeamcProofs.CertCheck.Eval
import BeamcProofs.Ssa.VerifyCommon

/-!
# Evaluating the checker from `Arena.new` (R10, evaluation support; V2)

`check_function_cut` starts from `Arena.new`, whose hash table has 1024 slots: `cbv` must not write it out. `tabOf cells`
is that table as a list of its written slots, the last write first. `cbv` keeps `tabOf` folded and uses these rules
(scoped to this namespace):

* `new_eq`: `Arena.new` is the empty arena over `tabOf []`;
* `readTab`: a read at slot `i` is `look cells i`;
* `writeTab`: a write at slot `i` puts `(i, v)` in front;
* `valTab`, `lenSlots`: the table has 1024 slots.

They do not depend on the program, and a probe past a taken slot is evaluated as any other read. They do not cover
`Arena.grow`, which starts at 512 nodes.
-/

namespace BeamcProofs.CertCheck.ArenaTab

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core

/-- The value of slot `k`: its last write, or `NONE`. -/
def look : List (Nat × Std.U32) → Nat → Std.U32
  | [], _ => ssa_sym.sym.NONE
  | (j, v) :: rest, k => if j = k then v else look rest k

/-- The 1024-slot table with the writes `cells`, the last first. -/
def tabOf (cells : List (Nat × Std.U32)) : alloc.vec.Vec Std.U32 :=
  alloc.vec.Vec.from ((List.range 1024).map (look cells)) (by
    rw [List.length_map, List.length_range]; scalar_tac)

theorem tabOf_val (cells : List (Nat × Std.U32)) : (tabOf cells).val = (List.range 1024).map (look cells) :=
  alloc.vec.Vec.from_val _ _

theorem tabOf_length (cells : List (Nat × Std.U32)) : (tabOf cells).val.length = 1024 := by
  rw [tabOf_val, List.length_map, List.length_range]

theorem index_at {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e, h]

/-- A read or a write outside the table, kept folded. The evaluated runs have none. -/
def outRead (cells : List (Nat × Std.U32)) (i : Std.Usize) : Result Std.U32 :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) (tabOf cells) i

@[inherit_doc outRead]
def outWrite (cells : List (Nat × Std.U32)) (i : Std.Usize) :
    Result (Std.U32 × (Std.U32 → alloc.vec.Vec Std.U32)) :=
  alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) (tabOf cells) i

@[scoped cbv_eval] theorem readTab (cells : List (Nat × Std.U32)) (i : Std.Usize) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) (tabOf cells) i =
      if i.val < 1024 then ok (look cells i.val) else outRead cells i := by
  split
  · rename_i h
    exact index_at (by
      rw [tabOf_val, List.getElem?_map, List.getElem?_range h]
      rfl)
  · rfl

@[scoped cbv_eval] theorem writeTab (cells : List (Nat × Std.U32)) (i : Std.Usize) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) (tabOf cells) i =
      if i.val < 1024 then ok (look cells i.val, fun v => tabOf ((i.val, v) :: cells)) else outWrite cells i := by
  split
  · rename_i h
    have r := readTab cells i
    rw [ite_eq_left h, alloc.vec.Vec.index_slice_index] at r
    rw [alloc.vec.Vec.index_mut_slice_index]
    unfold alloc.vec.Vec.index_mut_usize
    rw [r]
    change Std.bind (ok _) _ = _
    rw [bind_ok]
    apply congrArg (fun set : Std.U32 → alloc.vec.Vec Std.U32 => ok (look cells i.val, set))
    funext v
    apply alloc.vec.Vec.ext
    have e : ((tabOf cells).set i v).val = (tabOf cells).val.set i.val v := by simp
    rw [e, tabOf_val, tabOf_val]
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp only [List.getElem_set, List.getElem_map, List.getElem_range]
      rfl
  · rfl

/-- The table's slots, kept folded: only their number is read outside `readTab` and `writeTab`. -/
def slotsOf (cells : List (Nat × Std.U32)) : List Std.U32 := (List.range 1024).map (look cells)

/-- `Vec.len` is reducible: `cbv` meets its unfolding, `(tabOf cells).val.length`. -/
@[scoped cbv_eval] theorem valTab (cells : List (Nat × Std.U32)) :
    alloc.vec.Vec.val (tabOf cells) = slotsOf cells := tabOf_val cells

@[scoped cbv_eval] theorem lenSlots (cells : List (Nat × Std.U32)) : List.length (slotsOf cells) = 1024 := by
  unfold slotsOf
  rw [List.length_map, List.length_range]

theorem resize_nil {α : Type} (m : Nat) (x : α) : ([] : List α).resize m x = List.replicate m x := by
  simp [List.resize]

/-- A resize of the empty vector to 1024 slots. -/
theorem resize_new (n : Std.Usize) (hn : n.val = 1024) :
    alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n ssa_sym.sym.NONE = ok (tabOf []) := by
  have hlen : (alloc.vec.Vec.new Std.U32).length = 0 := rfl
  have hval : (alloc.vec.Vec.new Std.U32).val = [] := rfl
  unfold alloc.vec.Vec.resize
  simp only [hlen, Nat.not_lt_zero, ↓reduceIte, Bind.bind, bind_ok]
  apply congrArg ok
  apply alloc.vec.Vec.ext
  rw [tabOf_val, show look [] = Function.const Nat ssa_sym.sym.NONE from funext fun _ => rfl, List.map_const,
    List.length_range]
  simp only [alloc.vec.Vec.from_val, hval, hn]
  exact resize_nil 1024 ssa_sym.sym.NONE

/-- **`Arena.new`** is the empty arena over the folded table. -/
@[scoped cbv_eval] theorem new_eq : ssa_sym.sym.Arena.new =
    ok { nodes := alloc.vec.Vec.new _, table := tabOf [], fresh := 0#u32, overflow := false } := by
  unfold ssa_sym.sym.Arena.new
  rw [resize_new 1024#usize (by scalar_tac)]
  rw [bind_ok]

attribute [scoped cbv_opaque] tabOf slotsOf outRead outWrite ssa_sym.sym.Arena.new

end BeamcProofs.CertCheck.ArenaTab
