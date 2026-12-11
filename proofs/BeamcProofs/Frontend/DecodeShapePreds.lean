/-
What each operand-shape predicate of `validate::check_loader_shape`
(`crates/beamc-core/src/beam/validate.rs`) guarantees when it returns `true`.
-/
import BeamcProofs.Frontend.DecodeShapes

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

/-- A successful `Vec` index reads the list. -/
theorem vec_index_some {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    alloc.vec.Vec.getElem?_Nat_eq] at h
  rcases hx : v.val[i.val]? with _ | y
  · rw [hx] at h; simp at h
  · rw [hx] at h; exact congrArg some (Result.ok_injective h)

/-- `check_loader_shape` accepts an instruction only if each of its eight predicates does. -/
theorem check_loader_shape_parts {ins : BeamInstr}
    (h : beam.validate.check_loader_shape ins = ok (.Ok ())) :
    beam.validate.tagged_tuple_arity_ok ins = ok true ∧
    beam.validate.native_record_source_ok ins = ok true ∧
    beam.validate.record_scope_ok ins = ok true ∧
    beam.validate.heap_need_ok ins = ok true ∧
    beam.validate.type_test_fail_label_ok ins = ok true ∧
    beam.validate.trim_ok ins = ok true ∧
    beam.validate.init_yregs_ok ins = ok true ∧
    beam.validate.select_ok ins = ok true := by
  unfold beam.validate.check_loader_shape at h
  obtain ⟨b0, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t0
  subst t0
  obtain ⟨b1, hb1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t1
  subst t1
  obtain ⟨b2, hb2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t2
  subst t2
  obtain ⟨b3, hb3, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t3
  subst t3
  obtain ⟨b4, hb4, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t4
  subst t4
  obtain ⟨b5, hb5, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t5
  subst t5
  obtain ⟨b6, hb6, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t6
  subst t6
  obtain ⟨b7, hb7, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t7
  subst t7
  exact ⟨hb, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩

/-- `is_tagged_tuple` (159) has a nonzero arity. -/
theorem tagged_tuple_arity_ok_true {ins : BeamInstr}
    (h : beam.validate.tagged_tuple_arity_ok ins = ok true) (op : ins.opcode.val = 159) :
    ∀ a, ins.args.val[2]? = some (.Unsigned a) → a.val ≠ 0 := by
  intro a ha
  unfold beam.validate.tagged_tuple_arity_ok at h
  have : (ins.opcode != 159#u16) = false := by
    simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by simpa using op)
  rw [this] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨ba, hba, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have : ins.args.val[2]? = some ba := by simpa using vec_index_some hba
  rw [ha] at this
  cases (Option.some.inj this)
  intro z
  have : a = 0#u64 := UScalar.eq_of_val_eq (by simpa using z)
  subst this
  first
    | (have h2 : false = true := Result.ok_injective h; cases h2)
    | (revert h; decide)

/-- A type test branches to a nonzero label. -/
theorem type_test_fail_label_ok_true {ins : BeamInstr}
    (h : beam.validate.type_test_fail_label_ok ins = ok true)
    (test : beam.validate.is_type_test ins.opcode = ok true) :
    ∀ l, ins.args.val[0]? = some (.Label l) → l.val ≠ 0 := by
  intro l hl
  unfold beam.validate.type_test_fail_label_ok at h
  obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rw [test] at hb
  cases Result.ok_injective hb
  simp only [↓reduceIte] at h
  obtain ⟨ba, hba, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have : ins.args.val[0]? = some ba := by simpa using vec_index_some hba
  rw [hl] at this
  cases (Option.some.inj this)
  intro z
  have : l = 0#u32 := UScalar.eq_of_val_eq (by simpa using z)
  subst this
  first
    | (have h2 : false = true := Result.ok_injective h; cases h2)
    | (revert h; decide)

end BeamcProofs.Frontend
