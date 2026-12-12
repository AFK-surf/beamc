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

/-- `check_loader_shape` accepts an instruction only if each of its nine predicates does. -/
theorem check_loader_shape_parts {m : BeamModule} {ins : BeamInstr}
    (h : beam.validate.check_loader_shape m ins = ok (.Ok ())) :
    beam.validate.tagged_tuple_arity_ok ins = ok true ∧
    beam.validate.native_record_source_ok ins = ok true ∧
    beam.validate.record_scope_ok ins = ok true ∧
    beam.validate.heap_need_ok ins = ok true ∧
    beam.validate.type_test_fail_label_ok ins = ok true ∧
    beam.validate.trim_ok ins = ok true ∧
    beam.validate.init_yregs_ok ins = ok true ∧
    beam.validate.grouped_list_ok ins = ok true ∧
    beam.validate.put_record_ok m ins = ok true := by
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
  obtain ⟨b8, hb8, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  rotate_left
  · repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  rename_i t8
  subst t8
  exact ⟨hb, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩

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


/-! ### Grouped list operands and `put_record` -/

private theorem spec_ok_of {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- A list operand read in groups of `g` (`grouped_list_operand`) has no partial last group. -/
theorem grouped_list_ok_true {ins : BeamInstr} (h : beam.validate.grouped_list_ok ins = ok true)
    {pos g : Usize} (hg : beam.validate.grouped_list_operand ins.opcode = ok (pos, g))
    (g0 : g.val ≠ 0) :
    ∀ l, ins.args.val[pos.val]? = some (.List l) → l.val.length % g.val = 0 := by
  intro l hl
  have hne : ¬ g = 0#usize := fun e => g0 (by rw [e]; rfl)
  unfold beam.validate.grouped_list_ok at h
  obtain ⟨⟨p, gg⟩, hpg, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rw [hg] at hpg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpg)
  change (if g = 0#usize then ok true else _) = ok true at h
  rw [if_neg hne] at h
  obtain ⟨ba, hba, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rw [show ins.args.val[pos.val]? = some ba by simpa using vec_index_some hba] at hl
  cases Option.some.inj hl
  dsimp only at h
  obtain ⟨z, hz, zv⟩ := spec_ok_of (Usize.rem_spec (alloc.vec.Vec.len l) (y := g) g0)
  rw [hz] at h
  obtain ⟨z', hz', h⟩ := (bind_tc_ok_iff _ _ _).mp h
  cases Result.ok_injective hz'
  have e : z = 0#usize := by simpa using Result.ok_injective h
  subst e
  simpa using zv.symm

/-- The `put_record` row of `grouped_list_operand`: `Updates` (operand 5) in pairs. -/
theorem grouped_list_operand_put_record {op : U16} (h : op.val = 189) :
    beam.validate.grouped_list_operand op = ok (5#usize, 2#usize) := by
  have e : op = 189#u16 := UScalar.eq_of_val_eq (by simpa using h)
  subst e
  unfold beam.validate.grouped_list_operand
  simp [beam.opcodes.OP_SELECT_VAL, beam.opcodes.OP_SELECT_TUPLE_ARITY,
    beam.opcodes.OP_PUT_MAP_ASSOC, beam.opcodes.OP_PUT_MAP_EXACT,
    beam.opcodes.OP_GET_MAP_ELEMENTS, beam.opcodes.OP_GET_RECORD_ELEMENTS,
    beam.opcodes.OP_UPDATE_RECORD, beam.opcodes.OP_PUT_RECORD]


/-- `put_record` (189): creating a local record (`Src` nil, `Id` an atom) needs
`local_record_declared` (the name is not `'_'` and `Recs` declares it); updating needs `Src` a
register. -/
theorem put_record_ok_true {m : BeamModule} {ins : BeamInstr}
    (h : beam.validate.put_record_ok m ins = ok true) (op : ins.opcode.val = 189) :
    (ins.args.val[2]? = some .Nil → ∀ i, ins.args.val[1]? = some (.Atom i) →
      beam.validate.local_record_declared m i = ok true) ∧
    (∀ src, ins.args.val[2]? = some src → src ≠ .Nil → beam.validate.is_reg src = ok true) := by
  unfold beam.validate.put_record_ok at h
  rw [show beam.opcodes.OP_PUT_RECORD = 189#u16 by rw [beam.opcodes.OP_PUT_RECORD],
    show (ins.opcode != 189#u16) = false by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by simpa using op)] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨ba, hba, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have h2 : ins.args.val[2]? = some ba := by simpa using vec_index_some hba
  constructor
  · intro hn i hi
    rw [hn] at h2
    cases Option.some.inj h2
    dsimp only at h
    obtain ⟨ba1, hba1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rw [show ins.args.val[1]? = some ba1 by simpa using vec_index_some hba1] at hi
    cases Option.some.inj hi
    exact h
  · intro src hs ne
    rw [hs] at h2
    have e : src = ba := Option.some.inj h2
    subst e
    cases src <;> first | exact absurd rfl ne | exact h

end BeamcProofs.Frontend
