/-
The operand kinds of a decoded module's instructions (`crates/beamc-core/src/beam/validate.rs`,
`check_spec` / `operand_kind_ok`): every instruction has the operand count of its opcode in
OTP 29's table and each operand the kind its spec byte names.
-/
import BeamcProofs.Frontend.DecodeShapeArgs

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

/-- A source operand as `validate::is_source` accepts it. -/
def IsSource : BeamArg → Prop
  | .LiteralInt _ | .BigInt _ | .Atom _ | .XReg _ | .YReg _ | .LiteralRef _ | .FloatBits _
  | .TypedReg _ _ _ | .Nil | .Char _ => True
  | _ => False

/-! ### Operand kinds -/

theorem kind_label {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 76#u8 a = ok true) : ∃ l, a = .Label l := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

private theorem label_required_jump : beam.validate.label_required 61#u16 = ok true := by
  unfold beam.validate.label_required
  simp only [beam.opcodes.OP_CALL, beam.opcodes.OP_CALL_LAST, beam.opcodes.OP_CALL_ONLY, beam.opcodes.OP_JUMP]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]

private theorem zero_bne_zero : (0#u32 != 0#u32) = false := by decide

/-- The `L` operand of `jump` is a label other than 0 (`label_required`). -/
theorem kind_label_jump {m : BeamModule} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m 61#u16 76#u8 a = ok true) : ∃ l : U32, a = .Label l ∧ l.val ≠ 0 := by
  obtain ⟨l, rfl⟩ := kind_label h
  refine ⟨l, rfl, fun zero => ?_⟩
  have hl : l = 0#u32 := UScalar.eq_of_val_eq (by simp [zero])
  subst hl
  change (if (0#u32 != 0#u32) = true then ok true else do
      let b ← beam.validate.label_required 61#u16
      ok (¬ b)) = ok true at h
  rw [zero_bne_zero, label_required_jump] at h
  simp at h

theorem kind_source {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 83#u8 a = ok true) : IsSource a := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | trivial
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

theorem kind_unsigned {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 85#u8 a = ok true) : ∃ v, a = .Unsigned v := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

theorem kind_atom {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 65#u8 a = ok true) : ∃ i, a = .Atom i := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

theorem kind_list {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 108#u8 a = ok true) : ∃ l, a = .List l := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

theorem kind_heap {m : BeamModule} {op : U16} {a : BeamArg}
    (h : beam.validate.operand_kind_ok m op 77#u8 a = ok true) :
    (∃ v, a = .Unsigned v) ∨ ∃ l, a = .AllocList l := by
  unfold beam.validate.operand_kind_ok at h
  cases a
  all_goals first
    | exact .inl ⟨_, rfl⟩
    | exact .inr ⟨_, rfl⟩
    | (exfalso; have h2 : false = true := Result.ok_injective h; cases h2)

/-! ### `check_spec` -/

theorem check_spec_loop_kinds {m : BeamModule} {op : U16} {spec : Slice U8}
    {args : Slice BeamArg} :
    ∀ (fuel : Nat) (bad k r : Usize), spec.val.length - k.val = fuel →
      spec.val.length ≤ bad.val →
      beam.validate.check_spec_loop m op spec args bad k = ok r → spec.val.length ≤ r.val →
      ∀ j (hj : j < spec.val.length), k.val ≤ j →
        ∃ ha : j < args.val.length,
          beam.validate.operand_kind_ok m op spec.val[j] args.val[j] = ok true := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
  intro bad k r hfuel hbad h hr j hj hk
  unfold beam.validate.check_spec_loop at h
  have hlt : k < Slice.len spec := by
    show k.val < (Slice.len spec).val
    rw [Slice.len_val]; simp only [Slice.length]; omega
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨c, hc, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have hc' : c = spec.val[k.val] :=
    of_spec (Slice.index_usize_spec spec k (by simp only [Slice.length]; omega)) hc
  obtain ⟨ba, hba, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have hka : k.val < args.val.length := by
    unfold Slice.index_usize at hba
    split at hba
    · simp at hba
    · rename_i x hx
      have : args.val[k.val]? = some x := hx
      exact (List.getElem?_eq_some_iff.mp this).1
  have hba' : ba = args.val[k.val] :=
    of_spec (Slice.index_usize_spec args k (by simp only [Slice.length]; exact hka)) hba
  obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · rename_i btrue
    obtain ⟨k1, hk1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have nk := add_one_val hk1
    rcases Nat.eq_or_lt_of_le hk with same | later
    · subst same
      have hb2 : b = true := by simpa using btrue
      rw [hb2, hc', hba'] at hb
      exact ⟨hka, hb⟩
    · exact ih (spec.val.length - k1.val) (by omega) bad k1 r rfl hbad h hr j hj (by omega)
  · exfalso
    unfold beam.validate.check_spec_loop at h
    have : ¬ Slice.len spec < Slice.len spec := by
      intro c; exact absurd c (by show ¬ (Slice.len spec).val < (Slice.len spec).val; omega)
    simp only [this, ↓reduceIte] at h
    have := Result.ok_injective h
    subst this
    omega

/-- `check_spec` accepts only operands of the kinds its spec names. -/
theorem check_spec_kinds {m : BeamModule} {op : U16} {spec : Slice U8} {args : Slice BeamArg}
    (h : beam.validate.check_spec m op spec args = ok (.Ok ())) :
    ∀ j (hj : j < spec.val.length), ∃ ha : j < args.val.length,
      beam.validate.operand_kind_ok m op spec.val[j] args.val[j] = ok true := by
  unfold beam.validate.check_spec at h
  obtain ⟨bad1, hbad1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  try dsimp only at h
  split at h
  · exfalso
    repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  · rename_i notLess
    have nl : spec.val.length ≤ bad1.val := by
      have : ¬ bad1.val < (Slice.len spec).val := notLess
      rw [Slice.len_val] at this; simp only [Slice.length] at this; omega
    intro j hj
    exact check_spec_loop_kinds _ (Slice.len spec) 0#usize bad1 rfl
      (by simp [Slice.len_val, Slice.length]) hbad1 nl j hj (by simp)

/-! ### What `check_instr_operands` establishes -/

/-- Operand count, operand kinds and operand ranges of an instruction `check_instr_operands`
accepted. -/
theorem check_instr_operands_facts {m : BeamModule} {defined : Slice Bool} {ins : BeamInstr}
    (h : beam.validate.check_instr_operands m defined ins = ok (.Ok ())) :
    ∃ oi, beam.opcodes.op_info (UScalar.cast .U32 ins.opcode) = ok (some oi) ∧
      ins.args.val.length = oi.arity.val ∧
      ∀ j (hj : j < oi.spec.val.length), ∃ ha : j < (alloc.vec.Vec.deref ins.args).val.length,
        beam.validate.operand_kind_ok m ins.opcode oi.spec.val[j]
          (alloc.vec.Vec.deref ins.args).val[j] = ok true := by
  obtain ⟨oi, hoi, len⟩ := check_instr_operands_arity h
  refine ⟨oi, hoi, len, ?_⟩
  unfold beam.validate.check_instr_operands at h
  obtain ⟨i, hi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have hi' : i = UScalar.cast .U32 ins.opcode := (Result.ok_injective hi).symm
  subst hi'
  obtain ⟨o, ho, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rw [hoi] at ho
  cases Result.ok_injective ho
  try simp only at h
  split at h
  · exfalso
    repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  obtain ⟨i2, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  split at h
  · exfalso
    repeat (obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h)
    simp at h
  obtain ⟨s, hs, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have hs' : s = oi.spec := (Result.ok_injective hs).symm
  subst hs'
  obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · intro j hj
    exact check_spec_kinds (by cases v; exact hr) j hj
  · exact absurd h (from_residual_ne_ok _ _ _)

@[simp] theorem deref_val' {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  rw [deref_eq_slice]; rfl

end BeamcProofs.Frontend
