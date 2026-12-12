/-
Every instruction of a module `decode_module` returns passed the per-instruction checks of
`validate_module` (`crates/beamc-core/src/beam/validate.rs`, `check_instr_operands`): its operand
ranges (`check_args_ranges`) and its operand shapes (`check_loader_shape`). The steps follow the
production code's `?` chain: `decode_module` → `validate_module` → `check_code` →
`check_instrs` (one `check_instr` per instruction) → `check_instr_operands`.
-/
import BeamcProofs.Frontend.DecodeLiterals

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

/-- One `?` step: `branch r = ok (.Continue v)` exactly when `r = .Ok v`. -/
theorem branch_ok_cases {T E} {r : core.result.Result T E} {cf}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact .inl ⟨v, rfl, (Result.ok_injective h).symm⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact .inr ⟨e, rfl, (Result.ok_injective h).symm⟩

set_option maxHeartbeats 1000000 in
/-- `validate_module` accepts a module only after `check_code` accepted it (its first step). -/
theorem validate_module_code {m : BeamModule}
    (h : beam.validate.validate_module m = ok (.Ok ())) :
    ∃ entryArity, beam.validate.check_code m = ok (.Ok entryArity) := by
  unfold beam.validate.validate_module at h
  obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact ⟨v, hr⟩
  · exact absurd h (from_residual_ne_ok _ _ _)

set_option maxHeartbeats 1000000 in
/-- `check_code` accepts a module only after `check_instrs` accepted every instruction against
the label table `check_labels` built. -/
theorem check_code_instrs {m : BeamModule} {entryArity : alloc.vec.Vec Std.U32}
    (h : beam.validate.check_code m = ok (.Ok entryArity)) :
    ∃ dv, beam.validate.check_labels m = ok (.Ok dv) ∧ ∃ arity0 count arity1,
      beam.validate.check_instrs m (alloc.vec.Vec.deref dv) arity0 = ok (.Ok count, arity1) := by
  unfold beam.validate.check_code at h
  obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨⟨s1, back⟩, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨⟨r1, s2⟩, hr1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨cf1, hcf1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rcases branch_ok_cases hcf1 with ⟨v1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩
    · exact ⟨v, hr, _, _, _, hr1⟩
    · exact absurd h (from_residual_ne_ok _ _ _)
  · exact absurd h (from_residual_ne_ok _ _ _)

/-- The loop of `check_instrs` ends without an error only if `check_instr` accepted every
instruction from `i` on. -/
theorem check_instrs_loop_ok {m : BeamModule} {defined : Slice Bool} :
    ∀ (n : Nat) (arity : Slice Std.U32) (count : Std.U32) (err : Option CompileError)
      (i : Usize) (arity' : Slice Std.U32) (count' : Std.U32),
      m.code.val.length - i.val = n →
      beam.validate.check_instrs_loop m defined arity count err i = ok (arity', count', none) →
      ∀ j : Nat, i.val ≤ j → j < m.code.val.length →
        ∃ k : Usize, ∃ a b a', k.val = j ∧
          beam.validate.check_instr m defined k a = ok (.Ok b, a') := by
  intro n
  induction n with
  | zero => intro _ _ _ i _ _ hn _ j hj hl; omega
  | succ n ih =>
    intro arity count err i arity' count' hn h j hj hl
    have hlt : i < alloc.vec.Vec.len m.code := by
      show i.val < (alloc.vec.Vec.len m.code).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    unfold beam.validate.check_instrs_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨⟨r, a1⟩, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    cases r with
    | Err ce =>
      try simp only at h
      unfold beam.validate.check_instrs_loop at h
      simp at h
    | Ok b =>
      try simp only at h
      obtain ⟨c1, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨i1, hi1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hi1
      rcases Nat.eq_or_lt_of_le hj with same | later
      · exact ⟨i, _, _, _, same, hr⟩
      · exact ih a1 c1 err i1 arity' count' (by omega) h j (by omega) hl

/-- `check_instr` accepts an instruction only after `check_instr_operands` did (its first
step). -/
theorem check_instr_operands_ok {m : BeamModule} {defined : Slice Bool} {i : Usize}
    {a : Slice Std.U32} {b : Bool} {a' : Slice Std.U32}
    (h : beam.validate.check_instr m defined i a = ok (.Ok b, a')) :
    ∃ ins, m.code.val[i.val]? = some ins ∧
      beam.validate.check_instr_operands m defined ins = ok (.Ok ()) := by
  unfold beam.validate.check_instr at h
  obtain ⟨ins, hins, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  have hget : m.code.val[i.val]? = some ins := by
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
      alloc.vec.Vec.getElem?_Nat_eq] at hins
    rcases hx : m.code.val[i.val]? with _ | x
    · rw [hx] at hins; simp at hins
    · rw [hx] at hins; exact congrArg some (Result.ok_injective hins)
  rcases branch_ok_cases hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · exact ⟨ins, hget, by cases v; exact hr⟩
  · simp only at h
    obtain ⟨x, hx, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have := (Prod.mk.inj (Result.ok_injective h)).1
    subst this
    exact absurd hx (from_residual_ne_ok _ _ _)

set_option maxHeartbeats 1000000 in
/-- `check_instr_operands` accepts an instruction only after `check_args_ranges` and
`check_loader_shape` did. -/
theorem check_instr_operands_parts {m : BeamModule} {defined : Slice Bool} {ins : BeamInstr}
    (h : beam.validate.check_instr_operands m defined ins = ok (.Ok ())) :
    (∃ r, beam.validate.check_args_ranges m defined (alloc.vec.Vec.deref ins.args) 0#u32 =
      ok (.Ok r)) ∧ beam.validate.check_loader_shape m ins = ok (.Ok ()) := by
  unfold beam.validate.check_instr_operands at h
  repeat' (first
    | (rw [bind_tc_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
    | (rw [bind_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
    | split at h
    | dsimp only at h)
  all_goals first
    | exact absurd h (from_residual_ne_ok _ _ _)
    | (have e := Result.ok_injective h; cases e; done)
    | (simp only [branch_continue_iff] at *
       subst_vars
       exact ⟨⟨_, by assumption⟩, h⟩)

/-- **Every instruction of a decoded module passed `check_instr_operands`**, against the label
table `check_labels` built. -/
theorem decode_module_operands {bytes : Slice U8} {m : BeamModule}
    (h : beam.decode_module bytes = ok (.Ok m)) :
    ∃ dv, beam.validate.check_labels m = ok (.Ok dv) ∧ ∀ ins ∈ m.code.val,
      beam.validate.check_instr_operands m (alloc.vec.Vec.deref dv) ins = ok (.Ok ()) := by
  obtain ⟨ea, hc⟩ := validate_module_code (decode_module_validated h)
  obtain ⟨dv, hl, a0, count, a1, hi⟩ := check_code_instrs hc
  refine ⟨dv, hl, fun ins member => ?_⟩
  unfold beam.validate.check_instrs at hi
  obtain ⟨⟨a2, c2, err⟩, hloop, hi⟩ := (bind_tc_ok_iff _ _ _).mp hi
  cases err with
  | some ce => simp at hi
  | none =>
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem member
    obtain ⟨k, a, b, a', hk, hci⟩ := check_instrs_loop_ok _ a0 0#u32 none 0#usize a2 c2 rfl hloop
      j (by simp) hj
    obtain ⟨ins', hins', hops⟩ := check_instr_operands_ok hci
    rw [hk] at hins'
    have : ins' = m.code.val[j] := by
      simp only [List.getElem?_eq_getElem hj] at hins'
      exact (Option.some.inj hins').symm
    subst this
    exact hops

end BeamcProofs.Frontend
