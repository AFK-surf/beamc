import BeamcProofs.Frontend.DecodeShapes
import BeamcProofs.Ssa.VerifyCommon

/-! **The decoder's export checks (Front C, `EXPORT-ENTRY-F0`).** `validate_module` records the
arity of every function entry label (`check_instrs`, at each `func_info`) and accepts a module only
if every export points to a function entry of its arity (`check_entry_tables`) and is named like
that function (`check_conformance`). -/

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

/-- One `check_instr` changes the entry-arity table only at a `func_info`: the entry label after it
gets the function's arity plus one. -/
theorem check_instr_table {m : BeamModule} {defined : Slice Bool} {i : Usize}
    {a : Slice Std.U32} {b : Bool} {a' : Slice Std.U32}
    (h : beam.validate.check_instr m defined i a = ok (.Ok b, a')) :
    a' = a ∨ ∃ (ins : BeamInstr) (n : Std.U64) (l : Std.U32) (i1 : Usize) (v : Std.U32),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamInstr) m.code i = ok ins ∧
      ins.opcode = beam.opcodes.OP_FUNC_INFO ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args 2#usize =
        ok (.Unsigned n) ∧
      i + 1#usize = ok i1 ∧ beam.validate.label_of m i1 = ok (some l) ∧
      UScalar.cast .U32 n + 1#u32 = ok v ∧ Slice.update a (UScalar.cast .Usize l) v = ok a' := by
  unfold beam.validate.check_instr at h
  repeat' (first
    | (rw [bind_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
    | split at h
    | dsimp only at h)
  all_goals first
    | exact absurd h (from_residual_ne_ok _ _ _)
    | (have e := Result.ok_injective h; cases e; done)
    | (left; have e := Result.ok_injective h; cases e; rfl)
    | (right
       have e := Result.ok_injective h
       simp only [Prod.mk.injEq] at e
       obtain ⟨-, rfl⟩ := e
       simp only [lift, Result.ok.injEq] at *
       subst_vars
       refine ⟨_, _, _, _, _, by assumption, ?_, by assumption, by assumption, by assumption,
         by assumption, by assumption⟩
       simp only [bne_iff_ne, ne_eq, Decidable.not_not] at *
       assumption)

/-- Every nonzero entry of the entry-arity table was written at a `func_info`: the label after it,
and the function's arity plus one. -/
def EntryTable (m : BeamModule) (a : List Std.U32) : Prop :=
  ∀ (l : Nat) (v : Std.U32), a[l]? = some v → v ≠ 0#u32 →
    ∃ (i : Usize) (ins : BeamInstr) (n : Std.U64) (i1 : Usize) (l' : Std.U32),
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamInstr) m.code i = ok ins ∧
      ins.opcode = beam.opcodes.OP_FUNC_INFO ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args 2#usize =
        ok (.Unsigned n) ∧
      i + 1#usize = ok i1 ∧ beam.validate.label_of m i1 = ok (some l') ∧ l'.val = l ∧
      UScalar.cast .U32 n + 1#u32 = ok v

theorem update_val {α : Type} {a a' : Slice α} {i : Usize} {x : α} (h : Slice.update a i x = ok a') :
    a'.val = a.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rw [← Result.ok_injective h, Slice.from_val]

theorem check_instr_entry_table {m : BeamModule} {defined : Slice Bool} {i : Usize}
    {a : Slice Std.U32} {b : Bool} {a' : Slice Std.U32}
    (h : beam.validate.check_instr m defined i a = ok (.Ok b, a')) (held : EntryTable m a.val) :
    EntryTable m a'.val := by
  rcases check_instr_table h with rfl | ⟨ins, n, l, i1, v, insAt, op, arg, next, labelAt, value, updated⟩
  · exact held
  · intro l2 v2 at' ne
    rw [update_val updated, List.getElem?_set] at at'
    split at at'
    · rename_i same
      have hv : v = v2 := by simp at at'; exact at'.2
      subst hv
      refine ⟨i, ins, n, i1, l, insAt, op, arg, next, labelAt, ?_, value⟩
      rw [← same, BeamcProofs.Ssa.cast_usize]
    · exact held l2 v2 at' ne

/-- The loop of `check_instrs` keeps the entry-arity table explained. -/
theorem check_instrs_loop_table {m : BeamModule} {defined : Slice Bool} :
    ∀ (k : Nat) (arity : Slice Std.U32) (count : Std.U32) (err : Option CompileError)
      (i : Usize) (arity' : Slice Std.U32) (count' : Std.U32),
      m.code.val.length - i.val = k →
      beam.validate.check_instrs_loop m defined arity count err i = ok (arity', count', none) →
      EntryTable m arity.val → EntryTable m arity'.val := by
  intro k
  induction k with
  | zero =>
    intro arity count err i arity' count' hn h held
    have hge : ¬ i < alloc.vec.Vec.len m.code := by
      intro lt
      have : i.val < (alloc.vec.Vec.len m.code).val := lt
      rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this; omega
    unfold beam.validate.check_instrs_loop at h
    simp only [hge, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    exact held
  | succ k ih =>
    intro arity count err i arity' count' hn h held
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
      exact ih a1 c1 err i1 arity' count' (by omega) h (check_instr_entry_table hr held)

end BeamcProofs.Frontend
