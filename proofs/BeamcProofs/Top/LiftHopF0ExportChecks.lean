import BeamcProofs.Frontend.DecodeShapes
import BeamcProofs.Frontend.DecodeShapeArgs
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
      UScalar.cast .U32 n + 1#u32 = ok v ∧ Slice.update a (UScalar.cast .Usize l) v = ok a' ∧ n ≤ 255#u64 := by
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
         by assumption, by assumption, by assumption⟩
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
      UScalar.cast .U32 n + 1#u32 = ok v ∧ n ≤ 255#u64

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
  rcases check_instr_table h with rfl | ⟨ins, n, l, i1, v, insAt, op, arg, next, labelAt, value, updated, small⟩
  · exact held
  · intro l2 v2 at' ne
    rw [update_val updated, List.getElem?_set] at at'
    split at at'
    · rename_i same
      have hv : v = v2 := by simp at at'; exact at'.2
      subst hv
      refine ⟨i, ins, n, i1, l, insAt, op, arg, next, labelAt, ?_, value, small⟩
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

theorem check_instrs_loop_len {m : BeamModule} {defined : Slice Bool} :
    ∀ (k : Nat) (arity : Slice Std.U32) (count : Std.U32) (err : Option CompileError)
      (i : Usize) (arity' : Slice Std.U32) (count' : Std.U32),
      m.code.val.length - i.val = k →
      beam.validate.check_instrs_loop m defined arity count err i = ok (arity', count', none) →
      arity'.val.length = arity.val.length := by
  intro k
  induction k with
  | zero =>
    intro arity count err i arity' count' hn h
    have hge : ¬ i < alloc.vec.Vec.len m.code := by
      intro lt
      have : i.val < (alloc.vec.Vec.len m.code).val := lt
      rw [alloc.vec.Vec.len_val] at this; simp only [alloc.vec.Vec.length] at this; omega
    unfold beam.validate.check_instrs_loop at h
    simp only [hge, ↓reduceIte] at h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    rfl
  | succ k ih =>
    intro arity count err i arity' count' hn h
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
      rw [ih a1 c1 err i1 arity' count' (by omega) h]
      rcases check_instr_table hr with rfl | ⟨_, _, _, _, _, _, _, _, _, _, _, updated, -⟩
      · rfl
      · rw [update_val updated, List.length_set]

/-- **The entry-arity table `check_code` returns is explained by the module's `func_info`s.** -/
theorem check_code_table {m : BeamModule} {ea : alloc.vec.Vec Std.U32}
    (h : beam.validate.check_code m = ok (.Ok ea)) :
    EntryTable m ea.val ∧ ea.val.length = (UScalar.cast .Usize m.label_count).val := by
  unfold beam.validate.check_code at h
  obtain ⟨r, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try dsimp only at h
    obtain ⟨i, hi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨d0, hd0, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨⟨s, back⟩, hsb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have hp : (s, back) = alloc.vec.Vec.deref_mut d0 := (Result.ok_injective hsb).symm
    have hs : s = (alloc.vec.Vec.deref_mut d0).1 := by rw [← hp]
    have hback : back = (alloc.vec.Vec.deref_mut d0).2 := by rw [← hp]
    try dsimp only at h
    obtain ⟨⟨r1, s2⟩, hr1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf1, hcf1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rcases branch_ok_cases hcf1 with ⟨v1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩
    · try dsimp only at h
      obtain ⟨r2, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨cf2, hcf2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      rcases branch_ok_cases hcf2 with ⟨v2, rfl, rfl⟩ | ⟨e2, rfl, rfl⟩
      · try dsimp only at h
        have e := core.result.Result.Ok.inj (Result.ok_injective h)
        have hd0' : d0.val = (alloc.vec.Vec.new Std.U32).val.resize i.val 0#u32 :=
          of_spec (alloc.vec.Vec.resize_spec _ _ _ _ rfl) hd0
        -- the loop of `check_instrs`
        unfold beam.validate.check_instrs at hr1
        obtain ⟨⟨a1, fc, err⟩, hloop, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
        cases err with
        | some ce => simp at hr1
        | none =>
          have e1 := Result.ok_injective hr1
          simp only [Prod.mk.injEq] at e1
          obtain ⟨-, rfl⟩ := e1
          have zero : EntryTable m s.val := by
            intro l w at' ne
            rw [hs] at at'
            have at'' : d0.val[l]? = some w := by
              first | exact at' | simpa [alloc.vec.Vec.deref_mut, alloc.vec.Vec.slice] using at'
            simp only [hd0', alloc.vec.Vec.new, List.resize] at at''
            simp [List.getElem?_replicate] at at''
            exact absurd at''.2.symm ne
          have final := check_instrs_loop_table _ s 0#u32 none 0#usize a1 fc rfl hloop zero
          have lenFinal := check_instrs_loop_len _ s 0#u32 none 0#usize a1 fc rfl hloop
          rw [← e, hback]
          refine ⟨?_, ?_⟩
          · first | exact final | simpa [alloc.vec.Vec.deref_mut, alloc.vec.Vec.slice] using final
          · have iv : i = UScalar.cast .Usize m.label_count := (Result.ok_injective hi).symm
            subst iv
            rw [hs] at lenFinal
            have d0len : d0.val.length = (UScalar.cast .Usize m.label_count).val := by
              rw [hd0']; simp [alloc.vec.Vec.new, List.resize]
            have l2 : a1.val.length = d0.val.length := lenFinal
            show a1.val.length = (UScalar.cast .Usize m.label_count).val
            rw [l2]; exact d0len
      · exact absurd h (from_residual_ne_ok _ _ _)
    · exact absurd h (from_residual_ne_ok _ _ _)
  · exact absurd h (from_residual_ne_ok _ _ _)

/-- `first_bad_export` reports no bad entry only if every entry is a function entry of its arity. -/
theorem first_bad_export_loop_ok {t : Slice ExportEntry} {ea : Slice Std.U32} :
    ∀ (k : Nat) (bad i : Usize) (out : Usize), t.val.length - i.val = k →
      beam.validate.first_bad_export_loop t ea bad i = ok out → t.val.length ≤ out.val →
      bad.val = t.val.length →
      ∀ j e, i.val ≤ j → t.val[j]? = some e → beam.validate.is_entry ea e.label e.arity = ok true := by
  intro k
  induction k with
  | zero =>
    intro bad i out hk _ _ _ j e hj at'
    have h1 : j < t.val.length := (List.getElem?_eq_some_iff.mp at').1
    omega
  | succ k ih =>
    intro bad i out hk h hout hbad j e hj at'
    have hlt : i < Slice.len t := by
      show i.val < (Slice.len t).val
      rw [Slice.len_val]; simp only [Slice.length]; omega
    unfold beam.validate.first_bad_export_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨ee, hee, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨b, hb, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    have eeAt : t.val[i.val]? = some ee := by
      obtain ⟨inside, eq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hee
      rw [eq]; exact List.getElem?_eq_getElem inside
    split at h
    · rename_i good
      obtain ⟨i1, hi1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hi1
      rcases Nat.eq_or_lt_of_le hj with same | later
      · subst same
        rw [eeAt] at at'
        obtain rfl := Option.some.inj at'
        rw [hb, good]
      · exact ih bad i1 out (by omega) h hout hbad j e (by omega) at'
    · -- a bad entry: the loop ends with `bad := i < len`
      exfalso
      unfold beam.validate.first_bad_export_loop at h
      have hge : ¬ Slice.len t < Slice.len t := lt_irrefl _
      simp only [hge, ↓reduceIte] at h
      have e := Result.ok_injective h
      rw [← e] at hout
      have : i.val < t.val.length := by omega
      omega

/-- **`validate_module` accepts a module only if every export points to a function entry of its
arity, and after `check_conformance` accepted it.** -/
theorem validate_exports {m : BeamModule} (h : beam.validate.validate_module m = ok (.Ok ())) :
    ∃ ea : alloc.vec.Vec Std.U32, EntryTable m ea.val ∧
      ea.val.length = (UScalar.cast .Usize m.label_count).val ∧
      (∀ e ∈ m.exports.val, beam.validate.is_entry (alloc.vec.Vec.deref ea) e.label e.arity = ok true) ∧
      beam.validate.check_conformance m = ok (.Ok ()) := by
  unfold beam.validate.validate_module at h
  obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨ea, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try dsimp only at h
    obtain ⟨r1, hr1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨cf1, hcf1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rcases branch_ok_cases hcf1 with ⟨v1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩
    · try dsimp only at h
      obtain ⟨r2, hr2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨cf2, hcf2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      rcases branch_ok_cases hcf2 with ⟨v2, rfl, rfl⟩ | ⟨e2, rfl, rfl⟩
      · refine ⟨ea, (check_code_table hr).1, (check_code_table hr).2, ?_, by cases v2; exact hr2⟩
        -- `check_entry_tables`: no bad export
        unfold beam.validate.check_entry_tables at hr1
        obtain ⟨out, hout, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
        dsimp only at hr1
        split at hr1
        · obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
          obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
          obtain ⟨_, _, hr1⟩ := (bind_tc_ok_iff _ _ _).mp hr1
          simp at hr1
        · rename_i notLess
          intro e member
          obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp member
          unfold beam.validate.first_bad_export at hout
          have ge : m.exports.val.length ≤ out.val := by
            have : ¬ out.val < (alloc.vec.Vec.len m.exports).val := notLess
            rw [alloc.vec.Vec.len_val] at this
            simp only [alloc.vec.Vec.length] at this
            omega
          exact first_bad_export_loop_ok _ (Slice.len (alloc.vec.Vec.deref m.exports)) 0#usize out rfl hout
            (by simpa using ge) (by simp) j e (by simp) (by simpa using at')
      · exact absurd h (from_residual_ne_ok _ _ _)
    · exact absurd h (from_residual_ne_ok _ _ _)
  · exact absurd h (from_residual_ne_ok _ _ _)

end BeamcProofs.Frontend
