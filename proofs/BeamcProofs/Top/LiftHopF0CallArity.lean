import BeamcProofs.Top.LiftHopF0ExportChecks

/-! **A local call names a function entry of its arity (`validate_module` pass 3).**
`check_code` builds the entry-arity table (`check_instrs`, one entry per `func_info`: the label after
it gets the arity plus one, `EntryTable`) and then accepts the module only if every local call
(`call` 4, `call_last` 5, `call_only` 6) passes `check_call_arity` against it (`check_code_end` →
`check_call_arities`, `validate.rs`): its label's entry is nonzero and is the call's arity plus
one. So the label is the one after a `func_info` that declares the call's arity. -/

namespace BeamcProofs.Frontend

open Aeneas Aeneas.Std Result beamc_core beam

/-- The loop of `check_call_arities` ends without an error only if `check_call_arity` accepted
every instruction from `i` on. -/
theorem check_call_arities_loop_ok {m : BeamModule} {ea : Slice Std.U32} :
    ∀ (n : Nat) (i : Usize), m.code.val.length - i.val = n →
      beam.validate.check_call_arities_loop m ea none i = ok none →
      ∀ (j : Nat) (ins : BeamInstr), i.val ≤ j → m.code.val[j]? = some ins →
        beam.validate.check_call_arity m ins ea = ok (.Ok ()) := by
  intro n
  induction n with
  | zero =>
    intro i hn _ j ins hj at'
    have := (List.getElem?_eq_some_iff.mp at').1
    omega
  | succ n ih =>
    intro i hn h j ins hj at'
    have hlt : i < alloc.vec.Vec.len m.code := by
      show i.val < (alloc.vec.Vec.len m.code).val
      rw [alloc.vec.Vec.len_val]; simp only [alloc.vec.Vec.length]; omega
    unfold beam.validate.check_call_arities_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨bi, hbi, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨r, hr, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    cases r with
    | Err ce =>
      try simp only at h
      unfold beam.validate.check_call_arities_loop at h
      simp at h
    | Ok u =>
      try simp only at h
      obtain ⟨i1, hi1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      have next := add_one_val hi1
      rcases Nat.eq_or_lt_of_le hj with same | later
      · subst same
        obtain ⟨inside, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbi
        have biAt : m.code.val[i.val]? = some bi := by rw [e]; exact List.getElem?_eq_getElem inside
        rw [biAt] at at'
        obtain rfl := Option.some.inj at'
        cases u
        exact hr
      · exact ih i1 (by omega) h j ins (by omega) at'

set_option maxHeartbeats 1000000 in
/-- **`check_code` accepts a module only if every instruction passed `check_call_arity` against
the entry-arity table it returns.** -/
theorem check_code_calls {m : BeamModule} {ea : alloc.vec.Vec Std.U32}
    (h : beam.validate.check_code m = ok (.Ok ea)) :
    ∀ ins ∈ m.code.val, beam.validate.check_call_arity m ins (alloc.vec.Vec.deref ea) = ok (.Ok ()) := by
  unfold beam.validate.check_code at h
  obtain ⟨r, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_tc_ok_iff _ _ _).mp h
  rcases branch_ok_cases hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try dsimp only at h
    obtain ⟨i, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨d0, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    obtain ⟨⟨s, back⟩, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    try dsimp only at h
    obtain ⟨⟨r1, s2⟩, _, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    try dsimp only at h
    obtain ⟨cf1, hcf1, h⟩ := (bind_tc_ok_iff _ _ _).mp h
    rcases branch_ok_cases hcf1 with ⟨v1, rfl, rfl⟩ | ⟨e1, rfl, rfl⟩
    · try dsimp only at h
      obtain ⟨r2, hr2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      obtain ⟨cf2, hcf2, h⟩ := (bind_tc_ok_iff _ _ _).mp h
      rcases branch_ok_cases hcf2 with ⟨v2, rfl, rfl⟩ | ⟨e2, rfl, rfl⟩
      · try dsimp only at h
        have e := core.result.Result.Ok.inj (Result.ok_injective h)
        subst e
        unfold beam.validate.check_code_end at hr2
        obtain ⟨r3, hr3, hr2⟩ := (bind_tc_ok_iff _ _ _).mp hr2
        obtain ⟨cf3, hcf3, hr2⟩ := (bind_tc_ok_iff _ _ _).mp hr2
        rcases branch_ok_cases hcf3 with ⟨v3, rfl, rfl⟩ | ⟨e3, rfl, rfl⟩
        · unfold beam.validate.check_call_arities at hr3
          obtain ⟨err, hloop, hr3⟩ := (bind_tc_ok_iff _ _ _).mp hr3
          cases err with
          | some ce => simp at hr3
          | none =>
            intro ins mem
            obtain ⟨j, at'⟩ := List.getElem?_of_mem mem
            exact check_call_arities_loop_ok _ 0#usize rfl hloop j ins (by simp) at'
        · exact absurd hr2 (from_residual_ne_ok _ _ _)
      · exact absurd h (from_residual_ne_ok _ _ _)
    · exact absurd h (from_residual_ne_ok _ _ _)
  · exact absurd h (from_residual_ne_ok _ _ _)

private theorem vindex_of {α} {v : alloc.vec.Vec α} {i : Usize} {k : Nat} {x : α} (hi : i.val = k)
    (h : v.val[k]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  subst hi
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq]
  simp [h]

private theorem call_err_ne {α : Type} (x : Result α) (g : α → Result CompileError) :
    (do let i ← x; let ce ← g i; ok (core.result.Result.Err ce : core.result.Result Unit CompileError)) ≠
      ok (.Ok ()) := by
  intro h
  obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
  simp at h

/-- The body `check_call_arity` runs at a local call: the label's entry is the arity plus one. -/
private theorem call_entry {ea : Slice Std.U32} {a : Std.U64} {l : Std.U32}
    (h : (do
      let i := Slice.len ea
      if UScalar.cast .Usize l >= i then
        let i1 ← lift (UScalar.cast .U64 (UScalar.cast .Usize l))
        let ce ← beam.derr_n (toStr "local call does not target a function entry of that arity") i1
        ok (core.result.Result.Err ce)
      else
        let i1 ← Slice.index_usize ea (UScalar.cast .Usize l)
        if i1 = 0#u32 then
          let i2 ← lift (UScalar.cast .U64 (UScalar.cast .Usize l))
          let ce ← beam.derr_n (toStr "local call does not target a function entry of that arity") i2
          ok (core.result.Result.Err ce)
        else
          let i2 ← i1 - 1#u32
          let i3 ← lift (UScalar.cast .U64 i2)
          if i3 != a then
            let i4 ← lift (UScalar.cast .U64 (UScalar.cast .Usize l))
            let ce ← beam.derr_n (toStr "local call does not target a function entry of that arity") i4
            ok (core.result.Result.Err ce)
          else ok (core.result.Result.Ok ())) = ok (.Ok ())) :
    ∃ v : Std.U32, ea.val[l.val]? = some v ∧ v ≠ 0#u32 ∧ v.val = a.val + 1 := by
  by_cases ge : UScalar.cast .Usize l >= Slice.len ea
  · simp only [ge, ↓reduceIte] at h
    exact absurd h (call_err_ne _ _)
  simp only [ge, ↓reduceIte] at h
  obtain ⟨v, hv, h⟩ := (bind_ok_iff _ _ _).mp h
  by_cases z : v = 0#u32
  · simp only [z, ↓reduceIte] at h
    exact absurd h (call_err_ne _ _)
  simp only [z, ↓reduceIte] at h
  obtain ⟨w, hw, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨x, hx, h⟩ := (bind_ok_iff _ _ _).mp h
  by_cases ne : (x != a) = true
  · simp only [ne, ↓reduceIte] at h
    exact absurd h (call_err_ne _ _)
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at ne
  subst ne
  obtain ⟨inside, e⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hv
  have zv : v.val ≠ 0 := fun h0 => z (UScalar.eq_of_val_eq (by simpa using h0))
  have wv : w.val = v.val - 1 := by
    have s := UScalar.sub_equiv v 1#u32
    rw [hw] at s
    simp at s; omega
  have xv : x.val = w.val := by
    simp only [lift, Result.ok.injEq] at hx
    rw [← hx, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := w.hBounds; simp only [UScalarTy.numBits] at *; omega)
  refine ⟨v, ?_, z, by omega⟩
  rw [← BeamcProofs.Ssa.cast_usize l, e]
  exact List.getElem?_eq_getElem inside

/-- **A validated module's local call names a function entry of its arity.** -/
theorem validated_local_call {m : BeamModule} (hv : beam.validate.validate_module m = ok (.Ok ()))
    {ins : BeamInstr} (mem : ins ∈ m.code.val)
    (op : ins.opcode = beam.opcodes.OP_CALL ∨ ins.opcode = beam.opcodes.OP_CALL_LAST ∨
      ins.opcode = beam.opcodes.OP_CALL_ONLY)
    {a : Std.U64} {l : Std.U32} (arg0 : ins.args.val[0]? = some (.Unsigned a))
    (arg1 : ins.args.val[1]? = some (.Label l)) :
    ∃ (k : Nat) (fi : BeamInstr) (n : Std.U64) (i1 : Usize),
      m.code.val[k]? = some fi ∧ fi.opcode = beam.opcodes.OP_FUNC_INFO ∧
      fi.args.val[2]? = some (.Unsigned n) ∧ i1.val = k + 1 ∧
      beam.validate.label_of m i1 = ok (some l) ∧ n.val = a.val := by
  obtain ⟨ea, hc⟩ := validate_module_code hv
  have table := (check_code_table hc).1
  have call := check_code_calls hc ins mem
  have i0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args 0#usize =
      ok (.Unsigned a) := vindex_of rfl arg0
  have i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args 1#usize =
      ok (.Label l) := vindex_of rfl arg1
  have n54 : beam.opcodes.OP_CALL_LAST ≠ beam.opcodes.OP_CALL := by
    unfold beam.opcodes.OP_CALL_LAST beam.opcodes.OP_CALL; decide
  have n64 : beam.opcodes.OP_CALL_ONLY ≠ beam.opcodes.OP_CALL := by
    unfold beam.opcodes.OP_CALL_ONLY beam.opcodes.OP_CALL; decide
  have n65 : beam.opcodes.OP_CALL_ONLY ≠ beam.opcodes.OP_CALL_LAST := by
    unfold beam.opcodes.OP_CALL_ONLY beam.opcodes.OP_CALL_LAST; decide
  unfold beam.validate.check_call_arity at call
  obtain ⟨v, vAt, vne, vVal⟩ : ∃ v : Std.U32, (alloc.vec.Vec.deref ea).val[l.val]? = some v ∧
      v ≠ 0#u32 ∧ v.val = a.val + 1 := by
    rcases op with o | o | o
    · simp only [o, ↓reduceIte, i0, i1, bind_ok, beam.validate.arg_u] at call
      exact call_entry call
    · simp only [o, n54, ↓reduceIte, i0, i1, bind_ok, beam.validate.arg_u] at call
      exact call_entry call
    · simp only [o, n64, n65, ↓reduceIte, i0, i1, bind_ok, beam.validate.arg_u] at call
      exact call_entry call
  have vAt' : ea.val[l.val]? = some v := by
    first | exact vAt | simpa [alloc.vec.Vec.deref] using vAt
  obtain ⟨i, fi, n, i1', l', fiAt, fop, farg, next, lab, l'v, value, small⟩ := table l.val v vAt' vne
  obtain ⟨inside, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ fiAt
  have l'l : l' = l := UScalar.eq_of_val_eq l'v
  subst l'l
  obtain ⟨ainside, ae⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ farg
  have nv : n.val = a.val := by
    have nsmall : n.val ≤ 255 := by scalar_tac
    have castv : (UScalar.cast .U32 n).val = n.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have : (2:ℕ) ^ UScalarTy.U32.numBits = 4294967296 := rfl; omega)
    have s := UScalar.add_equiv (UScalar.cast .U32 n) 1#u32
    rw [value] at s
    simp only [castv] at s
    simp at s
    omega
  refine ⟨i.val, fi, n, i1', by rw [e]; exact List.getElem?_eq_getElem inside, fop, ?_, add_one_val next, lab, nv⟩
  rw [ae]
  exact List.getElem?_eq_getElem ainside

end BeamcProofs.Frontend
