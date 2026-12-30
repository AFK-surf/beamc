import BeamcProofs.Top.LiftHopF0ExportChecks

/-! **A local call names a function entry of its arity (`validate_module` pass 3).**
`check_code` builds the entry-arity table (`check_instrs`, one entry per `func_info`: the label after
it gets the arity plus one, `EntryTable`) and then accepts the module only if every local call
(`call` 4, `call_last` 5, `call_only` 6) passes `check_call_arity` against it (`check_code_end` →
`check_call_arities`, `validate.rs`): its label's entry is nonzero and is the call's arity plus
one. So the label is the one after a `func_info` that declares the call's arity.

The same pass checks a BIF instruction with operands (`bif1`–`bif3`, `gc_bif1`–`gc_bif3`): its import's arity
is its operand count (`validated_bif_arity`). So is the arity of a remote call (`call_ext` 7,
`call_ext_last` 8) its import's (`validated_call_ext_arity`). -/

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

/-- The body `check_call_arity` runs at a remote call: its import has the call's arity. -/
private theorem ext_entry {m : BeamModule} {a i : Std.U64} (below : i.val < m.imports.val.length)
    (h : (do
      let im ← lift (UScalar.cast .Usize i)
      let ie ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ImportEntry) m.imports im
      let i1 ← lift (UScalar.cast .U64 ie.arity)
      if i1 != a then
        let ce ← beam.derr_n (toStr "call_ext arity differs from import arity") a
        ok (core.result.Result.Err ce)
      else ok (core.result.Result.Ok ())) = ok (.Ok ())) :
    ∃ e, m.imports.val[i.val]? = some e ∧ e.arity.val = a.val := by
  obtain ⟨im, him, h⟩ := (bind_ok_iff _ _ _).mp h
  simp only [lift, Result.ok.injEq] at him
  subst him
  obtain ⟨ie, hie, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_ok_iff _ _ _).mp h
  by_cases ne : (i1 != a) = true
  · simp only [ne, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := (bind_ok_iff _ _ _).mp h
    simp at h
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at ne
  subst ne
  simp only [lift, Result.ok.injEq] at hi1
  obtain ⟨inside, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hie
  have imports : (alloc.vec.Vec.len m.imports).val = m.imports.val.length := by
    rw [alloc.vec.Vec.len_val]; try rfl
  have index : (UScalar.cast .Usize i).val = i.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have := (alloc.vec.Vec.len m.imports).hBounds
    rw [imports] at this
    omega
  have arity : i1.val = ie.arity.val := by
    rw [← hi1, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := ie.arity.hBounds; simp only [UScalarTy.numBits] at *; omega)
  refine ⟨ie, ?_, arity.symm⟩
  rw [← index, e]
  exact List.getElem?_eq_getElem inside

/-- **A validated module's `call_ext` 7 or `call_ext_last` 8 names an import of its arity.** -/
theorem validated_call_ext_arity {m : BeamModule} (hv : beam.validate.validate_module m = ok (.Ok ()))
    {ins : BeamInstr} (mem : ins ∈ m.code.val) (op : ins.opcode.val = 7 ∨ ins.opcode.val = 8)
    {a i : Std.U64} (arg0 : ins.args.val[0]? = some (.Unsigned a))
    (arg1 : ins.args.val[1]? = some (.Unsigned i)) (below : i.val < m.imports.val.length) :
    ∃ e, m.imports.val[i.val]? = some e ∧ e.arity.val = a.val := by
  obtain ⟨ea, hc⟩ := validate_module_code hv
  have call := check_code_calls hc ins mem
  have i0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args 0#usize =
      ok (.Unsigned a) := vindex_of rfl arg0
  have i1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args 1#usize =
      ok (.Unsigned i) := vindex_of rfl arg1
  unfold beam.validate.check_call_arity at call
  rcases op with h | h
  · have o : ins.opcode = beam.opcodes.OP_CALL_EXT :=
      UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_CALL_EXT])
    have n0 : beam.opcodes.OP_CALL_EXT ≠ beam.opcodes.OP_CALL := by
      unfold beam.opcodes.OP_CALL_EXT beam.opcodes.OP_CALL; decide
    have n1 : beam.opcodes.OP_CALL_EXT ≠ beam.opcodes.OP_CALL_LAST := by
      unfold beam.opcodes.OP_CALL_EXT beam.opcodes.OP_CALL_LAST; decide
    have n2 : beam.opcodes.OP_CALL_EXT ≠ beam.opcodes.OP_CALL_ONLY := by
      unfold beam.opcodes.OP_CALL_EXT beam.opcodes.OP_CALL_ONLY; decide
    simp only [o, n0, n1, n2, ↓reduceIte, i0, i1, bind_ok, beam.validate.arg_u] at call
    exact ext_entry below call
  · have o : ins.opcode = beam.opcodes.OP_CALL_EXT_LAST :=
      UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_CALL_EXT_LAST])
    have n0 : beam.opcodes.OP_CALL_EXT_LAST ≠ beam.opcodes.OP_CALL := by
      unfold beam.opcodes.OP_CALL_EXT_LAST beam.opcodes.OP_CALL; decide
    have n1 : beam.opcodes.OP_CALL_EXT_LAST ≠ beam.opcodes.OP_CALL_LAST := by
      unfold beam.opcodes.OP_CALL_EXT_LAST beam.opcodes.OP_CALL_LAST; decide
    have n2 : beam.opcodes.OP_CALL_EXT_LAST ≠ beam.opcodes.OP_CALL_ONLY := by
      unfold beam.opcodes.OP_CALL_EXT_LAST beam.opcodes.OP_CALL_ONLY; decide
    have n3 : beam.opcodes.OP_CALL_EXT_LAST ≠ beam.opcodes.OP_CALL_EXT := by
      unfold beam.opcodes.OP_CALL_EXT_LAST beam.opcodes.OP_CALL_EXT; decide
    simp only [o, n0, n1, n2, n3, ↓reduceIte, i0, i1, bind_ok, beam.validate.arg_u] at call
    exact ext_entry below call

/-- The body `check_call_arity` runs at a BIF instruction with operands: the import at `pos` has as many
arguments as the instruction has operands beside its `skip` others. -/
private theorem bif_entry {m : BeamModule} {ins : BeamInstr} {pos skip : Usize} {i : Std.U64}
    (at' : ins.args.val[pos.val]? = some (.Unsigned i)) (below : i.val < m.imports.val.length)
    (h : (do
      let (pos, n) ← (do
        let i1 ← alloc.vec.Vec.len ins.args - skip
        ok (pos, i1))
      let ba ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice BeamArg) ins.args pos
      let j ← beam.validate.arg_u ba
      let im ← lift (UScalar.cast .Usize j)
      let ie ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ImportEntry) m.imports im
      let i1 ← lift (UScalar.cast .Usize ie.arity)
      if i1 != n then
        let i2 ← lift (UScalar.cast .U64 n)
        let ce ← beam.derr_n (toStr "bif operand count differs from import arity") i2
        ok (core.result.Result.Err ce)
      else ok (core.result.Result.Ok ())) = ok (.Ok ())) :
    ∃ e, m.imports.val[i.val]? = some e ∧ e.arity.val + skip.val = ins.args.val.length := by
  obtain ⟨⟨pos', n⟩, sel, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨n', count, sel⟩ := (bind_ok_iff _ _ _).mp sel
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective sel)
  try simp only [uncurry_apply_pair] at h
  try dsimp only at h
  simp only [vindex_of rfl at', bind_ok, beam.validate.arg_u] at h
  obtain ⟨im, him, h⟩ := (bind_ok_iff _ _ _).mp h
  simp only [lift, Result.ok.injEq] at him
  subst him
  obtain ⟨ie, hie, h⟩ := (bind_ok_iff _ _ _).mp h
  obtain ⟨i1, hi1, h⟩ := (bind_ok_iff _ _ _).mp h
  by_cases ne : (i1 != n') = true
  · simp only [ne, ↓reduceIte] at h
    exact absurd h (call_err_ne _ _)
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at ne
  subst ne
  simp only [lift, Result.ok.injEq] at hi1
  obtain ⟨inside, e⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hie
  have imports : (alloc.vec.Vec.len m.imports).val = m.imports.val.length := by
    rw [alloc.vec.Vec.len_val]; try rfl
  have operands : (alloc.vec.Vec.len ins.args).val = ins.args.val.length := by
    rw [alloc.vec.Vec.len_val]; try rfl
  have index : (UScalar.cast .Usize i).val = i.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have := (alloc.vec.Vec.len m.imports).hBounds
    rw [imports] at this
    omega
  have arity : i1.val = ie.arity.val := by rw [← hi1]; exact BeamcProofs.Ssa.cast_usize _
  have total : (alloc.vec.Vec.len ins.args).val = i1.val + skip.val := by
    have spec := UScalar.sub_equiv (alloc.vec.Vec.len ins.args) skip
    rw [count] at spec
    exact spec.2.1
  refine ⟨ie, ?_, by omega⟩
  rw [← index, e]
  exact List.getElem?_eq_getElem inside

set_option maxHeartbeats 1000000 in
/-- **A validated module's `bif1` 10, `bif2` 11 or `bif3` 185 names an import of its operand count.** -/
theorem validated_bif_arity {m : BeamModule} (hv : beam.validate.validate_module m = ok (.Ok ()))
    {ins : BeamInstr} (mem : ins ∈ m.code.val)
    (op : ins.opcode.val = 10 ∨ ins.opcode.val = 11 ∨ ins.opcode.val = 185)
    {i : Std.U64} (at' : ins.args.val[1]? = some (.Unsigned i)) (below : i.val < m.imports.val.length) :
    ∃ e, m.imports.val[i.val]? = some e ∧ e.arity.val + 3 = ins.args.val.length := by
  obtain ⟨ea, hc⟩ := validate_module_code hv
  have call := check_code_calls hc ins mem
  unfold beam.validate.check_call_arity at call
  have finish := @bif_entry m ins 1#usize 3#usize i at' below
  rcases op with h | h | h
  · have o : ins.opcode = beam.opcodes.OP_BIF1 := UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_BIF1])
    have n0 : beam.opcodes.OP_BIF1 ≠ beam.opcodes.OP_CALL := by
      unfold beam.opcodes.OP_BIF1 beam.opcodes.OP_CALL; decide
    have n1 : beam.opcodes.OP_BIF1 ≠ beam.opcodes.OP_CALL_LAST := by
      unfold beam.opcodes.OP_BIF1 beam.opcodes.OP_CALL_LAST; decide
    have n2 : beam.opcodes.OP_BIF1 ≠ beam.opcodes.OP_CALL_ONLY := by
      unfold beam.opcodes.OP_BIF1 beam.opcodes.OP_CALL_ONLY; decide
    have n3 : beam.opcodes.OP_BIF1 ≠ beam.opcodes.OP_CALL_EXT := by
      unfold beam.opcodes.OP_BIF1 beam.opcodes.OP_CALL_EXT; decide
    have n4 : beam.opcodes.OP_BIF1 ≠ beam.opcodes.OP_CALL_EXT_LAST := by
      unfold beam.opcodes.OP_BIF1 beam.opcodes.OP_CALL_EXT_LAST; decide
    have n5 : beam.opcodes.OP_BIF1 ≠ beam.opcodes.OP_CALL_EXT_ONLY := by
      unfold beam.opcodes.OP_BIF1 beam.opcodes.OP_CALL_EXT_ONLY; decide
    have n6 : beam.opcodes.OP_BIF1 ≠ beam.opcodes.OP_BIF0 := by
      unfold beam.opcodes.OP_BIF1 beam.opcodes.OP_BIF0; decide
    simp only [o, n0, n1, n2, n3, n4, n5, n6, ↓reduceIte] at call
    exact finish call
  · have o : ins.opcode = beam.opcodes.OP_BIF2 := UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_BIF2])
    have n0 : beam.opcodes.OP_BIF2 ≠ beam.opcodes.OP_CALL := by
      unfold beam.opcodes.OP_BIF2 beam.opcodes.OP_CALL; decide
    have n1 : beam.opcodes.OP_BIF2 ≠ beam.opcodes.OP_CALL_LAST := by
      unfold beam.opcodes.OP_BIF2 beam.opcodes.OP_CALL_LAST; decide
    have n2 : beam.opcodes.OP_BIF2 ≠ beam.opcodes.OP_CALL_ONLY := by
      unfold beam.opcodes.OP_BIF2 beam.opcodes.OP_CALL_ONLY; decide
    have n3 : beam.opcodes.OP_BIF2 ≠ beam.opcodes.OP_CALL_EXT := by
      unfold beam.opcodes.OP_BIF2 beam.opcodes.OP_CALL_EXT; decide
    have n4 : beam.opcodes.OP_BIF2 ≠ beam.opcodes.OP_CALL_EXT_LAST := by
      unfold beam.opcodes.OP_BIF2 beam.opcodes.OP_CALL_EXT_LAST; decide
    have n5 : beam.opcodes.OP_BIF2 ≠ beam.opcodes.OP_CALL_EXT_ONLY := by
      unfold beam.opcodes.OP_BIF2 beam.opcodes.OP_CALL_EXT_ONLY; decide
    have n6 : beam.opcodes.OP_BIF2 ≠ beam.opcodes.OP_BIF0 := by
      unfold beam.opcodes.OP_BIF2 beam.opcodes.OP_BIF0; decide
    have n7 : beam.opcodes.OP_BIF2 ≠ beam.opcodes.OP_BIF1 := by
      unfold beam.opcodes.OP_BIF2 beam.opcodes.OP_BIF1; decide
    simp only [o, n0, n1, n2, n3, n4, n5, n6, n7, ↓reduceIte] at call
    exact finish call
  · have o : ins.opcode = beam.opcodes.OP_BIF3 := UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_BIF3])
    have n0 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_CALL := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_CALL; decide
    have n1 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_CALL_LAST := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_CALL_LAST; decide
    have n2 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_CALL_ONLY := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_CALL_ONLY; decide
    have n3 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_CALL_EXT := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_CALL_EXT; decide
    have n4 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_CALL_EXT_LAST := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_CALL_EXT_LAST; decide
    have n5 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_CALL_EXT_ONLY := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_CALL_EXT_ONLY; decide
    have n6 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_BIF0 := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_BIF0; decide
    have n7 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_BIF1 := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_BIF1; decide
    have n8 : beam.opcodes.OP_BIF3 ≠ beam.opcodes.OP_BIF2 := by
      unfold beam.opcodes.OP_BIF3 beam.opcodes.OP_BIF2; decide
    simp only [o, n0, n1, n2, n3, n4, n5, n6, n7, n8, ↓reduceIte] at call
    exact finish call

set_option maxHeartbeats 1000000 in
/-- **A validated module's `gc_bif1` 124, `gc_bif2` 125 or `gc_bif3` 152 names an import of its operand count.** -/
theorem validated_gc_bif_arity {m : BeamModule} (hv : beam.validate.validate_module m = ok (.Ok ()))
    {ins : BeamInstr} (mem : ins ∈ m.code.val)
    (op : ins.opcode.val = 124 ∨ ins.opcode.val = 125 ∨ ins.opcode.val = 152)
    {i : Std.U64} (at' : ins.args.val[2]? = some (.Unsigned i)) (below : i.val < m.imports.val.length) :
    ∃ e, m.imports.val[i.val]? = some e ∧ e.arity.val + 4 = ins.args.val.length := by
  obtain ⟨ea, hc⟩ := validate_module_code hv
  have call := check_code_calls hc ins mem
  unfold beam.validate.check_call_arity at call
  have finish := @bif_entry m ins 2#usize 4#usize i at' below
  rcases op with h | h | h
  · have o : ins.opcode = beam.opcodes.OP_GC_BIF1 := UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_GC_BIF1])
    have n0 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_CALL := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_CALL; decide
    have n1 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_CALL_LAST := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_CALL_LAST; decide
    have n2 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_CALL_ONLY := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_CALL_ONLY; decide
    have n3 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_CALL_EXT := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_CALL_EXT; decide
    have n4 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_CALL_EXT_LAST := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_CALL_EXT_LAST; decide
    have n5 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_CALL_EXT_ONLY := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_CALL_EXT_ONLY; decide
    have n6 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_BIF0 := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_BIF0; decide
    have n7 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_BIF1 := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_BIF1; decide
    have n8 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_BIF2 := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_BIF2; decide
    have n9 : beam.opcodes.OP_GC_BIF1 ≠ beam.opcodes.OP_BIF3 := by
      unfold beam.opcodes.OP_GC_BIF1 beam.opcodes.OP_BIF3; decide
    simp only [o, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, ↓reduceIte] at call
    exact finish call
  · have o : ins.opcode = beam.opcodes.OP_GC_BIF2 := UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_GC_BIF2])
    have n0 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_CALL := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_CALL; decide
    have n1 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_CALL_LAST := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_CALL_LAST; decide
    have n2 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_CALL_ONLY := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_CALL_ONLY; decide
    have n3 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_CALL_EXT := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_CALL_EXT; decide
    have n4 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_CALL_EXT_LAST := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_CALL_EXT_LAST; decide
    have n5 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_CALL_EXT_ONLY := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_CALL_EXT_ONLY; decide
    have n6 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_BIF0 := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_BIF0; decide
    have n7 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_BIF1 := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_BIF1; decide
    have n8 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_BIF2 := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_BIF2; decide
    have n9 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_BIF3 := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_BIF3; decide
    have n10 : beam.opcodes.OP_GC_BIF2 ≠ beam.opcodes.OP_GC_BIF1 := by
      unfold beam.opcodes.OP_GC_BIF2 beam.opcodes.OP_GC_BIF1; decide
    simp only [o, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, ↓reduceIte] at call
    exact finish call
  · have o : ins.opcode = beam.opcodes.OP_GC_BIF3 := UScalar.eq_of_val_eq (by simp [h, beam.opcodes.OP_GC_BIF3])
    have n0 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_CALL := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_CALL; decide
    have n1 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_CALL_LAST := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_CALL_LAST; decide
    have n2 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_CALL_ONLY := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_CALL_ONLY; decide
    have n3 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_CALL_EXT := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_CALL_EXT; decide
    have n4 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_CALL_EXT_LAST := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_CALL_EXT_LAST; decide
    have n5 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_CALL_EXT_ONLY := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_CALL_EXT_ONLY; decide
    have n6 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_BIF0 := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_BIF0; decide
    have n7 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_BIF1 := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_BIF1; decide
    have n8 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_BIF2 := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_BIF2; decide
    have n9 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_BIF3 := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_BIF3; decide
    have n10 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_GC_BIF1 := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_GC_BIF1; decide
    have n11 : beam.opcodes.OP_GC_BIF3 ≠ beam.opcodes.OP_GC_BIF2 := by
      unfold beam.opcodes.OP_GC_BIF3 beam.opcodes.OP_GC_BIF2; decide
    simp only [o, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, ↓reduceIte] at call
    exact finish call

end BeamcProofs.Frontend
