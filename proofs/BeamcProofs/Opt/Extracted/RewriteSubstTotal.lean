import BeamcProofs.Opt.Extracted.RewriteSubst
/-
  The production use substitution `opt.rewrite.apply_subst` succeeds on
  every function and every table. Every lookup is bounds-checked against
  the table, and every loop only rewrites in place.
-/

namespace BeamcProofs.Opt.Extracted.RewriteSubst

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt

/-- A loop whose body keeps an invariant and decreases a measure on every
continuation returns a value, and the value satisfies what every exit
from an invariant state guarantees. -/
theorem loop_total_with {State Output : Type}
    (body : State → Result (ControlFlow State Output)) (remaining : State → Nat)
    (invariant : State → Prop) (result : Output → Prop)
    (step : ∀ state, invariant state →
      (∃ out, body state = ok (.done out) ∧ result out) ∨
        (∃ next, body state = ok (.cont next) ∧ invariant next ∧ remaining next < remaining state)) :
    ∀ state, invariant state → ∃ out, loop body state = ok out ∧ result out := by
  intro state
  induction rank : remaining state using Nat.strong_induction_on generalizing state with
  | _ n ih =>
    intro valid
    rw [loop.eq_1]
    obtain ⟨out, finished, holds⟩ | ⟨next, continued, nextValid, decreases⟩ := step state valid
    · exact ⟨out, by simp only [finished, bind_ok], holds⟩
    · obtain ⟨out, run, holds⟩ := ih (remaining next) (rank ▸ decreases) next rfl nextValid
      exact ⟨out, by simp only [continued, bind_ok, run], holds⟩

theorem loop_total {State Output : Type}
    (body : State → Result (ControlFlow State Output)) (remaining : State → Nat)
    (invariant : State → Prop)
    (step : ∀ state, invariant state →
      (∃ out, body state = ok (.done out)) ∨
        (∃ next, body state = ok (.cont next) ∧ invariant next ∧ remaining next < remaining state)) :
    ∀ state, invariant state → ∃ out, loop body state = ok out := by
  intro state valid
  obtain ⟨out, run, _⟩ := loop_total_with body remaining invariant (fun _ => True) (by
    intro state valid
    rcases step state valid with ⟨out, finished⟩ | continued
    · exact .inl ⟨out, finished, trivial⟩
    · exact .inr continued) state valid
  exact ⟨out, run⟩

theorem r_total (v : ssa.ValId) (table : Slice ssa.ValId) : ∃ w, opt.ir.r v table = ok w := by
  unfold opt.ir.r
  simp only [lift, bind_ok]
  split
  · rename_i inside
    have bound : (UScalar.cast UScalarTy.Usize v).val < table.val.length := by scalar_tac
    exact ⟨table.val[(UScalar.cast UScalarTy.Usize v).val]'bound, by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem bound]⟩
  · exact ⟨v, rfl⟩

theorem r_all_total (values table : Slice ssa.ValId) : ∃ out, opt.ir.r_all values table = ok out := by
  unfold opt.ir.r_all opt.ir.r_all_loop
  refine loop_total _ (fun (current, k) => current.length - k.val)
    (fun (current, _) => current.length = values.length) ?_ _ rfl
  rintro ⟨current, k⟩ same
  simp only [opt.ir.r_all_loop.body]
  split
  · rename_i inside
    right
    have bound : k.val < current.val.length := by scalar_tac
    obtain ⟨w, rewrite⟩ := r_total (current.val[k.val]'bound) table
    have room : k.val + 1 ≤ Usize.max := by scalar_tac
    obtain ⟨next, incremented, nextVal⟩ : ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
      have := UScalar.add_equiv k 1#usize
      cases h : k + 1#usize <;> simp_all; scalar_tac
    refine ⟨(current.set k w, next), ?_, ?_, ?_⟩
    · simp [Slice.index_mut_usize, Slice.index_usize, Slice.getElem?_Usize_eq,
        List.getElem?_eq_getElem bound, rewrite, incremented]
    · simp [Slice.length, Slice.set_val_eq] at same ⊢; exact same
    · simp [Slice.length, Slice.set_val_eq]; omega
  · left
    exact ⟨_, rfl⟩

/-- The production lookup result. -/
noncomputable def rv (v : ssa.ValId) (table : Slice ssa.ValId) : ssa.ValId :=
  Classical.choose (r_total v table)

/-- The production result of rewriting a slice of operands. -/
noncomputable def rAll (values table : Slice ssa.ValId) : Slice ssa.ValId :=
  Classical.choose (r_all_total values table)

private theorem r_eq (v : ssa.ValId) (table : Slice ssa.ValId) : opt.ir.r v table = ok (rv v table) :=
  Classical.choose_spec (r_total v table)

private theorem r_all_eq (values table : Slice ssa.ValId) :
    opt.ir.r_all values table = ok (rAll values table) :=
  Classical.choose_spec (r_all_total values table)

theorem instr_subst_total (i : ssa.SsaInstr) (table : Slice ssa.ValId) :
    ∃ out, opt.ir.instr_subst_uses i table = ok out := by
  cases i <;> simp only [opt.ir.instr_subst_uses, r_eq, r_all_eq, lift, alloc.vec.Vec.deref_mut, bind_ok]
  all_goals first
    | exact ⟨_, rfl⟩
    | split <;> exact ⟨_, rfl⟩

theorem term_subst_total (t : ssa.SsaTerm) (table : Slice ssa.ValId) :
    ∃ out, opt.ir.term_subst_uses t table = ok out := by
  cases t <;> simp only [opt.ir.term_subst_uses, r_eq, r_all_eq, lift, alloc.vec.Vec.deref_mut, bind_ok]
  all_goals try exact ⟨_, rfl⟩
  rename_i value kind cases fallback defaults
  obtain ⟨out, run⟩ : ∃ out, opt.ir.term_subst_uses_loop table cases 0#usize = ok out := by
    unfold opt.ir.term_subst_uses_loop
    refine loop_total _ (fun (current, k) => current.length - k.val)
      (fun (current, _) => current.length = cases.length) ?_ _ rfl
    rintro ⟨current, k⟩ same
    simp only [opt.ir.term_subst_uses_loop.body]
    split
    · rename_i inside
      right
      have bound : k.val < current.val.length := by scalar_tac
      have room : k.val + 1 ≤ Usize.max := by scalar_tac
      obtain ⟨next, incremented, nextVal⟩ : ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
        have := UScalar.add_equiv k 1#usize
        cases h : k + 1#usize <;> simp_all; scalar_tac
      refine ⟨(current.set k { current.val[k.val] with args := { slice := rAll (current.val[k.val]).args.slice table } }, next), ?_, ?_, ?_⟩
      · simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize,
          List.getElem?_eq_getElem bound, r_all_eq, incremented, lift, alloc.vec.Vec.deref_mut]
      · simp [alloc.vec.Vec.length] at same ⊢; exact same
      · simp [alloc.vec.Vec.length]; omega
    · left
      exact ⟨_, rfl⟩
  exact ⟨.Switch (rv value table) kind out fallback { slice := rAll defaults.slice table }, by
    simp only [run, bind_ok]; rfl⟩

private theorem next_usize (k : Usize) (room : k.val + 1 ≤ Usize.max) :
    ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  cases h : k + 1#usize <;> simp_all; scalar_tac

private theorem slice_read {current : Slice ssa.ValId} {i : Usize} (inside : i.val < current.val.length) :
    Slice.index_usize current i = ok (current.val[i.val]'inside) := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem inside]

theorem resolve_subst_total (table : Slice ssa.ValId) : ∃ out, opt.rewrite.resolve_subst table = ok out := by
  have chase : ∀ (current : Slice ssa.ValId), current.length = table.length → ∀ (cur : ssa.ValId) (steps : Usize),
      ∃ out, opt.rewrite.resolve_subst_loop0_loop0 current table.len cur steps = ok out := by
    intro current same cur steps
    unfold opt.rewrite.resolve_subst_loop0_loop0
    refine loop_total _ (fun (_, k) => table.len.val - k.val) (fun _ => True) ?_ _ trivial
    rintro ⟨cur, k⟩ _
    simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok]
    split
    · rename_i inside
      have bound : (UScalar.cast UScalarTy.Usize cur).val < current.val.length := by
        simp only [Slice.length] at same; scalar_tac
      simp only [slice_read bound, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        ssa.ValId.Insts.CoreCmpPartialEqValId.eq, bind_ok]
      by_cases fixed : current.val[(UScalar.cast UScalarTy.Usize cur).val]'bound = cur
      · left; exact ⟨cur, by simp at fixed; simp [fixed]⟩
      · by_cases more : k < table.len
        · right
          obtain ⟨next, incremented, nextVal⟩ := next_usize k (by scalar_tac)
          refine ⟨(current.val[(UScalar.cast UScalarTy.Usize cur).val]'bound, next),
            by simp at fixed; simp [fixed, more, incremented], trivial, ?_⟩
          simp only [nextVal]
          scalar_tac
        · left; exact ⟨cur, by simp at fixed; simp [fixed, more]⟩
    · left; exact ⟨_, rfl⟩
  unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0
  dsimp only
  refine loop_total _ (fun (_, k) => table.len.val - k.val)
    (fun (current, _) => current.length = table.length) ?_ _ rfl
  rintro ⟨current, k⟩ same
  simp only [opt.rewrite.resolve_subst_loop0.body]
  split
  · rename_i inside
    right
    have bound : k.val < current.val.length := by simp only [Slice.length] at same; scalar_tac
    obtain ⟨out, chased⟩ := chase current same (current.val[k.val]'bound) 0#usize
    obtain ⟨next, incremented, nextVal⟩ := next_usize k (by scalar_tac)
    refine ⟨(current.set k out, next), ?_, ?_, ?_⟩
    · simp only [slice_read bound, chased, bind_ok, Slice.update, incremented,
        List.getElem?_eq_getElem bound]
      rfl
    · simp only [Slice.length, Slice.set_val_eq, List.length_set] at same ⊢; exact same
    · simp only [nextVal]; scalar_tac
  · left; exact ⟨_, rfl⟩

private theorem rewrite_block_instrs (blocks : alloc.vec.Vec ssa.SsaBlock) (table : Slice ssa.ValId)
    (b : Usize) (inside : b.val < blocks.val.length) :
    ∃ out, opt.rewrite.apply_subst_loop0_loop0 blocks table b 0#usize = ok out ∧
      out.val.length = blocks.val.length := by
  unfold opt.rewrite.apply_subst_loop0_loop0
  refine loop_total_with _
    (fun (state : alloc.vec.Vec ssa.SsaBlock × Usize) =>
      ((state.1.val[b.val]?).map (·.instrs.val.length)).getD 0 - state.2.val)
    (fun (state : alloc.vec.Vec ssa.SsaBlock × Usize) => state.1.val.length = blocks.val.length)
    (fun (out : alloc.vec.Vec ssa.SsaBlock) => out.val.length = blocks.val.length) ?_ _ rfl
  rintro ⟨current, i⟩ same
  have bound : b.val < current.val.length := same ▸ inside
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) current b =
      ok (current.val[b.val]'bound) := by
    simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
      List.getElem?_eq_getElem bound]
  simp only [opt.rewrite.apply_subst_loop0_loop0.body, read, bind_ok]
  split
  · rename_i more
    right
    have column : i.val < (current.val[b.val]'bound).instrs.val.length := by scalar_tac
    obtain ⟨rewritten, rewrite⟩ := instr_subst_total ((current.val[b.val]'bound).instrs.val[i.val]'column) table
    obtain ⟨next, incremented, nextVal⟩ := next_usize i (by scalar_tac)
    refine ⟨(current.set b { current.val[b.val]'bound with
      instrs := (current.val[b.val]'bound).instrs.set i rewritten }, next), ?_, ?_, ?_⟩
    · simp [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
        alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq,
        List.getElem?_eq_getElem bound, List.getElem?_eq_getElem column, rewrite, incremented]
    · simp only [alloc.vec.Vec.set_val_eq, List.length_set]; exact same
    · simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self bound, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem bound, List.length_set, nextVal]
      omega
  · left
    exact ⟨_, rfl, same⟩

/-- **Totality of the production substitution.** `apply_subst` succeeds on
every function and every table. -/
theorem apply_subst_total (f : ssa.SsaFunction) (table : Slice ssa.ValId) :
    ∃ out, opt.rewrite.apply_subst f table = ok out := by
  obtain ⟨resolved, resolving⟩ := resolve_subst_total table
  obtain ⟨parts, scanned⟩ : ∃ parts, opt.rewrite.apply_subst_loop0 f resolved 0#usize = ok parts := by
    unfold opt.rewrite.apply_subst_loop0
    refine loop_total _ (fun (state : ssa.SsaFunction × Usize) => state.1.blocks.val.length - state.2.val)
      (fun (state : ssa.SsaFunction × Usize) => state.1.blocks.val.length = f.blocks.val.length) ?_ _ rfl
    rintro ⟨current, b⟩ same
    simp only [opt.rewrite.apply_subst_loop0.body]
    split
    · rename_i more
      right
      have bound : b.val < current.blocks.val.length := by scalar_tac
      obtain ⟨rows, rowsRun, rowsLength⟩ := rewrite_block_instrs current.blocks resolved b bound
      have rowBound : b.val < rows.val.length := rowsLength ▸ bound
      obtain ⟨term, termRun⟩ := term_subst_total (rows.val[b.val]'rowBound).term resolved
      obtain ⟨next, incremented, nextVal⟩ := next_usize b (by scalar_tac)
      refine ⟨({ current with blocks := rows.set b { rows.val[b.val]'rowBound with term := term } }, next),
        ?_, ?_, ?_⟩
      · simp [rowsRun, alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
          alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_getElem rowBound,
          termRun, incremented]
      · simp only [alloc.vec.Vec.set_val_eq, List.length_set, rowsLength]; exact same
      · simp only [alloc.vec.Vec.set_val_eq, List.length_set, rowsLength, nextVal]
        omega
    · left
      exact ⟨_, rfl⟩
  obtain ⟨fi, i, i1, i2, cc, v, v1, v2, v3⟩ := parts
  exact ⟨_, by simp only [opt.rewrite.apply_subst, resolving, scanned, bind_ok]; rfl⟩

end BeamcProofs.Opt.Extracted.RewriteSubst
