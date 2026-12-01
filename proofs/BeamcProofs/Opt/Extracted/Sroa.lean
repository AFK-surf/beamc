import BeamcProofs.Ssa.VerifyCommon

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize sidx_ok spec_iff_ok vidx_ok)

private theorem clone_values (ids : alloc.vec.Vec ssa.ValId) :
    alloc.vec.CloneVec.clone ssa.ValId.Insts.CoreCloneClone ids = ok ids := by
  have clone := Slice.clone_spec (s := ids.slice)
    (clone := ssa.ValId.Insts.CoreCloneClone.clone) (fun _ _ => rfl)
  obtain ⟨slice, run, rfl⟩ := (spec_iff_ok _ _).mp clone
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone ssa.ValId.Insts.CoreCloneClone.clone ids.slice) _ = _
  rw [run, bind_ok]

/-- Successful lookup in the Rust witness checker returns the exact operands
of a tuple constructor at the recorded instruction definition. -/
theorem tuple_elems_sound {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {value : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId}
    (lookup : opt.sroa.tuple_elems f defs value = ok (some elems)) :
    ∃ block index row dst stack,
      defs.val[value.val]? = some (.Instr block index) ∧
      f.blocks.val[block.val]? = some row ∧
      row.instrs.val[index.val]? = some (.MakeTuple dst elems stack) := by
  unfold opt.sroa.tuple_elems at lookup
  simp only [lift, bind_ok] at lookup
  split at lookup
  · simp at lookup
  · rw [bind_eq_ok] at lookup
    obtain ⟨site, readDef, lookup⟩ := lookup
    obtain ⟨inDefs, defEq⟩ := sidx_ok _ _ _ readDef
    cases site <;> try solve | simp at lookup
    rename_i block index
    rw [bind_eq_ok] at lookup
    obtain ⟨row, readRow, lookup⟩ := lookup
    obtain ⟨inBlocks, rowEq⟩ := vidx_ok _ _ _ readRow
    rw [bind_eq_ok] at lookup
    obtain ⟨instr, readInstr, lookup⟩ := lookup
    obtain ⟨inRow, instrEq⟩ := vidx_ok _ _ _ readInstr
    cases instr <;> try solve | simp at lookup
    rename_i dst ids stack
    simp only [clone_values, bind_ok] at lookup
    have same : ids = elems := Option.some.inj (Result.ok_injective lookup)
    subst ids
    refine ⟨block, index, row, dst, stack, ?_, ?_, ?_⟩
    · simpa only [cast_usize] using
        (List.getElem?_eq_getElem inDefs).trans (congrArg some defEq.symm)
    · simpa only [cast_usize] using
        (List.getElem?_eq_getElem inBlocks).trans (congrArg some rowEq.symm)
    · simpa only [cast_usize] using
        (List.getElem?_eq_getElem inRow).trans (congrArg some instrEq.symm)

/-- The production arity check certifies a constructor with the requested
number of operands at the recorded return-value definition. -/
theorem returns_tuple_true {f : ssa.SsaFunction} {defs : Slice opt.cfg.DefSite}
    {value : ssa.ValId} {arity : U32}
    (accepted : opt.sroa.returns_tuple f defs value arity = ok true) :
    ∃ block index row dst elems stack,
      defs.val[value.val]? = some (.Instr block index) ∧
      f.blocks.val[block.val]? = some row ∧
      row.instrs.val[index.val]? = some (.MakeTuple dst elems stack) ∧
      elems.val.length = arity.val := by
  unfold opt.sroa.returns_tuple at accepted
  rw [bind_eq_ok] at accepted
  obtain ⟨result, lookup, accepted⟩ := accepted
  cases result with
  | none => simp at accepted
  | some elems =>
    simp only [lift, bind_ok] at accepted
    have arityEq : elems.len = UScalar.cast .Usize arity := by simpa using accepted
    obtain ⟨block, index, row, dst, stack, definition, found, constructor⟩ :=
      tuple_elems_sound lookup
    refine ⟨block, index, row, dst, elems, stack, definition, found, constructor, ?_⟩
    simpa using congrArg UScalar.val arityEq

end BeamcProofs.Opt.Extracted.Sroa
