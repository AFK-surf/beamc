import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.ScalarEval

namespace BeamcProofs.Opt.Extracted.LiftEmission

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok cast_usize push_ok spec_iff_ok loop_ind sidx_ok add1_ok)

/-- Reading a defined register selects the value already assigned to its
CoreSSA name. The production lifter uses this for register operands. -/
theorem read_register_value {regs : Slice (Option ssa.ValId)} {reg : U32}
    {value : ssa.ValId} (defined : regs.val[reg.val]? = some (some value)) :
    ssa.lift.read_register regs reg = ok (.Ok value) := by
  let i := UScalar.cast .Usize reg
  have bound : i.val < regs.val.length := by
    simpa [i, cast_usize] using (List.getElem?_eq_some_iff.mp defined).1
  have enabled : i < Slice.len regs := by
    change i.val < (Slice.len regs).val
    simpa using bound
  have indexed : Slice.index_usize regs i = ok (some value) := by
    unfold Slice.index_usize
    simp only [show regs[i]? = regs.val[reg.val]? from by simp [i], defined]
  have enabled' : ¬ Slice.len regs ≤ UScalar.cast .Usize reg := not_le.mpr enabled
  have indexed' : Slice.index_usize regs (UScalar.cast .Usize reg) = ok (some value) := indexed
  simp only [ssa.lift.read_register, lift, bind_ok, enabled', ite_false, indexed']

/-- A register-to-register move adds no SSA instruction. It changes the
destination register's binding to the source's existing SSA id. -/
theorem write_register_binding (regs : Slice (Option ssa.ValId)) (reg : U32)
    (value : ssa.ValId) (bound : reg.val < regs.val.length) :
    ∃ out, ssa.lift.write_register regs reg value = ok out ∧
      out.val = regs.val.set reg.val (some value) := by
  have inside : (UScalar.cast .Usize reg).val < regs.val.length := by
    simpa only [cast_usize] using bound
  obtain ⟨out, run, shape⟩ := (spec_iff_ok _ _).1
    (Slice.update_spec regs (UScalar.cast .Usize reg) (some value) inside)
  refine ⟨out, ?_, ?_⟩
  · simpa [ssa.lift.write_register, lift, bind_ok] using run
  · simpa only [Slice.set_val_eq, cast_usize] using congrArg
      (fun s : Slice (Option ssa.ValId) => s.val) shape

private theorem terminate_block_spec (blocks : Slice ssa.SsaBlock) (current : U32)
    (term : ssa.SsaTerm) (inside : current.val < blocks.val.length) :
    ∃ out, ssa.lift.terminate_block blocks (some current) term = ok (out, none) ∧
      out.val = blocks.val.set current.val { blocks.val[current.val] with term } := by
  let i := UScalar.cast .Usize current
  have bound : i.val < blocks.val.length := by simpa [i, cast_usize] using inside
  obtain ⟨⟨old, put⟩, indexed, oldEq, putEq⟩ := (spec_iff_ok _ _).1
    (Slice.index_mut_usize_spec blocks i bound)
  have restored : put old = blocks := by
    apply Slice.ext
    rw [putEq, Slice.set_val_eq, oldEq, List.set_getElem_self]
  have read : Slice.index_mut_usize blocks (UScalar.cast .Usize current) = ok (old, put) :=
    indexed
  refine ⟨put { old with term }, ?_, ?_⟩
  · simp only [ssa.lift.terminate_block, lift, bind_ok, read]
    change Std.bind (Slice.index_mut_usize (put old) (UScalar.cast .Usize current))
      (fun (updated, writeBack) => ok (writeBack { updated with term }, none)) = _
    rw [restored, read, bind_ok]
  · simp [putEq, Slice.set_val_eq, oldEq, i]

/-- Finishing a jump writes the resolved target and ordered arguments and
closes the current block. -/
theorem finish_jump_block (blocks : Slice ssa.SsaBlock) (current : U32)
    (target : ssa.BlockId) (args : alloc.vec.Vec ssa.ValId)
    (inside : current.val < blocks.val.length) :
    ∃ out, ssa.lift.finish_jump blocks (some current) target args = ok (out, none) ∧
      out.val = blocks.val.set current.val
        { blocks.val[current.val] with term := .Jump target args } := by
  simpa only [ssa.lift.finish_jump] using
    terminate_block_spec blocks current (.Jump target args) inside

/-- The production return uses one value, the SSA binding of BEAM x0. -/
theorem finish_return_block (blocks : Slice ssa.SsaBlock) (current : U32) (value : ssa.ValId)
    (inside : current.val < blocks.val.length) :
    ∃ out values, ssa.lift.finish_return blocks (some current) value = ok (out, none) ∧
      values.val = [value] ∧
      out.val = blocks.val.set current.val
        { blocks.val[current.val] with term := .Return values } := by
  let empty := alloc.vec.Vec.with_capacity ssa.ValId 1#usize
  have capacity : empty.val.length < Usize.max := by
    have sufficient := usize_max_ge
    rw [UScalar.max_USize_eq] at sufficient
    change 0 < Usize.max
    omega
  obtain ⟨values, pushed, vals⟩ := (spec_iff_ok _ _).1
    (alloc.vec.Vec.push_spec empty value capacity)
  obtain ⟨out, finished, shape⟩ := terminate_block_spec blocks current (.Return values) inside
  refine ⟨out, values, ?_, vals, shape⟩
  simpa only [ssa.lift.finish_return, show alloc.vec.Vec.with_capacity ssa.ValId 1#usize =
    empty from rfl, pushed, bind_ok] using finished

/-- An ordinary BEAM jump passes its target's registers in parameter
order. The failure-edge x0 substitution is separate from this case. -/
theorem collect_jump_arguments {regs : Slice (Option ssa.ValId)}
    {paramRegs : Slice U32} {args : alloc.vec.Vec ssa.ValId} (values : List ssa.ValId)
    (sameLength : values.length = paramRegs.val.length)
    (assigned : ∀ (i : Nat) (reg : U32) (value : ssa.ValId), paramRegs.val[i]? = some reg → values[i]? = some value →
      regs.val[reg.val]? = some (some value))
    (run : ssa.lift.collect_edge_args regs paramRegs none = ok (some args)) :
    args.val = values := by
  unfold ssa.lift.collect_edge_args at run
  obtain ⟨⟨result, missing⟩, steps, done⟩ := (bind_eq_ok _ _ _).mp run
  have nonempty : missing = false ∧ result = args := by cases missing <;> simp_all
  obtain ⟨rfl, rfl⟩ := nonempty
  unfold ssa.lift.collect_edge_args_loop at steps
  refine loop_ind _ (fun (state : alloc.vec.Vec ssa.ValId × Usize × Bool) =>
      paramRegs.val.length - state.2.1.val)
    (fun (acc, k, missing) => k.val ≤ paramRegs.val.length ∧ missing = false ∧
      acc.val = values.take k.val)
    (fun output => output.1.val = values) ?_ _ _ ⟨by simp, rfl, rfl⟩ steps
  rintro ⟨acc, k, missing⟩ ⟨bounded, rfl, argPrefix⟩
  constructor
  · intro output done
    simp only [ssa.lift.collect_edge_args_loop.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i pastEnd
      have endReached : paramRegs.val.length ≤ k.val := by simpa using pastEnd
      have complete : k.val = values.length := by omega
      have eq : (acc, false) = output := by simpa using done
      subst output
      rw [argPrefix, complete, List.take_length]
  · intro next step
    simp only [ssa.lift.collect_edge_args_loop.body] at step
    split at step
    · simp only [Bool.false_eq_true, ite_false] at step
      obtain ⟨reg, indexed, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨inside, regAt⟩ := sidx_ok _ _ _ indexed
      have valueInside : k.val < values.length := by omega
      have regAtSome : paramRegs.val[k.val]? = some reg := by
        rw [List.getElem?_eq_getElem inside, regAt]
      have lookup := assigned k.val reg values[k.val] regAtSome
        (List.getElem?_eq_getElem valueInside)
      have read : Slice.index_usize regs (UScalar.cast .Usize reg) =
          ok (some values[k.val]) := by
        unfold Slice.index_usize
        rw [show regs[UScalar.cast .Usize reg]? = regs.val[reg.val]? from by simp, lookup]
      obtain ⟨operand, selected, step⟩ := (bind_eq_ok _ _ _).mp step
      have operandEq : operand = some values[k.val] := by
        split at selected <;> simp only [lift, bind_ok] at selected
        all_goals exact Result.ok_injective (selected.symm.trans read)
      subst operand
      obtain ⟨state, pushed, step⟩ := (bind_eq_ok _ _ _).mp step
      change Std.bind (alloc.vec.Vec.push acc values[k.val])
        (fun a => ok (a, false)) = ok state at pushed
      obtain ⟨acc', pushedRun, sameState⟩ := (bind_eq_ok _ _ _).mp pushed
      cases Result.ok_injective sameState
      obtain ⟨k', advanced, step⟩ := (bind_eq_ok _ _ _).mp step
      have eq : (acc', k', false) = next := by simpa using step
      subst next
      have successor := add1_ok _ _ advanced
      refine ⟨⟨by omega, rfl, ?_⟩, by simp only; omega⟩
      rw [push_ok _ _ _ pushedRun, argPrefix, successor, List.take_succ_eq_append_getElem valueInside]
    · simp at step

/-- Entering a lifted function appends one real reduction check to the
entry block and selects that block for subsequent emission. -/
theorem start_entry_check {blocks : Slice ssa.SsaBlock} {regs outRegs : Slice (Option ssa.ValId)}
    {current outCurrent : Option U32} {entry : U32} {params : Slice ssa.ValId}
    {out : Slice ssa.SsaBlock} (inside : entry.val < blocks.val.length)
    (run : ssa.lift.start_entry blocks regs current entry params = ok (out, outRegs, outCurrent)) :
    outCurrent = some entry ∧
      ∃ instrs, instrs.val = blocks.val[entry.val].instrs.val ++ [.RedsCheck 1#u32] ∧
        out.val = blocks.val.set entry.val { blocks.val[entry.val] with instrs } := by
  let i := UScalar.cast .Usize entry
  have bound : i.val < blocks.val.length := by simpa [i, cast_usize] using inside
  obtain ⟨⟨block, put⟩, indexed, blockEq, putEq⟩ := (spec_iff_ok _ _).1
    (Slice.index_mut_usize_spec blocks i bound)
  have read : Slice.index_mut_usize blocks (UScalar.cast .Usize entry) = ok (block, put) :=
    indexed
  simp only [ssa.lift.start_entry, lift, bind_ok, read] at run
  change Std.bind (alloc.vec.Vec.push block.instrs (.RedsCheck 1#u32))
    (fun instrs => Std.bind (ssa.lift.start_entry_loop regs params 0#usize)
      (fun updated => ok (put { block with instrs }, updated, some entry))) = _ at run
  obtain ⟨instrs, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, done⟩ := (bind_eq_ok _ _ _).mp run
  have eq := Result.ok_injective done
  have cursor : some entry = outCurrent := congrArg (fun result => result.2.2) eq
  have output : put { block with instrs } = out := congrArg Prod.fst eq
  refine ⟨cursor.symm, instrs, ?_, ?_⟩
  · simpa [blockEq, i] using push_ok _ _ _ pushed
  · simp [← output, putEq, Slice.set_val_eq, blockEq, i]

end BeamcProofs.Opt.Extracted.LiftEmission
