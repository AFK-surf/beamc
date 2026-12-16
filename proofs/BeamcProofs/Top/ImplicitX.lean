/-
**`implicit_x` of the call instructions** (frames switch U1, F-A): the implicit X count `compute_layout`
raises `nx` to, for the calls whose arity operand is it. Used to bound the X registers a call's
dispatch collects (`LiftF0Sites.XArgsBelow`) without the register file being the X bank alone.
-/
import BeamcCore.Lift.Funs

namespace BeamcProofs.Top.ImplicitX

open Aeneas Aeneas.Std Result

/-- `implicit_x` of an instruction whose first operand is the unsigned arity `n`, for the calls
whose implicit X count is that arity (`call` 4, `call_last` 5, `call_only` 6, `call_ext_only` 78). -/
theorem implicit_x_first {ins : beamc_core.beam.BeamInstr} {n : U64}
    (op : ins.opcode = 4#u16 ∨ ins.opcode = 5#u16 ∨ ins.opcode = 6#u16 ∨ ins.opcode = 78#u16)
    (h0 : ins.args.val[0]? = some (.Unsigned n)) :
    BeamcCore.Lift.ssa.lift.implicit_x ins = ok (UScalar.cast .U32 n) := by
  unfold BeamcCore.Lift.ssa.lift.implicit_x
  have len : 0 < ins.args.val.length := (List.getElem?_eq_some_iff.mp h0).1
  have ne : alloc.vec.Vec.is_empty ins.args = ok false := by
    simp [alloc.vec.Vec.is_empty]; intro e; simp [e] at len
  have at0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg) ins.args 0#usize =
      ok (.Unsigned n) := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have e : ins.args[(0#usize : Usize).val]? = ins.args.val[0]? := rfl
    rw [e, h0]; rfl
  rcases op with o | o | o | o <;> simp [ne, at0, BeamcCore.Lift.ssa.lift.uval, o]

/-- `implicit_x` of `call_fun2 Tag Arity Func`: the arity (second operand). -/
theorem implicit_x_call_fun2 {ins : beamc_core.beam.BeamInstr} {n : U64} (op : ins.opcode = 178#u16)
    (h1 : ins.args.val[1]? = some (.Unsigned n)) :
    BeamcCore.Lift.ssa.lift.implicit_x ins = ok (UScalar.cast .U32 n) := by
  unfold BeamcCore.Lift.ssa.lift.implicit_x
  have len : 1 < ins.args.val.length := (List.getElem?_eq_some_iff.mp h1).1
  have ne : alloc.vec.Vec.is_empty ins.args = ok false := by
    simp [alloc.vec.Vec.is_empty]; intro e; simp [e] at len
  obtain ⟨a0, h0⟩ : ∃ a0, ins.args.val[0]? = some a0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have at0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg) ins.args 0#usize =
      ok a0 := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have e : ins.args[(0#usize : Usize).val]? = ins.args.val[0]? := rfl
    rw [e, h0]; rfl
  have at1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg) ins.args 1#usize =
      ok (.Unsigned n) := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have e : ins.args[(1#usize : Usize).val]? = ins.args.val[1]? := rfl
    rw [e, h1]; rfl
  cases a0 <;> simp [ne, at0, at1, BeamcCore.Lift.ssa.lift.uval, op] <;> split <;> simp

/-- `implicit_x` of `call_fun Arity`: the arity plus the closure register `x[Arity]`. -/
theorem implicit_x_call_fun {ins : beamc_core.beam.BeamInstr} {n : U64} (op : ins.opcode = 75#u16)
    (h0 : ins.args.val[0]? = some (.Unsigned n)) (small : n.val ≤ 255) :
    ∃ ix : U32, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix ∧ ix.val = n.val + 1 := by
  unfold BeamcCore.Lift.ssa.lift.implicit_x
  have len : 0 < ins.args.val.length := (List.getElem?_eq_some_iff.mp h0).1
  have ne : alloc.vec.Vec.is_empty ins.args = ok false := by
    simp [alloc.vec.Vec.is_empty]; intro e; simp [e] at len
  have at0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.beam.BeamArg) ins.args 0#usize =
      ok (.Unsigned n) := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have e : ins.args[(0#usize : Usize).val]? = ins.args.val[0]? := rfl
    rw [e, h0]; rfl
  have castV : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
  obtain ⟨ix, hix, ixv⟩ : ∃ ix : U32, UScalar.cast .U32 n + 1#u32 = ok ix ∧ ix.val = n.val + 1 := by
    have := UScalar.add_equiv (UScalar.cast .U32 n) 1#u32
    cases h : UScalar.cast .U32 n + 1#u32 with
    | ok ix => rw [h] at this; exact ⟨ix, rfl, by simp at this; omega⟩
    | fail e => rw [h] at this; simp at this; omega
    | div => rw [h] at this; simp at this
  refine ⟨ix, ?_, ixv⟩
  simp [ne, at0, BeamcCore.Lift.ssa.lift.uval, op, hix]

end BeamcProofs.Top.ImplicitX
