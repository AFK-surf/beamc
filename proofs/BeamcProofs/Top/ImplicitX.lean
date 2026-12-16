/-
**`implicit_x` of the call instructions** (frames switch U1, F-A): the implicit X count `compute_layout`
raises `nx` to, for the calls whose arity operand is it. Used to bound the X registers a call's
dispatch collects (`LiftF0Sites.XArgsBelow`) without the register file being the X bank alone.
-/
import BeamcProofs.Sim.BeamToSsa.LiftRegisters

namespace BeamcProofs.Top.ImplicitX

open Aeneas Aeneas.Std Result
open BeamcProofs.Ssa (bind_eq_ok)

/-- `implicit_x` of an instruction whose first operand is the unsigned arity `n`, for the calls
whose implicit X count is that arity (`call` 4, `call_last` 5, `call_only` 6, `call_ext_only` 78). -/
theorem implicit_x_first {ins : beamc_core.beam.BeamInstr} {n : U64}
    (op : ins.opcode = 4#u16 ∨ ins.opcode = 5#u16 ∨ ins.opcode = 6#u16 ∨ ins.opcode = 78#u16)
    (h0 : ins.args.val[0]? = some (.Unsigned n)) :
    BeamcCore.Lift.ssa.lift.implicit_x ins = ok (UScalar.cast .U32 n) := by
  unfold BeamcCore.Lift.ssa.lift.implicit_x
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  have len : ins.args.val.length ≠ 0 := by
    have := (List.getElem?_eq_some_iff.mp h0).1; omega
  split
  · rename_i hz; simp only [decide_eq_true_eq] at hz; exact absurd hz len
  · rw [BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? ins.args 0#usize _ h0, bind_ok]
    simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok]
    rcases op with o | o | o | o <;> rw [o] <;> rfl

/-- `implicit_x` of `call_fun2 Tag Arity Func`: the arity (second operand). -/
theorem implicit_x_call_fun2 {ins : beamc_core.beam.BeamInstr} {n : U64} (op : ins.opcode = 178#u16)
    (h1 : ins.args.val[1]? = some (.Unsigned n)) :
    BeamcCore.Lift.ssa.lift.implicit_x ins = ok (UScalar.cast .U32 n) := by
  unfold BeamcCore.Lift.ssa.lift.implicit_x
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  have len1 : 1 < ins.args.val.length := (List.getElem?_eq_some_iff.mp h1).1
  obtain ⟨a0, h0⟩ : ∃ a0, ins.args.val[0]? = some a0 := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨u0, hu0⟩ : ∃ v, BeamcCore.Lift.ssa.lift.uval a0 = ok v := by
    cases a0 <;> simp only [BeamcCore.Lift.ssa.lift.uval] <;>
      first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)
  split
  · rename_i hz; simp only [decide_eq_true_eq] at hz
    have len : ins.args.val.length ≠ 0 := by omega
    exact absurd hz len
  · rw [BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? ins.args 0#usize _ h0, bind_ok, hu0, bind_ok,
      bind_ok, op]
    simp only [BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? ins.args 1#usize _ h1, bind_ok,
      BeamcCore.Lift.ssa.lift.uval]
    first | rfl | decide

/-- `implicit_x` of `call_fun Arity`: the arity plus the closure register `x[Arity]`. -/
theorem implicit_x_call_fun {ins : beamc_core.beam.BeamInstr} {n : U64} (op : ins.opcode = 75#u16)
    (h0 : ins.args.val[0]? = some (.Unsigned n)) (small : n.val ≤ 255) :
    ∃ ix : U32, BeamcCore.Lift.ssa.lift.implicit_x ins = ok ix ∧ ix.val = n.val + 1 := by
  have castV : (UScalar.cast .U32 n).val = n.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.U32_numBits_eq]; omega
  obtain ⟨ix, hix⟩ : ∃ ix : U32, UScalar.cast .U32 n + 1#u32 = ok ix ∧ ix.val = n.val + 1 := by
    have h := UScalar.add_equiv (UScalar.cast .U32 n) 1#u32
    revert h
    cases e : UScalar.cast .U32 n + 1#u32 <;> intro h <;> simp_all <;> scalar_tac
  refine ⟨ix, ?_, hix.2⟩
  unfold BeamcCore.Lift.ssa.lift.implicit_x
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  have len : ins.args.val.length ≠ 0 := by
    have := (List.getElem?_eq_some_iff.mp h0).1; omega
  split
  · rename_i hz; simp only [decide_eq_true_eq] at hz; exact absurd hz len
  · rw [BeamcProofs.Sim.BeamToSsa.LiftRegisters.indexed_of_getElem? ins.args 0#usize _ h0, bind_ok]
    simp only [BeamcCore.Lift.ssa.lift.uval, bind_ok]
    rw [op]
    exact hix.1

end BeamcProofs.Top.ImplicitX
