import BeamcCore.Lift.Funs
import BeamcProofs.Ssa.VerifyCommon

/-!
The lifter refuses a tail call (`call_last` 5, `call_only` 6, `call_ext_last` 8, `call_ext_only` 78,
`apply_last` 113) reached with a non-empty handler stack (`ssa/lift.rs`, the three tail-call arms,
fail-closed): a tail call leaves the frame, so an exception in the callee goes to the caller while the
source would unwind to the handler still open here. `beam_validator` rejects such bytecode when the
callee may return (`unfinished_catch_try`); it admits a callee that never returns, which the lifter
refuses too. So a successful dispatch of any of the five ran with an empty handler stack
(`tail_dispatch_empty`).
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftTailDispatch

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

-- Reduce the opcode matcher in hypothesis `run` to its selected branch, leaving binds intact.
open Lean Meta Elab Tactic in
local elab "reduce_dispatch_at_run" : tactic => withMainContext do
  let ldecl ← getLocalDeclFromUserName `run
  let some (_, left, right) := ldecl.type.eq? | throwError "expected equality"
  let selected ← withTransparency .all <| withCanUnfoldPred
    (fun _ i => pure (i.name != ``Aeneas.Std.bind && i.name != ``Bind.bind)) <| whnf left
  let goal ← getMainGoal
  replaceMainGoal [← goal.replaceLocalDeclDefEq ldecl.fvarId (← mkEq selected right)]

/-- The check the three arms make, on an empty handler stack. -/
theorem no_handler {state : FnLift} (empty : state.hstack.val = []) :
    alloc.vec.Vec.is_empty state.hstack = ok true := by
  simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, empty]

/-- A successful local or external tail call of the named-call family had no handler open. -/
theorem named_tail_empty {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {op : U16} {index : Usize} {done : Unit}
    (tail : op = 5#u16 ∨ op = 6#u16 ∨ op = 8#u16 ∨ op = 78#u16)
    (run : FnLift.lift_named_call state input args op index = ok (.Ok done, after)) :
    state.hstack.val = [] := by
  by_contra nonempty
  have flag : alloc.vec.Vec.is_empty state.hstack = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, nonempty]
  unfold FnLift.lift_named_call at run
  rcases tail with rfl | rfl | rfl | rfl <;>
  · reduce_dispatch_at_run
    rw [flag, bind_ok] at run
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run

/-- A successful `apply_last` had no handler open. -/
theorem apply_last_empty {state after : FnLift} {input : LiftInput} {args : Slice beam.BeamArg}
    {index : Usize} {done : Unit}
    (run : FnLift.lift_apply_or_make_fun state input args 113#u16 index = ok (.Ok done, after)) :
    state.hstack.val = [] := by
  by_contra nonempty
  have flag : alloc.vec.Vec.is_empty state.hstack = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, nonempty]
  unfold FnLift.lift_apply_or_make_fun at run
  reduce_dispatch_at_run
  rw [flag, bind_ok] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run

/-- **A tail call the lifter accepts has no handler open**, for each of the five tail-call opcodes. -/
theorem tail_dispatch_empty {state after : FnLift} {input : LiftInput} {index block skip : Usize}
    {ins : beam.BeamInstr} (bytecode : input.m.code.val[index.val]? = some ins)
    (opcode : ins.opcode = 5#u16 ∨ ins.opcode = 6#u16 ∨ ins.opcode = 8#u16 ∨ ins.opcode = 78#u16 ∨
      ins.opcode = 113#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    state.hstack.val = [] := by
  have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.BeamInstr)
      input.m.code index = ok ins := by
    simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, bytecode]
  rw [FnLift.lift_instr, indexed, bind_ok] at run
  rcases opcode with op | op | op | op | op
  all_goals
    rw [op] at run
    reduce_dispatch_at_run
    obtain ⟨⟨outcome, next⟩, called, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases outcome with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok _ =>
      first
      | exact named_tail_empty (.inl rfl) called
      | exact named_tail_empty (.inr (.inl rfl)) called
      | exact named_tail_empty (.inr (.inr (.inl rfl))) called
      | exact named_tail_empty (.inr (.inr (.inr rfl))) called
      | exact apply_last_empty called

end BeamcProofs.Sim.BeamToSsa.LiftTailDispatch
