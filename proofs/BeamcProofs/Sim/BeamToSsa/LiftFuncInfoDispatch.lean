import BeamcProofs.Sim.BeamToSsa.LiftRegisters

/-!
The lifter refuses a `func_info` (opcode 2) reached with a non-empty handler stack
(`ssa/lift.rs`, the `OP_FUNC_INFO` arm of `lift_instr`, fail-closed): a successful dispatch of
`func_info` ran with an empty handler stack.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftFuncInfo

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

-- Reduce the dispatcher match in hypothesis `run` to its selected branch, leaving binds intact
-- (as `LiftLiteral.beamc_lift_reduce_head` does for a goal).
open Lean Meta Elab Tactic in
local elab "reduce_dispatch_at_run" : tactic => withMainContext do
  let ldecl ← getLocalDeclFromUserName `run
  let some (_, left, right) := ldecl.type.eq? | throwError "expected equality"
  let selected ← withTransparency .all <| withCanUnfoldPred
    (fun _ i => pure (i.name != ``Aeneas.Std.bind && i.name != ``Bind.bind)) <| whnf left
  let goal ← getMainGoal
  replaceMainGoal [← goal.replaceLocalDeclDefEq ldecl.fvarId (← mkEq selected right)]

theorem func_info_dispatch_empty {state after : FnLift} {input : LiftInput}
    {index block skip : Usize} {ins : beamc_core.beam.BeamInstr}
    (bytecode : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 2#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    state.hstack.val = [] := by
  have indexed := LiftRegisters.indexed_of_getElem? input.m.code index ins bytecode
  rw [FnLift.lift_instr, indexed, bind_ok, opcode] at run
  by_contra nonempty
  have flag : alloc.vec.Vec.is_empty state.hstack = ok false := by
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, nonempty]
  reduce_dispatch_at_run
  rw [flag, bind_ok] at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  cases Result.ok_injective run

end BeamcProofs.Sim.BeamToSsa.LiftFuncInfo
