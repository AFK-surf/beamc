import BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

/-! The edge `effect_of` lists for a `jump`: its target label. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftJumpEdges

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped LiftSelectEdges

/-- The `effect_of` of a `jump` lists its target label. -/
theorem jump_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isJump : ins.opcode = 61#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (targetArg : ins.args.val[0]? = some a)
    (labelOf : ssa.lift.label_of a = ok label) : label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [isJump] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  have same : a = a0 := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have h : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at h
    rw [h] at targetArg
    exact (Option.some.inj targetArg).symm
  subst same
  obtain rfl := Result.ok_injective (labelOf.symm.trans targetRun)
  change label ∈ v.val
  rw [BeamcProofs.Ssa.push_ok _ _ _ push]
  exact List.mem_append_right _ (List.mem_singleton_self _)

end BeamcProofs.Sim.BeamToSsa.LiftJumpEdges
