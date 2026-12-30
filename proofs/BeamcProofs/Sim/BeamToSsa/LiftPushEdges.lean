import BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

/-! The handler label `effect_of` pushes for a `try` or `catch`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftPushEdges

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped LiftSelectEdges

/-- The `effect_of` of a `try` or `catch` pushes its handler label. -/
theorem push_label {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (isPush : ins.opcode = 104#u16 ∨ ins.opcode = 62#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {a : beam.BeamArg} {label : U32} (labelArg : ins.args.val[1]? = some a)
    (labelOf : ssa.lift.label_of a = ok label) : ∃ y isCatch, e0.push = some (y, label, isCatch) := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rcases isPush with opcode | opcode
  all_goals
    rw [opcode] at run
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨y, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a1, a1At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have same : a = a1 := by
      obtain ⟨inside, a1Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a1At
      have h : ins.args.val[(1#usize).val]? = some a1 := by rw [List.getElem?_eq_getElem inside, a1Val]
      change ins.args.val[1]? = some a1 at h
      rw [h] at labelArg
      exact (Option.some.inj labelArg).symm
    subst same
    obtain rfl := Result.ok_injective (labelOf.symm.trans targetRun)
    exact ⟨y, _, rfl⟩

end BeamcProofs.Sim.BeamToSsa.LiftPushEdges
