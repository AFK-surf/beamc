import BeamcProofs.Sim.BeamToSsa.LiftTryClosureDriver
import BeamcProofs.Sim.BeamToSsa.LiftTryClosureVerify
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open scoped Evaluation

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private def index (isCaller : Bool) : Usize := if isCaller then 0#usize else 1#usize
private def pools : alloc.vec.Vec (alloc.vec.Vec ssa.LitNode) := vec [vec [], vec []]

private theorem planned (raises : Bool) (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) (isCaller : Bool) :
    lift_planned (planFromAtoms raises table) (index isCaller) = ok (.Ok (function raises isCaller, vec [])) := by
  let plan := planFromAtoms raises table
  let fid := (function raises isCaller).id
  have castIndex : UScalar.cast .Usize fid = index isCaller := by
    apply UScalar.eq_of_val_eq
    cases isCaller
    · change (UScalar.cast .Usize 1#u32).val = 1
      simp
    · change (UScalar.cast .Usize 0#u32).val = 0
      simp
  have castId : UScalar.cast .U32 (index isCaller) = fid := by
    apply UScalar.eq_of_val_eq
    cases isCaller
    · change (UScalar.cast .U32 1#usize).val = 1
      simp
    · change (UScalar.cast .U32 0#usize).val = 0
      simp
  have castModule : UScalar.cast .Usize (info isCaller).module = 0#usize := by
    apply UScalar.eq_of_val_eq
    cases isCaller
    all_goals change (UScalar.cast .Usize 0#u32).val = 0
    all_goals simp
  have castArity : UScalar.cast .U16 (info isCaller).arity = (function raises isCaller).arity := by
    cases isCaller <;> with_unfolding_all rfl
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.funcs (UScalar.cast .Usize fid) = ok (info isCaller) := by
    rw [castIndex]
    cases isCaller <;> with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.prog.modules (UScalar.cast .Usize (info isCaller).module) = ok (beamModule raises) := by
    rw [castModule]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.mods (UScalar.cast .Usize (info isCaller).module) = ok moduleContext := by
    rw [castModule]
    with_unfolding_all rfl
  have parameters : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize (info isCaller).arity) = ok (function raises isCaller).param_types := by
    rw [Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    cases isCaller
    all_goals simp [info, callerInfo, calleeInfo, function, caller, callee, TailCall.callee, echoFn, vec, alloc.vec.Vec.from_val]
  have inputEq : (⟨plan.ctx.atoms.names.deref, plan.ctx.extra, beamModule raises, moduleContext,
      plan.literals.deref⟩ : ssa.lift.LiftInput) = input raises := by
    change (⟨table.names.deref, TryCall.extraAtoms, beamModule raises, moduleContext,
      (vec []).deref⟩ : ssa.lift.LiftInput) = input raises
    rw [names]
    rfl
  have built := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (inputEq.symm ▸ prepared raises isCaller) (inputEq.symm ▸ emitted_ok raises isCaller) (compacted raises isCaller) parameters
  rw [castArity] at built
  have liftFn : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref fid =
      ok (.Ok (function raises isCaller, vec [])) := by
    cases isCaller <;> exact built
  change lift_planned plan (index isCaller) = _
  simp only [lift_planned, lift, bind_ok, castId, liftFn, core.result.Result.Insts.CoreOpsTry.branch]
  change Aeneas.Std.bind (ssa.verify.verify_function (function raises isCaller)) _ = _
  simp only [verified, bind_ok]

private theorem finished (raises : Bool) (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) :
    lift_finish (planFromAtoms raises table) (functions raises) pools = ok (.Ok (compiledProgram raises)) := by
  have assembled : lift_finish (planFromAtoms raises table) (functions raises) pools =
      ok (.Ok { compiledProgram raises with atom_table := table.names }) := by
    cases raises <;> rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  rw [assembled, names]
  rfl

theorem compiles (raises : Bool) (table : ssa.atoms.AtomTable) (ready : lift_prepare (beamProgram raises) = ok (.Ok (planFromAtoms raises table)))
    (names : table.names = ClosureCall.atoms) : lift_program (beamProgram raises) = ok (.Ok (compiledProgram raises)) := by
  refine LiftParallel.sequential_at_prepared_base ready (finished raises table names) ?_ ?_
  · intro i inside
    change i < 2 at inside
    have row : i = 0 ∨ i = 1 := by omega
    rcases row with rfl | rfl <;> simp [LiftAssembly.poolPrefix, pools, vec]
  · intro i f localLits row pool
    have inside := (List.getElem?_eq_some_iff.mp row).1
    change i.val < 2 at inside
    have selected : i.val = 0 ∨ i.val = 1 := by omega
    rcases selected with selected | selected
    · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by simpa using selected)
      obtain rfl := Option.some.inj row.symm
      obtain rfl := Option.some.inj pool.symm
      exact planned raises table names true
    · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq (by simpa using selected)
      obtain rfl := Option.some.inj row.symm
      obtain rfl := Option.some.inj pool.symm
      exact planned raises table names false

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryClosure
