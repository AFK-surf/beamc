import BeamcProofs.Sim.BeamToSsa.LiftListReverseDriver
import BeamcProofs.Sim.BeamToSsa.LiftListReversePrepare
import BeamcProofs.Sim.BeamToSsa.LiftListReverseTarget
import BeamcProofs.Sim.BeamToSsa.LiftListReverseVerify
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse

open Aeneas Aeneas.Std Result Spec FullMachine BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem planned (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) :
    lift_planned (planFromAtoms table) 0#usize = ok (.Ok (function, vec [])) := by
  let plan := planFromAtoms table
  have castZero : UScalar.cast .Usize (0#u32) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp
  have castId : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  have castArity : UScalar.cast .U16 info.arity = 2#u16 := by
    apply UScalar.eq_of_val_eq
    simp [info]
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.funcs (UScalar.cast .Usize (0#u32)) = ok info := by
    rw [castZero]
    with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.prog.modules (UScalar.cast .Usize info.module) = ok beamModule := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [castZero]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.mods (UScalar.cast .Usize info.module) = ok moduleContext := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [castZero]
    with_unfolding_all rfl
  have parameters : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize info.arity) = ok (vec [.Term, .Term]) := by
    rw [Evaluation.replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp [info, vec, alloc.vec.Vec.from_val]
  have inputEq : (⟨plan.ctx.atoms.names.deref, plan.ctx.extra, beamModule, moduleContext,
      plan.literals.deref⟩ : ssa.lift.LiftInput) = input := by
    change (⟨table.names.deref, TryCall.extraAtoms, beamModule, moduleContext, (vec []).deref⟩ :
      ssa.lift.LiftInput) = input
    rw [names]
    rfl
  have built := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (inputEq.symm ▸ prepared) (inputEq.symm ▸ emitted_ok) compacted parameters
  rw [castArity] at built
  have liftFn : ssa.lift.lift_function plan.prog plan.ctx plan.literals.deref 0#u32 =
      ok (.Ok (function, vec [])) := built
  change lift_planned plan 0#usize = _
  simp only [lift_planned, lift, bind_ok, castId, liftFn, core.result.Result.Insts.CoreOpsTry.branch]
  change Aeneas.Std.bind (ssa.verify.verify_function function) _ = _
  simp only [verified, bind_ok]

private theorem finished (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) :
    lift_finish (planFromAtoms table) (vec [function]) (vec [vec []]) = ok (.Ok compiledProgram) := by
  have result : lift_finish (planFromAtoms table) (vec [function]) (vec [vec []]) =
      ok (.Ok { compiledProgram with atom_table := ClosureCall.atoms }) := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  rw [result]
  rfl

theorem compiles (table : ssa.atoms.AtomTable) (preparedPlan : lift_prepare beamProgram = ok (.Ok (planFromAtoms table)))
    (names : table.names = ClosureCall.atoms) : lift_program beamProgram = ok (.Ok compiledProgram) := by
  refine LiftParallel.sequential_at_prepared_base preparedPlan (finished table names) ?_ ?_
  · intro i inside
    change i < 1 at inside
    obtain rfl : i = 0 := by omega
    simp [LiftAssembly.poolPrefix]
  · intro i f localLits row pool
    have inside := (List.getElem?_eq_some_iff.mp row).1
    change i.val < 1 at inside
    have index : i.val = 0 := by omega
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by simpa using index)
    obtain rfl := Option.some.inj row.symm
    obtain rfl := Option.some.inj pool.symm
    exact planned table names

/-- The extracted compiler links both list guards, the data instructions and
self-tail call. From the same arguments and sufficient reduction budget, both
machines reverse a proper list onto the accumulator or reject an integer tail. -/
theorem production_list_reverse :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 2 = .function 2 ∧
      target.tables.exports 31 32 2 = .function 0 ∧
      (decoded table).1.fetch ⟨31, 3⟩ = some sourceCons ∧
      (decoded table).1.fetch ⟨31, 4⟩ = some sourceSplit ∧
      (decoded table).1.fetch ⟨31, 5⟩ = some sourcePush ∧
      (decoded table).1.fetch ⟨31, 6⟩ = some sourceRecurse ∧
      (decoded table).1.fetch ⟨31, 8⟩ = some sourceNil ∧
      target.fetch ⟨31, 2⟩ = some targetCons ∧
      target.fetch ⟨31, 8⟩ = some targetHead ∧
      target.fetch ⟨31, 9⟩ = some targetTail ∧
      target.fetch ⟨31, 10⟩ = some targetPush ∧
      target.fetch ⟨31, 11⟩ = some targetRecurse ∧
      target.fetch ⟨31, 4⟩ = some targetNil ∧
      (∀ head tail acc budget,
        TracedStep.run (sourceStep table) 5 (initial 2 (budget + 1) (.cons head tail) acc) =
          ([], some (.inr (initial 2 budget tail (.cons head acc)))) ∧
        TracedStep.run targetStep 8 (initial 0 (budget + 2) (.cons head tail) acc) =
          ([], some (.inr (initial 0 budget tail (.cons head acc))))) ∧
      (∀ elements endValue acc,
        let budget := 2 * elements.length + 1
        TracedStep.run (sourceStep table) (5 * elements.length + 7)
          (initial 2 budget (spine elements endValue) acc) = returned (answer elements endValue acc) ∧
        TracedStep.run targetStep (8 * elements.length + 8)
          (initial 0 budget (spine elements endValue) acc) = returned (answer elements endValue acc)) := by
  obtain ⟨table, preparedPlan, names⟩ := prepare
  obtain ⟨srcCons, srcSplit, srcPush, srcRecurse, srcNil⟩ := source_sites table
  obtain ⟨ssaCons, ssaHead, ssaTail, ssaPush, ssaRecurse, ssaNil⟩ := target_sites
  refine ⟨table, preparedPlan, compiles table preparedPlan names, source_projected table, target_projected,
    source_entry table, target_entry, srcCons, srcSplit, srcPush, srcRecurse, srcNil,
    ssaCons, ssaHead, ssaTail, ssaPush, ssaRecurse, ssaNil, ?_, ?_⟩
  · intro head tail acc budget
    exact ⟨source_cons_prefix table head tail acc budget 0, target_cons_prefix head tail acc budget 0⟩
  · intro elements endValue acc
    dsimp only
    exact ⟨source_runs table elements endValue acc _ (by omega), target_runs elements endValue acc _ (by omega)⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ListReverse
