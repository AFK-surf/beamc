import BeamcProofs.Sim.BeamToSsa.LiftCatchArityDriver
import BeamcProofs.Sim.BeamToSsa.LiftCatchArityPrepare
import BeamcProofs.Sim.BeamToSsa.LiftCatchArityTarget
import BeamcProofs.Sim.BeamToSsa.LiftCatchArityVerify
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity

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
  have castArity : UScalar.cast .U16 info.arity = 1#u16 := by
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
      (UScalar.cast .Usize info.arity) = ok (vec [.Term]) := by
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

/-- The source and linked SSA execute both ordinary tuple-arity branches and
catch the default branch's badmatch. The source clears its active catch on an
ordinary return. On failure both machines consume the pending exception and
return the same EXIT tuple via their shared return blocks. -/
theorem production_catch_tuple_arity :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 1 = .function 2 ∧
      target.tables.exports 31 32 1 = .function 0 ∧
      (decoded table).1.tables.atomTable = runtimeNames ∧
      target.tables.atomTable ++ ["EXIT"] = runtimeNames ∧
      runtime.exceptionExitAtom = 35 ∧ runtimeNames[35]? = some "EXIT" ∧
      (decoded table).1.fetch ⟨31, 4⟩ = some (.reference (.catchEnter 1024 14)) ∧
      (decoded table).1.fetch ⟨31, 5⟩ = some (.select sourceSelect) ∧
      (decoded table).1.fetch ⟨31, 13⟩ = some (.raise (.tagged 7 (.reg 0))) ∧
      (decoded table).1.fetch ⟨31, 15⟩ = some (.reference (.catchEnd 1024)) ∧
      target.fetch ⟨31, 2⟩ = some targetSelect ∧
      target.fetch ⟨31, 9⟩ = some (.caughtPrimitive (.raise .error) [.param 10] [] exceptionTarget) ∧
      target.fetch ⟨31, 12⟩ = some (.landing .catchHandler [10]) ∧
      target.fetch ⟨31, 11⟩ = some (.reference (.control (.retMany [.param 5]))) ∧
      (∀ value, At (sourceStep table) 3 2 value 5 [sourceHandler] none 0 value) ∧
      (∀ hit : Hit,
        At (sourceStep table) 4 2 hit.value hit.sourcePc [sourceHandler] none 0 hit.value ∧
        At targetStep 3 0 hit.value hit.targetPc [] none 2 hit.value ∧
        At (sourceStep table) 8 2 hit.value 15 [sourceHandler] none 0 hit.answer ∧
        At (sourceStep table) 9 2 hit.value 16 [] none 0 hit.answer ∧
        At targetStep 5 0 hit.value 11 [] none 4 hit.answer ∧
        TracedStep.run (sourceStep table) 11 (initial 2 hit.value) = returned hit.answer ∧
        TracedStep.run targetStep 6 (initial 0 hit.value) = returned hit.answer) ∧
      (∀ value : FullVal, FallsThrough value →
        At (sourceStep table) 4 2 value 12 [sourceHandler] none 0 value ∧
        At targetStep 3 0 value 7 [] none 3 value ∧
        At (sourceStep table) 6 2 value 14 [] (some (sourceHandler, rejected value)) 0 value ∧
        At targetStep 6 0 value 12 [] (some (exceptionTarget.handler, rejected value)) 3 value ∧
        At (sourceStep table) 8 2 value 16 [] none 0 (caughtValue value) ∧
        At targetStep 7 0 value 13 [] none 10 (caughtValue value) ∧
        At targetStep 8 0 value 11 [] none 4 (caughtValue value) ∧
        TracedStep.run (sourceStep table) 10 (initial 2 value) = returned (caughtValue value) ∧
        TracedStep.run targetStep 9 (initial 0 value) = returned (caughtValue value)) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨catchSite, sourceSelectSite, sourceRaiseSite, endSite⟩ := source_sites table
  obtain ⟨targetSelectSite, targetRaiseSite, landingSite, returnSite⟩ := target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected,
    source_entry table, target_entry, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, exit_name, catchSite, sourceSelectSite, sourceRaiseSite, endSite,
    targetSelectSite, targetRaiseSite, landingSite, returnSite, source_installs table, ?_, ?_⟩
  · intro hit
    obtain ⟨beforeEnd, afterEnd, sourceReturn⟩ := source_normal table hit
    obtain ⟨beforeReturn, targetReturn⟩ := target_normal hit
    exact ⟨source_hits table hit, target_hits hit, beforeEnd, afterEnd, beforeReturn, sourceReturn, targetReturn⟩
  · intro value miss
    obtain ⟨sourcePending, afterEnd, sourceReturn⟩ := source_caught table value miss
    obtain ⟨targetPending, readValue, beforeReturn, targetReturn⟩ := target_caught value miss
    exact ⟨source_defaults table value miss, target_defaults value miss, sourcePending, targetPending,
      afterEnd, readValue, beforeReturn, sourceReturn, targetReturn⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.CatchArity
