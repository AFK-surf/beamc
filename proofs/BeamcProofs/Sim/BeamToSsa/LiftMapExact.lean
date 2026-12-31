import BeamcProofs.Sim.BeamToSsa.LiftMapExactDriver
import BeamcProofs.Sim.BeamToSsa.LiftMapExactPrepare
import BeamcProofs.Sim.BeamToSsa.LiftMapExactTarget
import BeamcProofs.Sim.BeamToSsa.LiftMapExactVerify
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact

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

/-- A production lift of one exported function. A present key is replaced
and the unrelated entry is preserved. A missing key or a non-map integer
takes the emitted exception edge and is read by the real try landing.
The class and reason match beamrt's exact-update errors. Both machines
return the same map on success or the same class and reason on failure. -/
theorem production_map_exact_in_try :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals =
        some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 2 = .function 2 ∧
      target.tables.exports 31 32 2 = .function 0 ∧
      compiledProgram.atom_table.val[3]? = some "error" ∧
      compiledProgram.atom_table.val[14]? = some "badmap" ∧
      compiledProgram.atom_table.val[15]? = some "badkey" ∧
      (decoded table).1.fetch ⟨31, 4⟩ = some (.reference (.tryEnter 1024 9)) ∧
      (decoded table).1.fetch ⟨31, 5⟩ = some (.reference sourcePut) ∧
      (decoded table).1.fetch ⟨31, 6⟩ = some (.reference (.tryEnd 1024)) ∧
      (decoded table).1.fetch ⟨31, 10⟩ = some (.reference (.tryCase 1024)) ∧
      target.fetch ⟨31, 3⟩ = some targetPut ∧
      target.fetch ⟨31, 8⟩ = some targetEdge ∧
      target.fetch ⟨31, 5⟩ = some targetLanding ∧
      (∀ old replacement other : FullVal,
        At (sourceStep table) 4 2 (original old other) replacement 6 [sourceHandler] none
          [(0, some (original replacement other))] ∧
        At (sourceStep table) 5 2 (original old other) replacement 7 [] none
          [(0, some (original replacement other))] ∧
        At targetStep 4 0 (original old other) replacement 4 [] none
          [(8, some (original replacement other))] ∧
        TracedStep.run (sourceStep table) 7 (initial 2 (original old other) replacement) =
          returned (original replacement other) ∧
        TracedStep.run targetStep 5 (initial 0 (original old other) replacement) =
          returned (original replacement other)) ∧
      (∀ (failure : Failure) (replacement : FullVal),
        At (sourceStep table) 4 2 failure.value replacement 9 [] (some (sourceHandler, failure.exception))
          [(0, some failure.value), (1, some replacement)] ∧
        At targetStep 4 0 failure.value replacement 8 [] (some (exceptionTarget.handler, failure.exception))
          [(8, none)] ∧
        At targetStep 5 0 failure.value replacement 5 [] (some (exceptionTarget.handler, failure.exception))
          [(8, none)] ∧
        At (sourceStep table) 6 2 failure.value replacement 11 [] none
          [(0, some (.atom 3)), (1, some failure.exception.reason), (2, some (.rawStacktrace .error .nil))] ∧
        At targetStep 6 0 failure.value replacement 6 [] none
          [(9, some (.atom 3)), (10, some failure.exception.reason), (11, some (.rawStacktrace .error .nil))] ∧
        TracedStep.run (sourceStep table) 9 (initial 2 failure.value replacement) = returned failure.answer ∧
        TracedStep.run targetStep 8 (initial 0 failure.value replacement) = returned failure.answer) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨enter, put, finish, read⟩ := source_sites table
  obtain ⟨caughtPut, edge, landing⟩ := target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected, source_entry table,
    target_entry, rfl, rfl, rfl, enter, put, finish, read, caughtPut, edge, landing, ?_, ?_⟩
  · intro old replacement other
    obtain ⟨beforeEnd, afterEnd, sourceReturn⟩ := source_normal table old replacement other
    obtain ⟨updated, targetReturn⟩ := target_normal old replacement other
    exact ⟨beforeEnd, afterEnd, updated, sourceReturn, targetReturn⟩
  · intro failure replacement
    obtain ⟨sourcePending, sourceLanded, sourceReturn⟩ := source_caught table failure replacement
    obtain ⟨targetPending, targetReader, targetLanded, targetReturn⟩ := target_caught failure replacement
    exact ⟨sourcePending, targetPending, targetReader, sourceLanded, targetLanded, sourceReturn, targetReturn⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapExact
