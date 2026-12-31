import BeamcProofs.Sim.BeamToSsa.LiftMapUpdateDriver
import BeamcProofs.Sim.BeamToSsa.LiftMapUpdatePrepare
import BeamcProofs.Sim.BeamToSsa.LiftMapUpdateTarget
import BeamcProofs.Sim.BeamToSsa.LiftMapUpdateVerify
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapUpdate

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
  have castArity : UScalar.cast .U16 info.arity = 3#u16 := by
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
      (UScalar.cast .Usize info.arity) = ok (vec [.Term, .Term, .Term]) := by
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

/-- The actual program replaces key 10, inserts key 20, and preserves key 30
when present. Both projected machines observe the three lookup results, or
follow the real missing-key continuation with the original and updated maps. -/
theorem production_map_update_and_lookup :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 3 = .function 2 ∧
      target.tables.exports 31 32 3 = .function 0 ∧
      (decoded table).1.fetch ⟨31, 3⟩ = some (.reference sourcePut) ∧
      (decoded table).1.fetch ⟨31, 4⟩ = some (.reference sourceGet) ∧
      target.fetch ⟨31, 4⟩ = some targetPut ∧
      target.fetch ⟨31, 8⟩ = some targetGet ∧
      target.fetch ⟨31, 13⟩ = some targetFailure ∧
      ∀ v : Inputs,
        (∀ kept : Option FullVal,
          At (sourceStep table) 2 2 v kept 4 [(0, some (v.original kept)), (3, some (v.updated kept))] ∧
          At targetStep 5 0 v kept 5 [(6, some (v.original kept)), (14, some (v.updated kept))]) ∧
        (∀ kept : FullVal,
          At (sourceStep table) 3 2 v (some kept) 5
            [(0, some v.replacement), (1, some v.insertion), (2, some kept), (3, some (v.updated (some kept)))] ∧
          At targetStep 9 0 v (some kept) 9
            [(16, some v.replacement), (18, some v.insertion), (20, some kept), (14, some (v.updated (some kept)))] ∧
          TracedStep.run (sourceStep table) 5 (initial 2 v (some kept)) = returned (v.found kept) ∧
          TracedStep.run targetStep 11 (initial 0 v (some kept)) = returned (v.found kept)) ∧
        (At (sourceStep table) 3 2 v none 7
            [(0, some (v.original none)), (1, some v.replacement), (2, some v.insertion), (3, some (v.updated none))] ∧
          At targetStep 9 0 v none 13 [(16, none), (18, none), (20, none)] ∧
          At targetStep 10 0 v none 11 [(9, some (v.original none)), (10, some (v.updated none))] ∧
          TracedStep.run (sourceStep table) 6 (initial 2 v none) = returned v.missed ∧
          TracedStep.run targetStep 12 (initial 0 v none) = returned v.missed) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨sourcePutSite, sourceGetSite⟩ := source_sites table
  obtain ⟨targetPutSite, targetGetSite, edgeSite⟩ := target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected,
    source_entry table, target_entry, sourcePutSite, sourceGetSite, targetPutSite, targetGetSite, edgeSite, ?_⟩
  intro v
  refine ⟨fun kept => ⟨source_updates table v kept, target_updates v kept⟩, ?_, ?_⟩
  · intro kept
    obtain ⟨sourceFound, sourceReturn⟩ := source_hits table v kept
    obtain ⟨targetFound, targetReturn⟩ := target_hits v kept
    exact ⟨sourceFound, targetFound, sourceReturn, targetReturn⟩
  · obtain ⟨sourceMissing, sourceReturn⟩ := source_misses table v
    obtain ⟨targetMissing, failure, targetReturn⟩ := target_misses v
    exact ⟨sourceMissing, targetMissing, failure, sourceReturn, targetReturn⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapUpdate
