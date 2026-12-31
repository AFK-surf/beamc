import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionDriver
import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionPrepare
import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionTarget
import BeamcProofs.Sim.BeamToSsa.LiftTupleConstructionVerify
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction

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

/-- The extracted lifter and the two linked machines agree on the exact
rearrangement of every pair and triple. All other modeled values take the
default and raise a case-clause error carrying the unmodified scrutinee. -/
theorem production_tuple_arity_construction :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 1 = .function 2 ∧
      target.tables.exports 31 32 1 = .function 0 ∧
      (decoded table).1.fetch ⟨31, 3⟩ = some (.select sourceSelect) ∧
      target.fetch ⟨31, 2⟩ = some targetSelect ∧
      (decoded table).1.fetch ⟨31, 16⟩ = some sourceFailure ∧
      target.fetch ⟨31, 14⟩ = some targetFailure ∧
      (∀ a b : FullVal,
        let original : FullVal := .tuple [a, b]
        At (sourceStep table) 5 7 (initial 2 original) [(1, a), (2, b)] ∧
        At targetStep 5 5 (initial 0 original) [(7, a), (8, b)] ∧
        TracedStep.run (sourceStep table) 7 (initial 2 original) = returned (.tuple [b, a]) ∧
        TracedStep.run targetStep 7 (initial 0 original) = returned (.tuple [b, a])) ∧
      (∀ a b c : FullVal,
        let original : FullVal := .tuple [a, b, c]
        At (sourceStep table) 6 13 (initial 2 original) [(1, a), (2, b), (3, c)] ∧
        At targetStep 6 10 (initial 0 original) [(10, a), (11, b), (12, c)] ∧
        TracedStep.run (sourceStep table) 8 (initial 2 original) = returned (.tuple [c, a, b]) ∧
        TracedStep.run targetStep 8 (initial 0 original) = returned (.tuple [c, a, b])) ∧
      (∀ value, FallsThrough value →
        At (sourceStep table) 2 15 (initial 2 value) [(0, value)] ∧
        At targetStep 3 12 (initial 0 value) [(5, value)] ∧
        TracedStep.run (sourceStep table) 4 (initial 2 value) = rejected value ∧
        TracedStep.run targetStep 6 (initial 0 value) = rejected value) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨srcSelect, srcFail⟩ := source_sites table
  obtain ⟨ssaSelect, ssaFail⟩ := target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected,
    source_entry table, target_entry, srcSelect, ssaSelect, srcFail, ssaFail, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨source_pair_fields table a b, target_pair_fields a b,
      source_normal table (.pair a b), target_normal (.pair a b)⟩
  · intro a b c
    exact ⟨source_triple_fields table a b c, target_triple_fields a b c,
      source_normal table (.triple a b c), target_normal (.triple a b c)⟩
  · intro value miss
    exact ⟨source_default table value miss, target_default value miss,
      source_rejects table value miss, target_rejects value miss⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TupleConstruction
