import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsDriver
import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsPrepare
import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsTarget
import BeamcProofs.Sim.BeamToSsa.LiftArithmeticGuardsVerify
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards

open Aeneas Aeneas.Std Result Spec FullMachine BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem compacted : ssa.verify.compact_and_mark_loops_core emitted.blocks = ok (.Ok function.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv
  all_goals with_unfolding_all rfl

private theorem planned (table : ssa.atoms.AtomTable) (names : table.names = atoms) :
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

private theorem finished (table : ssa.atoms.AtomTable) (names : table.names = atoms) :
    lift_finish (planFromAtoms table) (vec [function]) (vec [vec []]) = ok (.Ok compiledProgram) := by
  have result : lift_finish (planFromAtoms table) (vec [function]) (vec [vec []]) =
      ok (.Ok { compiledProgram with atom_table := atoms }) := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  rw [result]
  rfl

private theorem compiles_plan (table : ssa.atoms.AtomTable) (preparedPlan : lift_prepare beamProgram = ok (.Ok (planFromAtoms table)))
    (names : table.names = atoms) : lift_program beamProgram = ok (.Ok compiledProgram) := by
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

theorem compiles : lift_program beamProgram = ok (.Ok compiledProgram) := compiles_plan atomTable prepare rfl

/-- The extracted compiler and both linked executions agree on all three
arithmetic results and the selected return for every pair of integers whose
three results are integer terms (`ResultsFit`).
A nonnumeric operand exits with the same error on both sides. -/
theorem production_arithmetic_guards :
    lift_prepare beamProgram = ok (.Ok (planFromAtoms atomTable)) ∧
    lift_program beamProgram = ok (.Ok compiledProgram) ∧
    LiftSourceNames.projectModules linkage (planFromAtoms atomTable) ClosureCall.literals =
      some (decoded atomTable) ∧
    LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
    (decoded atomTable).1.tables.exports 31 32 2 = .function 2 ∧ target.tables.exports 31 32 2 = .function 0 ∧
    (decoded atomTable).1.fetch ⟨31, 3⟩ = some (.reference sourceAdd) ∧
    (decoded atomTable).1.fetch ⟨31, 4⟩ = some (.reference sourceSub) ∧
    (decoded atomTable).1.fetch ⟨31, 5⟩ = some (.reference sourceMul) ∧
    (decoded atomTable).1.fetch ⟨31, 6⟩ = some (.reference sourceLt) ∧
    (decoded atomTable).1.fetch ⟨31, 10⟩ = some (.reference sourceGe) ∧
    (decoded atomTable).1.fetch ⟨31, 14⟩ = some (.reference sourceEq) ∧
    target.fetch ⟨31, 2⟩ = some targetAdd ∧ target.fetch ⟨31, 3⟩ = some targetSub ∧
    target.fetch ⟨31, 4⟩ = some targetMul ∧ target.fetch ⟨31, 6⟩ = some targetLt ∧
    target.fetch ⟨31, 9⟩ = some targetGe ∧ target.fetch ⟨31, 12⟩ = some targetEq ∧
    (∀ left right : Int, ResultsFit left right →
      resultsView (TracedStep.run (sourceStep atomTable) 4 (initial 2 (.int left) (.int right))) [2, 3, 4] =
        ([], some (⟨31, 6⟩, outputs left right)) ∧
      resultsView (TracedStep.run targetStep 5 (initial 0 (.int left) (.int right))) [16, 17, 18] =
        ([], some (⟨31, 5⟩, outputs left right)) ∧
      TracedStep.run (sourceStep atomTable) 12 (initial 2 (.int left) (.int right)) = returned (selected left right) ∧
      TracedStep.run targetStep 15 (initial 0 (.int left) (.int right)) = returned (selected left right)) ∧
    (∀ left right : FullVal, NonNumeric left ∨ NonNumeric right →
      TracedStep.run (sourceStep atomTable) 2 (initial 2 left right) = rejected ∧
      TracedStep.run targetStep 3 (initial 0 left right) = rejected) := by
  obtain ⟨srcAdd, srcSub, srcMul, srcLt, srcGe, srcEq⟩ := source_sites atomTable
  obtain ⟨ssaAdd, ssaSub, ssaMul, ssaLt, ssaGe, ssaEq⟩ := target_sites
  exact ⟨prepare, compiles, source_projected atomTable, target_projected, source_entry atomTable, target_entry,
    srcAdd, srcSub, srcMul, srcLt, srcGe, srcEq, ssaAdd, ssaSub, ssaMul, ssaLt, ssaGe, ssaEq,
    fun left right fits => ⟨source_results atomTable left right fits, target_results left right fits,
      source_returns atomTable left right fits, target_returns left right fits⟩,
    fun left right bad => ⟨source_bad atomTable left right bad, target_bad left right bad⟩⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ArithmeticGuards
