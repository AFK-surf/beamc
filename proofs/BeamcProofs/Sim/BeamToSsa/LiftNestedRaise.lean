import BeamcProofs.Sim.BeamToSsa.LiftNestedRaiseDriver
import BeamcProofs.Sim.BeamToSsa.LiftNestedRaisePrepare
import BeamcProofs.Sim.BeamToSsa.LiftNestedRaiseTarget
import BeamcProofs.Sim.BeamToSsa.LiftNestedRaiseVerify
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NestedRaise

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
      ok (.Ok { compiledProgram with atom_table := table.names }) := by
    rcases System.Platform.numBits_eq with bits | bits
    all_goals conv_lhs => cbv
    all_goals with_unfolding_all rfl
  rw [result, names]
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

/-- The extracted compiler installs both try landings. The inner reader
recovers the class, reason and raw trace, then BUILD_STACKTRACE materializes
both frames. RAISE sends the same exception through the outer edge. Both
programs return the class, reason and preserved raw trace together. -/
theorem production_nested_try_reraise :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals =
        some (decoded table) ∧
      LiftSsaExt.program compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 3 = .function 2 ∧
      target.tables.exports 31 32 3 = .function 0 ∧
      (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourceRaise) ∧
      (decoded table).1.fetch ⟨31, 12⟩ = some (.reference (.tryCase 1025)) ∧
      (decoded table).1.fetch ⟨31, 16⟩ = some (.reference sourceBuild) ∧
      (decoded table).1.fetch ⟨31, 17⟩ = some (.reference sourceRethrow) ∧
      (decoded table).1.fetch ⟨31, 19⟩ = some (.reference (.tryCase 1024)) ∧
      target.fetch ⟨31, 2⟩ = some targetRaise ∧
      target.fetch ⟨31, 4⟩ = some (.landing .tryHandler [11, 12, 13]) ∧
      target.fetch ⟨31, 5⟩ = some targetBuild ∧
      target.fetch ⟨31, 6⟩ = some targetRethrow ∧
      target.fetch ⟨31, 8⟩ = some (.landing .tryHandler [15, 16, 17]) ∧
      target.fetch ⟨31, 11⟩ = some (jumpRow 4 []) ∧
      target.fetch ⟨31, 12⟩ = some (jumpRow 8 []) ∧
      ∀ payload : Payload,
        At (sourceStep table) 5 2 payload 11 [outerHandler] (some (innerHandler, payload.exception)) [] ∧
        At targetStep 3 0 payload 11 [] (some (innerEdge.handler, payload.exception)) [(10, none)] ∧
        At (sourceStep table) 7 2 payload 13 [outerHandler] none
          [(0, some payload.classValue), (1, some payload.reason), (2, some payload.raw)] ∧
        At targetStep 5 0 payload 5 [] none
          [(11, some payload.classValue), (12, some payload.reason), (13, some payload.raw)] ∧
        At (sourceStep table) 11 2 payload 17 [outerHandler] none
          [(0, some payload.trace), (1025, some payload.reason), (1026, some payload.raw)] ∧
        At targetStep 6 0 payload 6 [] none
          [(12, some payload.reason), (13, some payload.raw), (14, some payload.trace)] ∧
        At (sourceStep table) 12 2 payload 18 [] (some (outerHandler, payload.exception)) [] ∧
        At targetStep 7 0 payload 12 [] (some (outerEdge.handler, payload.exception)) [] ∧
        At (sourceStep table) 14 2 payload 20 [] none
          [(0, some payload.classValue), (1, some payload.reason), (2, some payload.raw)] ∧
        At targetStep 9 0 payload 9 [] none
          [(15, some payload.classValue), (16, some payload.reason), (17, some payload.raw)] ∧
        TracedStep.run (sourceStep table) 17 (initial 2 payload) = returned payload.answer ∧
        TracedStep.run targetStep 11 (initial 0 payload) = returned payload.answer := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨sourceRaw, sourceInner, sourceMaterialize, sourceRaiseAgain, sourceOuter⟩ := source_sites table
  obtain ⟨targetRaw, targetInner, targetMaterialize, targetRaiseAgain, targetOuter, innerJump, outerJump⟩ :=
    target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected, source_entry table,
    target_entry, sourceRaw, sourceInner, sourceMaterialize, sourceRaiseAgain, sourceOuter, targetRaw,
    targetInner, targetMaterialize, targetRaiseAgain, targetOuter, innerJump, outerJump, ?_⟩
  intro payload
  obtain ⟨sourceCaught, sourceRead, sourceBuilt, sourceRethrown, sourceReadAgain, sourceReturn⟩ :=
    source_trace table payload
  obtain ⟨targetCaught, targetRead, targetBuilt, targetRethrown, targetReadAgain, targetReturn⟩ :=
    target_trace payload
  exact ⟨sourceCaught, targetCaught, sourceRead, targetRead, sourceBuilt, targetBuilt, sourceRethrown,
    targetRethrown, sourceReadAgain, targetReadAgain, sourceReturn, targetReturn⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.NestedRaise
