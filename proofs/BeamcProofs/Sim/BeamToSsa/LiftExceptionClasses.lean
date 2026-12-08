import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesDriver
import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesPrepare
import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesTarget
import BeamcProofs.Sim.BeamToSsa.LiftExceptionClassesVerify
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses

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
private theorem planned (table : ssa.atoms.AtomTable) (names : table.names = ClosureCall.atoms) :
    lift_planned (planFromAtoms table) 0#usize = ok (.Ok (function, vec [])) := by
  let plan := planFromAtoms table
  have castZero : UScalar.cast .Usize (0#u32) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp
  have castId : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  have castArity : UScalar.cast .U16 info.arity = 4#u16 := by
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
      (UScalar.cast .Usize info.arity) = ok (vec [.Term, .Term, .Term, .Term]) := by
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

/-- The class returned by TRY_CASE is an exact discriminator for all three
exception classes. -/
theorem class_filter (raised wanted : ExcClass) :
    (FullVal.atom (Beam.classAtom raised)).exactEq (.atom (Beam.classAtom wanted)) =
      decide (raised = wanted) := by
  cases raised <;> cases wanted <;> simp [FullVal.exactEq, Beam.classAtom]

/-- An exported function runs through the extracted production lifter and both
linked machines. A matching class returns the caught class, original reason,
raw stacktrace and its materialized form. Every mismatching filter preserves
the original exception on exit. An ordinary RAW_RAISE result passes through
TRY_END and returns the incoming reason. -/
theorem production_exception_classes :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 4 = .function 2 ∧
      target.tables.exports 31 32 4 = .function 0 ∧
      (decoded table).1.fetch ⟨31, 5⟩ = some (.reference (.tryEnter 1024 11)) ∧
      (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourceRaise) ∧
      (decoded table).1.fetch ⟨31, 7⟩ = some (.reference (.tryEnd 1024)) ∧
      (decoded table).1.fetch ⟨31, 12⟩ = some (.reference (.tryCase 1024)) ∧
      (decoded table).1.fetch ⟨31, 13⟩ = some (.reference sourceGuard) ∧
      (decoded table).1.fetch ⟨31, 16⟩ = some (.reference sourceBuild) ∧
      (decoded table).1.fetch ⟨31, 21⟩ = some (.reference sourceRethrow) ∧
      target.fetch ⟨31, 2⟩ = some targetRaise ∧
      target.fetch ⟨31, 4⟩ = some (.landing .tryHandler [17, 18, 19]) ∧
      target.fetch ⟨31, 5⟩ = some targetCompare ∧
      target.fetch ⟨31, 11⟩ = some targetBuild ∧
      target.fetch ⟨31, 7⟩ = some targetRethrow ∧
      (∀ (payload : Payload) (wanted : FullVal),
        At (sourceStep table) 7 13 (initial 2 payload wanted) [] none
          [(0, payload.classValue), (1, payload.reason), (2, payload.raw), (1025, wanted)] ∧
        At targetStep 5 5 (initial 0 payload wanted) [] none
          [(17, payload.classValue), (18, payload.reason), (19, payload.raw), (12, wanted)] ∧
        (payload.classValue.exactEq wanted = true →
          TracedStep.run (sourceStep table) 14 (initial 2 payload wanted) = returned payload.answer ∧
          TracedStep.run targetStep 11 (initial 0 payload wanted) = returned payload.answer) ∧
        (payload.classValue.exactEq wanted = false →
          TracedStep.run (sourceStep table) 10 (initial 2 payload wanted) = exited payload.exception ∧
          TracedStep.run targetStep 8 (initial 0 payload wanted) = exited payload.exception)) ∧
      (∀ reason trace wanted,
        At (sourceStep table) 6 8 (start 2 normalInput reason trace wanted) [] none
          [(0, .atom atomBadarg), (1, reason)] ∧
        At targetStep 3 3 (start 0 normalInput reason trace wanted) [] none
          [(16, .atom atomBadarg), (9, reason)] ∧
        TracedStep.run (sourceStep table) 9 (start 2 normalInput reason trace wanted) = returned reason ∧
        TracedStep.run targetStep 4 (start 0 normalInput reason trace wanted) = returned reason) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨srcTry, srcRaise, srcEnd, srcCatch, srcCompare, srcBuild, srcRethrow⟩ := source_sites table
  obtain ⟨ssaRaise, ssaCatch, ssaCompare, ssaBuild, ssaRethrow⟩ := target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected,
    source_entry table, target_entry, srcTry, srcRaise, srcEnd, srcCatch, srcCompare, srcBuild, srcRethrow,
    ssaRaise, ssaCatch, ssaCompare, ssaBuild, ssaRethrow, ?_, ?_⟩
  · intro payload wanted
    exact ⟨source_caught table payload wanted, target_caught payload wanted,
      fun matchClass => ⟨source_matched table payload wanted matchClass, target_matched payload wanted matchClass⟩,
      fun mismatch => ⟨source_unmatched table payload wanted mismatch, target_unmatched payload wanted mismatch⟩⟩
  · intro reason trace wanted
    obtain ⟨srcEnd, srcReturn⟩ := source_normal table reason trace wanted
    obtain ⟨ssaNext, ssaReturn⟩ := target_normal reason trace wanted
    exact ⟨srcEnd, ssaNext, srcReturn, ssaReturn⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.ExceptionClasses
