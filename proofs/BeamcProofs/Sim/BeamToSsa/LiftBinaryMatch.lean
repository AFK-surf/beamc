import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchDriver
import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchPrepare
import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchTarget
import BeamcProofs.Sim.BeamToSsa.LiftBinaryMatchVerify
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryMatch

open Aeneas Aeneas.Std Result Spec FullMachine BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program
open BeamcProofs.Opt.Extracted
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

private theorem planned (table : ssa.atoms.AtomTable) (names : table.names = atoms) :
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

/-- The real linked source and SSA match an eight-bit prefix, advance the
match position to eight, and return exactly the remaining bits. Both the
non-bitstring failure and the insufficient-length failure return through
their own emitted continuation with no change to the match position. -/
theorem production_binary_match_tail :
    lift_prepare beamProgram = ok (.Ok (planFromAtoms atomTable)) ∧
    lift_program beamProgram = ok (.Ok compiledProgram) ∧
    LiftSourceNames.projectModules linkage (planFromAtoms atomTable) ClosureCall.literals =
      some (decoded atomTable) ∧
    LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
    (decoded atomTable).1.tables.exports 31 32 1 = .function 2 ∧
    target.tables.exports 31 32 1 = .function 0 ∧
    compiledProgram.atom_table.val[35]? = some "ensure_at_least" ∧
    (decoded atomTable).1.fetch ⟨31, 3⟩ = some (.reference sourceStart) ∧
    (decoded atomTable).1.fetch ⟨31, 5⟩ = some (.reference sourceEnsure) ∧
    (decoded atomTable).1.fetch ⟨31, 6⟩ = some (.reference sourceSeek) ∧
    (decoded atomTable).1.fetch ⟨31, 7⟩ = some (.reference sourceTail) ∧
    target.fetch ⟨31, 2⟩ = some targetStart ∧
    target.fetch ⟨31, 3⟩ = some targetEnsure ∧
    target.fetch ⟨31, 4⟩ = some targetBranch ∧
    target.fetch ⟨31, 9⟩ = some targetFailure ∧
    target.fetch ⟨31, 11⟩ = some targetSeek ∧
    target.fetch ⟨31, 12⟩ = some targetTail ∧
    (∀ tail : BitSlice,
      At (sourceStep atomTable) 3 2 (.bitstring (prefixed tail)) 5 #[⟨prefixed tail, 0⟩]
        [(0, some (.matchCtx 0))] ∧
      At targetStep 3 0 (.bitstring (prefixed tail)) 3 #[⟨prefixed tail, 0⟩]
        [(4, some (.matchCtx 0))] ∧
      At (sourceStep atomTable) 5 2 (.bitstring (prefixed tail)) 7 #[⟨prefixed tail, 8⟩]
        [(0, some (.matchCtx 0))] ∧
      At targetStep 7 0 (.bitstring (prefixed tail)) 12 #[⟨prefixed tail, 8⟩]
        [(4, some (.matchCtx 0)), (5, some (.bool true))] ∧
      TracedStep.run (sourceStep atomTable) 7 (initial 2 (.bitstring (prefixed tail))) = returned (.bitstring tail) ∧
      TracedStep.run targetStep 9 (initial 0 (.bitstring (prefixed tail))) = returned (.bitstring tail)) ∧
    (∀ short : Short,
      At (sourceStep atomTable) 4 2 (.bitstring short.bits) 12 #[⟨short.bits, 0⟩]
        [(0, some (.matchCtx 0))] ∧
      At targetStep 5 0 (.bitstring short.bits) 7 #[⟨short.bits, 0⟩]
        [(4, some (.matchCtx 0)), (5, some (.bool false)), (7, none)] ∧
      TracedStep.run (sourceStep atomTable) 7 (initial 2 (.bitstring short.bits)) = returned (.int (-2)) ∧
      TracedStep.run targetStep 7 (initial 0 (.bitstring short.bits)) = returned (.int (-2))) ∧
    (∀ value : Int,
      At (sourceStep atomTable) 2 2 (.int value) 9 #[] [(0, some (.int value))] ∧
      At targetStep 3 0 (.int value) 9 #[] [(4, none), (5, none)] ∧
      TracedStep.run (sourceStep atomTable) 5 (initial 2 (.int value)) = returned (.int (-1)) ∧
      TracedStep.run targetStep 6 (initial 0 (.int value)) = returned (.int (-1))) := by
  obtain ⟨srcStart, srcEnsure, srcSeek, srcTail⟩ := source_sites atomTable
  obtain ⟨ssaStart, ssaEnsure, ssaBranch, ssaFail, ssaSeek, ssaTail⟩ := target_sites
  refine ⟨prepare, compiles, source_projected atomTable, target_projected, source_entry atomTable, target_entry,
    rfl, srcStart, srcEnsure, srcSeek, srcTail, ssaStart, ssaEnsure, ssaBranch, ssaFail, ssaSeek, ssaTail, ?_, ?_, ?_⟩
  · intro tail
    obtain ⟨srcContext, srcPosition, srcReturn⟩ := source_hit atomTable tail
    obtain ⟨ssaContext, ssaPosition, ssaReturn⟩ := target_hit tail
    exact ⟨srcContext, ssaContext, srcPosition, ssaPosition, srcReturn, ssaReturn⟩
  · intro short
    obtain ⟨srcFail, srcReturn⟩ := source_short atomTable short
    obtain ⟨ssaFail, ssaReturn⟩ := target_short short
    exact ⟨srcFail, ssaFail, srcReturn, ssaReturn⟩
  · intro value
    obtain ⟨srcFail, srcReturn⟩ := source_nonbit atomTable value
    obtain ⟨ssaFail, ssaReturn⟩ := target_nonbit value
    exact ⟨srcFail, ssaFail, srcReturn, ssaReturn⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryMatch
