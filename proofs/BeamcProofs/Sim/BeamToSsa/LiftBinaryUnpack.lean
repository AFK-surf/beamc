import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackDriver
import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackPrepare
import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackTarget
import BeamcProofs.Sim.BeamToSsa.LiftBinaryUnpackVerify
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack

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

/-- The production lifter and the linked source and SSA models agree on
opposite-endian integer extraction and all three failure edges of the fixture. -/
theorem production_binary_unpack :
    lift_prepare beamProgram = ok (.Ok (planFromAtoms atomTable)) ∧
    lift_program beamProgram = ok (.Ok compiledProgram) ∧
    LiftSourceNames.projectModules linkage (planFromAtoms atomTable) ClosureCall.literals =
      some (decoded atomTable) ∧
    LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
    (decoded atomTable).1.tables.exports 31 32 1 = .function 2 ∧
    target.tables.exports 31 32 1 = .function 0 ∧
    (decoded atomTable).1.fetch ⟨31, 3⟩ = some (.reference sourceStart) ∧
    (decoded atomTable).1.fetch ⟨31, 5⟩ = some (.reference sourceEnsure) ∧
    (decoded atomTable).1.fetch ⟨31, 6⟩ = some (.reference sourceBig) ∧
    (decoded atomTable).1.fetch ⟨31, 7⟩ = some (.reference sourceLittle) ∧
    (decoded atomTable).1.fetch ⟨31, 8⟩ = some (.reference sourceTail) ∧
    target.fetch ⟨31, 2⟩ = some targetStart ∧
    target.fetch ⟨31, 3⟩ = some targetEnsure ∧
    target.fetch ⟨31, 13⟩ = some targetBig ∧
    target.fetch ⟨31, 15⟩ = some targetLittle ∧
    target.fetch ⟨31, 16⟩ = some targetTail ∧
    (At (sourceStep atomTable) 6 2 (.bitstring packet) 8 #[⟨packet, 32⟩]
        [(1, some firstField), (2, some secondField)] ∧
      At targetStep 9 0 (.bitstring packet) 16 #[⟨packet, 32⟩]
        [(7, some firstField), (9, some secondField)] ∧
      TracedStep.run (sourceStep atomTable) 9 (initial 2 (.bitstring packet)) = returned fieldsValue ∧
      TracedStep.run targetStep 13 (initial 0 (.bitstring packet)) = returned fieldsValue) ∧
    (At (sourceStep atomTable) 6 2 (.bitstring trailingPacket) 8 #[⟨trailingPacket, 32⟩]
        [(1, some firstField), (2, some secondField)] ∧
      At targetStep 9 0 (.bitstring trailingPacket) 16 #[⟨trailingPacket, 32⟩]
        [(7, some firstField), (9, some secondField)] ∧
      TracedStep.run (sourceStep atomTable) 10 (initial 2 (.bitstring trailingPacket)) = returned (.int (-3)) ∧
      TracedStep.run targetStep 13 (initial 0 (.bitstring trailingPacket)) = returned (.int (-3))) ∧
    (At (sourceStep atomTable) 4 2 (.bitstring shortPacket) 14 #[⟨shortPacket, 0⟩] [(1, none), (2, none)] ∧
      At targetStep 5 0 (.bitstring shortPacket) 7 #[⟨shortPacket, 0⟩] [(7, none), (9, none)] ∧
      TracedStep.run (sourceStep atomTable) 7 (initial 2 (.bitstring shortPacket)) = returned (.int (-2)) ∧
      TracedStep.run targetStep 7 (initial 0 (.bitstring shortPacket)) = returned (.int (-2))) ∧
    (∀ value : Int,
      At (sourceStep atomTable) 2 2 (.int value) 11 #[] [(1, none), (2, none)] ∧
      At targetStep 3 0 (.int value) 11 #[] [(7, none), (9, none)] ∧
      TracedStep.run (sourceStep atomTable) 5 (initial 2 (.int value)) = returned (.int (-1)) ∧
      TracedStep.run targetStep 6 (initial 0 (.int value)) = returned (.int (-1))) := by
  obtain ⟨srcStart, srcEnsure, srcBig, srcLittle, srcTail⟩ := source_sites atomTable
  obtain ⟨ssaStart, ssaEnsure, ssaBig, ssaLittle, ssaTail⟩ := target_sites
  refine ⟨prepare, compiles, source_projected atomTable, target_projected, source_entry atomTable, target_entry,
    srcStart, srcEnsure, srcBig, srcLittle, srcTail, ssaStart, ssaEnsure, ssaBig, ssaLittle, ssaTail, ?_, ?_, ?_, ?_⟩
  · exact ⟨(source_hit atomTable).1, target_hit.1, (source_hit atomTable).2, target_hit.2⟩
  · exact ⟨(source_trailing atomTable).1, target_trailing.1, (source_trailing atomTable).2, target_trailing.2⟩
  · exact ⟨(source_short atomTable).1, target_short.1, (source_short atomTable).2, target_short.2⟩
  · intro value
    exact ⟨(source_nonbit atomTable value).1, (target_nonbit value).1,
      (source_nonbit atomTable value).2, (target_nonbit value).2⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryUnpack
