import BeamcProofs.Sim.BeamToSsa.LiftMapMultiDriver
import BeamcProofs.Sim.BeamToSsa.LiftMapMultiPrepare
import BeamcProofs.Sim.BeamToSsa.LiftMapMultiTarget
import BeamcProofs.Sim.BeamToSsa.LiftMapMultiVerify
import BeamcProofs.Sim.BeamToSsa.LiftGuard
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti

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

private theorem returned_map (table : ssa.atoms.AtomTable) (entries : Bindings)
    (key value probe : FullVal) :
    TracedStep.run (sourceStep table) 7 (initial 2 (.map entries) key value probe) =
      returned (expected entries key value probe) ∧
    TracedStep.run targetStep 9 (initial 0 (.map entries) key value probe) =
      returned (expected entries key value probe) := by
  rcases lookupCases (updated entries key value) key probe with missing | ⟨first, second, found⟩
  · simpa only [expected, missing] using
      And.intro (source_miss table entries key value probe missing).2 (target_miss entries key value probe missing).2
  · simpa only [expected, found, List.cons_append, List.nil_append] using
      And.intro (source_hit table entries key value probe first second found).2
        (target_hit entries key value probe first second found).2

/-- The extracted compiler preserves a dynamic associative update and both
multi-key lookup paths. The source and linked SSA agree for every modeled map
and report the exact bad-map payload for every non-map input. -/
theorem production_map_multi_key :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 4 = .function 2 ∧
      target.tables.exports 31 32 4 = .function 0 ∧
      (decoded table).1.fetch ⟨31, 3⟩ = some sourceGuard ∧
      (decoded table).1.fetch ⟨31, 4⟩ = some (.reference sourcePut) ∧
      (decoded table).1.fetch ⟨31, 5⟩ = some (.reference sourceGet) ∧
      (decoded table).1.fetch ⟨31, 12⟩ = some (.reference sourceBad) ∧
      target.fetch ⟨31, 2⟩ = some targetGuard ∧
      target.fetch ⟨31, 8⟩ = some targetPut ∧
      target.fetch ⟨31, 9⟩ = some targetGet ∧
      target.fetch ⟨31, 12⟩ = some targetFailure ∧
      target.fetch ⟨31, 6⟩ = some targetBad ∧
      (∀ key value, updated [] key value = [(key, value)]) ∧
      (∀ tail oldKey oldValue key value, oldKey.exactEq key = true →
        updated ((oldKey, oldValue) :: tail) key value = (oldKey, value) :: tail) ∧
      (∀ (entries : Bindings) (key value probe : FullVal),
        let result := updated entries key value
        let source := initial 2 (.map entries) key value probe
        let lowered := initial 0 (.map entries) key value probe
        At (sourceStep table) 3 5 source [(0, some (.map entries)), (4, some (.map result))] ∧
        At targetStep 5 9 lowered [(8, some (.map entries)), (19, some (.map result))] ∧
        TracedStep.run (sourceStep table) 7 source = returned (expected entries key value probe) ∧
        TracedStep.run targetStep 9 lowered = returned (expected entries key value probe) ∧
        (∀ first second, lookupBoth result key probe = some [first, second] →
          At (sourceStep table) 4 6 source [(1, some first), (2, some second), (4, some (.map result))] ∧
          At targetStep 6 10 lowered [(20, some first), (21, some second), (19, some (.map result))]) ∧
        (lookupBoth result key probe = none →
          At (sourceStep table) 4 8 source
            [(0, some (.map entries)), (1, some key), (2, some value), (4, some (.map result))] ∧
          At targetStep 6 12 lowered [(20, none), (21, none)])) ∧
      (∀ input key value probe, isMap input = false →
        TracedStep.run (sourceStep table) 4 (initial 2 input key value probe) = rejected input ∧
        TracedStep.run targetStep 5 (initial 0 input key value probe) = rejected input) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨srcGuard, srcPut, srcGet, srcBad⟩ := source_sites table
  obtain ⟨ssaGuard, ssaPut, ssaGet, ssaFail, ssaBad⟩ := target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected,
    source_entry table, target_entry, srcGuard, srcPut, srcGet, srcBad, ssaGuard, ssaPut, ssaGet, ssaFail,
    ssaBad, creates, replaces, ?_, ?_⟩
  · intro entries key value probe
    obtain ⟨sourceReturned, targetReturned⟩ := returned_map table entries key value probe
    exact ⟨source_updated table entries key value probe, target_updated entries key value probe,
      sourceReturned, targetReturned,
      fun first second found => ⟨(source_hit table entries key value probe first second found).1,
        (target_hit entries key value probe first second found).1⟩,
      fun missing => ⟨(source_miss table entries key value probe missing).1,
        (target_miss entries key value probe missing).1⟩⟩
  · intro input key value probe nonMap
    exact ⟨source_bad table input key value probe nonMap, target_bad input key value probe nonMap⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MapMulti
