import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateDriver
import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreatePrepare
import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateTarget
import BeamcProofs.Sim.BeamToSsa.LiftBinaryCreateVerify
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryCreate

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

/-- Both linked programs write the constructed value and then return it. -/
def Constructs (v : Inputs) (bits : List Bool) : Prop :=
  At (sourceStep atomTable) 2 2 v 4 0 (some (.bitstring ⟨bits⟩)) ∧
  At targetStep 4 0 v 4 11 (some (.bitstring ⟨bits⟩)) ∧
  TracedStep.run (sourceStep atomTable) 3 (initial 2 v) = returned (.bitstring ⟨bits⟩) ∧
  TracedStep.run targetStep 5 (initial 0 v) = returned (.bitstring ⟨bits⟩)

/-- The source register retains the input and the result slot stays unset
across the SSA failure trampoline. Both programs return from the failure label. -/
def Rejects (v : Inputs) : Prop :=
  Prim.eval ClosureCall.runtime 31 (initial 2 v).process (.bsCreateBin modelSegments) v.operands =
    .failed (bsCreateBinFailure modelSegments v.operands) (initial 2 v).process ∧
  At (sourceStep atomTable) 2 2 v 5 0 (some v.integer) ∧
  At targetStep 4 0 v 7 11 none ∧
  At targetStep 5 0 v 5 11 none ∧
  TracedStep.run (sourceStep atomTable) 5 (initial 2 v) = returned (.int (-1)) ∧
  TracedStep.run targetStep 7 (initial 0 v) = returned (.int (-1))

private theorem constructs (v : Inputs) (bits : List Bool) (built : v.build = some bits) : Constructs v bits := by
  obtain ⟨src, srcReturn⟩ := source_hits atomTable v bits built
  obtain ⟨ssa, ssaReturn⟩ := target_hits v bits built
  exact ⟨src, ssa, srcReturn, ssaReturn⟩

private theorem rejects (v : Inputs) (built : v.build = none) : Rejects v := by
  obtain ⟨src, srcReturn⟩ := source_rejects atomTable v built
  obtain ⟨edge, ssa, ssaReturn⟩ := target_rejects v built
  exact ⟨by simp only [construction_eval, built], src, edge, ssa, srcReturn, ssaReturn⟩

/-- The extracted compiler links the exported mixed-segment constructor.
Its executions return an integer byte followed by the requested bit prefix.
Width and type errors take the emitted failure continuation. -/
theorem production_binary_create :
    lift_prepare beamProgram = ok (.Ok (planFromAtoms atomTable)) ∧
    lift_program beamProgram = ok (.Ok compiledProgram) ∧
    LiftSourceNames.projectModules linkage (planFromAtoms atomTable) ClosureCall.literals =
      some (decoded atomTable) ∧
    LiftSsaExt.program (funIndex := none) compiledProgram ClosureCall.external = some target ∧
    (decoded atomTable).1.tables.exports 31 32 3 = .function 2 ∧
    target.tables.exports 31 32 3 = .function 0 ∧
    compiledProgram.atom_table.val[34]? = some "integer" ∧
    compiledProgram.atom_table.val[35]? = some "binary" ∧
    (decoded atomTable).1.fetch ⟨31, 3⟩ = some (.reference sourceConstruct) ∧
    target.fetch ⟨31, 3⟩ = some targetConstruct ∧
    target.fetch ⟨31, 7⟩ = some targetFailure ∧
    (∀ (integer : Int) (slice : BitSlice) (n : Nat), (n : Int) ≤ fixMax → n ≤ slice.bits.length →
      Constructs ⟨.int integer, .bitstring slice, .int n⟩ (joinedBits integer slice n)) ∧
    (∀ (integer : Int) (slice : BitSlice) (n : Nat), (n : Int) ≤ fixMax → slice.bits.length < n →
      Rejects ⟨.int integer, .bitstring slice, .int n⟩) ∧
    (∀ (integer : Int) (slice : BitSlice) (n : Int), n < 0 →
      Rejects ⟨.int integer, .bitstring slice, .int n⟩) ∧
    (∀ (value : BitSlice) (slice width : FullVal), Rejects ⟨.bitstring value, slice, width⟩) ∧
    (∀ (integer invalid : Int) (n : FullVal), Rejects ⟨.int integer, .int invalid, n⟩) ∧
    (∀ (integer : Int) (slice width : BitSlice), Rejects ⟨.int integer, .bitstring slice, .bitstring width⟩) := by
  refine ⟨prepare, compiles, source_projected atomTable, target_projected, source_entry atomTable,
    target_entry, rfl, rfl, source_site atomTable, target_sites.1, target_sites.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro integer slice n small enough
    exact constructs _ _ (build_success integer slice n small enough)
  · intro integer slice n small short
    exact rejects _ (build_too_short integer slice n small short)
  · intro integer slice n negative
    exact rejects _ (build_negative integer slice n negative)
  · intro value slice width
    exact rejects _ (build_integer_type value slice width)
  · intro integer invalid n
    exact rejects _ (build_binary_type integer invalid n)
  · intro integer slice width
    exact rejects _ (build_width_type integer slice width)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryCreate
