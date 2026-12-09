import BeamcProofs.Sim.BeamToSsa.LiftBinaryHeaderSliceDriver
import BeamcProofs.Sim.BeamToSsa.LiftBinaryHeaderSlicePrepare
import BeamcProofs.Sim.BeamToSsa.LiftBinaryHeaderSliceTarget
import BeamcProofs.Sim.BeamToSsa.LiftBinaryHeaderSliceVerify
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice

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

/-- In `all` mode the payload must be byte-aligned after the header and padding. -/
theorem expected_all (bits : BitSlice) :
    expected (.bitstring bits) (.atom 28) =
      if 11 ≤ bits.bits.length ∧ (bits.bits.length - 11) % 8 = 0 then acceptedValue bits else rejectedValue := by
  by_cases aligned : (bits.bits.length - 11) % 8 = 0 <;> simp [expected, payloadWidth, aligned]

/-- With an explicit legal byte count, the tail test requires the payload to
end exactly at the packet boundary. -/
theorem expected_count (bits : BitSlice) (bytes : Int) (width : Nat)
    (valid : segmentWidth (.int bytes) 8 = some width) :
    expected (.bitstring bits) (.int bytes) =
      if 11 + width = bits.bits.length then acceptedValue bits else rejectedValue := by
  have fits : (11 ≤ bits.bits.length ∧ width = bits.bits.length - 11) ↔
      11 + width = bits.bits.length := by omega
  simp only [expected, payloadWidth, valid, Option.some.injEq, fits]

/-- The extracted production lifter links header reading, padding skip,
payload extraction and exact tail checking into both machines. The
execution laws are universal in the BEAM value and the payload-size operand. -/
theorem production_binary_header_slice :
    ∃ table,
      lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧
      lift_program beamProgram = ok (.Ok compiledProgram) ∧
      LiftSourceNames.projectModules ClosureCall.linkage (planFromAtoms table) ClosureCall.literals = some (decoded table) ∧
      LiftSsaExt.program compiledProgram ClosureCall.external = some target ∧
      (decoded table).1.tables.exports 31 32 2 = .function 2 ∧
      target.tables.exports 31 32 2 = .function 0 ∧
      (decoded table).1.fetch ⟨31, 3⟩ = some (.reference sourceStart) ∧
      (decoded table).1.fetch ⟨31, 4⟩ = some (.reference sourceHeader) ∧
      (decoded table).1.fetch ⟨31, 5⟩ = some (.reference sourceSkip) ∧
      (decoded table).1.fetch ⟨31, 6⟩ = some (.reference sourcePayload) ∧
      (decoded table).1.fetch ⟨31, 7⟩ = some (.reference sourceTail) ∧
      target.fetch ⟨31, 2⟩ = some targetStart ∧
      target.fetch ⟨31, 4⟩ = some targetHeader ∧
      target.fetch ⟨31, 6⟩ = some targetSkip ∧
      target.fetch ⟨31, 7⟩ = some targetPayload ∧
      target.fetch ⟨31, 8⟩ = some targetTail ∧
      (∀ input size,
        TracedStep.run (sourceStep table) 10 (initial 2 input size) = returned (expected input size) ∧
        TracedStep.run targetStep 14 (initial 0 input size) = returned (expected input size)) ∧
      (∀ bits size, 11 ≤ bits.bits.length →
        AtPayload (sourceStep table) 4 6 0 3 (initial 2 (.bitstring bits) size) bits ∧
        AtPayload targetStep 7 7 4 9 (initial 0 (.bitstring bits) size) bits) := by
  obtain ⟨table, ready, names⟩ := prepare
  obtain ⟨srcStart, srcHead, srcSkip, srcPayload, srcTail⟩ := source_sites table
  obtain ⟨ssaStart, ssaHead, ssaSkip, ssaPayload, ssaTail⟩ := target_sites
  refine ⟨table, ready, compiles table ready names, source_projected table, target_projected,
    source_entry table, target_entry, srcStart, srcHead, srcSkip, srcPayload, srcTail,
    ssaStart, ssaHead, ssaSkip, ssaPayload, ssaTail, ?_, ?_⟩
  · intro input size
    exact ⟨source_run table input size, target_run input size⟩
  · intro bits size enough
    exact ⟨source_padding table bits size enough, target_padding bits size enough⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.BinaryHeaderSlice
