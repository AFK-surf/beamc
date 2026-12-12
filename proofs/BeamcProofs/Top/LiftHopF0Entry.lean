import BeamcProofs.Top.LiftHopF0PlacedOrLabel

/-! **`ENTRY-AGREE-F0` building blocks (Front C, G2b).** Every numbered block of a linked lift is
emitted on its schedule, so its start is an emission cursor (`LinkedLift.emits_block`). -/

open private LiftedRows from BeamcProofs.Sim.BeamToSsa.LiftProgram

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

/-- **Schedule split.** A numbered block inside a function schedule is emitted on it: the
schedule reaches it, runs `lift_block` on it, and continues to its end. -/
theorem schedule_split {input : LiftInput} {s0 : FnLift × Usize} {fin : FnLift × Usize}
    (steps : LiftCfgSim.FunctionEmissionSteps input s0 fin) {b : Usize}
    (lo : s0.2.val ≤ b.val) (hi : b.val < fin.2.val)
    (numbered : ∃ id, s0.1.ssa_of.val[b.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ (blockIn blockOut : FnLift) (next : Usize),
      LiftCfgSim.FunctionEmissionSteps input s0 (blockIn, b) ∧
      FnLift.lift_block blockIn input b = ok (.Ok (), blockOut) ∧ next.val = b.val + 1 ∧
      LiftCfgSim.FunctionEmissionSteps input (blockOut, next) fin := by
  induction steps with
  | refl => exact absurd hi (by omega)
  | @skip state b' next' prev none step ih =>
    have frame := (LiftEmissionEffects.function_emission_frame prev).numbers
    by_cases here : b.val = b'.val
    · exfalso
      obtain ⟨id, at0, ne⟩ := numbered
      change state.ssa_of = s0.1.ssa_of at frame
      rw [← frame, here] at at0
      rw [at0] at none
      exact ne (Option.some.inj none)
    · obtain ⟨blockIn, blockOut, next, pre, run, nextEq, post⟩ :=
        ih (by show b.val < b'.val; have h1 : b.val < next'.val := hi; omega)
      exact ⟨blockIn, blockOut, next, pre, run, nextEq, .skip post none step⟩
  | @emit state emitted b' next' prev named run step ih =>
    by_cases here : b.val = b'.val
    · have bEq : b = b' := UScalar.eq_of_val_eq here
      subst bEq
      exact ⟨state, emitted, next', prev, run, step, .refl⟩
    · obtain ⟨blockIn, blockOut, next, pre, run', nextEq, post⟩ :=
        ih (by show b.val < b'.val; have h1 : b.val < next'.val := hi; omega)
      exact ⟨blockIn, blockOut, next, pre, run', nextEq, .emit post named run step⟩

/-- **A numbered block of a linked lift starts an emission cursor.** -/
theorem LinkedLift.emits_block {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {b : Usize} (hi : b.val < lifted.stop.val)
    (numbered : ∃ id, lifted.start.ssa_of.val[b.val]? = some id ∧ id ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ (blockIn : FnLift) (start : FnLift × Usize),
      LiftCfgSim.FunctionEmissionSteps lifted.input (lifted.start, 0#usize) (blockIn, b) ∧
      LiftLiteral.BlockStarts blockIn b start ∧ lifted.emitsIn b start.2 start.1 := by
  obtain ⟨blockIn, blockOut, next, pre, run, nextEq, post⟩ :=
    schedule_split lifted.schedule (b := b) (by simp) hi numbered
  obtain ⟨start, finish, started, steps, last⟩ := LiftLiteral.block_start_emission run
  exact ⟨blockIn, start, pre, started,
    ⟨next, blockIn, blockOut, start, finish, pre, run, nextEq, post, started, .refl, steps, last⟩⟩

/-- **A function of a real lifter output has a linked lift.** -/
theorem real_linked_lift {World : Type} {runtime : BeamcProofs.Spec.Runtime World} {core : ssa.SsaProgram}
    [ProgOf core] {real : BeamcProofs.Top.LiftHopGeneric.RealLift core} {lifted : LiftSsaExt.Program}
    {folded : LiftGuard.SourceProgram}
    (setting : BeamcProofs.Top.LiftHopGeneric.Setting runtime core real lifted folded)
    {id : ssa.FuncId} {f : ssa.SsaFunction} (row : core.functions.val[id.val]? = some f) :
    ∃ lifted : LinkedLift core f, ∃ (entry : U32) (initialized : BeamcCore.Lift.ssa.lift.FnLift)
      (args : alloc.vec.Vec ssa.ValId) (scheduled : BeamcCore.Lift.ssa.lift.FnLift),
      LiftLiteral.allocateEntryBlock lifted.ready = ok (entry, initialized) ∧
      LiftLiteral.EntryJump lifted.input entry args scheduled lifted.start := by
  obtain ⟨plan, prepared, _, functionsRun, _⟩ := LiftProgram.lift_program_tables real.lifts
  obtain ⟨_, rows⟩ := LiftProgram.lift_program_functions_rows functionsRun
  have idxRow : core.functions.val[(UScalar.cast .Usize id).val]? = some f := by
    rw [BeamcProofs.Ssa.cast_usize]; exact row
  obtain ⟨pool, newLits, run, _⟩ := rows _ f idxRow
  have castBack : UScalar.cast .U32 (UScalar.cast .Usize id) = id := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, BeamcProofs.Ssa.cast_usize]
    exact Nat.mod_eq_of_lt id.hBounds
  rw [castBack] at run
  exact linked_lift_entry setting.prog prepared rfl run (List.mem_of_getElem? row)

end BeamcProofs.Sim.BeamToSsa.LiftMixed
