/-
**`realLift_empty` (Front C, follow-up of #1254; `LIFT-REAL-NONEMPTY`).** The antecedent of the
generic lift hop's `*All` parts is inhabited: the empty BEAM program is a real lifter output. Its
`lift_prepare` (seeding the well-known atoms, collecting none, finishing the table) and
`lift_finish` (no functions) are evaluated in the kernel for each word size, `lift_program` follows
by `LiftParallel.sequential_at_prepared_base`, and the remaining `RealLift` fields hold vacuously
(no module, no function). This is the kernel witness the reviewer asked for; a nonempty real
program is V5's part of `LIFT-REAL-NONEMPTY`.
-/
import BeamcProofs.Sim.BeamToSsa.LiftParallel
import BeamcProofs.Top.LiftHopGeneric
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64

open Aeneas Aeneas.Std Result
open BeamcCore.Lift BeamcCore.Lift.ssa.program
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftFixtureAtoms
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

namespace BeamcProofs.Top.RealLiftEmpty

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

/-- The BEAM program with no module. -/
def emptyProgram : beam.BeamProgram := ⟨vec []⟩

noncomputable def preparedE64 (bits : System.Platform.numBits = 64) :
    Σ' x, lift_prepare emptyProgram = ok x := ⟨_, by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨_, fresh, seeded⟩ := seed64 bits
  simp only [fresh, seeded, bind_ok]
  conv_lhs => cbv⟩

theorem prepareE64 (bits : System.Platform.numBits = 64) :
    ∃ plan, lift_prepare emptyProgram = ok (.Ok plan) ∧ plan.exports_in_order.val = [] :=
  ⟨_, (preparedE64 bits).2.trans (congrArg ok (by with_unfolding_all exact rfl)),
    by with_unfolding_all exact rfl⟩

noncomputable def finishE64 (bits : System.Platform.numBits = 64) :
    Σ' x, (do
      let r ← lift_prepare emptyProgram
      match r with
      | .Ok plan => lift_finish plan (vec []) (vec [])
      | .Err e => ok (.Err e)) = ok x := ⟨_, by
  rw [(preparedE64 bits).2]
  conv_lhs => cbv⟩

theorem finishOkE64 (bits : System.Platform.numBits = 64) :
    ∃ p, (finishE64 bits).1 = .Ok p := ⟨_, by with_unfolding_all exact rfl⟩

noncomputable def preparedE32 (bits : System.Platform.numBits = 32) :
    Σ' x, lift_prepare emptyProgram = ok x := ⟨_, by
  unfold lift_prepare lift_prepare_with_on_load
  dsimp only
  obtain ⟨_, fresh, seeded⟩ := seed32 bits
  simp only [fresh, seeded, bind_ok]
  conv_lhs => cbv⟩

theorem prepareE32 (bits : System.Platform.numBits = 32) :
    ∃ plan, lift_prepare emptyProgram = ok (.Ok plan) ∧ plan.exports_in_order.val = [] :=
  ⟨_, (preparedE32 bits).2.trans (congrArg ok (by with_unfolding_all exact rfl)),
    by with_unfolding_all exact rfl⟩

noncomputable def finishE32 (bits : System.Platform.numBits = 32) :
    Σ' x, (do
      let r ← lift_prepare emptyProgram
      match r with
      | .Ok plan => lift_finish plan (vec []) (vec [])
      | .Err e => ok (.Err e)) = ok x := ⟨_, by
  rw [(preparedE32 bits).2]
  conv_lhs => cbv⟩

theorem finishOkE32 (bits : System.Platform.numBits = 32) :
    ∃ p, (finishE32 bits).1 = .Ok p := ⟨_, by with_unfolding_all exact rfl⟩

/-- **A real lifter output from any successful lift of the empty program.** -/
noncomputable def realLiftOfEmpty {plan : LiftPlan} {p : BeamcCore.Opt.ssa.SsaProgram}
    (prep : lift_prepare emptyProgram = ok (.Ok plan))
    (fin : lift_finish plan (vec []) (vec []) = ok (.Ok p))
    (noExports : plan.exports_in_order.val = []) :
    BeamcProofs.Top.LiftHopGeneric.RealLift p := by
  have planProg : plan.prog = emptyProgram := LiftProgram.prepared_program (deferOnLoad := false) prep
  have noFunctions : p.functions.val = [] := by
    have := (LiftProgram.lift_finish_tables fin).2.1
    exact List.eq_nil_of_length_eq_zero (this.trans rfl)
  let link : BeamcProofs.Frontend.Linkage := ⟨p.atom_table.val, fun _ _ _ => false, fun _ => none, fun _ => 0⟩
  have projected : ∃ raw names, LiftSourceNames.projectModules link plan
      (BeamcProofs.Top.moduleLiterals link emptyProgram.modules.val) = some (raw, names) := by
    simp only [LiftSourceNames.projectModules, planProg]
    simp [emptyProgram, vec]
    all_goals exact ⟨_, _, rfl⟩
  exact {
    link := link
    beam := emptyProgram
    plan := plan
    raw := projected.choose
    names := projected.choose_spec.choose
    decoded := by intro m hm; simp [emptyProgram, vec] at hm
    lifts := LiftProgram.lift_program_mode_congr prep
      (fun rows run => List.eq_nil_of_length_eq_zero
        (((BeamcProofs.Opt.Extracted.ProgramTables.export_rows_in_order run).1).trans
          (by rw [BeamcProofs.Ssa.deref_val, noExports]; rfl)))
      (LiftParallel.sequential_at_prepared_base prep fin
        (by intro i inside; change i < ([] : List _).length at inside; simp at inside)
        (by intro i f localLits row; change ([] : List _)[i.val]? = some f at row; simp at row))
    prepares := prep
    inFragment := by intro i m row; change ([] : List _)[i]? = some m at row; simp at row
    projects := projected.choose_spec.choose_spec
    linkNames := rfl
    tailSites := fun _ => false
    tailExact := by
      intro _ _ s t site
      have := site.lifted.installed
      rw [noFunctions] at this
      simp at this }

theorem realLift_empty64 (bits : System.Platform.numBits = 64) :
    ∃ p, Nonempty (BeamcProofs.Top.LiftHopGeneric.RealLift p) := by
  obtain ⟨plan, prep, noExports⟩ := prepareE64 bits
  have fin : lift_finish plan (vec []) (vec []) = ok (finishE64 bits).1 := by
    have h := (finishE64 bits).2
    simp only [prep, bind_ok] at h
    exact h
  obtain ⟨p, done⟩ := finishOkE64 bits
  rw [done] at fin
  exact ⟨p, ⟨realLiftOfEmpty prep fin noExports⟩⟩
theorem realLift_empty32 (bits : System.Platform.numBits = 32) :
    ∃ p, Nonempty (BeamcProofs.Top.LiftHopGeneric.RealLift p) := by
  obtain ⟨plan, prep, noExports⟩ := prepareE32 bits
  have fin : lift_finish plan (vec []) (vec []) = ok (finishE32 bits).1 := by
    have h := (finishE32 bits).2
    simp only [prep, bind_ok] at h
    exact h
  obtain ⟨p, done⟩ := finishOkE32 bits
  rw [done] at fin
  exact ⟨p, ⟨realLiftOfEmpty prep fin noExports⟩⟩

/-- **The empty program is a real lifter output**, on either word size. -/
theorem realLift_empty : ∃ p, Nonempty (BeamcProofs.Top.LiftHopGeneric.RealLift p) :=
  System.Platform.numBits_eq.elim realLift_empty32 realLift_empty64

end BeamcProofs.Top.RealLiftEmpty
