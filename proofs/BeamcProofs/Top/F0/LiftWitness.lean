/-
R10 witnesses on the F0 run (`F0-RUN-TRACE`, `Top/F0/RunData.lean`) for the lifter's link fields
of `OpenObligations` (F0 closure table rows 7 and 8'), with `model.link := RunData.f0Link`:

* row 7, `LIFT-LINK` (`lifted`, `liftLinks`): the lifter output `stF0.core` links
  (`LiftSsaExt.program`), with the concrete linked program `f0Lifted`;
* row 8', `LIFT-PROJECT` (`liftProject`): its projection to `FullSsa` is the full-form
  translation `f0Input` (`LinksWitness`). `stF0.core` is in the domain of the reference translation
  `CoreToFullSsa.program` (the lifter's `func_info` raise blocks are removed by
  `compact_and_mark_loops`, `LiftF0Rows.lift_function_f0_no_raise`), so `liftProject_of_program`
  gives the field.

The AArch64 run (`stF0A64`) shares these stages, and the same fields hold there (last section).

These are instances: the rows stay open until their `∀ program of the fragment` lemmas exist
(Front C). The evaluation is by the kernel (`decide` on `Option.isSome`).
-/
import BeamcProofs.Top.F0.LinksWitness
import BeamcProofs.Top.Obligations
import BeamcProofs.Top.F0.RunDataA64

namespace BeamcProofs.Top.F0.LiftWitness

open BeamcProofs.Top BeamcProofs.Top.F0.RunData BeamcProofs.Top.F0.LinksWitness

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- Row 7 evaluated: `LiftSsaExt.program stF0.core (linkExternal f0Link)` is defined. -/
theorem f0_liftLinks_isSome :
    (Sim.BeamToSsa.LiftSsaExt.program (funIndex := none) stF0.core (linkExternal f0Link)).isSome = true := by
  decide

/-- The run's linked lifted program (the data field `lifted` of `OpenObligations`). -/
def f0Lifted : Sim.BeamToSsa.LiftSsaExt.Program :=
  (Sim.BeamToSsa.LiftSsaExt.program (funIndex := none) stF0.core (linkExternal f0Link)).get f0_liftLinks_isSome

/-- **Row 7, `LIFT-LINK` on the F0 run** (`F0.md` row 7): the field `liftLinks` of
`OpenObligations` holds for `st := stF0`, `model.link := f0Link`, `lifted := f0Lifted`. -/
theorem f0_liftLinks :
    Sim.BeamToSsa.LiftSsaExt.program (funIndex := none) stF0.core (linkExternal f0Link) = some f0Lifted :=
  (Option.some_get f0_liftLinks_isSome).symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The run's lifter output is in the domain of the reference translation. -/
theorem f0_program_isSome :
    (Opt.Extracted.CoreToFullSsa.program (funIndex := none) stF0.core (linkExternal f0Link)).isSome = true := by
  decide

/-- **Row 8', `LIFT-PROJECT` on the F0 run** (`F0.md` row 8'): the field `liftProject` of
`OpenObligations` holds for `lifted := f0Lifted`, `input := f0Input`. -/
theorem f0_liftProject : Sim.BeamToSsa.LiftVertical.project f0Lifted = f0Input := by
  obtain ⟨standard, hstandard⟩ := Option.isSome_iff_exists.mp f0_program_isSome
  exact liftProject_of_program f0_liftLinks hstandard f0_inputLinks


/-! ## AArch64 (`stF0A64`)

The AArch64 run shares every stage up to `lower_rt` with the x86-64 one (`stF0A64_low`), so the
four link fields hold there with the same values. -/

theorem stF0A64_core : stF0A64.core = stF0.core := rfl

theorem stF0A64_optimized : stF0A64.optimized = stF0.optimized := rfl

/-- Row 9 on the AArch64 run. -/
theorem f0A64_inputLinks :
    Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) stF0A64.core (linkExternal f0Link) = some f0Input := by
  rw [stF0A64_core]; exact f0_inputLinks

/-- Row 13 on the AArch64 run. -/
theorem f0A64_lowLinks :
    Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) (loweredProgram stF0A64.optimized stF0A64.low)
      (linkExternal f0Link) = some f0Lowered := by
  rw [stF0A64_optimized, stF0A64_low]; exact f0_lowLinks

/-- Row 7 on the AArch64 run. -/
theorem f0A64_liftLinks :
    Sim.BeamToSsa.LiftSsaExt.program (funIndex := none) stF0A64.core (linkExternal f0Link) = some f0Lifted := by
  rw [stF0A64_core]; exact f0_liftLinks


/-! ## `entries` (`OPT-ENTRY`, row 11): the data part

The field `entries` asks, for every call the loader boots, that the call is valid for `input`, has
an entry in it, and that `linkedStart` is the initial state there. The data is fixed here:
`f0LinkedStart` is that initial state, and `f0_entries` gives the conclusion of the field for every
call to one of the program's three exports (`f/0` at pc 0, `module_info/0` at 4,
`module_info/1` at 8 of `f0Input`) whose arguments are terms valid for `f0Input`. Three hypotheses
remain unproved for the field: that a booted call is one of the three exports, that its arguments
are terms, and that they satisfy `ValidFor f0Input`. -/

section Entries

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound (ExportedCall)

variable {World : Type}

/-- The linked entry state of a call (the data field `linkedStart` of `OpenObligations`). -/
def f0LinkedStart (call : ExportedCall) (process : Process World) : State World :=
  match call.entry f0Input with
  | some s => State.initial s process call.args
  | none => State.initial ⟨call.modAtom, 0⟩ process call.args

theorem f0Input_export_f : f0Input.exports 31 32 0 = .function 0 := rfl
theorem f0Input_export_module_info0 : f0Input.exports 31 33 0 = .function 4 := rfl
theorem f0Input_export_module_info1 : f0Input.exports 31 33 1 = .function 8 := rfl

/-- **The entries of the program's exports in `f0Input`** (data for `entries`, row 11). What this
proves: each of the three exports has its entry in `f0Input` (pc 0 / 4 / 8,
`f0Input_export_*`), so a call to one of them with term arguments has `entry = some s`. The other
two parts of the conclusion are not proved here: `call.ValidFor f0Input` is the hypothesis `valid`
passed through, and `f0LinkedStart … = State.initial s …` holds by the definition of
`f0LinkedStart`.

**Still unproved for the field** (which quantifies the calls `model.boot` starts): that a booted
call is one of the three exports, that its arguments are terms, and that they satisfy
`ValidFor f0Input` (the substantial part). These three are hypotheses here. -/
theorem f0_entries (call : ExportedCall) (process : Process World)
    (exported : (call.modAtom, call.funAtom, call.args.length) = (31, 32, 0) ∨
      (call.modAtom, call.funAtom, call.args.length) = (31, 33, 0) ∨
      (call.modAtom, call.funAtom, call.args.length) = (31, 33, 1))
    (terms : call.args.all (CallRep.accepts .term) = true) (valid : call.ValidFor f0Input) :
    ∃ s, call.ValidFor f0Input ∧ call.entry f0Input = some s ∧
      f0LinkedStart call process = State.initial s process call.args := by
  have entry : ∃ pc, call.entry f0Input = some ⟨call.modAtom, pc⟩ := by
    obtain ⟨m, n, args⟩ := call
    simp only [Prod.mk.injEq] at exported
    rcases exported with ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩ | ⟨rfl, rfl, ha⟩
    · exact ⟨0, by simp only [ExportedCall.entry, terms, ↓reduceIte, ha, f0Input_export_f]⟩
    · exact ⟨4, by simp only [ExportedCall.entry, terms, ↓reduceIte, ha,
        f0Input_export_module_info0]⟩
    · exact ⟨8, by simp only [ExportedCall.entry, terms, ↓reduceIte, ha,
        f0Input_export_module_info1]⟩
  obtain ⟨pc, hentry⟩ := entry
  exact ⟨_, valid, hentry, by simp only [f0LinkedStart, hentry]⟩

end Entries

end BeamcProofs.Top.F0.LiftWitness
