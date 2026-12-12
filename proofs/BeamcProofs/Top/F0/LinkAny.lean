/-
The F0 link witnesses (rows 7, 8', 9 and 13 of the F0 closure table) for **any** linkage, so that
the F0 instance needs no premise on `model.link` beyond the top theorems' own `LinkAgrees` (the
names are the compiler's atom table).

`LinksWitness` / `LiftWitness` state the fields for `model.link := f0Link`, which pins the
runtime's builtin registry to the run's imports. That pin is not needed: the translations
`CoreToFullSsa.program` / `programExt` build their code from the SSA program alone, and the imports
`external` enter only the `exports` field of the result (`| none => external m n a`). So whether
they are defined does not depend on `external` (`program_isSome_congr`,
`programExt_isSome_congr`), and each field holds for every linkage `L`, with the program's
`exports` falling back to `linkExternal L`:

* row 9, `inputLinks`: `f0_inputLinks_at`, `input := f0InputAt L`;
* row 13, `lowLinks`: `f0_lowLinks_at`, `lowered := f0LoweredAt L`;
* row 7, `liftLinks`: `f0_liftLinks_at`, `lifted := f0LiftedAt L`;
* row 8', `liftProject`: `f0_liftProject_at`.

At `L := f0Link` the values are the existing ones (`f0InputAt_f0Link`, `f0LoweredAt_f0Link`,
`f0LiftedAt_f0Link`). `f0_end_to_end` states its fields on `f0InputAt` / `f0LoweredAt` /
`f0LiftedAt model.link` (no `linkF0`), so a witness of a field that mentions these programs must be
given in that form for every `L` (or carried over from `f0Input` / `f0Lowered` / `f0Lifted`, as
`BootEntry.f0_entry_at` and `HopAt.hopOkS_at` do).
-/
import BeamcProofs.Top.F0.LiftWitness

namespace BeamcProofs.Top.F0.LinkAny

open BeamcProofs.Top BeamcProofs.Top.F0.RunData BeamcProofs.Top.F0.LinksWitness
open BeamcProofs.Top.F0.LiftWitness
open BeamcProofs.Spec FullMachine
open Opt.Extracted
open BeamcCore.Opt

/-! ## The translations are defined independently of the imports -/

/-- A bind followed by `pure` is defined exactly when its first part is, whatever it returns. -/
theorem isSome_bind_pure {α β γ : Type _} (x : Option α) (f : α → β) (g : α → γ) :
    (x >>= fun c => pure (f c)).isSome = (x >>= fun c => pure (g c)).isSome := by
  cases x <;> rfl

/-- Whether `programExt p external` is defined does not depend on `external`: the imports only
fill the `exports` of names the program does not define. -/
theorem programExt_isSome_congr (p : ssa.SsaProgram) (e e' : Exports) :
    (CoreToFullSsa.programExt p e).isSome = (CoreToFullSsa.programExt p e').isSome := by
  unfold CoreToFullSsa.programExt
  dsimp only
  exact isSome_bind_pure _ _ _

/-- The same for the reference translation `program`. -/
theorem program_isSome_congr (p : ssa.SsaProgram) (e e' : Exports) :
    (CoreToFullSsa.program p e).isSome = (CoreToFullSsa.program p e').isSome := by
  unfold CoreToFullSsa.program
  dsimp only
  exact isSome_bind_pure _ _ _

/-! ## Row 9, `OPT-IN-LINK` (`inputLinks`) -/

theorem f0_inputLinks_isSome_at (L : Frontend.Linkage) :
    (CoreToFullSsa.programExt stF0.core (linkExternal L)).isSome = true :=
  (programExt_isSome_congr _ _ _).trans f0_inputLinks_isSome

/-- The `FullSsa` meaning of the run's lifter output under the linkage `L` (the data field
`input` of `OpenObligations`). -/
def f0InputAt (L : Frontend.Linkage) : FullSsa.Program :=
  (CoreToFullSsa.programExt stF0.core (linkExternal L)).get (f0_inputLinks_isSome_at L)

/-- **Row 9 on the F0 run, for any linkage**: the field `inputLinks` of `OpenObligations` holds
for `st := stF0`, `model.link := L`, `input := f0InputAt L`. -/
theorem f0_inputLinks_at (L : Frontend.Linkage) :
    CoreToFullSsa.programExt stF0.core (linkExternal L) = some (f0InputAt L) :=
  (Option.some_get (f0_inputLinks_isSome_at L)).symm

theorem f0InputAt_f0Link : f0InputAt f0Link = f0Input := rfl

/-- **`CERT-OPT` on the F0 run, for any linkage**: the run's optimized program is its lifted one
(F0 is compiled by plain `--certified`, `certifiedMode`, whose optimizer step is the identity:
`certifiedOpt_certifiedMode`), so the hop is `StageResumable.refl` over row 9 whatever the
field's premises. -/
theorem f0_certOpt_at {World : Type} (L : Frontend.Linkage) (runtime : Runtime World)
    {mode : Aeneas.Std.U64} {plan : witness.ProgramWitness} (_certified : certified mode = true)
    (_opt : certifiedOpt mode = true)
    (_ran : BeamcCore.Orch.opt.optimize_certified stF0.core plan =
      Aeneas.Std.Result.ok (.Ok stF0.optimized)) :
    StageResumable runtime (linkExternal L) stF0.core stF0.optimized :=
  StageResumable.refl (f0_inputLinks_at L)

/-! ## Row 13, `P-LOWSEM-LINK` (`lowLinks`) -/

theorem f0_lowLinks_isSome_at (L : Frontend.Linkage) :
    (CoreToFullSsa.programExt (loweredProgram stF0.optimized stF0.low)
      (linkExternal L)).isSome = true :=
  (programExt_isSome_congr _ _ _).trans f0_lowLinks_isSome

/-- The `FullSsa` meaning of the run's lowered program under the linkage `L` (the data field
`lowered` of `BackendParts`). -/
def f0LoweredAt (L : Frontend.Linkage) : FullSsa.Program :=
  (CoreToFullSsa.programExt (loweredProgram stF0.optimized stF0.low) (linkExternal L)).get
    (f0_lowLinks_isSome_at L)

/-- **Row 13 on the F0 run, for any linkage**: the field `lowLinks` of `BackendParts` holds for
`st := stF0`, `external := linkExternal L`, `lowered := f0LoweredAt L`. -/
theorem f0_lowLinks_at (L : Frontend.Linkage) :
    CoreToFullSsa.programExt (loweredProgram stF0.optimized stF0.low) (linkExternal L) =
      some (f0LoweredAt L) :=
  (Option.some_get (f0_lowLinks_isSome_at L)).symm

theorem f0LoweredAt_f0Link : f0LoweredAt f0Link = f0Lowered := rfl

/-! ## Row 7, `LIFT-LINK` (`liftLinks`), and row 8', `LIFT-PROJECT` (`liftProject`) -/

theorem f0_program_isSome_at (L : Frontend.Linkage) :
    (CoreToFullSsa.program stF0.core (linkExternal L)).isSome = true :=
  (program_isSome_congr _ _ _).trans f0_program_isSome

/-- The reference translation of the run's lifter output under the linkage `L`. -/
def f0StandardAt (L : Frontend.Linkage) : FullSsa.Program :=
  (CoreToFullSsa.program stF0.core (linkExternal L)).get (f0_program_isSome_at L)

theorem f0_program_at (L : Frontend.Linkage) :
    CoreToFullSsa.program stF0.core (linkExternal L) = some (f0StandardAt L) :=
  (Option.some_get (f0_program_isSome_at L)).symm

/-- The run's linked lifted program under the linkage `L` (the data field `lifted` of
`OpenObligations`): the reference rows, as the lifter takes them inside the reference domain. -/
def f0LiftedAt (L : Frontend.Linkage) : Sim.BeamToSsa.LiftSsaExt.Program :=
  .reference (f0StandardAt L)

/-- **Row 7 on the F0 run, for any linkage**: the field `liftLinks` of `OpenObligations` holds
for `st := stF0`, `model.link := L`, `lifted := f0LiftedAt L`. -/
theorem f0_liftLinks_at (L : Frontend.Linkage) :
    Sim.BeamToSsa.LiftSsaExt.program stF0.core (linkExternal L) = some (f0LiftedAt L) :=
  Sim.BeamToSsa.LiftSsaExt.program_reference (f0_program_at L)

theorem f0LiftedAt_f0Link : f0LiftedAt f0Link = f0Lifted :=
  Option.some.inj ((f0_liftLinks_at f0Link).symm.trans f0_liftLinks)

/-- **Row 8' on the F0 run, for any linkage**: the field `liftProject` of `OpenObligations`
holds for `lifted := f0LiftedAt L`, `input := f0InputAt L`. -/
theorem f0_liftProject_at (L : Frontend.Linkage) :
    Sim.BeamToSsa.LiftVertical.project (f0LiftedAt L) = f0InputAt L :=
  liftProject_of_program (f0_liftLinks_at L) (f0_program_at L) (f0_inputLinks_at L)

end BeamcProofs.Top.F0.LinkAny
