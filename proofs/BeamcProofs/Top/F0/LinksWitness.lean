/-
R10 witnesses on the F0 run (`F0-RUN-TRACE`, `Top/F0/RunData.lean`) for two link obligations of
the top theorem (F0 closure table rows 9 and 13). Each is the field of `OpenObligations` /
`BackendParts` evaluated on the run's stages, with `model.link := RunData.f0Link` and therefore
`external := linkExternal f0Link`:

* row 9, `OPT-IN-LINK` (`inputLinks`): the lifter output `stF0.core` is in the domain of the
  full-form translation `CoreToFullSsa.programExt`;
* row 13, `P-LOWSEM-LINK` (`lowLinks`): the lowered program `loweredProgram stF0.optimized
  stF0.low` is in that domain.

The certified build does not run the optimizer (#1099), and the run's `stF0.optimized` is
`stF0.core` (`stF0_optimized`).

These are instances: the rows stay open until their `∀ program of the fragment` lemmas exist
(C3 / C2). The evaluation is by the kernel (`decide` on `Option.isSome`).
-/
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Top.F0.External
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

namespace BeamcProofs.Top.F0.LinksWitness

open BeamcProofs.Top BeamcProofs.Top.F0.RunData


/-- The certified run does not optimize: the optimizer stage's output is the lifted program. -/
theorem stF0_optimized : stF0.optimized = stF0.core := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- Row 9 evaluated: `programExt stF0.core (linkExternal f0Link)` is defined. -/
theorem f0_inputLinks_isSome :
    (Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) stF0.core (linkExternal f0Link)).isSome = true := by
  decide

/-- The `FullSsa` meaning of the run's lifter output (the data field `input` of
`OpenObligations`). -/
def f0Input : Spec.FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) stF0.core (linkExternal f0Link)).get f0_inputLinks_isSome

/-- **Row 9, `OPT-IN-LINK` on the F0 run** (`F0.md` row 9): the field `inputLinks` of
`OpenObligations` holds for `st := stF0`, `model.link := f0Link`, `input := f0Input`. -/
theorem f0_inputLinks :
    Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) stF0.core (linkExternal f0Link) = some f0Input :=
  (Option.some_get f0_inputLinks_isSome).symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- Row 13 evaluated: `programExt (loweredProgram stF0.optimized stF0.low) (linkExternal f0Link)`
is defined. -/
theorem f0_lowLinks_isSome :
    (Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) (loweredProgram stF0.optimized stF0.low)
      (linkExternal f0Link)).isSome = true := by
  decide

/-- The `FullSsa` meaning of the run's lowered program (the data field `lowered` of
`BackendParts`). -/
def f0Lowered : Spec.FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) (loweredProgram stF0.optimized stF0.low)
    (linkExternal f0Link)).get f0_lowLinks_isSome

/-- **Row 13, `P-LOWSEM-LINK` on the F0 run** (`F0.md` row 13): the field `lowLinks` of
`BackendParts` holds for `st := stF0`, `external := linkExternal f0Link`,
`lowered := f0Lowered`. -/
theorem f0_lowLinks :
    Opt.Extracted.CoreToFullSsa.programExt (funIndex := none) (loweredProgram stF0.optimized stF0.low)
      (linkExternal f0Link) = some f0Lowered :=
  (Option.some_get f0_lowLinks_isSome).symm

end BeamcProofs.Top.F0.LinksWitness
