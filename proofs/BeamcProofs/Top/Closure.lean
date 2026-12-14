/-
# The headline, closed (V5)

`generalObligations`: every stage interface of `GeneralObligations` by its `<field>_all`;
`endToEnd_all : Stmt.endToEnd` (the headline row of `General.stages.tsv`) and
`certifiedObligations_all`. Reservations: README "The headline and its reservations".
-/
import BeamcProofs.Top.General
import BeamcProofs.Top.NarrowGeneral
import BeamcProofs.Top.NarrowFragment
import BeamcProofs.Top.BootGeneral
import BeamcProofs.Top.ComposeAll

namespace BeamcProofs.Top.General

/-- **Every stage interface holds** for every certified run. -/
theorem generalObligations : GeneralObligations where
  literalsTotal := literalsTotal_all
  inFragment := inFragment_all
  imageAtoms := imageAtoms_all
  bootExported := bootExported_all
  exportsEntered := exportsEntered_all
  compose := compose_all

/-- **The headline** (`General.stages.tsv` stage `headline`) under `APPLY-SWITCH-PENDING`
(`Stmt.switchPending`): what the narrow build stopped giving when the local-call / apply switch
opened `call` / `call_last` / `call_only` / `apply` / `apply_last`. DO NOT MERGE: this switch Draft
leaves `GeneralObligations` alone; `endToEnd_all` returns, unconditional, once every field of
`Narrow.SwitchPending` is discharged by its owner. -/
theorem endToEnd_all_of_switchPending (switchPending : Stmt.switchPending) : Stmt.endToEnd :=
  endToEnd_of_obligations generalObligations switchPending

/-- Workflow A's theorem for every input (stage `obligations`), under `APPLY-SWITCH-PENDING`. -/
theorem certifiedObligations_all_of_switchPending (switchPending : Stmt.switchPending) :
    Stmt.certifiedObligations :=
  certifiedObligations_of_obligations generalObligations switchPending

end BeamcProofs.Top.General
