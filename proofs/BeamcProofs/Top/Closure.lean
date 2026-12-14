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

/-- **The headline** (`General.stages.tsv` stage `headline`). -/
theorem endToEnd_all : Stmt.endToEnd := endToEnd_of_obligations generalObligations

/-- Workflow A's theorem for every input (stage `obligations`). -/
theorem certifiedObligations_all : Stmt.certifiedObligations :=
  certifiedObligations_of_obligations generalObligations

end BeamcProofs.Top.General
