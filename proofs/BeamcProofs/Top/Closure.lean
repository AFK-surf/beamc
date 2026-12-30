/-
# The headline, closed (V5)

`generalObligations`: every stage interface of `GeneralObligations` by its `<field>_all`;
`endToEndStrict_all : Stmt.endToEndStrict` (the first conjunct of the headline, `Top/Headline.lean`) and
`certifiedObligations_all`. Reservations: README "The headline and its reservations".
-/
import BeamcProofs.Top.General
import BeamcProofs.Top.NarrowGeneral
import BeamcProofs.Top.NarrowFragment
import BeamcProofs.Top.BootGeneral
import BeamcProofs.Top.ComposeAll
import BeamcProofs.Top.LitSees

namespace BeamcProofs.Top.General

/-- **`LIT-SEES-RUN`, proved**: B3's `litSees_of_run` from the certified run, `DriverAgrees` and
the loader's `LinkData` / `LitAreaLoaded` (`LoadsImage.linkData` / `.litLoaded`). -/
theorem litSeesOfRun_all : Stmt.litSeesOfRun :=
  fun _ _ _ _ _ _ _ _ _ _ _ run agrees loads =>
    LitSees.litSees_of_run run agrees loads.linkData loads.litLoaded

/-- **Every stage interface holds** for every certified run. -/
theorem generalObligations : GeneralObligations where
  literalsTotal := literalsTotal_all
  inFragment := inFragment_all
  imageAtoms := imageAtoms_all
  bootExported := bootExported_all
  exportsEntered := exportsEntered_all
  compose := compose_all
  litSeesOfRun := litSeesOfRun_all

/-- **The headline of the strict certified build**, the first conjunct of `endToEnd_all` (`Top/Headline.lean`). -/
theorem endToEndStrict_all : Stmt.endToEndStrict :=
  endToEndStrict_of_obligations generalObligations

/-- Workflow A's theorem for every input (stage `obligations`). -/
theorem certifiedObligations_all : Stmt.certifiedObligations :=
  certifiedObligations_of_obligations generalObligations

end BeamcProofs.Top.General
