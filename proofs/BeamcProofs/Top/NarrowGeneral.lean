import BeamcProofs.Top.General
import BeamcProofs.Top.Narrow

/-! # `GeneralObligations` fields the narrow certified build discharges (E1)

* `Stmt.literalsTotal` (`DECODE-LIT-TOTAL`): a certified run's modules have empty literal tables
  (`check_narrow`, `Narrow.CompileSpec.literalsTotal`), so every literal converts. -/

namespace BeamcProofs.Top.General

/-- **`DECODE-LIT-TOTAL` for every certified run** (narrow build). -/
theorem literalsTotal_all : Stmt.literalsTotal := by
  intro World isa model prod raw target witness st img run _ m mem values hv v vm
  obtain ⟨_, _, _, cs, -, -⟩ := run
  exact Narrow.CompileSpec.literalsTotal cs model.link m mem values hv v vm

end BeamcProofs.Top.General
