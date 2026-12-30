import BeamcProofs.Top.General
import BeamcProofs.Top.Narrow
import BeamcProofs.Top.NarrowLiteralsTotal

/-! # `GeneralObligations` fields the narrow certified build discharges (E1)

* `Stmt.literalsTotal` (`DECODE-LIT-TOTAL`): every literal of a certified run's modules converts
  (`Narrow.CompileSpec.literalsTotal`: the lifter converted every chunk, and `check_narrow`'s
  literal scan gives the shapes the reference conversion needs). -/

namespace BeamcProofs.Top.General

/-- **`DECODE-LIT-TOTAL` for every certified run** (narrow build). -/
theorem literalsTotal_all : Stmt.literalsTotal := by
  intro World isa model prod raw target witness st img bm _ run names m mem values hv v vm
  obtain ⟨_, _, _, cs, -, -⟩ := run
  exact Narrow.CompileSpec.literalsTotal cs model.link names m mem values hv v vm

end BeamcProofs.Top.General
