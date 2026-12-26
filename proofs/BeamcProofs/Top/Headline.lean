import BeamcProofs.Top.Closure
import BeamcProofs.Top.CutSelHop

/-!
# The headline (V5)

`endToEnd_all : Stmt.endToEnd`, the headline row of `General.stages.tsv`: the strict certified build
(`endToEndStrict_all`, `Top/Closure.lean`) and the CUT build (`endToEndCut_all`, `Top/CutSelHop.lean`).
Reservations: README "The headline and its reservations".
-/

namespace BeamcProofs.Top.General

/-- **The headline** (`General.stages.tsv` stage `headline`). -/
theorem endToEnd_all : Stmt.endToEnd :=
  ⟨endToEndStrict_all, endToEndCut_all⟩

end BeamcProofs.Top.General
