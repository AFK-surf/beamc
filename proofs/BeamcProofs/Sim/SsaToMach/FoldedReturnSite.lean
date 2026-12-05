import BeamcProofs.Sim.SsaToMach.CheckedReturn
import BeamcProofs.Sim.EndToEnd.OptimizerWitness

namespace BeamcProofs.Sim.SsaToMach

open Opt.FullPassSound.ProductionDriverStages (arithFoldAfterFullSsa)
open EndToEnd.OptimizerWitness (optimizerEntry)
open CheckedReturn (Site)

/-- Shared description of the two return rows in the actual Fold output. -/
def foldedReturnSite : Site arithFoldAfterFullSsa optimizerEntry where
  expr := .constSmall 27
  slot := 6
  fits := by decide
  body := rfl
  terminal := .inr rfl
  outermost := rfl

end BeamcProofs.Sim.SsaToMach
