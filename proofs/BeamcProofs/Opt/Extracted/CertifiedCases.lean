import BeamcProofs.Opt.Extracted.CertifiedKeeps
import BeamcProofs.Refine.Stage

/-!
# `CERT-OPT`: the fallback branch (LV, 12-12)

`optimize_certified` either returns its input (the fallback, `StageResumable.refl`) or an output
that passed `wf::check_program` and `verify_all` (`Accepted`). So `CERT-OPT` reduces to its
accepted branch, which `StageResumable.of_certified` (④ + `FunSim.refl`) closes from the L3
bridge and the lowering's relocation facts.
-/

namespace BeamcProofs.Top

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.CertifiedKeeps (Accepted optimize_certified_cases)

variable {World : Type}

/-- **`CERT-OPT` from its accepted branch.** -/
theorem CertOpt.resumable_of_accepted {runtime : Runtime World} {external : Exports}
    {prog q : ssa.SsaProgram} {w : witness.ProgramWitness} {A : FullSsa.Program}
    (h : opt.optimize_certified prog w = ok (.Ok q))
    (lowered : CoreToFullSsa.programExt prog external = some A)
    (accepted : Accepted prog q → StageResumable runtime external prog q) :
    StageResumable runtime external prog q := by
  rcases optimize_certified_cases h with rfl | acc
  · exact StageResumable.refl lowered
  · exact accepted acc

end BeamcProofs.Top
