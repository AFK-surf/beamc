import BeamcProofs.Opt.FullPassSound.Fold.CalleesNotApplyNames
import BeamcProofs.Opt.Extracted.FoldDrivers
import BeamcProofs.Opt.Extracted.SroaPhisProduction
import BeamcProofs.Opt.Extracted.PipelineFunction

/-! # The optimizer passes add no export names (`NO-APPLY-FACT-NOT-THREADED`, optimizer half)

Each pass below rewrites only the function vector, so its output's export triples are
among its input's (`Fold.ExportsWithin`). The callee fact stated once on the optimizer's
input (`Fold.ExportsNotApplyUnder`) then holds on every intermediate program. -/

set_option Elab.async false

namespace BeamcProofs.Opt.Extracted.ExportsKept

open Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound.Fold (ExportsWithin)
open Pipeline (replaceFunction)

theorem of_shape {q r p : ssa.SsaProgram} (shape : q = r) (same : r.exports = p.exports) :
    ExportsWithin q p :=
  .of_eq ((congrArg ssa.SsaProgram.exports shape).trans same)

theorem canon_cmps {p q : ssa.SsaProgram} {fi : Usize} {fx facts n}
    (run : opt.fold.canon_cmps p fi fx = ok (n, q, facts)) : ExportsWithin q p := by
  obtain ⟨_, _, _, shape⟩ := FoldDrivers.canon_cmps_shape run
  exact of_shape shape rfl

theorem fold_function {p q : ssa.SsaProgram} {fi fx useExec facts}
    (run : opt.fold.fold_function p fi fx useExec = ok (q, facts)) : ExportsWithin q p :=
  .of_functions (FoldDrivers.fold_function_updates_only_functions run)

theorem replace (p : ssa.SsaProgram) (fi : Usize) (f : ssa.SsaFunction) :
    ExportsWithin (replaceFunction p fi f) p :=
  .of_eq rfl

theorem sroa_phis_history {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts}
    {n : U32} (history : SroaPhis.History fi p facts q next n) : ExportsWithin q p := by
  induction history with
  | start => exact .refl p
  | append _ round _ prior =>
    exact ExportsWithin.trans (of_shape round.install rfl) prior

theorem sroa_phis {fi : Usize} {p q : ssa.SsaProgram} {facts next : opt.facts.Facts} {n : U32}
    (run : opt.sroa.sroa_phis p fi facts = ok (n, q, next)) : ExportsWithin q p :=
  sroa_phis_history (SroaPhis.production run)

end BeamcProofs.Opt.Extracted.ExportsKept
