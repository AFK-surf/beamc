import BeamcProofs.Sim.BeamToSsa.LiftEscapeProjection
import BeamcProofs.Sim.EndToEnd.LiftOptimizerExtended

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open BeamToSsa
open BeamcProofs.Opt.Extracted
open EscapeFlags
open Pipeline (Between DriverProjection EscapeLink refines_refl)

/-- The total optimizer projection makes the same choice before and after a
flag-only edit, since both linking and representability are invariant. -/
theorem linkedOptimizerProgram_flags {p q : ssa.SsaProgram}
    {external : ssa.SsaProgram → Exports} (fallback : FullSsa.Program)
    (rows : ProgramRows SameOperands p q) (exports : external p = external q) :
    linkedOptimizerProgram external fallback p = linkedOptimizerProgram external fallback q := by
  unfold linkedOptimizerProgram
  rw [LiftSsaExt.program_flag_projection rows (external p), exports]

private theorem linkedOptimizer_flags_refine {World : Type} (runtime : Runtime World)
    {p q : ssa.SsaProgram} {external : ssa.SsaProgram → Exports} {fallback : FullSsa.Program}
    {entry : FullSsa.Program → State World} (rows : ProgramRows SameOperands p q)
    (exports : external p = external q) :
    Between runtime (linkedOptimizerProgram external fallback)
      (fun code => entry (linkedOptimizerProgram external fallback code)) p q := by
  have same := linkedOptimizerProgram_flags fallback rows exports
  simpa only [Between, same] using
    (refines_refl runtime (linkedOptimizerProgram external fallback q)
      (entry (linkedOptimizerProgram external fallback q)))

/-- Fill the extended driver's escape field from the real escape pass.
The driver projection already supplies stability of external resolution. -/
theorem linkedOptimizer_escape {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World) :
    EscapeLink runtime (linkedOptimizerProgram ctx.external ctx.fallback)
      (fun code => ctx.entry (linkedOptimizerProgram ctx.external ctx.fallback code)) := by
  intro p q facts hints noescape stats ran
  have rows := (apply_rows ran).1
  exact linkedOptimizer_flags_refine runtime rows (ctx.flagExports rows)

/-- The same flag invariance fills the finish-stage flags field after the
actual driver's sanitization or fallback. -/
theorem linkedOptimizer_finish_flags {World : Type} (ctx : DriverProjection World)
    (runtime : Runtime World)
    {before after : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_finish_flags before plan = ok after) :
    Between runtime (linkedOptimizerProgram ctx.external ctx.fallback)
      (fun code => ctx.entry (linkedOptimizerProgram ctx.external ctx.fallback code)) before.p after.p := by
  have rows := Pipeline.finish_flags_rows ran
  exact linkedOptimizer_flags_refine runtime rows (ctx.flagExports rows)

end BeamcProofs.Sim.EndToEnd
