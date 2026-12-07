import BeamcProofs.Sim.BeamToSsa.LiftFixtureFacts

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

theorem echo_opt (atoms : alloc.vec.Vec String) :
    opt.facts.Facts.all_any (echoCore atoms) = ok seedFacts ∧
      opt.fold.canon_cmps (echoCore atoms) 0#usize seedFacts = ok (0#u32, echoCore atoms, seedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    constructor <;> (conv_lhs => cbv) <;> with_unfolding_all rfl

def EchoCompilation : Prop :=
  ∃ (plan : LiftPlan) (mc : ssa.program.ModCtx),
    lift_prepare input = ok (.Ok plan) ∧
    lift_planned plan 0#usize = ok (.Ok (echoFn, vec [])) ∧
    lift_finish plan (vec [echoFn]) (vec [vec []]) = ok (.Ok (echoCore plan.ctx.atoms.names)) ∧
    plan.prog.modules.val = [fixture] ∧ plan.ctx.mods.val = [mc] ∧ mc.mod_atom.val = 31 ∧
    plan.ctx.atoms.names.val = echoAtoms ∧ plan.literals.val = []

structure PreparedEcho where
  plan : LiftPlan
  context : ssa.program.ModCtx
  prepared : lift_prepare input = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [fixture]
  contextAt : plan.ctx.mods.val = [context]
  named : context.mod_atom.val = 31
  atoms : plan.ctx.atoms.names.val = echoAtoms
  literals : plan.literals.val = []

noncomputable def prepareEcho32 (bits : System.Platform.numBits = 32) : PreparedEcho := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl⟩

noncomputable def prepareEcho64 (bits : System.Platform.numBits = 64) : PreparedEcho := by
  exact ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, rfl, rfl⟩

theorem echoCompiles32 (bits : System.Platform.numBits = 32) : EchoCompilation := by
  let prep := prepareEcho32 bits
  refine ⟨prep.plan, prep.context, prep.prepared, ?_, ?_, prep.moduleAt, prep.contextAt,
    prep.named, prep.atoms, prep.literals⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem echoCompiles64 (bits : System.Platform.numBits = 64) : EchoCompilation := by
  let prep := prepareEcho64 bits
  refine ⟨prep.plan, prep.context, prep.prepared, ?_, ?_, prep.moduleAt, prep.contextAt,
    prep.named, prep.atoms, prep.literals⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

/-- Evaluate on both platform widths supported by the extracted program.
Each reduction step carries an equality checked by Lean. -/
theorem echoCompiles : EchoCompilation :=
  System.Platform.numBits_eq.elim echoCompiles32 echoCompiles64

theorem echo_merge :
    opt.rewrite.merge_blocks echoFn = ok (1#u32, echoMergedFn) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
