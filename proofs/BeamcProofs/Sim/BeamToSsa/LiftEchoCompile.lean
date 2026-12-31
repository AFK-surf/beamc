import BeamcProofs.Sim.BeamToSsa.LiftFixtureFacts
import BeamcProofs.Sim.BeamToSsa.LiftFixtureCompilation
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64
import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureRun

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open scoped Evaluation
open Evaluation (replicateValTypes)
open LiftFixtureAtoms

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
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
  exact ⟨_, _, by
    have collected : collect_input_modules input (seeded32 bits).1.2 =
        ok (collected32 bits).1 := (collected32 bits).2
    check_fixture_prepare input (seed32 bits) (seeded32 bits).1.2 (collected32 bits).1
      collected (collectedOk32 bits).2 (table32 bits), rfl, rfl, rfl, rfl, rfl⟩

noncomputable def prepareEcho64 (bits : System.Platform.numBits = 64) : PreparedEcho := by
  exact ⟨_, _, by
    have collected : collect_input_modules input (seeded64 bits).1.2 =
        ok (collected64 bits).1 := (collected64 bits).2
    check_fixture_prepare input (seed64 bits) (seeded64 bits).1.2 (collected64 bits).1
      collected (collectedOk64 bits).2 (table64 bits), rfl, rfl, rfl, rfl, rfl⟩


private theorem verified : ssa.verify.verify_function echoFn = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

private theorem planned (prep : PreparedEcho) (functions : prep.plan.ctx.funcs.val = [echoInfo]) :
    lift_planned prep.plan 0#usize = ok (.Ok (echoFn, vec [])) := by
  have modules : prep.plan.prog.modules = vec [fixture] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.moduleAt
  have contexts : prep.plan.ctx.mods = vec [prep.context] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.contextAt
  have infos : prep.plan.ctx.funcs = vec [echoInfo] :=
    (alloc.vec.Vec.eq_iff _ _).mpr functions
  have literals : prep.plan.literals = vec [] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.literals
  have offset : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.funcs (UScalar.cast .Usize (0#u32)) = ok echoInfo := by
    rw [infos, offset]
    with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.prog.modules (UScalar.cast .Usize echoInfo.module) = ok fixture := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [modules, offset]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.mods (UScalar.cast .Usize echoInfo.module) = ok prep.context := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [contexts, offset]
    with_unfolding_all rfl
  have params : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize echoInfo.arity) = ok (vec [.Term]) := by
    rw [replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [vec, alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl
  have compiled := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (echoAnalysis prep.plan prep.context) (echoEmitAll prep.plan prep.context) echoCompact params
  have named : prep.context.mod_atom = 31#u32 := UScalar.eq_of_val_eq prep.named
  rw [named] at compiled
  apply planned_of_verified _ verified
  rw [show UScalar.cast .U32 (0#usize) = 0#u32 from UScalar.eq_of_val_eq (by simp), literals]
  exact compiled

theorem echoCompiles32 (bits : System.Platform.numBits = 32) : EchoCompilation := by
  let prep := prepareEcho32 bits
  refine ⟨prep.plan, prep.context, prep.prepared, ?_, ?_, prep.moduleAt, prep.contextAt,
    prep.named, prep.atoms, prep.literals⟩
  · exact planned prep (by with_unfolding_all rfl)
  · dsimp only [prep, prepareEcho32]
    conv_lhs => cbv
    with_unfolding_all rfl

theorem echoCompiles64 (bits : System.Platform.numBits = 64) : EchoCompilation := by
  let prep := prepareEcho64 bits
  refine ⟨prep.plan, prep.context, prep.prepared, ?_, ?_, prep.moduleAt, prep.contextAt,
    prep.named, prep.atoms, prep.literals⟩
  · exact planned prep (by with_unfolding_all rfl)
  · dsimp only [prep, prepareEcho64]
    conv_lhs => cbv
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
