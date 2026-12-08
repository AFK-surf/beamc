import BeamcProofs.Sim.BeamToSsa.LiftTailLoopPrepare
import BeamcProofs.Sim.BeamToSsa.LiftEchoFixtureRows

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program
open scoped Evaluation
open Evaluation (replicateValTypes)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)

set_option Elab.async false
set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace TailLoop

private def liftInput (plan : LiftPlan) (mc : ssa.program.ModCtx) : LiftInput :=
  ⟨plan.ctx.atoms.names.deref, plan.ctx.extra, beamModule, { mc with label_func := labels },
    (vec []).deref⟩

private def tailBlocks : alloc.vec.Vec ssa.SsaBlock :=
  vec [echoRawEntry, echoRawDead,
    { echoRawBefore with term := .TailCallDirect 0#u32 (vec [1#u32]) }]

private def emitted (input : LiftInput) : FnLift :=
  { echoReturnCursor input with blocks := tailBlocks, cur := none }

private theorem analyze32 (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (bits : System.Platform.numBits = 32) :
    LiftFunction.Prepared (liftInput plan mc) echoInfo (echoAnalyzed (liftInput plan mc)) := by
  let input := liftInput plan mc
  refine ⟨vec (List.replicate 3 ssa.program.NONE), echoSplit input, echoLayoutState input,
    echoEffects input, echoEffects input, echoHandlers input, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

private theorem analyze64 (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (bits : System.Platform.numBits = 64) :
    LiftFunction.Prepared (liftInput plan mc) echoInfo (echoAnalyzed (liftInput plan mc)) := by
  let input := liftInput plan mc
  refine ⟨vec (List.replicate 3 ssa.program.NONE), echoSplit input, echoLayoutState input,
    echoEffects input, echoEffects input, echoHandlers input, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    conv_lhs => cbv
    first | with_unfolding_all rfl | finish_lift_reduction

private theorem analyze (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    LiftFunction.Prepared (liftInput plan mc) echoInfo (echoAnalyzed (liftInput plan mc)) :=
  System.Platform.numBits_eq.elim (analyze32 plan mc) (analyze64 plan mc)

private theorem emit32 (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (bits : System.Platform.numBits = 32) :
    FnLift.lift_all (echoAnalyzed (liftInput plan mc)) (liftInput plan mc) =
      ok (.Ok (), emitted (liftInput plan mc)) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit64 (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (bits : System.Platform.numBits = 64) :
    FnLift.lift_all (echoAnalyzed (liftInput plan mc)) (liftInput plan mc) =
      ok (.Ok (), emitted (liftInput plan mc)) := by
  conv_lhs => cbv
  finish_lift_reduction

private theorem emit (plan : LiftPlan) (mc : ssa.program.ModCtx) :
    FnLift.lift_all (echoAnalyzed (liftInput plan mc)) (liftInput plan mc) =
      ok (.Ok (), emitted (liftInput plan mc)) :=
  System.Platform.numBits_eq.elim (emit32 plan mc) (emit64 plan mc)

private theorem compact :
    ssa.verify.compact_and_mark_loops_core tailBlocks = ok (.Ok fn.blocks) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

private theorem verified : ssa.verify.verify_function fn = ok (.Ok ()) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals conv_lhs => cbv

private theorem planned (prep : Prepared) (functions : prep.plan.ctx.funcs.val = [echoInfo]) :
    lift_planned prep.plan 0#usize = ok (.Ok (fn, vec [])) := by
  have modules : prep.plan.prog.modules = vec [beamModule] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.moduleAt
  have contexts : prep.plan.ctx.mods = vec [prep.context] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.contextAt
  have infos : prep.plan.ctx.funcs = vec [echoInfo] :=
    (alloc.vec.Vec.eq_iff _ _).mpr functions
  have literals : prep.plan.literals = vec [] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.noLiterals
  have offset : UScalar.cast .Usize (0#u32) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.funcs (UScalar.cast .Usize (0#u32)) = ok echoInfo := by
    rw [infos, offset]
    with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.prog.modules (UScalar.cast .Usize echoInfo.module) = ok beamModule := by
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
  have analysis := analyze prep.plan prep.context
  have emission := emit prep.plan prep.context
  have context : { prep.context with label_func := labels } = prep.context := by
    rw [← prep.labelMap]
  simp only [liftInput, context] at analysis emission
  have compiled := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    analysis emission compact params
  have named : prep.context.mod_atom = 31#u32 := UScalar.eq_of_val_eq prep.moduleName
  rw [named] at compiled
  apply planned_of_verified _ verified
  rw [show UScalar.cast .U32 (0#usize) = 0#u32 from UScalar.eq_of_val_eq (by simp), literals]
  exact compiled

theorem planned32 (bits : System.Platform.numBits = 32) :
    lift_planned (prepared32 bits).plan 0#usize = ok (.Ok (fn, vec [])) :=
  planned (prepared32 bits) (by with_unfolding_all rfl)

theorem planned64 (bits : System.Platform.numBits = 64) :
    lift_planned (prepared64 bits).plan 0#usize = ok (.Ok (fn, vec [])) :=
  planned (prepared64 bits) (by with_unfolding_all rfl)

end TailLoop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
