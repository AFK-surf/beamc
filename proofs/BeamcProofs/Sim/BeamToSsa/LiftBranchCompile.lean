import BeamcProofs.Sim.BeamToSsa.LiftBranchVerify
import BeamcProofs.Sim.BeamToSsa.LiftBranchAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftBranchFunctionEmission
import BeamcProofs.Sim.BeamToSsa.LiftBranchCompaction

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Lean Meta
open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift
open beamc_core
open BeamcCore.Lift.ssa.program

open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Opt.Extracted

namespace Branch

private theorem plannedBranch (prep : PreparedBranch) :
    lift_planned prep.plan 0#usize = ok (.Ok (function, vec [])) := by
  have modules : prep.plan.prog.modules = vec [beamModule] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.modules
  have contexts : prep.plan.ctx.mods = vec [prep.context] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.contexts
  have infos : prep.plan.ctx.funcs = vec [info] :=
    (alloc.vec.Vec.eq_iff _ _).mpr prep.functions
  have literals : prep.plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr prep.literals
  have fnId : UScalar.cast .U32 (0#usize) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    simp
  have offset : UScalar.cast .Usize (0#u32) = 0#usize := by
    apply UScalar.eq_of_val_eq
    simp
  have params : alloc.vec.from_elem_global ssa.ValType.Insts.CoreCloneClone .Term
      (UScalar.cast .Usize info.arity) = ok (vec [.Term]) := by
    rw [replicateValTypes]
    apply congrArg ok
    apply (alloc.vec.Vec.eq_iff _ _).mpr
    simp only [vec, alloc.vec.Vec.from_val, BeamcProofs.Ssa.cast_usize]
    rfl
  have infoRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.funcs (UScalar.cast .Usize (0#u32)) = ok info := by
    rw [infos, offset]
    with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.prog.modules (UScalar.cast .Usize info.module) = ok beamModule := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [modules, offset]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      prep.plan.ctx.mods (UScalar.cast .Usize info.module) = ok prep.context := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [contexts, offset]
    with_unfolding_all rfl
  have compiled := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (analysis prep.plan prep.context) (emitAll prep.plan prep.context) compact params
  have named : prep.context.mod_atom = 31#u32 := UScalar.eq_of_val_eq prep.named
  rw [named] at compiled
  have lifted : BeamcCore.Lift.ssa.lift.lift_function prep.plan.prog prep.plan.ctx
      (alloc.vec.Vec.deref prep.plan.literals) 0#u32 = ok (.Ok (function, vec [])) := by
    rw [literals]
    exact compiled
  simp only [lift_planned, lift, bind_ok, fnId, lifted, core.result.Result.Insts.CoreOpsTry.branch]
  change Aeneas.Std.bind (ssa.verify.verify_function function) _ = _
  simp only [verify, bind_ok]

def Compilation : Prop :=
  ∃ (plan : LiftPlan) (mc : ssa.program.ModCtx),
    lift_prepare beamProgram = ok (.Ok plan) ∧
    lift_planned plan 0#usize = ok (.Ok (function, vec [])) ∧
    lift_finish plan (vec [function]) (vec [vec []]) = ok (.Ok (core plan.ctx.atoms.names)) ∧
    plan.prog.modules.val = [beamModule] ∧ plan.ctx.mods.val = [mc] ∧ mc.mod_atom.val = 31 ∧
    plan.ctx.atoms.names.val = echoAtoms ∧ plan.literals.val = []

theorem compiles : Compilation := by
  rcases System.Platform.numBits_eq with bits | bits
  · let prep := prepareBranch32 bits
    refine ⟨prep.plan, prep.context, prep.prepared, plannedBranch prep, ?_, prep.modules, prep.contexts,
      prep.named, prep.atoms, prep.literals⟩
    conv_lhs => cbv
    with_unfolding_all rfl
  · let prep := prepareBranch64 bits
    refine ⟨prep.plan, prep.context, prep.prepared, plannedBranch prep, ?_, prep.modules, prep.contexts,
      prep.named, prep.atoms, prep.literals⟩
    conv_lhs => cbv
    with_unfolding_all rfl

end Branch

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
