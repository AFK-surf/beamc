import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopAnalysis
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopAll
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopSchedule
import BeamcProofs.Sim.BeamToSsa.LiftOptimizedLoopVerify

/-! The loop example's `lift_planned`, from the evaluated emission phases
rather than from evaluating `lift_planned`. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.program
open scoped Evaluation
open Evaluation (replicateValTypes)

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem planned (plan : LiftPlan) (mc : ssa.program.ModCtx)
    (modules : plan.prog.modules.val = [beamModule]) (contexts : plan.ctx.mods.val = [mc])
    (functions : plan.ctx.funcs.val = [info]) (named : mc.mod_atom.val = 31)
    (literals : plan.literals.val = []) :
    lift_planned plan 0#usize = ok (.Ok (function, vec [])) := by
  have modules : plan.prog.modules = vec [beamModule] := (alloc.vec.Vec.eq_iff _ _).mpr modules
  have contexts : plan.ctx.mods = vec [mc] := (alloc.vec.Vec.eq_iff _ _).mpr contexts
  have infos : plan.ctx.funcs = vec [info] := (alloc.vec.Vec.eq_iff _ _).mpr functions
  have literals : plan.literals = vec [] := (alloc.vec.Vec.eq_iff _ _).mpr literals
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
      plan.ctx.funcs (UScalar.cast .Usize (0#u32)) = ok info := by
    rw [infos, offset]
    with_unfolding_all rfl
  have moduleRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.prog.modules (UScalar.cast .Usize info.module) = ok beamModule := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [modules, offset]
    with_unfolding_all rfl
  have contextRun : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _)
      plan.ctx.mods (UScalar.cast .Usize info.module) = ok mc := by
    change alloc.vec.Vec.index _ _ (UScalar.cast .Usize (0#u32)) = _
    rw [contexts, offset]
    with_unfolding_all rfl
  have compiled := LiftFunction.lift_function_of_emission infoRun moduleRun contextRun
    (analysis plan mc) (emitAll plan mc) compact params
  have named : mc.mod_atom = 31#u32 := UScalar.eq_of_val_eq named
  rw [named] at compiled
  have lifted : BeamcCore.Lift.ssa.lift.lift_function plan.prog plan.ctx
      (alloc.vec.Vec.deref plan.literals) 0#u32 = ok (.Ok (function, vec [])) := by
    rw [literals]
    exact compiled
  simp only [lift_planned, lift, bind_ok, fnId, lifted, core.result.Result.Insts.CoreOpsTry.branch]
  change Aeneas.Std.bind (ssa.verify.verify_function function) _ = _
  simp only [verify, bind_ok]

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Loop
