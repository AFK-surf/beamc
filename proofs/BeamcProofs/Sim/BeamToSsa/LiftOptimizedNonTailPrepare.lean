import BeamcProofs.Sim.BeamToSsa.LiftOptimizedNonTailData
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomCollect
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64
import BeamcProofs.Sim.BeamToSsa.LiftTryCallAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftTryCallAtomTable64
import BeamcProofs.Sim.BeamToSsa.LiftTryCallPlusBif

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift beamc_core BeamcCore.Lift.ssa.program
open scoped BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Evaluation

set_option cbv.maxSteps 1200000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option pp.maxSteps 450

namespace NonTailSum

open LiftFixtureAtoms
open scoped TryCall.PlusBifEvaluation

def plannedContext : ssa.program.ModCtx :=
  ⟨31#u32, atomMap, vec [], labelFunctions, vec [.Bif 25#u32 35#u32]⟩

private def plannedFunctions : alloc.vec.Vec ssa.program.FuncInfo :=
  vec [⟨0#u32, 0#usize, 1#usize, 10#usize, 32#u32, 1#u32⟩,
    ⟨0#u32, 10#usize, 11#usize, 14#usize, 33#u32, 1#u32⟩]

def planned : LiftPlan :=
  { prog := beamProgram
    ctx := ⟨TryCall.plan.ctx.atoms, extraAtoms, plannedFunctions, vec [plannedContext]⟩
    literals := vec []
    exports_in_order := TryCall.plan.exports_in_order
    fun_keys := TryCall.plan.fun_keys
    records := vec [] }

private theorem collect_atoms (collector : ssa.atoms.AtomCollector) :
    collect_input_modules beamProgram collector = collect_input_modules TryCall.beamProgram collector :=
  collect_singleton_fields (left := beamModule) (right := TryCall.beamModule) rfl rfl collector

noncomputable def prepared32 (bits : System.Platform.numBits = 32) : Prepared :=
  ⟨planned, plannedContext, by
    unfold lift_prepare lift_prepare_with_on_load
    dsimp only
    obtain ⟨_, fresh, seeded⟩ := seed32 bits
    simp only [fresh, seeded, bind_ok]
    show (collect_input_modules beamProgram (seeded32 bits).1.2 >>= _) = _
    simp only [collect_atoms, (TryCallAtoms32.collected bits).2, bind_tc_ok]
    show (core.result.Result.Insts.CoreOpsTry.branch (TryCallAtoms32.collected bits).1.1 >>= _) = _
    simp only [TryCallAtoms32.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    show (ssa.atoms.AtomCollector.finish (TryCallAtoms32.collected bits).1.2 >>= _) = _
    simp only [TryCallAtoms32.finished bits, bind_tc_ok]
    conv_lhs => cbv
    with_unfolding_all rfl,
    rfl, rfl, rfl, by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, rfl⟩

noncomputable def prepared64 (bits : System.Platform.numBits = 64) : Prepared :=
  ⟨planned, plannedContext, by
    unfold lift_prepare lift_prepare_with_on_load
    dsimp only
    obtain ⟨_, fresh, seeded⟩ := seed64 bits
    simp only [fresh, seeded, bind_ok]
    show (collect_input_modules beamProgram (seeded64 bits).1.2 >>= _) = _
    simp only [collect_atoms, (TryCallAtoms.collected bits).2, bind_tc_ok]
    show (core.result.Result.Insts.CoreOpsTry.branch (TryCallAtoms.collected bits).1.1 >>= _) = _
    simp only [TryCallAtoms.collect_success bits, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    show (ssa.atoms.AtomCollector.finish (TryCallAtoms.collected bits).1.2 >>= _) = _
    simp only [TryCallAtoms.finished bits, bind_tc_ok]
    conv_lhs => cbv
    with_unfolding_all rfl,
    rfl, rfl, rfl, by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by with_unfolding_all rfl, rfl⟩

end NonTailSum

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
