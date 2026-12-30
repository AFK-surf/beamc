import BeamcProofs.Sim.BeamToSsa.LiftMarkerReceiveFixture
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomCollect
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive

open Aeneas Aeneas.Std Result BeamcCore.Lift BeamcCore.Opt
open BeamcCore.Lift.ssa.program LiftFixtureAtoms
open scoped Evaluation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.maxSteps 1200000

def planFromAtoms (table : ssa.atoms.AtomTable) : LiftPlan :=
  { prog := beamProgram
    ctx := ⟨table, TryCall.extraAtoms, vec [info], vec [moduleContext]⟩
    literals := vec []
    exports_in_order := vec [(2130303787009#u64, 0#u32)]
    fun_keys := vec [(2130303787009#u64, 0#u32)]
    records := vec [] }

private theorem collect (collector : ssa.atoms.AtomCollector) :
    collect_input_modules beamProgram collector = collect_input_modules LiftFixtureAtoms.program collector :=
  collect_singleton_fields (left := beamModule) (right := fixture) rfl rfl collector

private theorem prepare32 (bits : System.Platform.numBits = 32) :
    ∃ table, lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧ table.names = atoms := by
  let table : ssa.atoms.AtomTable :=
    { names := (named32 bits).1.2, sorted := (ranked32 bits).1, appearance_ids := (named32 bits).1.1 }
  refine ⟨table, ?_, ?_⟩
  · unfold lift_prepare lift_prepare_with_on_load
    dsimp only
    obtain ⟨_, fresh, seeded⟩ := seed32 bits
    simp only [fresh, seeded, bind_ok]
    show (collect_input_modules beamProgram (seeded32 bits).1.2 >>= _) = _
    simp only [collect, (collected32 bits).2, bind_tc_ok]
    show (core.result.Result.Insts.CoreOpsTry.branch (collected32 bits).1.1 >>= _) = _
    simp only [(collectedOk32 bits).2, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    show (ssa.atoms.AtomCollector.finish (collected32 bits).1.2 >>= _) = _
    simp only [table32 bits, bind_tc_ok]
    conv_lhs => cbv
    with_unfolding_all rfl
  · with_unfolding_all rfl

private theorem prepare64 (bits : System.Platform.numBits = 64) :
    ∃ table, lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧ table.names = atoms := by
  let table : ssa.atoms.AtomTable :=
    { names := (named64 bits).1.2, sorted := (ranked64 bits).1, appearance_ids := (named64 bits).1.1 }
  refine ⟨table, ?_, ?_⟩
  · unfold lift_prepare lift_prepare_with_on_load
    dsimp only
    obtain ⟨_, fresh, seeded⟩ := seed64 bits
    simp only [fresh, seeded, bind_ok]
    show (collect_input_modules beamProgram (seeded64 bits).1.2 >>= _) = _
    simp only [collect, (collected64 bits).2, bind_tc_ok]
    show (core.result.Result.Insts.CoreOpsTry.branch (collected64 bits).1.1 >>= _) = _
    simp only [(collectedOk64 bits).2, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    show (ssa.atoms.AtomCollector.finish (collected64 bits).1.2 >>= _) = _
    simp only [table64 bits, bind_tc_ok]
    conv_lhs => cbv
    with_unfolding_all rfl
  · with_unfolding_all rfl

theorem prepare : ∃ table, lift_prepare beamProgram = ok (.Ok (planFromAtoms table)) ∧ table.names = atoms :=
  System.Platform.numBits_eq.elim prepare32 prepare64

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.MarkerReceive
