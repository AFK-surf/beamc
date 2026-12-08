import BeamcProofs.Sim.BeamToSsa.LiftFixtureCompilation
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomCollect
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable32
import BeamcProofs.Sim.BeamToSsa.LiftFixtureAtomTable64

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

namespace TailLoop

def bytecode : beam.BeamInstr := ⟨6#u16, vec [.Unsigned 1#u64, .Label 2#u32]⟩

def beamModule : beam.BeamModule :=
  { fixture with code := vec [fixture.code.val[0], fixture.code.val[1], fixture.code.val[2],
      bytecode, fixture.code.val[4]] }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def fn : ssa.SsaFunction :=
  { echoFn with blocks := vec [echoFn.blocks.val[0],
      { echoFn.blocks.val[1] with term := .TailCallDirect 0#u32 (vec [1#u32]) }] }

def core (atoms : alloc.vec.Vec String) : ssa.SsaProgram :=
  { echoCore atoms with functions := vec [fn] }

def labels : alloc.vec.Vec U32 :=
  vec [ssa.program.NONE, ssa.program.NONE, 0#u32]

structure Prepared where
  plan : LiftPlan
  context : ssa.program.ModCtx
  ready : lift_prepare beamProgram = ok (.Ok plan)
  moduleAt : plan.prog.modules.val = [beamModule]
  contextAt : plan.ctx.mods.val = [context]
  moduleName : context.mod_atom.val = 31
  labelMap : context.label_func = labels
  atomNames : plan.ctx.atoms.names.val = echoAtoms
  noLiterals : plan.literals.val = []

noncomputable def prepared32 (bits : System.Platform.numBits = 32) : Prepared :=
  ⟨_, _, by
    have collected : collect_input_modules beamProgram (seeded32 bits).1.2 =
        ok (collected32 bits).1 :=
      (collect_singleton_fields (left := beamModule) (right := fixture)
        rfl rfl (seeded32 bits).1.2).trans (collected32 bits).2
    check_fixture_prepare beamProgram (seed32 bits) (seeded32 bits).1.2 (collected32 bits).1
      collected (collectedOk32 bits).2 (table32 bits),
    rfl, rfl, rfl, by with_unfolding_all rfl, rfl, rfl⟩

noncomputable def prepared64 (bits : System.Platform.numBits = 64) : Prepared :=
  ⟨_, _, by
    have collected : collect_input_modules beamProgram (seeded64 bits).1.2 =
        ok (collected64 bits).1 :=
      (collect_singleton_fields (left := beamModule) (right := fixture)
        rfl rfl (seeded64 bits).1.2).trans (collected64 bits).2
    check_fixture_prepare beamProgram (seed64 bits) (seeded64 bits).1.2 (collected64 bits).1
      collected (collectedOk64 bits).2 (table64 bits),
    rfl, rfl, rfl, by with_unfolding_all rfl, rfl, rfl⟩

end TailLoop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
