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
  ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, by with_unfolding_all rfl, rfl, rfl⟩

noncomputable def prepared64 (bits : System.Platform.numBits = 64) : Prepared :=
  ⟨_, _, by conv_lhs => cbv, rfl, rfl, rfl, by with_unfolding_all rfl, rfl, rfl⟩

def Compiles : Prop :=
  ∃ prep : Prepared,
    lift_planned prep.plan 0#usize = ok (.Ok (fn, vec [])) ∧
    lift_finish prep.plan (vec [fn]) (vec [vec []]) = ok (.Ok (core prep.plan.ctx.atoms.names))

theorem compiles32 (bits : System.Platform.numBits = 32) : Compiles := by
  let prep := prepared32 bits
  refine ⟨prep, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem compiles64 (bits : System.Platform.numBits = 64) : Compiles := by
  let prep := prepared64 bits
  refine ⟨prep, ?_, ?_⟩
  · conv_lhs => cbv
    finish_lift_reduction
  · conv_lhs => cbv
    with_unfolding_all rfl

theorem compiles : Compiles :=
  System.Platform.numBits_eq.elim compiles32 compiles64

/-- The comparison pass examines the actual tail-recursive function.
There are no comparisons to rewrite. -/
theorem canon (atoms : alloc.vec.Vec String) :
    opt.fold.canon_cmps (core atoms) 0#usize seedFacts = ok (0#u32, core atoms, seedFacts) := by
  rcases System.Platform.numBits_eq with bits | bits
  all_goals
    conv_lhs => cbv
    with_unfolding_all rfl

end TailLoop

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
