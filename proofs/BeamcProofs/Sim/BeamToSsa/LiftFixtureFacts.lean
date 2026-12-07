import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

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

def seedFacts : opt.facts.Facts :=
  ⟨vec [vec [.Any, .Any, .Any]], vec [vec [.Any]], vec [⟨vec [3#u64]⟩], ⟨vec [0#u64]⟩⟩

def echoMergedFn : ssa.SsaFunction :=
  { echoFn with blocks := vec [
      ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Return (vec [0#u32])⟩,
      ⟨1#u32, vec [], vec [], .Unreachable⟩] }

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
