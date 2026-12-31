import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-! Rows and effects of the echo example that other fixtures reuse. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture

open Aeneas Aeneas.Std BeamcCore.Opt Result
open BeamcCore.Lift

def echoEffect : BeamcCore.Lift.ssa.lift.Eff :=
  ⟨vec [], vec [], vec [], false, false, 0#u32, vec [], false, none, false, false, none, none⟩

def echoRawEntry : ssa.SsaBlock :=
  ⟨0#u32, vec [0#u32], vec [.RedsCheck 1#u32], .Jump 2#u32 (vec [0#u32])⟩

def echoRawBefore : ssa.SsaBlock :=
  ⟨2#u32, vec [1#u32], vec [], .Unreachable⟩

def echoRawReturn : ssa.SsaBlock :=
  { echoRawBefore with term := .Return (vec [1#u32]) }

def echoRawDead : ssa.SsaBlock :=
  ⟨1#u32, vec [], vec [.ConstAtom 2#u32 8#u32], .Raise 2#u64 2#u32⟩

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture
