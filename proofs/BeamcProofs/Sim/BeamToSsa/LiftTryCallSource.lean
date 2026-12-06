import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas.Std BeamcCore.Opt Spec FullMachine LiftGuard
open BeamcProofs.Opt.Extracted
set_option maxHeartbeats 3000000

def value : FullVal := .int 42

def runtime : Runtime Unit where
  atoms := ⟨25, 34⟩
  tryClauseAtom := 27
  exceptionExitAtom := 21
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 28
  invokeBif := fun w _ => (.returned .nil, w)
  send := fun w _ _ m => (.returned m, w)
  wait := fun w _ _ => (.blocked, w)

def process : Process Unit := ⟨⟨0, 0, 1, 0⟩, 10, #[], {}, ()⟩

def badarith : Exception := ⟨.error, .atom atomBadarith, .nil⟩

def linkage : Frontend.Linkage := ⟨atoms, fun _ _ _ => false⟩

private theorem raw_exists :
    (LiftSourceNames.projectModules linkage plan (fun _ => [])).isSome = true := by
  with_unfolding_all rfl

private def rawProjection : SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules linkage plan (fun _ => [])).get raw_exists

def raw : SourceProgram := rawProjection.1

def names : LiftSourceNames.ModuleNames := rawProjection.2

theorem raw_projected :
    LiftSourceNames.projectModules linkage plan (fun _ => []) = some (raw, names) :=
  (Option.some_get raw_exists).symm

theorem raw_export : raw.tables.exports 31 32 1 = .function 2 := by with_unfolding_all rfl

def initialRegs (arg : FullVal) : RegFile := fun i => [arg][i]?

def beamSavedRegs : RegFile := (initialRegs value).write 1024 value

def beamCallRegs : RegFile := beamSavedRegs.write 0 .nil

def sourceHandler : Handler := ⟨1025, 11, .tryHandler⟩

def sourceCaller : Continuation := ⟨⟨⟨31, 8⟩, beamCallRegs, [sourceHandler], none⟩, 0, none⟩

def charged : Process Unit := { process with reds := 9 }

def beamCaught : State Unit :=
  ⟨LiftSsaExt.handlerLanding sourceCaller.frame sourceHandler [] badarith, [], charged⟩

private def afterCase : RegFile :=
  ((beamCallRegs.write 0 (.atom (Beam.classAtom badarith.cls))).write 1 badarith.reason).write 2
    (.rawStacktrace badarith.cls badarith.stacktrace)

def sourceState : Nat → State Unit
  | 0 => State.initial ⟨31, 2⟩ process [value]
  | 1 => State.initial ⟨31, 3⟩ process [value]
  | 2 => State.initial ⟨31, 4⟩ process [value]
  | 3 => ⟨⟨⟨31, 5⟩, beamSavedRegs, [], none⟩, [], process⟩
  | 4 => ⟨⟨⟨31, 6⟩, beamSavedRegs, [sourceHandler], none⟩, [], process⟩
  | 5 => ⟨⟨⟨31, 7⟩, beamCallRegs, [sourceHandler], none⟩, [], process⟩
  | 6 => ⟨⟨⟨31, 18⟩, initialRegs .nil, [], none⟩, [sourceCaller], charged⟩
  | 7 => ⟨⟨⟨31, 19⟩, initialRegs .nil, [], none⟩, [sourceCaller], charged⟩
  | 8 => beamCaught
  | 9 => beamCaught.advance
  | 10 => ⟨⟨⟨31, 13⟩, afterCase, [], none⟩, [], charged⟩
  | 11 => ⟨⟨⟨31, 14⟩, afterCase.write 0 value, [], none⟩, [], charged⟩
  | _ => ⟨⟨⟨31, 15⟩, afterCase.write 0 value, [], none⟩, [], charged⟩

theorem source_call : raw.fetch (sourceState 5).frame.point =
    some (.reference (.callLocal 18 [.reg 0] (.keep 0))) := by with_unfolding_all rfl

theorem source_arithmetic : raw.fetch (sourceState 7).frame.point =
    some (.reference (.exec .add [.reg 0, .lit (.int 1)] [0])) := by with_unfolding_all rfl

theorem source_case : raw.fetch (sourceState 9).frame.point =
    some (.reference (.tryCase 1025)) := by with_unfolding_all rfl

private def sourceRow : Nat → FullBeam.Instr
  | 0 => .jump 3
  | 1 => .jump 4
  | 2 => .exec .move [.reg 0] [1024]
  | 3 => .tryEnter 1025 11
  | 4 => .exec .move [.lit .nil] [0]
  | 5 => .callLocal 18 [.reg 0] (.keep 0)
  | 6 => .jump 19
  | 7 => .exec .add [.reg 0, .lit (.int 1)] [0]
  | 8 => .jump 12
  | 9 => .tryCase 1025
  | 10 => .exec .move [.reg 1024] [0]
  | 11 => .jump 15
  | _ => .ret (.reg 0)

private theorem fetched (i : Nat) (inside : i ≤ 12) :
    raw.fetch (sourceState i).frame.point = some (.reference (sourceRow i)) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | with_unfolding_all rfl

theorem source_steps : ∀ i < 12, sourceStep runtime raw (sourceState i) =
    .next [] (sourceState (i + 1)) := by
  intro i inside
  rw [source_fetch_reference runtime raw _ (fetched i (by omega))]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | with_unfolding_all rfl

theorem source_done : sourceStep runtime raw (sourceState 12) =
    .done [.evReturn value] (.returned value) := by
  rw [source_fetch_reference runtime raw _ (fetched 12 (by decide))]
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
