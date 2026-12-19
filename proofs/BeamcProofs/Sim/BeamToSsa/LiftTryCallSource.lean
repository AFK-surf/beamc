import BeamcProofs.Sim.BeamToSsa.LiftSourceNames
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow
import BeamcProofs.Sim.BeamToSsa.LiftTryCallFixture
import BeamcProofs.Sim.BeamToSsa.LiftParallel

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open Aeneas.Std BeamcCore.Opt Spec FullMachine LiftGuard
open BeamcProofs.Opt.Extracted
set_option maxHeartbeats 300000
set_option pp.maxSteps 500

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

def process (reds : Nat) : Process Unit := ⟨⟨0, 0, 1, 0⟩, reds, #[], {}, ()⟩

private theorem charge_one (reds : Nat) : Spec.charge runtime.sliceReds (reds + 1) 1 = ([], reds) := by
  have enough : ¬ reds + 1 < 1 := by omega
  simp [Spec.charge, enough]

theorem charge_state (s : State Unit) (reds : Nat) (available : s.process.reds = reds + 1) :
    s.charge runtime 1 = ([], { s with process := { s.process with reds } }) := by
  simp only [State.charge, available, charge_one]

def badarith : Exception := ⟨.error, .atom atomBadarith, .nil⟩

def linkage : Frontend.Linkage := ⟨atoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩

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

theorem raw_export : raw.tables.exports 31 32 1 = .function 2 := by
  have sp : (LiftGuard.projectSource linkage beamModule []).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 1) (m := beamModule) (mc := moduleContext)
    raw_projected (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := linkage) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def initialRegs (arg : FullVal) : RegFile := fun i => [arg][i]?

def beamSavedRegs (value : FullVal) : RegFile := (initialRegs value).write 1024 value

def beamCallRegs (value : FullVal) : RegFile := (beamSavedRegs value).write 0 .nil

def sourceHandler : Handler := ⟨1025, 11, .tryHandler⟩

def sourceCaller (value : FullVal) : Continuation := ⟨⟨⟨31, 8⟩, beamCallRegs value, [sourceHandler], none⟩, 0, none, none⟩

def beamCaught (value : FullVal) (extra : Nat) : State Unit :=
  ⟨LiftSsaExt.handlerLanding (sourceCaller value).frame sourceHandler [] badarith, [], process (extra + 3)⟩

private def afterCase (value : FullVal) : RegFile :=
  (((beamCallRegs value).write 0 (.atom (Beam.classAtom badarith.cls))).write 1 badarith.reason).write 2
    (.rawStacktrace badarith.cls badarith.stacktrace)

/-- The entry has four reductions available in addition to the caller's spare budget. -/
def sourceState (value : FullVal) (extra : Nat) : Nat → State Unit
  | 0 => State.initial ⟨31, 2⟩ (process (extra + 4)) [value]
  | 1 => State.initial ⟨31, 3⟩ (process (extra + 4)) [value]
  | 2 => State.initial ⟨31, 4⟩ (process (extra + 4)) [value]
  | 3 => ⟨⟨⟨31, 5⟩, beamSavedRegs value, [], none⟩, [], process (extra + 4)⟩
  | 4 => ⟨⟨⟨31, 6⟩, beamSavedRegs value, [sourceHandler], none⟩, [], process (extra + 4)⟩
  | 5 => ⟨⟨⟨31, 7⟩, beamCallRegs value, [sourceHandler], none⟩, [], process (extra + 4)⟩
  | 6 => ⟨⟨⟨31, 18⟩, initialRegs .nil, [], none⟩, [sourceCaller value], process (extra + 3)⟩
  | 7 => ⟨⟨⟨31, 19⟩, initialRegs .nil, [], none⟩, [sourceCaller value], process (extra + 3)⟩
  | 8 => beamCaught value extra
  | 9 => (beamCaught value extra).advance
  | 10 => ⟨⟨⟨31, 13⟩, afterCase value, [], none⟩, [], process (extra + 3)⟩
  | 11 => ⟨⟨⟨31, 14⟩, (afterCase value).write 0 value, [], none⟩, [], process (extra + 3)⟩
  | _ => ⟨⟨⟨31, 15⟩, (afterCase value).write 0 value, [], none⟩, [], process (extra + 3)⟩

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

private def sourcePc : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 6
  | 5 => 7
  | 6 => 18
  | 7 => 19
  | 8 => 11
  | 9 => 12
  | 10 => 13
  | 11 => 14
  | _ => 15

private theorem source_point (value : FullVal) (extra i : Nat) :
    (sourceState value extra i).frame.point = ⟨31, sourcePc i⟩ := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

private theorem fetched_at_pc (i : Nat) (inside : i ≤ 12) :
    raw.fetch ⟨31, sourcePc i⟩ = some (.reference (sourceRow i)) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | with_unfolding_all rfl

private theorem fetched (value : FullVal) (extra i : Nat) (inside : i ≤ 12) :
    raw.fetch (sourceState value extra i).frame.point = some (.reference (sourceRow i)) := by
  rw [source_point]
  exact fetched_at_pc i inside

theorem source_call (value : FullVal) (extra : Nat) : raw.fetch (sourceState value extra 5).frame.point =
    some (.reference (.callLocal 18 [.reg 0] (.keep 0))) :=
  fetched value extra 5 (by decide)

theorem source_arithmetic (value : FullVal) (extra : Nat) : raw.fetch (sourceState value extra 7).frame.point =
    some (.reference (.exec .add [.reg 0, .lit (.int 1)] [0])) :=
  fetched value extra 7 (by decide)

theorem source_case (value : FullVal) (extra : Nat) : raw.fetch (sourceState value extra 9).frame.point =
    some (.reference (.tryCase 1025)) :=
  fetched value extra 9 (by decide)

theorem source_steps (value : FullVal) (extra : Nat) : ∀ i < 12, sourceStep runtime raw (sourceState value extra i) =
    .next [] (sourceState value extra (i + 1)) := by
  intro i inside
  by_cases callSite : i = 5
  · subst i
    rw [source_fetch_reference runtime raw _ (source_call value extra)]
    change FullMachine.callLocal runtime (sourceState value extra 5) 18 [.nil] (.keep 0) = _
    rw [FullMachine.callLocal, charge_state _ (extra + 3) rfl]
    with_unfolding_all rfl
  · rw [source_fetch_reference runtime raw _ (fetched value extra i (by omega))]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | omega | with_unfolding_all rfl

theorem source_done (value : FullVal) (extra : Nat) : sourceStep runtime raw (sourceState value extra 12) =
    .done [.evReturn value] (.returned value) := by
  rw [source_fetch_reference runtime raw _ (fetched value extra 12 (by decide))]
  with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
