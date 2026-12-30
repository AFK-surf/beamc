import BeamcProofs.Sim.BeamToSsa.LiftTryCallNestedFixture
import BeamcProofs.Sim.BeamToSsa.LiftTryCallSource
import BeamcProofs.Sim.BeamToSsa.LiftSourceShadow

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested

open Spec FullMachine LiftGuard
open BeamcProofs.Opt.Extracted

def linkage : Frontend.Linkage := ⟨atoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩

private theorem raw_exists : (LiftSourceNames.projectModules linkage plan (fun _ => [])).isSome = true := by
  with_unfolding_all rfl

private def projection : SourceProgram × LiftSourceNames.ModuleNames :=
  (LiftSourceNames.projectModules linkage plan (fun _ => [])).get raw_exists

def raw : SourceProgram := projection.1
def names : LiftSourceNames.ModuleNames := projection.2

theorem raw_projected : LiftSourceNames.projectModules linkage plan (fun _ => []) = some (raw, names) :=
  (Option.some_get raw_exists).symm

theorem raw_export : raw.tables.exports 31 32 1 = .function 2 := by
  have sp : (LiftGuard.projectSource linkage beamModule []).isSome = true := by with_unfolding_all rfl
  refine (LiftSourceShadow.exports_single (mod := 31) (f := 32) (a := 1) (m := beamModule) (mc := moduleContext)
    (raw_projected) (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by with_unfolding_all rfl) (Option.some_get sp).symm (by with_unfolding_all decide)
    (by with_unfolding_all decide) (LiftSourceShadow.bifShadowed_false (link := linkage) (m := 31) (f := 32) (a := 1) (sm := "m") (sf := "f")
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel))).trans ?_
  with_unfolding_all rfl

def sourceMiddle : Continuation := ⟨⟨⟨31, 21⟩, initialRegs .nil, [], none⟩, 0, none, none⟩

private def inMiddle (value : FullVal) (extra pc : Nat) : State Unit :=
  ⟨⟨⟨31, pc⟩, initialRegs .nil, [], none⟩, [sourceCaller value], process (extra + 5)⟩

private def inFault (value : FullVal) (extra pc : Nat) : State Unit :=
  ⟨⟨⟨31, pc⟩, initialRegs .nil, [], none⟩, [sourceMiddle, sourceCaller value], process (extra + 4)⟩

def source (value : FullVal) (extra : Nat) : Nat → State Unit
  | 0 => sourceState value (extra + 2) 0
  | 1 => sourceState value (extra + 2) 1
  | 2 => sourceState value (extra + 2) 2
  | 3 => sourceState value (extra + 2) 3
  | 4 => sourceState value (extra + 2) 4
  | 5 => sourceState value (extra + 2) 5
  | 6 => inMiddle value extra 18
  | 7 => inMiddle value extra 19
  | 8 => inMiddle value extra 20
  | 9 => inFault value extra 25
  | 10 => inFault value extra 26
  | 11 => beamCaught value (extra + 1)
  | 12 => sourceState value (extra + 1) 9
  | 13 => sourceState value (extra + 1) 10
  | 14 => sourceState value (extra + 1) 11
  | _ => sourceState value (extra + 1) 12

private def row : Nat → Nat × FullBeam.Instr
  | 0 => (2, .jump 3)
  | 1 => (3, .jump 4)
  | 2 => (4, .exec .move [.reg 0] [1024])
  | 3 => (5, .tryEnter 1025 11)
  | 4 => (6, .exec .move [.lit .nil] [0])
  | 5 => (7, .callLocal 18 [.reg 0] (.keep 0))
  | 6 => (18, .jump 19)
  | 7 => (19, .jump 20)
  | 8 => (20, .callLocal 25 [.reg 0] (.keep 0))
  | 9 => (25, .jump 26)
  | 10 => (26, .exec .add [.reg 0, .lit (.int 1)] [0])
  | 11 => (11, .jump 12)
  | 12 => (12, .tryCase 1025)
  | 13 => (13, .exec .move [.reg 1024] [0])
  | 14 => (14, .jump 15)
  | _ => (15, .ret (.reg 0))

private theorem fetch_row (value : FullVal) (extra i : Nat) (within : i ≤ 15) :
    raw.fetch (source value extra i).frame.point = some (.reference (row i).2) := by
  have point : (source value extra i).frame.point = ⟨31, (row i).1⟩ := by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl
  rw [point]
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | with_unfolding_all rfl

theorem source_call_row (value : FullVal) (extra : Nat) (outer : Bool) :
    raw.fetch (source value extra (if outer then 5 else 8)).frame.point =
      some (.reference (.callLocal (if outer then 18 else 25) [.reg 0] (.keep 0))) := by
  cases outer
  · exact fetch_row value extra 8 (by decide)
  · exact fetch_row value extra 5 (by decide)

theorem source_arithmetic (value : FullVal) (extra : Nat) :
    raw.fetch (source value extra 10).frame.point = some (.reference (.exec .add [.reg 0, .lit (.int 1)] [0])) :=
  fetch_row value extra 10 (by decide)

theorem source_steps (value : FullVal) (extra : Nat) : ∀ i < 15,
    sourceStep runtime raw (source value extra i) = .next [] (source value extra (i + 1)) := by
  intro i within
  rw [source_fetch_reference runtime raw _ (fetch_row value extra i (by omega))]
  by_cases firstCall : i = 5
  · subst i
    change FullMachine.callLocal runtime (source value extra 5) 18 [.nil] (.keep 0) = _
    rw [FullMachine.callLocal, charge_state _ (extra + 5) rfl]
    rfl
  by_cases secondCall : i = 8
  · subst i
    change FullMachine.callLocal runtime (source value extra 8) 25 [.nil] (.keep 0) = _
    rw [FullMachine.callLocal, charge_state _ (extra + 4) rfl]
    rfl
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | with_unfolding_all rfl

theorem source_return_row (value : FullVal) (extra : Nat) :
    raw.fetch (source value extra 15).frame.point = some (.reference (.ret (.reg 0))) :=
  fetch_row value extra 15 (by decide)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall.Nested
