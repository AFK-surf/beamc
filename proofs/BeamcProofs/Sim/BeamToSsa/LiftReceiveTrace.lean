import BeamcProofs.Sim.BeamToSsa.LiftReceiveFixture
import BeamcProofs.Sim.BeamToSsa.LiftSsaExt

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive

open Aeneas.Std Spec FullMachine
open BeamcProofs.Opt.Extracted

def runtime : Runtime Unit where
  atoms := ⟨25, 33⟩
  tryClauseAtom := 27
  exceptionExitAtom := 21
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 28
  invokeBif := fun world _ => (.returned .nil, world)
  send := fun world _ _ value => (.returned value, world)
  wait := fun world _ _ => (.blocked, world)

def receiver : EntityId := ⟨0, 0, 1, 0⟩

def initialMailbox (hit : Bool) : Mailbox :=
  let unmatched := ({} : Mailbox).enqueue false (.int 4)
  if hit then unmatched.enqueue false (.int 7) else unmatched

private def process (hit : Bool) : Process Unit :=
  ⟨receiver, 10, #[], initialMailbox hit, ()⟩

def remainingMailbox (hit : Bool) : Mailbox :=
  { initialMailbox hit with
    messages := [⟨0, false, .int 4⟩]
    ordinaryCursor := if hit then 0 else 1 }

def accepted (hit : Bool) : Trace :=
  if hit then [.evRecv receiver (.int 7)] else []

def answer (hit : Bool) : FullVal := .int (if hit then 7 else 0)

def linkage : Frontend.Linkage := ⟨echoAtoms, fun _ _ _ => false, fun _ => none, fun _ => 0⟩
def external : Exports := fun _ _ _ => .undefined

def source : FullBeam.Program :=
  (Frontend.projectModule linkage beamModule []).get (by with_unfolding_all rfl)

def target : LiftSsaExt.Program :=
  (LiftSsaExt.program (funIndex := none) compiledProgram external).get (by with_unfolding_all rfl)

theorem source_projected : Frontend.projectModule linkage beamModule [] = some source := by
  with_unfolding_all rfl

theorem target_projected : LiftSsaExt.program (funIndex := none) compiledProgram external = some target := by
  with_unfolding_all rfl

theorem recvPeek_rejects_non_term_message :
    LiftSsaExt.instr ⟨echoAtoms, [], #[]⟩ function 0 [] (.RecvPeek 4#u32 2#u32)
      (CoreToFullSsa.programLink (funIndex := none) compiledProgram) = none := rfl

theorem recvPeek_rejects_non_bool_flag :
    LiftSsaExt.instr ⟨echoAtoms, [], #[]⟩ function 0 [] (.RecvPeek 1#u32 3#u32)
      (CoreToFullSsa.programLink (funIndex := none) compiledProgram) = none := rfl

theorem recvPeek_rejects_out_of_range_flag :
    LiftSsaExt.instr ⟨echoAtoms, [], #[]⟩ function 0 [] (.RecvPeek 1#u32 6#u32)
      (CoreToFullSsa.programLink (funIndex := none) compiledProgram) = none := rfl

/-- The receive trace and mailbox are measured immediately before the actual
return step. This checks both the value returned and which message survived. -/
def ScanResult (step : State Unit → TracedStep (State Unit)) (entry : Nat) (hit : Bool) : Prop :=
  ∃ (fuel : Nat) (beforeReturn : State Unit),
    TracedStep.run step fuel (State.initial ⟨31, entry⟩ (process hit)) =
      (accepted hit, some (.inr beforeReturn)) ∧
    beforeReturn.process.mailbox = remainingMailbox hit ∧
    TracedStep.run step (fuel + 1) (State.initial ⟨31, entry⟩ (process hit)) =
      (accepted hit ++ [.evReturn (answer hit)], some (.inl (.returned (answer hit))))

theorem source_scan (hit : Bool) :
    source.exports 31 32 0 = .function 2 ∧ ScanResult (FullBeam.step runtime source) 2 hit := by
  refine ⟨by with_unfolding_all rfl, ?_⟩
  cases hit
  · refine ⟨10, _, by with_unfolding_all rfl, ?_, ?_⟩
    all_goals with_unfolding_all rfl
  · refine ⟨10, _, by with_unfolding_all rfl, ?_, ?_⟩
    all_goals with_unfolding_all rfl

theorem target_scan (hit : Bool) :
    target.tables.exports 31 32 0 = .function 0 ∧ ScanResult (LiftSsaExt.step runtime target) 0 hit := by
  refine ⟨by with_unfolding_all rfl, ?_⟩
  cases hit
  · refine ⟨14, _, by with_unfolding_all rfl, ?_, ?_⟩
    all_goals with_unfolding_all rfl
  · refine ⟨17, _, by with_unfolding_all rfl, ?_, ?_⟩
    all_goals with_unfolding_all rfl

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.Receive
