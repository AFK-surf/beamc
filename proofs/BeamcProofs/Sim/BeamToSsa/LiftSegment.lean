import BeamcProofs.Opt.Extracted.ProgramSimulation
import BeamcProofs.Opt.FullPassSound.Trace

namespace BeamcProofs.Sim.BeamToSsa

open Spec FullMachine
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)

variable {World : Type}

/-- A nonempty target execution. One machine step emits the entire visible
event group, with any number of silent steps before or after it. -/
inductive EmissionSpan (step : State World → TracedStep (State World)) :
    State World → Trace → State World → Prop
  | emit {start after finish : State World} {events suffix : Trace}
      (ran : step start = .next events after) (rest : Steps step after suffix finish)
      (quiet : eraseInternalEvents suffix = []) :
      EmissionSpan step start (events ++ suffix) finish
  | before {start middle finish : State World} {setup events : Trace}
      (prelude : Steps step start setup middle) (quiet : eraseInternalEvents setup = [])
      (rest : EmissionSpan step middle events finish) :
      EmissionSpan step start (setup ++ events) finish

theorem EmissionSpan.single {step : State World → TracedStep (State World)}
    {start finish : State World} {events : Trace} (ran : step start = .next events finish) :
    EmissionSpan step start events finish := by
  simpa only [List.append_nil] using EmissionSpan.emit ran (.refl finish) rfl

theorem EmissionSpan.after {step : State World → TracedStep (State World)}
    {start middle finish : State World} {left right : Trace}
    (span : EmissionSpan step start left middle) (tail : Steps step middle right finish)
    (quiet : eraseInternalEvents right = []) : EmissionSpan step start (left ++ right) finish := by
  induction span with
  | emit ran rest silent =>
    rw [List.append_assoc]
    exact .emit ran (rest.append tail) (by rw [eraseInternalEvents_append, silent, quiet, List.nil_append])
  | before prelude silent _ ih =>
    rw [List.append_assoc]
    exact .before prelude silent (ih tail)

theorem EmissionSpan.of_silent {step : State World → TracedStep (State World)}
    {start finish : State World} {events : Trace} (steps : Steps step start events finish)
    (quiet : eraseInternalEvents events = []) : (events = [] ∧ finish = start) ∨
      EmissionSpan step start events finish := by
  cases steps with
  | refl => exact .inl ⟨rfl, rfl⟩
  | next ran rest =>
    rw [eraseInternalEvents_append] at quiet
    exact .inr (.emit ran rest (List.append_eq_nil_iff.mp quiet).2)

end BeamcProofs.Sim.BeamToSsa
