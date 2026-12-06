import BeamcProofs.Sim.BeamToSsa.LiftTryCallSaved
import BeamcProofs.Sim.BeamToSsa.LiftReachableUnwind

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open BeamcCore.Opt Spec FullMachine LiftGuard LiftReachableFrames
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps PairedReachable)
open BeamcProofs.Opt.FullPassSound (ObservableTraceRefines)

private theorem silent_path {step : State World → TracedStep (State World)}
    {states : Nat → State World} {bound : Nat}
    (next : ∀ i < bound, step (states i) = .next [] (states (i + 1))) :
    ∀ i ≤ bound, Steps step (states 0) [] (states i) := by
  intro i
  induction i with
  | zero => intro _; exact .refl _
  | succ i ih =>
    intro inside
    exact (ih (by omega)).append (.next (next i (by omega)) (.refl _))

theorem reached_fault (stage : Stage) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime stage.code)
      (sourceState 0) (ssaPrefix stage 0) (sourceState 7) (ssaFault stage) :=
  ⟨[], [], silent_path source_steps 7 (by decide),
    silent_path (target_prefix stage) stage.faultIndex (Nat.le_refl _), rfl⟩

theorem raises_badarith (stage : Stage) :
    sourceStep runtime raw (sourceState 7) = (sourceState 7).raise badarith ∧
    LiftSsaExt.step runtime stage.code (ssaFault stage) = (ssaFault stage).raise badarith :=
  arithmetic_raise (op := .Add) source_arithmetic (target_arithmetic stage) rfl (target_read stage)
    (fun _ _ => .inl (by intro impossible; cases impossible))

theorem target_unwinds (stage : Stage) :
    LiftSsaExt.step runtime stage.code (ssaFault stage) = .next [] ssaCaught :=
  (raises_badarith stage).2.trans (by cases stage <;> with_unfolding_all rfl)

private theorem selected_singleton {α : Type} {expected selected : α} {skipped rest : List α}
    (shape : [expected] = skipped ++ selected :: rest) : selected = expected := by
  cases skipped with
  | nil => exact (List.cons.inj shape).1.symm
  | cons first skipped =>
    have lengths := congrArg List.length shape
    simp only [List.cons_append, List.length_cons, List.length_nil, List.length_append] at lengths
    omega

/-- The real arithmetic failure walks the saved caller on both sides.
The pair lands with the same exception and the original saved Y0 value. -/
theorem caught_restores_y (stage : Stage) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime stage.code)
      (sourceState 0) (ssaPrefix stage 0) beamCaught ssaCaught ∧
    LiftMixed.StatesAgree (core atomVector) stage.code beamCaught ssaCaught ∧
    beamCaught.frame.regs 1024 = some value ∧ ssaCaught.frame.regs 2 = some value := by
  have saved : List.Forall₂ (LiftMixed.SavedFramesAgree (core atomVector) stage.code)
      (sourceState 7).stack (ssaFault stage).stack := by
    cases stage <;> exact .cons (saved_frames _) .nil
  have sameProcess : { (sourceState 7).process with reds := 0 } =
      { (ssaFault stage).process with reds := 0 } := by
    cases stage <;> rfl
  have targetClear : (ssaFault stage).frame.handlers = [] := by cases stage <;> rfl
  obtain ⟨site, _, reached, agreement, sourceRegs, targetRegs⟩ := reachable_saved_unwind
    (reached_fault stage) saved sameProcess (raises_badarith stage).1
    (LiftBranchTrace.Prefix.refl runtime stage.code _) (raises_badarith stage).2 rfl targetClear
    (source_steps 7 (by decide))
  have targetRun := (raises_badarith stage).2.trans
    (site.target_step (ssaFault stage).process badarith (ssaFault stage).frame targetClear)
  obtain ⟨_, arrival⟩ := TracedStep.next_deterministic targetRun (target_unwinds stage)
  rw [arrival] at reached agreement targetRegs
  have exactSource : site.sourceCaller = sourceCaller := selected_singleton site.sourceShape
  have exactTarget : site.targetCaller = targetCaller := by
    apply selected_singleton (skipped := site.targetSkipped) (rest := site.targetRest)
    cases stage <;> exact site.targetShape
  rw [exactSource] at sourceRegs
  rw [exactTarget] at targetRegs
  exact ⟨reached, agreement, (congrFun sourceRegs 1024).trans rfl, (congrFun targetRegs 2).trans rfl⟩

private theorem source_after_catch :
    Steps (sourceStep runtime raw) beamCaught [] (sourceState 12) :=
  .next (source_steps 8 (by decide)) (.next (source_steps 9 (by decide))
    (.next (source_steps 10 (by decide)) (.next (source_steps 11 (by decide)) (.refl _))))

theorem reached_return (stage : Stage) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime stage.code)
      (sourceState 0) (ssaPrefix stage 0) (sourceState 12) ssaReturning :=
  (caught_restores_y stage).1.extend source_after_catch
    (.next (target_trampoline stage) (.next (target_case stage) (.refl _))) rfl

def Traces (step : State Unit → TracedStep (State Unit)) (entry : State Unit) : Trace → Prop :=
  fun trace => ∃ fuel, (TracedStep.run step fuel entry).1 = trace

private theorem trace_cases {step : State Unit → TracedStep (State Unit)}
    {entry finish : State Unit} {events : Trace}
    (path : Steps step entry events finish) (silent : events = [])
    (done : step finish = .done [.evReturn value] (.returned value)) :
    ∀ fuel, (TracedStep.run step fuel entry).1 = [] ∨
      (TracedStep.run step fuel entry).1 = [.evReturn value] := by
  induction path with
  | refl =>
    intro fuel
    cases fuel
    · exact .inl rfl
    · exact .inr (by simp [TracedStep.run, done])
  | @next start middle _ first rest ran _ ih =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp silent
    intro fuel
    cases fuel with
    | zero => exact .inl rfl
    | succ fuel => simpa [TracedStep.run, ran] using ih rfl done fuel

private theorem traces_of_return {step : State Unit → TracedStep (State Unit)} {entry finish : State Unit}
    (silent : Steps step entry [] finish)
    (done : step finish = .done [.evReturn value] (.returned value)) (trace : Trace) :
    Traces step entry trace ↔ trace = [] ∨ trace = [.evReturn value] := by
  constructor
  · rintro ⟨fuel, rfl⟩
    exact trace_cases silent rfl done fuel
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · obtain ⟨fuel, ran⟩ := silent.run_before 1
      exact ⟨fuel, by simpa [TracedStep.run, done] using ran⟩

private theorem source_silent :
    Steps (sourceStep runtime raw) (sourceState 0) [] (sourceState 12) :=
  silent_path source_steps 12 (Nat.le_refl 12)

private theorem target_silent (stage : Stage) :
    Steps (LiftSsaExt.step runtime stage.code) (ssaPrefix stage 0) [] ssaReturning :=
  (silent_path (target_prefix stage) stage.faultIndex (Nat.le_refl _)).append
    (.next (target_unwinds stage) (.next (target_trampoline stage) (.next (target_case stage) (.refl _))))

/-- The finite traces of the raw BEAM export and each independently
projected SSA stage coincide, including the return from its handler. -/
theorem stage_traces (stage : Stage) :
    Traces (LiftSsaExt.step runtime stage.code) (ssaPrefix stage 0) =
    Traces (sourceStep runtime raw) (sourceState 0) := by
  funext trace
  exact propext ((traces_of_return (target_silent stage) (target_done stage) trace).trans
    (traces_of_return source_silent source_done trace).symm)

theorem exception_refines (stage : Stage) :
    ObservableTraceRefines (Traces (LiftSsaExt.step runtime stage.code) (ssaPrefix stage 0))
      (Traces (sourceStep runtime raw) (sourceState 0)) := by
  rw [stage_traces]
  exact fun _ observed => observed

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
