import BeamcProofs.Sim.BeamToSsa.LiftRenameTrace
import BeamcProofs.Sim.BeamToSsa.LiftTryCallSaved
import BeamcProofs.Sim.BeamToSsa.LiftReachableUnwind

namespace BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall

open BeamcCore.Opt Spec FullMachine LiftGuard LiftReachableFrames
open BeamcProofs.Opt.Extracted
open ProgramSimulation (Steps PairedReachable)
open BeamcProofs.Opt.FullPassSound (ObservableTraceRefines observableTraces eraseInternalEvents)

/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallRefines (a) : LiftMixed.ProgOf (core a) := ⟨none⟩
/-- Fixture core: claims no program (`LIFT-PLACEMENT-ORIGIN` is vacuous for it). -/
local instance progOfLiftTryCallRefines2 (st : Stage) : LiftMixed.ProgOf st.core := ⟨none⟩

theorem silent_path {step : State World → TracedStep (State World)}
    {states : Nat → State World} {bound : Nat}
    (next : ∀ i < bound, step (states i) = .next [] (states (i + 1))) :
    ∀ i ≤ bound, Steps step (states 0) [] (states i) := by
  intro i
  induction i with
  | zero => intro _; exact .refl _
  | succ i ih =>
    intro inside
    exact (ih (by omega)).append (.next (next i (by omega)) (.refl _))

theorem reached_fault (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime stage.code)
      (sourceState value extra 0) (ssaPrefix stage value extra 0)
      (sourceState value extra 7) (ssaFault stage value extra) :=
  ⟨[], [], silent_path (source_steps value extra) 7 (by decide),
    silent_path (target_prefix stage value extra) stage.faultIndex (Nat.le_refl _), rfl⟩

theorem raises_badarith (stage : Stage) (value : FullVal) (extra : Nat) :
    sourceStep runtime raw (sourceState value extra 7) = (sourceState value extra 7).raise badarith ∧
    LiftSsaExt.step runtime stage.code (ssaFault stage value extra) = (ssaFault stage value extra).raise badarith :=
  arithmetic_raise (op := .Add) (source_arithmetic value extra) (target_arithmetic stage value extra)
    rfl (target_read stage value extra) rfl

theorem target_unwinds (stage : Stage) (value : FullVal) (extra : Nat) :
    LiftSsaExt.step runtime stage.code (ssaFault stage value extra) = .next [] (ssaCaught stage value extra) :=
  (raises_badarith stage value extra).2.trans (by cases stage <;> with_unfolding_all rfl)

private theorem selected_singleton {α : Type} {expected selected : α} {skipped rest : List α}
    (shape : [expected] = skipped ++ selected :: rest) : selected = expected := by
  cases skipped with
  | nil => exact (List.cons.inj shape).1.symm
  | cons first skipped =>
    have lengths := congrArg List.length shape
    simp only [List.cons_append, List.length_cons, List.length_nil, List.length_append] at lengths
    omega

private theorem lifted_catches (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime Stage.lifted.code)
      (sourceState value extra 0) (ssaPrefix .lifted value extra 0)
      (beamCaught value extra) (ssaCaught .lifted value extra) ∧
    LiftMixed.StatesAgree Stage.lifted.core Stage.lifted.code (beamCaught value extra) (ssaCaught .lifted value extra) ∧
    (beamCaught value extra).frame.regs 1024 = some value ∧
    (ssaCaught .lifted value extra).frame.regs 2 = some value := by
  have saved : List.Forall₂ (LiftMixed.SavedFramesAgree (core atomVector) Stage.lifted.code)
      (sourceState value extra 7).stack (ssaFault .lifted value extra).stack :=
    .cons (saved_frames value) .nil
  have raised := raises_badarith .lifted value extra
  obtain ⟨site, _, reached, agreement, sourceRegs, targetRegs⟩ := reachable_saved_unwind
    (reached_fault .lifted value extra) saved rfl raised.1
    (LiftBranchTrace.Prefix.refl runtime Stage.lifted.code _) raised.2 rfl rfl
    (source_steps value extra 7 (by decide))
  have targetRun := raised.2.trans
    (site.target_step (ssaFault .lifted value extra).process badarith (ssaFault .lifted value extra).frame rfl)
  obtain ⟨_, arrival⟩ := TracedStep.next_deterministic targetRun (target_unwinds .lifted value extra)
  rw [arrival] at reached agreement targetRegs
  rw [show site.sourceCaller = sourceCaller value from selected_singleton site.sourceShape] at sourceRegs
  rw [show site.targetCaller = targetCaller .lifted value from selected_singleton site.targetShape] at targetRegs
  exact ⟨reached, agreement, (congrFun sourceRegs 1024).trans rfl, (congrFun targetRegs 2).trans rfl⟩

/-- **Both sides have landed with the same exception**, at handlers of one kind, with nothing left on the stacks and
equal processes up to the reduction count. This is what an optimised stage keeps: its core has no lifter placement, so
the full agreement is claimed for the lifted stage only. -/
def LandedTogether (s t : State Unit) : Prop :=
  LiftMixed.PendingLanding s.frame t.frame ∧ s.stack = [] ∧ t.stack = [] ∧
    { s.process with reds := 0 } = { t.process with reds := 0 }

/-- The full agreement at the lifted stage: the handler row leads to the label of the caller's `try`. -/
theorem lifted_agrees (value : FullVal) (extra : Nat) :
    LiftMixed.StatesAgree Stage.lifted.core Stage.lifted.code (beamCaught value extra)
      (ssaCaught .lifted value extra) :=
  (lifted_catches value extra).2.1

/-- The original emission uses a catch trampoline. The optimized programs
unwind to the relocated landing instruction and retain the entry parameter
in the saved caller. -/
theorem caught_restores_y (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime stage.code)
      (sourceState value extra 0) (ssaPrefix stage value extra 0)
      (beamCaught value extra) (ssaCaught stage value extra) ∧
    LandedTogether (beamCaught value extra) (ssaCaught stage value extra) ∧
    (beamCaught value extra).frame.regs 1024 = some value ∧
    (ssaCaught stage value extra).frame.regs stage.savedSlot = some value := by
  cases stage
  · have caught := lifted_catches value extra
    exact ⟨caught.1,
      ⟨⟨sourceHandler, (Stage.callEdge _).handler, badarith, rfl, rfl, rfl, .inl rfl, rfl, rfl⟩, rfl, rfl,
      rfl⟩, caught.2.2⟩
  all_goals
    refine ⟨(reached_fault _ value extra).extend
      (.next (source_steps value extra 7 (by decide)) (.refl _))
      (.next (target_unwinds _ value extra) (.refl _)) rfl, ?_, rfl, rfl⟩
    exact ⟨⟨sourceHandler, (Stage.callEdge _).handler, badarith, rfl, rfl, rfl, .inl rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem source_after_catch (value : FullVal) (extra : Nat) :
    Steps (sourceStep runtime raw) (beamCaught value extra) [] (sourceState value extra 12) :=
  .next (source_steps value extra 8 (by decide)) (.next (source_steps value extra 9 (by decide))
    (.next (source_steps value extra 10 (by decide)) (.next (source_steps value extra 11 (by decide)) (.refl _))))

private theorem target_after_catch (stage : Stage) (value : FullVal) (extra : Nat) :
    Steps (LiftSsaExt.step runtime stage.code) (ssaCaught stage value extra) [] (ssaReturning stage value extra) := by
  cases stage
  · exact .next (target_trampoline value extra) (.next (target_case .lifted value extra) (.refl _))
  · exact .next (target_case .merged value extra) (.refl _)
  · exact .next (target_case .compacted value extra) (.refl _)

theorem reached_return (stage : Stage) (value : FullVal) (extra : Nat) :
    PairedReachable (sourceStep runtime raw) (LiftSsaExt.step runtime stage.code)
      (sourceState value extra 0) (ssaPrefix stage value extra 0)
      (sourceState value extra 12) (ssaReturning stage value extra) :=
  (caught_restores_y stage value extra).1.extend (source_after_catch value extra)
    (target_after_catch stage value extra) rfl

def Traces (step : State Unit → TracedStep (State Unit)) (entry : State Unit) : Trace → Prop :=
  fun trace => ∃ fuel, (TracedStep.run step fuel entry).1 = trace

private theorem trace_cases {step : State Unit → TracedStep (State Unit)}
    {entry finish : State Unit} {events : Trace} {value : FullVal}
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

theorem traces_of_return {step : State Unit → TracedStep (State Unit)} {entry finish : State Unit} {value : FullVal}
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

private theorem source_silent (value : FullVal) (extra : Nat) :
    Steps (sourceStep runtime raw) (sourceState value extra 0) [] (sourceState value extra 12) :=
  silent_path (source_steps value extra) 12 (Nat.le_refl 12)

private theorem target_silent (stage : Stage) (value : FullVal) (extra : Nat) :
    Steps (LiftSsaExt.step runtime stage.code) (ssaPrefix stage value extra 0) [] (ssaReturning stage value extra) :=
  (silent_path (target_prefix stage value extra) stage.faultIndex (Nat.le_refl _)).append
    (.next (target_unwinds stage value extra) (target_after_catch stage value extra))

/-- The finite traces of the raw BEAM export and each independently
projected SSA stage coincide, including the return from its handler. -/
theorem stage_traces (stage : Stage) (value : FullVal) (extra : Nat) :
    Traces (LiftSsaExt.step runtime stage.code) (ssaPrefix stage value extra 0) =
    Traces (sourceStep runtime raw) (sourceState value extra 0) := by
  funext trace
  exact propext ((traces_of_return (target_silent stage value extra) (target_done stage value extra) trace).trans
    (traces_of_return (source_silent value extra) (source_done value extra) trace).symm)

theorem exception_refines (stage : Stage) (value : FullVal) (extra : Nat) :
    ObservableTraceRefines (Traces (LiftSsaExt.step runtime stage.code) (ssaPrefix stage value extra 0))
      (Traces (sourceStep runtime raw) (sourceState value extra 0)) := by
  rw [stage_traces]
  exact fun _ observed => observed

/-- After a silent path, returning a renamed value gives the corresponding
renamed observable trace for every fuel bound. -/
theorem renamed_traces_of_return (names : LiftSourceNames.ModuleNames) (value : FullVal)
    {source target : State Unit → TracedStep (State Unit)} {s s' t t' : State Unit}
    (sourcePath : Steps source s [] s') (targetPath : Steps target t [] t')
    (sourceDone : source s' = .done [.evReturn value] (.returned value))
    (targetDone : target t' = .done [.evReturn (LiftRename.value (LiftRename.forward names) value)]
      (.returned (LiftRename.value (LiftRename.forward names) value))) :
    LiftRename.RenamedObservableRefines names (Traces target t) (Traces source s) := by
  rintro seen ⟨events, executed, rfl⟩
  have possible := (traces_of_return targetPath targetDone events).mp executed
  have sourceTraces := traces_of_return sourcePath sourceDone
  rcases possible with rfl | rfl
  · exact ⟨[], ⟨[], (sourceTraces []).mpr (.inl rfl), rfl⟩, rfl⟩
  · exact ⟨[.evReturn value], ⟨[.evReturn value], (sourceTraces _).mpr (.inr rfl), rfl⟩, rfl⟩

theorem exception_renamed_refines (stage : Stage) (value : FullVal) (extra : Nat) :
    LiftRename.RenamedObservableRefines names
      (Traces (LiftSsaExt.step runtime stage.code)
        (ssaPrefix stage (LiftRename.value (LiftRename.forward names) value) extra 0))
      (Traces (sourceStep runtime raw) (sourceState value extra 0)) :=
  renamed_traces_of_return names value (source_silent value extra) (target_silent stage _ extra)
    (source_done value extra) (target_done stage _ extra)

end BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.TryCall
