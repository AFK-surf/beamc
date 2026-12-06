import BeamcProofs.Sim.BeamToSsa.LiftIndirect

namespace BeamcProofs.Sim.BeamToSsa.LiftTailSource

open Spec FullMachine LiftIndirect
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps MatchStep)

variable {World : Type}

/-- The only erased frames have a single X0 result, an empty handler stack,
and a checked continuation in the actual source program. -/
inductive ForwardingStack (source : LiftGuard.SourceProgram) :
    List Continuation → List Continuation → Prop
  | nil : ForwardingStack source [] []
  | keep (caller : Continuation) {raw folded : List Continuation} :
      ForwardingStack source raw folded → ForwardingStack source (caller :: raw) (caller :: folded)
  | skip (caller : Continuation) {raw folded : List Continuation} :
      caller.dst = 0 → caller.workerDsts = none → caller.frame.handlers = [] →
      forwardingReturn source caller.frame.point = true →
      ForwardingStack source raw folded → ForwardingStack source (caller :: raw) folded

structure States (source : LiftGuard.SourceProgram) (raw folded : State World) : Prop where
  frame : raw.frame = folded.frame
  process : raw.process = folded.process
  stack : ForwardingStack source raw.stack folded.stack

theorem ForwardingStack.refl (source : LiftGuard.SourceProgram) (stack : List Continuation) :
    ForwardingStack source stack stack := by
  induction stack with
  | nil => exact .nil
  | cons caller _ ih => exact .keep caller ih

theorem States.refl (source : LiftGuard.SourceProgram) (s : State World) : States source s s :=
  ⟨rfl, rfl, .refl source s.stack⟩

theorem States.atPc {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (pc : Nat) : States source (raw.atPc pc) (folded.atPc pc) :=
  ⟨congrArg (fun frame : Frame => { frame with point := { frame.point with pc } }) related.frame,
    related.process, related.stack⟩

/-- Matching continuing, suspended and terminal results before allowing the
silent source steps needed to return through erased frames. -/
inductive Results (source : LiftGuard.SourceProgram) :
    TracedStep (State World) → TracedStep (State World) → Prop
  | next {events : Trace} {raw folded : State World} (related : States source raw folded) :
      Results source (.next events raw) (.next events folded)
  | blocked {events : Trace} {raw folded : State World} (related : States source raw folded) :
      Results source (.blocked events raw) (.blocked events folded)
  | done (events : Trace) (final : Final) : Results source (.done events final) (.done events final)
  | stuck : Results source .stuck .stuck

theorem Results.prepend {source : LiftGuard.SourceProgram} {raw folded : TracedStep (State World)}
    (related : Results source raw folded) (events : Trace) :
    Results source (raw.prepend events) (folded.prepend events) := by
  cases related <;> constructor <;> assumption

theorem Results.matchStep {source : LiftGuard.SourceProgram} {runtime : Runtime World}
    {raw : State World} {left right : TracedStep (State World)}
    (step : LiftGuard.sourceStep runtime source raw = left) (results : Results source left right) :
    MatchStep (LiftGuard.sourceStep runtime source) (States source (World := World)) raw right := by
  cases results with
  | next related =>
    exact ⟨_, _, by simpa only [List.append_nil] using Steps.next step (.refl _), rfl, related⟩
  | blocked related =>
    exact ⟨[], _, _, _, .refl _, step, rfl, related⟩
  | done =>
    exact ⟨[], _, _, .refl _, step, rfl⟩
  | stuck => trivial

/-- Unwinding can skip each erased frame without executing its return
continuation. The next saved handler and uncaught result are unchanged. -/
theorem ForwardingStack.unwind {source : LiftGuard.SourceProgram} {raw folded : List Continuation}
    (stack : ForwardingStack source raw folded) (process : Process World) (exc : Exception)
    (frame : Frame) :
    Results source (FullMachine.unwind process exc frame raw)
      (FullMachine.unwind process exc frame folded) := by
  induction stack generalizing frame with
  | nil =>
    rw [FullMachine.unwind]
    split
    · exact .next ⟨rfl, rfl, .nil⟩
    · exact .done _ _
  | keep caller stack ih =>
    rw [FullMachine.unwind, FullMachine.unwind]
    split
    · exact .next ⟨rfl, rfl, .keep caller stack⟩
    · exact ih caller.frame
  | @skip caller rest reduced dst single empty forwards stack ih =>
    cases handlers : frame.handlers with
    | cons handler tail =>
      simp only [FullMachine.unwind.eq_def process exc frame (caller :: rest),
        FullMachine.unwind.eq_def process exc frame reduced, handlers]
      exact .next ⟨rfl, rfl, .skip caller dst single empty forwards stack⟩
    | nil =>
      have remaining := ih caller.frame
      simp only [FullMachine.unwind.eq_def process exc caller.frame reduced, empty] at remaining
      simp only [FullMachine.unwind.eq_def process exc frame (caller :: rest),
        FullMachine.unwind.eq_def process exc frame reduced, handlers]
      exact remaining

theorem States.raise {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (exc : Exception) :
    Results source (raw.raise exc) (folded.raise exc) := by
  rw [State.raise, State.raise, related.frame, related.process]
  exact related.stack.unwind folded.process exc folded.frame

/-- Entering a selected closure body can turn its saved source continuation
into an erased frame when both the handler and forwarding checks pass. -/
theorem States.enter_folded {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (target : Point) (args : List FullVal)
    (clear : raw.frame.handlers = []) (forwarded : forwardingReturn source raw.advance.frame.point = true) :
    Results source (enterCall raw target args (.keep 0)) (enterCall folded target args .tail) :=
  .next ⟨rfl, related.process, .skip _ rfl rfl clear forwarded related.stack⟩

theorem States.enter_keep {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (target : Point) (args : List FullVal) (mode : CallMode) :
    Results source (enterCall raw target args mode) (enterCall folded target args mode) := by
  cases mode with
  | keep dst | keepMany dst =>
    have frame : raw.advance.frame = folded.advance.frame := (related.atPc
      (raw.frame.point.pc + 1)).frame.trans (by rw [related.frame]; rfl)
    simp only [enterCall, frame]
    exact .next ⟨rfl, related.process, .keep _ related.stack⟩
  | tail => exact .next ⟨rfl, related.process, related.stack⟩

private theorem forwarding_ready {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s : State World} {value : FullVal} (forwards : forwardingReturn source s.frame.point = true)
    (read : s.frame.regs 0 = some value) :
    ∃ ready, Steps (LiftGuard.sourceStep runtime source) s [] ready ∧
      ready.stack = s.stack ∧ ready.process = s.process ∧
      LiftGuard.sourceStep runtime source ready = returnValue ready value := by
  unfold forwardingReturn at forwards
  split at forwards
  · rename_i fetched
    refine ⟨s, .refl _, rfl, rfl, ?_⟩
    rw [LiftGuard.source_fetch_reference runtime source s fetched]
    simp only [FullBeam.exec, FullBeam.Src.read, read]
  · rename_i pc fetched
    have forward : pc = s.frame.point.pc + 1 := by
      simpa using (Bool.and_eq_true_iff.mp forwards).1
    subst pc
    let ready := s.atPc (s.frame.point.pc + 1)
    have ran : LiftGuard.sourceStep runtime source s = .next [] ready := by
      rw [LiftGuard.source_fetch_reference runtime source s fetched]
      simp [FullBeam.exec, jump, ready, show ¬ s.frame.point.pc + 1 ≤ s.frame.point.pc by omega]
    have exit := (Bool.and_eq_true_iff.mp forwards).2
    split at exit
    · rename_i atReturn
      refine ⟨ready, .next ran (.refl _), rfl, rfl, ?_⟩
      rw [LiftGuard.source_fetch_reference runtime source ready atReturn]
      simp only [FullBeam.exec, FullBeam.Src.read, ready, State.atPc, read]
    · contradiction
  · contradiction

/-- A folded return matches the original return through any number of
erased frames, including when the return is the final observable event. -/
theorem return_matches {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {raw folded : State World} {value : FullVal} (related : States source raw folded)
    (rawReturn : LiftGuard.sourceStep runtime source raw = returnValue raw value) :
    MatchStep (LiftGuard.sourceStep runtime source) (States source (World := World)) raw
      (returnValue folded value) := by
  obtain ⟨rawFrame, rawStack, rawProcess⟩ := raw
  obtain ⟨foldedFrame, foldedStack, foldedProcess⟩ := folded
  obtain ⟨rfl, rfl, stack⟩ := related
  change ForwardingStack source rawStack foldedStack at stack
  induction stack generalizing rawFrame rawProcess with
  | nil =>
    exact Results.matchStep rawReturn (.done _ _)
  | keep caller stack ih =>
    unfold returnValue returnValues at rawReturn ⊢
    dsimp only at rawReturn ⊢
    split at rawReturn
    · exact Results.matchStep rawReturn (.next ⟨rfl, rfl, stack⟩)
    · trivial
  | @skip caller rest reduced dst single _ forwards stack ih =>
    let after : State World :=
      ⟨{ caller.frame with regs := caller.frame.regs.write 0 value }, rest, rawProcess⟩
    have returns : LiftGuard.sourceStep runtime source ⟨rawFrame, caller :: rest, rawProcess⟩ =
        .next [] after := by
      simpa [after, returnValue, returnValues, RegFile.writeMany, dst, single] using rawReturn
    have read : after.frame.regs 0 = some value := by simp [after, RegFile.write]
    obtain ⟨ready, silent, sameStack, sameProcess, forwardsValue⟩ :=
      forwarding_ready (runtime := runtime) (source := source) (s := after) (value := value) forwards read
    obtain ⟨readyFrame, readyStack, readyProcess⟩ := ready
    change readyStack = rest at sameStack
    change readyProcess = rawProcess at sameProcess
    subst readyStack readyProcess
    exact MatchStep.prepend_silent (Steps.next returns silent) (ih readyFrame rawProcess forwardsValue)

theorem States.advance {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) : States source raw.advance folded.advance := by
  unfold State.advance
  rw [related.frame]
  exact related.atPc _

theorem States.withRegs {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (regs : RegFile) :
    States source (raw.withRegs regs) (folded.withRegs regs) :=
  ⟨congrArg (fun f : Frame => { f with regs }) related.frame, related.process, related.stack⟩

theorem States.withProcess {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (process : Process World) :
    States source { raw with process } { folded with process } :=
  ⟨related.frame, rfl, related.stack⟩

theorem States.charge {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (runtime : Runtime World) (cost : Nat) :
    (raw.charge runtime cost).1 = (folded.charge runtime cost).1 ∧
    States source (raw.charge runtime cost).2 (folded.charge runtime cost).2 := by
  unfold State.charge
  rw [related.process]
  exact ⟨rfl, related.frame, rfl, related.stack⟩

theorem States.jump {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (runtime : Runtime World) (target : Nat) :
    Results source (FullMachine.jump runtime raw target) (FullMachine.jump runtime folded target) := by
  unfold FullMachine.jump
  rw [related.frame]
  split
  · obtain ⟨same, charged⟩ := related.charge runtime 1
    change Results source (.next (raw.charge runtime 1).1 ((raw.charge runtime 1).2.atPc target))
      (.next (folded.charge runtime 1).1 ((folded.charge runtime 1).2.atPc target))
    rw [same]
    exact .next (charged.atPc target)
  · exact .next (related.atPc target)

private theorem primitive_results {source : LiftGuard.SourceProgram}
    {raw folded : State World} (related : States source raw folded)
    (runtime : Runtime World) (tables otherTables : FullBeam.Program)
    (op : Prim) (args : List FullBeam.Src) (dsts : List Nat) (fail : Option Nat) :
    Results source (FullBeam.exec runtime tables raw (.exec op args dsts fail))
      (FullBeam.exec runtime otherTables folded (.exec op args dsts fail)) := by
  simp only [FullBeam.exec, State.currentModule, related.frame, related.process]
  cases read : args.mapM (FullBeam.Src.read folded.frame.regs) with
  | none => exact .stuck
  | some values =>
    dsimp only
    cases op.eval runtime folded.frame.point.modAtom folded.process values with
    | malformed => exact .stuck
    | values defs process events =>
      dsimp only
      cases folded.frame.regs.writeMany dsts defs with
      | none => exact .stuck
      | some regs => exact .next ((related.advance.withRegs regs).withProcess process)
    | failed exc process events =>
      cases fail with
      | none => simpa only [related.frame] using ((related.withProcess process).raise exc).prepend events
      | some target =>
        simpa only [related.frame] using ((related.withProcess process).jump runtime target).prepend events

/-- Continuing addresses for the tail source proof. These witnesses are
decoded instructions or a resolved local closure, with its actual arguments
and checkable return continuation. -/
inductive Covered (source : LiftGuard.SourceProgram) (selected : Point → Bool)
    (s : State World) : Prop
  | jump {target : Nat}
      (fetch : source.fetch s.frame.point = some (.reference (.jump target)))
  | primitive {op : Prim} {args : List FullBeam.Src} {dsts : List Nat} {fail : Option Nat}
      (fetch : source.fetch s.frame.point = some (.reference (.exec op args dsts fail)))
  | data {op : LiftGuard.SourceData}
      (fetch : source.fetch s.frame.point = some (.data op))
  | select {op : LiftGuard.SourceSelect}
      (fetch : source.fetch s.frame.point = some (.select op))
  | raise {op : LiftGuard.SourceRaise}
      (fetch : source.fetch s.frame.point = some (.raise op))
  | reductions {cost : Nat}
      (fetch : source.fetch s.frame.point = some (.reference (.redsCheck cost)))
  | returned {arg : FullBeam.Src}
      (fetch : source.fetch s.frame.point = some (.reference (.ret arg)))
  | localCall {target : Nat} {args : List FullBeam.Src} {mode : CallMode}
      (fetch : source.fetch s.frame.point = some (.reference (.callLocal target args mode)))
  | localClosure {fn : FullBeam.Src} {args : List FullBeam.Src} {m index : Nat}
      {values captures : List FullVal} {entry : LocalFunEntry}
      (fetch : source.fetch s.frame.point = some (.reference (.callFun fn args (.keep 0))))
      (readFn : fn.read s.frame.regs = some (.fn (.local m index values.length) captures))
      (readArgs : args.mapM (FullBeam.Src.read s.frame.regs) = some values)
      (callee : source.tables.funs m index = some entry)
      (signature : entry.signature = ⟨values.length, captures.length⟩)

private theorem folded_mode {runtime : Runtime World} {s : State World}
    {source : LiftGuard.SourceProgram} {selected : Point → Bool}
    {fn : FullBeam.Src} {args : List FullBeam.Src}
    (fetched : (foldClosureTails selected source).fetch s.frame.point = some (.tailClosure fn args)) :
    LiftGuard.sourceStep runtime (foldClosureTails selected source) s =
      FullBeam.exec runtime source.tables s
        (.callFun fn args (if s.frame.handlers.isEmpty then .tail else .keep 0)) := by
  cases source <;>
    simp only [foldClosureTails, LiftGuard.SourceProgram.fetch] at fetched <;>
    simp only [foldClosureTails, LiftGuard.sourceStep, State.currentModule, fetched]

theorem Covered.match_folded_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {selected : Point → Bool} {raw folded : State World}
    (related : States source raw folded) (covered : Covered source selected folded) :
    MatchStep (LiftGuard.sourceStep runtime source) (States source (World := World)) raw
      (LiftGuard.sourceStep runtime (foldClosureTails selected source) folded) := by
  have fetchedRaw {ins} (fetched : source.fetch folded.frame.point = some ins) :
      source.fetch raw.frame.point = some ins := by rwa [related.frame]
  cases covered with
  | jump fetched =>
    have projected := folded_fetch (selected := selected) fetched
    rw [LiftGuard.source_fetch_reference runtime _ _ projected]
    exact Results.matchStep (LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched))
      (related.jump runtime _)
  | primitive fetched =>
    have projected := folded_fetch (selected := selected) fetched
    rw [LiftGuard.source_fetch_reference runtime _ _ projected]
    exact Results.matchStep (LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched))
      (primitive_results related runtime _ _ _ _ _ _)
  | @data op fetched =>
    have projected := folded_fetch (selected := selected) fetched
    rw [LiftGuard.source_fetch_data runtime _ _ projected]
    apply Results.matchStep (LiftGuard.source_fetch_data runtime _ _ (fetchedRaw fetched))
    simp only [LiftGuard.SourceData.step, related.frame]
    cases (do
      let operands ← op.args.mapM (FullBeam.Src.read folded.frame.regs)
      let results ← op.op.eval operands
      folded.frame.regs.writeMany op.writes results) with
    | none => exact .stuck
    | some regs => exact .next (related.advance.withRegs regs)
  | @select op fetched =>
    have projected := folded_fetch (selected := selected) fetched
    rw [LiftGuard.source_fetch_select runtime _ _ projected]
    apply Results.matchStep (LiftGuard.source_fetch_select runtime _ _ (fetchedRaw fetched))
    simp only [LiftGuard.SourceSelect.step, related.frame]
    cases op.operand.read folded.frame.regs <;> cases op.readCases folded.frame.regs
    case some.some => exact related.jump runtime _
    all_goals exact Results.stuck
  | @raise op fetched =>
    have projected := folded_fetch (selected := selected) fetched
    rw [LiftGuard.source_fetch_raise runtime _ _ projected]
    apply Results.matchStep (LiftGuard.source_fetch_raise runtime _ _ (fetchedRaw fetched))
    simp only [LiftGuard.SourceRaise.step, related.frame]
    cases op.reason folded.frame.regs with
    | none => exact .stuck
    | some reason => exact related.raise _
  | @reductions cost fetched =>
    have projected := folded_fetch (selected := selected) fetched
    rw [LiftGuard.source_fetch_reference runtime _ _ projected]
    have origin := LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched)
    apply Results.matchStep origin
    have ⟨events, charged⟩ := related.charge runtime cost
    change Results source (.next (raw.charge runtime cost).1 (raw.charge runtime cost).2.advance)
      (.next (folded.charge runtime cost).1 (folded.charge runtime cost).2.advance)
    rw [events]
    exact .next charged.advance
  | returned fetched =>
    have projected := folded_fetch (selected := selected) fetched
    rw [LiftGuard.source_fetch_reference runtime _ _ projected]
    have sourceStep := LiftGuard.source_fetch_reference runtime source raw (fetchedRaw fetched)
    simp only [FullBeam.exec] at sourceStep ⊢
    split
    · rename_i value read
      rw [related.frame, read] at sourceStep
      exact return_matches related sourceStep
    · trivial
  | localCall fetched =>
    have projected := folded_fetch (selected := selected) fetched
    rw [LiftGuard.source_fetch_reference runtime _ _ projected]
    have sourceStep := LiftGuard.source_fetch_reference runtime source raw (fetchedRaw fetched)
    simp only [FullBeam.exec, related.frame] at sourceStep ⊢
    split
    · rename_i target args mode values read
      rw [read] at sourceStep
      obtain ⟨events, charged⟩ := related.charge runtime 1
      have points : (raw.charge runtime 1).2.currentModule =
          (folded.charge runtime 1).2.currentModule :=
        congrArg (fun f : Frame => f.point.modAtom) charged.frame
      apply Results.matchStep sourceStep
      unfold callLocal
      dsimp only
      rw [events, points]
      exact (charged.enter_keep _ _ _).prepend _
    · trivial
  | @localClosure fn args m index values captures entry fetch readFn readArgs callee signature =>
    have origin := LiftGuard.source_fetch_reference runtime source raw (fetchedRaw fetch)
    simp only [FullBeam.exec, related.frame, readFn, readArgs, callFun,
      ne_eq, not_true_eq_false, ite_false, callee, signature, ite_true] at origin
    obtain ⟨events, charged⟩ := related.charge runtime 1
    rw [events] at origin
    apply Results.matchStep origin
    by_cases folds : selected folded.frame.point && forwardingReturn source folded.advance.frame.point
    · obtain ⟨enabled, forwarded⟩ := Bool.and_eq_true_iff.mp folds
      have projected := folded_closure_fetch fetch enabled forwarded
      rw [folded_mode projected]
      simp only [FullBeam.exec, readFn, readArgs, callFun,
        ne_eq, not_true_eq_false, ite_false, callee, signature, ite_true]
      split
      · rename_i clear
        have noHandlers : (raw.charge runtime 1).2.frame.handlers = [] := by
          simpa [State.charge, related.frame] using clear
        have next := charged.enter_folded ⟨m, entry.pc⟩ (values ++ captures) noHandlers
          (by simpa [State.charge, State.advance, State.atPc, related.frame] using forwarded)
        exact (next.prepend [_]).prepend _
      · exact ((charged.enter_keep ⟨m, entry.pc⟩ (values ++ captures) (.keep 0)).prepend [_]).prepend _
    · have projected := folded_fetch (selected := selected) fetch
      have disabled : ¬ (selected folded.frame.point &&
          forwardingReturn source { folded.frame.point with pc := folded.frame.point.pc + 1 }) = true := folds
      have retained : (foldClosureTails selected source).fetch folded.frame.point =
          some (.reference (.callFun fn args (.keep 0))) := by
        simpa only [foldInstruction, ite_eq_right disabled] using projected
      rw [LiftGuard.source_fetch_reference runtime _ _ retained]
      change Results source _ (FullBeam.exec runtime source.tables folded (.callFun fn args (.keep 0)))
      simp only [FullBeam.exec, readFn, readArgs, callFun,
        ne_eq, not_true_eq_false, ite_false, callee, signature, ite_true]
      exact ((charged.enter_keep ⟨m, entry.pc⟩ (values ++ captures) (.keep 0)).prepend [_]).prepend _

/-- All finite observations of a covered folded-source execution have a
corresponding original execution. Returns may consume zero or more
checked forwarding frames before the matching observable boundary. -/
theorem folded_trace_refines {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {selected : Point → Bool} {s t : State World} (entry : States source s t)
    (covered : ∀ atState, BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable
      (LiftGuard.sourceStep runtime (foldClosureTails selected source)) t atState →
        Covered source selected atState) :
    BeamcProofs.Opt.FullPassSound.ObservableTraceRefines
      (fun events => ∃ fuel, (TracedStep.run
        (LiftGuard.sourceStep runtime (foldClosureTails selected source)) fuel t).1 = events)
      (fun events => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel s).1 = events) := by
  open BeamcProofs.Opt.FullPassSound in
  have matchRun (fuel : Nat) (raw folded : State World)
      (reachable : BeamcProofs.Opt.Extracted.ProgramSimulation.Reachable
        (LiftGuard.sourceStep runtime (foldClosureTails selected source)) t folded)
      (related : States source raw folded) :
      ∃ total, eraseRuntimeEvents (TracedStep.run (LiftGuard.sourceStep runtime source) total raw).1 =
        eraseRuntimeEvents (TracedStep.run
          (LiftGuard.sourceStep runtime (foldClosureTails selected source)) fuel folded).1 := by
    induction fuel generalizing raw folded with
    | zero => exact ⟨0, rfl⟩
    | succ fuel ih =>
      have one := (covered folded reachable).match_folded_step (runtime := runtime) related
      cases outcome : LiftGuard.sourceStep runtime (foldClosureTails selected source) folded with
      | stuck => exact ⟨0, by simp only [TracedStep.run, outcome]⟩
      | next observed targetNext =>
        rw [outcome] at one
        obtain ⟨actual, sourceNext, steps, events, next⟩ := one
        have targetSuffix : Steps
            (LiftGuard.sourceStep runtime (foldClosureTails selected source)) folded observed targetNext := by
          simpa only [List.append_nil] using Steps.next outcome (.refl targetNext)
        obtain ⟨rest, restEvents⟩ := ih sourceNext targetNext (reachable.extend targetSuffix) next
        obtain ⟨total, run⟩ := steps.run_before rest
        exact ⟨total, by simp only [TracedStep.run, outcome, run, eraseRuntimeEvents_append,
          events, restEvents]⟩
      | done observed final =>
        rw [outcome] at one
        obtain ⟨before, last, atEnd, steps, terminal, events⟩ := one
        obtain ⟨total, run⟩ := steps.run_before 1
        exact ⟨total, by simpa only [TracedStep.run, outcome, run, terminal] using events⟩
      | blocked observed targetWait =>
        rw [outcome] at one
        obtain ⟨before, last, atWait, suspended, steps, terminal, events, _⟩ := one
        obtain ⟨total, run⟩ := steps.run_before 1
        exact ⟨total, by simpa only [TracedStep.run, outcome, run, terminal] using events⟩
  rintro visible ⟨trace, ⟨fuel, run⟩, projection⟩
  obtain ⟨total, same⟩ := matchRun fuel s t ⟨[], .refl _⟩ entry
  exact ⟨_, ⟨total, rfl⟩, same.trans ((congrArg _ run).trans projection)⟩

end BeamcProofs.Sim.BeamToSsa.LiftTailSource
