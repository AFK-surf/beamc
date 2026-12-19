import BeamcProofs.Sim.BeamToSsa.LiftIndirect
import BeamcProofs.Sim.BeamToSsa.LiftInfiniteSteps

namespace BeamcProofs.Sim.BeamToSsa.LiftTailSource

open Spec FullMachine LiftIndirect
open BeamcProofs.Opt.Extracted.ProgramSimulation (Steps MatchStep)
open BeamcProofs.Opt.FullPassSound (Segment)
open LiftInfiniteSteps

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
      caller.callHandler = none →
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

/-- Continuing tail-fold steps consume at least one original instruction. A stuck tail-fold
step has an original run that gets stuck after zero or more steps (the stuck matching of a
resumable hop). Other outcomes keep the existing finite trace interface. -/
def Match (step : State World → TracedStep (State World))
    (related : State World → State World → Prop) (s : State World) :
    TracedStep (State World) → Prop
  | .next observed t => ∃ n actual finish, Segment step s (n + 1) actual finish ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents actual =
        BeamcProofs.Opt.FullPassSound.eraseInternalEvents observed ∧ related finish t
  | .stuck => ∃ n actual finish, Segment step s n actual finish ∧ step finish = .stuck
  | result => MatchStep step related s result

theorem Match.of_stuck {step : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {s : State World} {result : TracedStep (State World)}
    (stuck : step s = .stuck) (same : result = .stuck) : Match step related s result := by
  subst same
  exact ⟨0, [], s, .nil s, stuck⟩

theorem Match.toMatchStep {step : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {s : State World} {result : TracedStep (State World)}
    (matched : Match step related s result) : MatchStep step related s result := by
  cases result with
  | next =>
    obtain ⟨_, events, after, path, same, relation⟩ := matched
    exact ⟨events, after, segment_steps path, same, relation⟩
  | stuck => trivial
  | done | blocked => exact matched

theorem Results.matchProgress {source : LiftGuard.SourceProgram} {runtime : Runtime World}
    {raw : State World} {left right : TracedStep (State World)}
    (step : LiftGuard.sourceStep runtime source raw = left) (results : Results source left right) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) raw right := by
  cases results with
  | next related =>
    exact ⟨0, _, _, by simpa only [List.append_nil] using Segment.cons step (.nil _), rfl, related⟩
  | blocked related =>
    exact ⟨[], _, _, _, .refl _, step, rfl, related⟩
  | done =>
    exact ⟨[], _, _, .refl _, step, rfl⟩
  | stuck => exact Match.of_stuck step rfl

theorem Results.matchStep {source : LiftGuard.SourceProgram} {runtime : Runtime World}
    {raw : State World} {left right : TracedStep (State World)}
    (step : LiftGuard.sourceStep runtime source raw = left) (results : Results source left right) :
    MatchStep (LiftGuard.sourceStep runtime source) (States source (World := World)) raw right :=
  (Results.matchProgress step results).toMatchStep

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
    · cases edge : caller.callHandler with
      | none => exact ih caller.frame
      | some handler => exact .next ⟨rfl, rfl, stack⟩
  | @skip caller rest reduced dst single empty plain forwards stack ih =>
    cases handlers : frame.handlers with
    | cons handler tail =>
      simp only [FullMachine.unwind.eq_def process exc frame (caller :: rest),
        FullMachine.unwind.eq_def process exc frame reduced, handlers]
      exact .next ⟨rfl, rfl, .skip caller dst single empty plain forwards stack⟩
    | nil =>
      have remaining := ih caller.frame
      simp only [FullMachine.unwind.eq_def process exc caller.frame reduced, empty] at remaining
      simp only [FullMachine.unwind.eq_def process exc frame (caller :: rest),
        FullMachine.unwind.eq_def process exc frame reduced, handlers, plain]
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
  .next ⟨rfl, related.process, .skip _ rfl rfl clear rfl forwarded related.stack⟩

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

private theorem prepend_empty (result : TracedStep α) : result.prepend [] = result := by
  cases result <;> rfl

private theorem prepend_steps {step : State World → TracedStep (State World)}
    {related : State World → State World → Prop} {start middle : State World} {prefixEvents : Trace}
    {outcome : TracedStep (State World)}
    (before : Steps step start prefixEvents middle) (matched : Match step related middle outcome) :
    Match step related start (outcome.prepend prefixEvents) := by
  open BeamcProofs.Opt.FullPassSound in
  cases outcome with
  | next events next =>
    obtain ⟨n, tr, finish, run, same, agreement⟩ := matched
    obtain ⟨k, initial⟩ := segment before
    exact ⟨k + n, prefixEvents ++ tr, finish,
      by simpa only [Nat.add_assoc] using initial.append run,
      by simp only [eraseInternalEvents_append, same], agreement⟩
  | done events final =>
    obtain ⟨tr, last, atEnd, run, done, same⟩ := matched
    exact ⟨prefixEvents ++ tr, last, atEnd, before.append run, done,
      by simp only [List.append_assoc, eraseInternalEvents_append, same]⟩
  | blocked events suspended =>
    obtain ⟨tr, last, atEnd, waiting, run, blocked, same, agreement⟩ := matched
    exact ⟨prefixEvents ++ tr, last, atEnd, waiting, before.append run, blocked,
      by simp only [List.append_assoc, eraseInternalEvents_append, same], agreement⟩
  | stuck =>
    obtain ⟨n, tr, finish, run, stuck⟩ := matched
    obtain ⟨k, initial⟩ := segment before
    exact ⟨k + n, prefixEvents ++ tr, finish, initial.append run, stuck⟩

/-- An instruction can emit a trace prefix before returning through any number of
erased frames. The return inputs can carry an updated runtime process,
as in the synchronous tail BIF case. -/
theorem return_progress {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {instruction raw folded : State World} {value : FullVal} (prefixEvents : Trace)
    (related : States source raw folded)
    (rawReturn : LiftGuard.sourceStep runtime source instruction = (returnValue raw value).prepend prefixEvents) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) instruction
      ((returnValue folded value).prepend prefixEvents) := by
  obtain ⟨rawFrame, rawStack, rawProcess⟩ := raw
  obtain ⟨foldedFrame, foldedStack, foldedProcess⟩ := folded
  obtain ⟨rfl, rfl, stack⟩ := related
  change ForwardingStack source rawStack foldedStack at stack
  induction stack generalizing rawFrame rawProcess instruction prefixEvents with
  | nil =>
    exact Results.matchProgress rawReturn ((Results.done _ _).prepend prefixEvents)
  | keep caller stack ih =>
    unfold returnValue returnValues at rawReturn ⊢
    dsimp only at rawReturn ⊢
    split at rawReturn
    · simp only [TracedStep.prepend, List.append_nil] at rawReturn ⊢
      exact Results.matchProgress rawReturn (.next ⟨rfl, rfl, stack⟩)
    · simp only [TracedStep.prepend] at rawReturn ⊢
      exact Match.of_stuck rawReturn rfl
  | @skip caller rest reduced dst single _ _ forwards stack ih =>
    let after : State World :=
      ⟨{ caller.frame with regs := caller.frame.regs.write 0 value }, rest, rawProcess⟩
    have returns : LiftGuard.sourceStep runtime source instruction = .next prefixEvents after := by
      simpa [after, returnValue, returnValues, RegFile.writeMany, dst, single, TracedStep.prepend] using rawReturn
    have read : after.frame.regs 0 = some value := by simp [after, RegFile.write]
    obtain ⟨ready, silent, sameStack, sameProcess, forwardsValue⟩ :=
      forwarding_ready (runtime := runtime) (source := source) (s := after) (value := value) forwards read
    obtain ⟨readyFrame, readyStack, readyProcess⟩ := ready
    change readyStack = rest at sameStack
    change readyProcess = rawProcess at sameProcess
    subst readyStack readyProcess
    have next : Match (LiftGuard.sourceStep runtime source) (States source (World := World))
        ⟨readyFrame, rest, rawProcess⟩ ((returnValue ⟨readyFrame, reduced, rawProcess⟩ value).prepend []) := by
      apply ih
      simpa only [prepend_empty] using forwardsValue
    rw [prepend_empty] at next
    exact prepend_steps (by simpa only [List.append_nil] using Steps.next returns silent) next

theorem return_matches {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {instruction raw folded : State World} {value : FullVal} (prefixEvents : Trace)
    (related : States source raw folded)
    (rawReturn : LiftGuard.sourceStep runtime source instruction = (returnValue raw value).prepend prefixEvents) :
    MatchStep (LiftGuard.sourceStep runtime source) (States source (World := World)) instruction
      ((returnValue folded value).prepend prefixEvents) :=
  (return_progress prefixEvents related rawReturn).toMatchStep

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

private theorem prepend_append (outcome : TracedStep α) (first last : Trace) :
    (outcome.prepend last).prepend first = outcome.prepend (first ++ last) := by
  cases outcome <;> simp only [TracedStep.prepend, List.append_assoc]

/-- Folding a call retains the original continuation in the source proof.
The saved raw frame has no handler and only forwards the X0 result. -/
private inductive CallModes (source : LiftGuard.SourceProgram) (frame : Frame) :
    CallMode → CallMode → Prop
  | same (mode : CallMode) : CallModes source frame mode mode
  | forwarded (clear : frame.handlers = [])
      (returns : forwardingReturn source { frame.point with pc := frame.point.pc + 1 } = true) :
      CallModes source frame (.keep 0) .tail

private theorem CallModes.enter {source : LiftGuard.SourceProgram} {raw folded : State World}
    {rawMode foldedMode : CallMode} (modes : CallModes source raw.frame rawMode foldedMode)
    (related : States source raw folded) (target : Point) (args : List FullVal) :
    Results source (enterCall raw target args rawMode) (enterCall folded target args foldedMode) := by
  cases modes with
  | same => exact related.enter_keep target args rawMode
  | forwarded clear forwards => exact related.enter_folded target args clear forwards

local elab "machineReturnCall" : term => do
  Lean.mkConstWithLevelParams
    `BeamcProofs.Spec.FullMachine.returnCall

private theorem machine_return_keep (s : State World) (dst : Nat) (value : FullVal) :
    machineReturnCall s (.keep dst) value = .next [] (s.advance.withRegs (s.frame.regs.write dst value)) := rfl

private theorem machine_return_keep_many (s : State World) (dst : Nat) (value : FullVal) :
    machineReturnCall s (.keepMany [dst]) value =
      .next [] (s.advance.withRegs (s.frame.regs.write dst value)) := rfl

private theorem CallModes.returned {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {atInstruction raw folded : State World} {rawMode foldedMode : CallMode} {value : FullVal}
    (events : Trace) (modes : CallModes source raw.frame rawMode foldedMode)
    (related : States source raw folded)
    (origin : LiftGuard.sourceStep runtime source atInstruction =
      (machineReturnCall raw rawMode value).prepend events) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) atInstruction
      ((machineReturnCall folded foldedMode value).prepend events) := by
  cases modes with
  | same =>
    cases rawMode with
    | tail => exact return_progress events related origin
    | keep dst =>
      have equal := congrArg Frame.regs related.frame
      simp only [machine_return_keep, equal] at origin ⊢
      exact Results.matchProgress origin ((Results.next (related.advance.withRegs _)).prepend events)
    | keepMany dsts =>
      cases dsts with
      | nil => exact Match.of_stuck origin rfl
      | cons dst rest =>
        cases rest with
        | nil =>
          have equal := congrArg Frame.regs related.frame
          simp only [machine_return_keep_many, equal] at origin ⊢
          exact Results.matchProgress origin ((Results.next (related.advance.withRegs _)).prepend events)
        | cons => exact Match.of_stuck origin rfl
  | forwarded clear forwards =>
    let saved : Continuation := ⟨raw.advance.frame, 0, none, none⟩
    let ready : State World := { raw with stack := saved :: raw.stack }
    have related' : States source ready folded :=
      ⟨related.frame, related.process, .skip saved rfl rfl clear rfl forwards related.stack⟩
    exact return_progress events related' origin

private theorem resolved_matches {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {exports : Exports}
    {atInstruction raw folded : State World} {rawMode foldedMode : CallMode}
    (events : Trace) (modes : CallModes source raw.frame rawMode foldedMode)
    (related : States source raw folded) (module function : Nat) (values : List FullVal)
    (origin : LiftGuard.sourceStep runtime source atInstruction =
      (invokeResolved runtime exports raw module function values rawMode).prepend events) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) atInstruction
      ((invokeResolved runtime exports folded module function values foldedMode).prepend events) := by
  simp only [invokeResolved] at origin ⊢
  cases exported : exports module function values.length <;>
    simp only [exported] at origin
  case function pc =>
    exact Results.matchProgress origin ((modes.enter related ⟨module, pc⟩ values).prepend events)
  case undefined =>
    exact Results.matchProgress origin ((related.raise ⟨.error, .atom atomUndef, .nil⟩).prepend events)
  case builtin =>
    have effective : raw.currentModule = folded.currentModule :=
      congrArg (fun f : Frame => f.point.modAtom) related.frame
    rw [related.process, effective] at origin
    generalize call : runtime.callBif folded.process folded.currentModule module function values = result at origin ⊢
    obtain ⟨answer, process, ev⟩ := result
    dsimp only at origin ⊢
    cases answer with
    | returned value =>
      simp only [prepend_append] at origin ⊢
      exact CallModes.returned (raw := { raw with process }) (folded := { folded with process })
        (events ++ ev) modes (related.withProcess process) origin
    | raised exception =>
      exact Results.matchProgress origin ((((related.withProcess process).raise exception).prepend ev).prepend events)

private theorem localFun_matches {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {funs : FunEntries}
    {atInstruction raw folded : State World} {rawMode foldedMode : CallMode}
    (events : Trace) (modes : CallModes source raw.frame rawMode foldedMode)
    (related : States source raw folded) (funVal : FullVal) (module index arity : Nat)
    (captures values : List FullVal)
    (origin : LiftGuard.sourceStep runtime source atInstruction =
      (enterLocalFun runtime funs raw funVal module index arity captures values rawMode).prepend events) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) atInstruction
      ((enterLocalFun runtime funs folded funVal module index arity captures values foldedMode).prepend events) := by
  simp only [enterLocalFun] at origin ⊢
  by_cases arityOk : values.length = arity
  · simp only [arityOk, ne_eq, not_true_eq_false, ite_false] at origin ⊢
    cases resolved : funs module index with
    | none =>
      simp only [resolved] at origin ⊢
      exact Results.matchProgress origin ((related.raise _).prepend events)
    | some entry =>
      by_cases signature : entry.signature = ⟨arity, captures.length⟩
      · simp only [resolved, signature, ite_true] at origin ⊢
        exact Results.matchProgress origin ((modes.enter related ⟨module, entry.pc⟩ (values ++ captures)).prepend events)
      · simp only [resolved, signature, ↓reduceIte] at origin ⊢
        exact Results.matchProgress origin ((related.raise _).prepend events)
  · simp only [arityOk, ne_eq, not_false_eq_true, ↓reduceIte] at origin ⊢
    exact Results.matchProgress origin ((related.raise _).prepend events)

/-- An external call, `erlang:apply/2,3` unwrapping included: both sides unwrap alike. -/
private theorem export_matches {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {exports : Exports} {funs : FunEntries}
    {atInstruction raw folded : State World} {rawMode foldedMode : CallMode}
    (events : Trace) (modes : CallModes source raw.frame rawMode foldedMode)
    (related : States source raw folded) (module function : Nat) (values : List FullVal)
    (origin : LiftGuard.sourceStep runtime source atInstruction =
      (invokeExport runtime exports funs raw module function values rawMode).prepend events) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) atInstruction
      ((invokeExport runtime exports funs folded module function values foldedMode).prepend events) := by
  simp only [invokeExport] at origin ⊢
  cases applies : runtime.isApply module function values.length
  · simp only [applies, Bool.false_eq_true, ↓reduceIte] at origin ⊢
    exact resolved_matches events modes related module function values origin
  · simp only [applies, ↓reduceIte] at origin ⊢
    revert origin
    cases unwrapApply runtime module function values with
    | call m f xs evs cost =>
      intro origin
      obtain ⟨same, charged⟩ := related.charge runtime cost
      have chargedModes : CallModes source (raw.charge runtime cost).2.frame rawMode foldedMode := modes
      simp only [prepend_append] at origin ⊢
      rw [← same]
      exact resolved_matches _ chargedModes charged m f xs origin
    | localFun funVal m index arity captures xs evs cost =>
      intro origin
      obtain ⟨same, charged⟩ := related.charge runtime cost
      have chargedModes : CallModes source (raw.charge runtime cost).2.frame rawMode foldedMode := modes
      simp only [prepend_append] at origin ⊢
      rw [← same]
      exact localFun_matches _ chargedModes charged funVal m index arity captures xs origin
    | raise exc evs cost =>
      intro origin
      obtain ⟨same, charged⟩ := related.charge runtime cost
      simp only [prepend_append] at origin ⊢
      rw [← same]
      exact Results.matchProgress origin ((charged.raise exc).prepend _)

private theorem closure_matches {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {atInstruction raw folded : State World} {rawMode foldedMode : CallMode}
    (modes : CallModes source raw.frame rawMode foldedMode) (related : States source raw folded)
    (callee : FullVal) (values : List FullVal)
    (origin : LiftGuard.sourceStep runtime source atInstruction =
      callFun runtime source.tables.exports source.tables.funs raw callee values rawMode) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) atInstruction
      (callFun runtime source.tables.exports source.tables.funs folded callee values foldedMode) := by
  obtain ⟨same, charged⟩ := related.charge runtime 1
  have chargedModes : CallModes source (raw.charge runtime 1).2.frame rawMode foldedMode := modes
  simp only [callFun, same] at origin
  simp only [callFun]
  cases callee <;> try
    exact Results.matchProgress origin ((charged.raise _).prepend _)
  case fn ref captures =>
    cases ref with
    | legacy =>
      exact Results.matchProgress origin (((charged.raise _).prepend _).prepend _)
    | «local» module index arity =>
      by_cases arityOk : values.length = arity
      · simp only [arityOk, ne_eq, not_true_eq_false, ite_false] at origin ⊢
        cases resolved : source.tables.funs module index with
        | none =>
          simp only [resolved] at origin ⊢
          exact Results.matchProgress origin (((charged.raise _).prepend _).prepend _)
        | some entry =>
          by_cases signature : entry.signature = ⟨arity, captures.length⟩
          · simp only [resolved, signature, ite_true] at origin ⊢
            exact Results.matchProgress origin
              (((chargedModes.enter charged ⟨module, entry.pc⟩ (values ++ captures)).prepend _).prepend _)
          · simp only [resolved, signature, ↓reduceIte] at origin ⊢
            exact Results.matchProgress origin (((charged.raise _).prepend _).prepend _)
      · simp only [ite_eq_left arityOk] at origin ⊢
        exact Results.matchProgress origin (((charged.raise _).prepend _).prepend _)
    | exported module function arity =>
      by_cases arityOk : values.length = arity
      · simp only [arityOk, ite_true, prepend_append] at origin ⊢
        exact export_matches _ chargedModes charged module function values origin
      · simp only [ite_eq_right arityOk] at origin ⊢
        exact Results.matchProgress origin (((charged.raise _).prepend _).prepend _)

/-- Handler instructions read and modify the active frame. Only the
raising instructions consult the saved stack. -/
private inductive HandlerInstruction : FullBeam.Instr → Prop
  | tryEnter (slot target : Nat) : HandlerInstruction (.tryEnter slot target)
  | tryEnd (slot : Nat) : HandlerInstruction (.tryEnd slot)
  | tryCase (slot : Nat) : HandlerInstruction (.tryCase slot)
  | tryCaseEnd (operand : FullBeam.Src) : HandlerInstruction (.tryCaseEnd operand)
  | catchEnter (slot target : Nat) : HandlerInstruction (.catchEnter slot target)
  | catchEnd (slot : Nat) : HandlerInstruction (.catchEnd slot)
  | raise (cls : ExcClass) (reason trace : FullBeam.Src) : HandlerInstruction (.raise cls reason trace)

local elab "machinePopHandler" : term => do
  Lean.mkConstWithLevelParams
    `BeamcProofs.Spec.FullMachine.popHandler

private theorem pop_matches {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (slot : Nat) (kind : HandlerKind) :
    Results source (machinePopHandler raw slot kind) (machinePopHandler folded slot kind) := by
  have pops (s : State World) : machinePopHandler s slot kind =
      (match s.frame.handlers with
       | handler :: rest =>
         if handler.slot == slot && handler.kind == kind then
           .next [] { s.advance with frame := { s.advance.frame with handlers := rest } }
         else .stuck
       | [] => .stuck) := rfl
  simp only [pops, related.frame]
  cases folded.frame.handlers with
  | nil => exact .stuck
  | cons handler rest =>
    dsimp only
    split
    · exact .next ⟨by rw [related.advance.frame], related.process, related.stack⟩
    · exact .stuck

private theorem handler_results {source : LiftGuard.SourceProgram}
    {raw folded : State World} {ins : FullBeam.Instr} (related : States source raw folded)
    (runtime : Runtime World) (handler : HandlerInstruction ins) :
    Results source (FullBeam.exec runtime source.tables raw ins)
      (FullBeam.exec runtime source.tables folded ins) := by
  cases handler with
  | tryEnter slot target | catchEnter slot target =>
    exact .next ⟨by rw [related.frame, related.advance.frame],
      related.process, related.stack⟩
  | tryEnd slot => exact pop_matches related slot .tryHandler
  | tryCase slot =>
    simp only [FullBeam.exec, tryCase, related.frame]
    cases folded.frame.caught with
    | none => exact .stuck
    | some caught =>
      obtain ⟨handler, exception⟩ := caught
      dsimp only
      split
      · exact .next ⟨by rw [related.advance.frame], related.process, related.stack⟩
      · exact .stuck
  | tryCaseEnd operand =>
    simp only [FullBeam.exec, related.frame]
    cases operand.read folded.frame.regs with
    | none => exact .stuck
    | some value => exact related.raise _
  | catchEnd slot =>
    simp only [FullBeam.exec, catchEnd, related.frame]
    cases folded.frame.caught with
    | none => exact pop_matches related slot .catchHandler
    | some caught =>
      obtain ⟨handler, exception⟩ := caught
      dsimp only
      split
      · exact .next ⟨by rw [related.advance.frame], related.process, related.stack⟩
      · exact .stuck
  | raise cls reason trace =>
    simp only [FullBeam.exec, related.frame]
    cases reason.read folded.frame.regs <;> cases trace.read folded.frame.regs
    case some.some => exact related.raise _
    all_goals exact Results.stuck

private theorem wait_results {source : LiftGuard.SourceProgram} {raw folded : State World}
    (related : States source raw folded) (runtime : Runtime World) (resume : Nat) (time : FullVal) :
    Results source (waitTimeout runtime raw resume time) (waitTimeout runtime folded resume time) := by
  simp only [waitTimeout, related.process]
  cases timeoutValue runtime time with
  | none => exact related.raise _
  | some duration =>
    dsimp only
    split
    · exact related.jump runtime resume
    · split
      · exact .next ⟨related.advance.frame, rfl, related.stack⟩
      · cases waited : runtime.wait folded.process.world folded.process.pid duration with
        | mk outcome world =>
          have outcomeEq := congrArg Prod.fst waited
          have worldEq := congrArg Prod.snd waited
          rw [outcomeEq, worldEq]
          cases outcome with
          | arrived messages => exact ((related.withProcess _).jump runtime resume).prepend [_]
          | timedOut =>
            dsimp only
            by_cases valid : duration.isSome = true
            · simp only [ite_eq_left valid]
              exact .next (related.advance.withProcess _)
            · simp only [ite_eq_right valid]
              exact .blocked (related.withProcess _)
          | blocked => exact .blocked (related.withProcess _)

private theorem match_closure_execution {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {raw folded : State World} {fn : FullBeam.Src} {args : List FullBeam.Src}
    {rawMode foldedMode : CallMode} (related : States source raw folded)
    (modes : CallModes source raw.frame rawMode foldedMode)
    (origin : LiftGuard.sourceStep runtime source raw =
      FullBeam.exec runtime source.tables raw (.callFun fn args rawMode)) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) raw
      (FullBeam.exec runtime source.tables folded (.callFun fn args foldedMode)) := by
  simp only [FullBeam.exec, related.frame] at origin ⊢
  split
  · rename_i value values readFn readValues
    rw [readFn, readValues] at origin
    exact closure_matches modes related value values origin
  · rename_i unread
    refine Match.of_stuck ?_ rfl
    rw [origin]
    split
    · rename_i readFn readValues
      exact (unread _ _ readFn readValues).elim
    · rfl

private theorem tail_closure_step {runtime : Runtime World} {s : State World}
    {source : LiftGuard.SourceProgram}
    {fn : FullBeam.Src} {args : List FullBeam.Src}
    (fetched : source.fetch s.frame.point = some (.tailClosure fn args)) :
    LiftGuard.sourceStep runtime source s =
      FullBeam.exec runtime source.tables s
        (.callFun fn args (if s.frame.handlers.isEmpty then .tail else .keep 0)) := by
  cases source with
  | reference => simp [LiftGuard.SourceProgram.fetch, Option.map_eq_some_iff] at fetched
  | extended tables code =>
    change (code s.currentModule)[s.frame.point.pc]? = some (.tailClosure fn args) at fetched
    simp only [LiftGuard.sourceStep, LiftGuard.SourceProgram.tables, fetched]

private theorem folded_call_modes {runtime : Runtime World} {s : State World}
    {source : LiftGuard.SourceProgram} {selected : Point → Bool}
    {fn : FullBeam.Src} {args : List FullBeam.Src} {mode : CallMode}
    (fetched : source.fetch s.frame.point = some (.reference (.callFun fn args mode))) :
    ∃ chosen, CallModes source s.frame mode chosen ∧
      LiftGuard.sourceStep runtime (foldClosureTails selected source) s =
        FullBeam.exec runtime source.tables s (.callFun fn args chosen) := by
  have atFolded := folded_fetch (selected := selected) fetched
  have unchanged {old : CallMode}
      (fetch : (foldClosureTails selected source).fetch s.frame.point =
        some (.reference (.callFun fn args old))) :
      LiftGuard.sourceStep runtime (foldClosureTails selected source) s =
        FullBeam.exec runtime source.tables s (.callFun fn args old) :=
    LiftGuard.source_fetch_reference runtime _ _ fetch
  cases mode with
  | tail => exact ⟨.tail, .same _, unchanged atFolded⟩
  | keepMany dsts => exact ⟨.keepMany dsts, .same _, unchanged atFolded⟩
  | keep dst =>
    cases dst with
    | succ n => exact ⟨.keep (n + 1), .same _, unchanged atFolded⟩
    | zero =>
      by_cases folds : (selected s.frame.point &&
          forwardingReturn source { s.frame.point with pc := s.frame.point.pc + 1 }) = true
      · have step := tail_closure_step (runtime := runtime)
          (show (foldClosureTails selected source).fetch s.frame.point = some (.tailClosure fn args) from
            by simpa only [foldInstruction, ite_eq_left folds] using atFolded)
        by_cases clear : s.frame.handlers = []
        · exact ⟨.tail, .forwarded clear (Bool.and_eq_true_iff.mp folds).2,
            by simpa only [clear, List.isEmpty_nil, ite_true, foldClosureTails,
              LiftGuard.SourceProgram.tables] using step⟩
        · exact ⟨.keep 0, .same _, by simpa [clear, foldClosureTails, LiftGuard.SourceProgram.tables] using step⟩
      · exact ⟨.keep 0, .same _, unchanged (by simpa only [foldInstruction, ite_eq_right folds] using atFolded)⟩

/-- An absent or missing-closure source row is stuck. -/
private theorem source_fetch_stuck {runtime : Runtime World} {p : LiftGuard.SourceProgram}
    {s : State World}
    (fetched : p.fetch s.frame.point = none ∨ p.fetch s.frame.point = some .missingClosure) :
    LiftGuard.sourceStep runtime p s = .stuck := by
  cases p with
  | reference old =>
    cases atCode : (old.code s.frame.point.modAtom)[s.frame.point.pc]? with
    | none => simp only [LiftGuard.sourceStep, FullBeam.step, State.currentModule, atCode]
    | some ins => simp [LiftGuard.SourceProgram.fetch, atCode] at fetched
  | extended tables code =>
    change (code s.frame.point.modAtom)[s.frame.point.pc]? = none ∨
      (code s.frame.point.modAtom)[s.frame.point.pc]? = some .missingClosure at fetched
    rcases fetched with atCode | atCode <;>
      simp only [LiftGuard.sourceStep, State.currentModule, atCode]

theorem match_folded_progress {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {selected : Point → Bool} {raw folded : State World}
    (related : States source raw folded) :
    Match (LiftGuard.sourceStep runtime source) (States source (World := World)) raw
      (LiftGuard.sourceStep runtime (foldClosureTails selected source) folded) := by
  have fetchedRaw {ins} (fetched : source.fetch folded.frame.point = some ins) :
      source.fetch raw.frame.point = some ins := by rwa [related.frame]
  cases fetched : source.fetch folded.frame.point with
  | none =>
    have absent : (foldClosureTails selected source).fetch folded.frame.point = none := by
      cases source <;> simpa [foldClosureTails, LiftGuard.SourceProgram.fetch] using fetched
    simp only [foldClosureTails, LiftGuard.SourceProgram.fetch] at absent
    simp only [foldClosureTails, LiftGuard.sourceStep, State.currentModule, absent]
    exact Match.of_stuck (source_fetch_stuck (.inl (by rw [related.frame]; exact fetched))) rfl
  | some ins =>
    cases ins with
    | missingClosure =>
      have projected := folded_fetch (selected := selected) fetched
      change _ = some LiftGuard.SourceInstruction.missingClosure at projected
      simp only [foldClosureTails, LiftGuard.SourceProgram.fetch] at projected
      simp only [foldClosureTails, LiftGuard.sourceStep, State.currentModule, projected]
      exact Match.of_stuck (source_fetch_stuck (.inr (fetchedRaw fetched))) rfl
    | tailClosure fn args =>
      have projected := folded_fetch (selected := selected) fetched
      change _ = some (LiftGuard.SourceInstruction.tailClosure fn args) at projected
      have foldedStep := tail_closure_step (runtime := runtime) projected
      simp only [foldClosureTails, LiftGuard.SourceProgram.tables] at foldedStep
      change LiftGuard.sourceStep runtime (foldClosureTails selected source) folded =
        FullBeam.exec runtime source.tables folded
          (.callFun fn args (if folded.frame.handlers.isEmpty then .tail else .keep 0)) at foldedStep
      rw [foldedStep]
      have origin := tail_closure_step (runtime := runtime) (fetchedRaw fetched)
      have handlers := congrArg Frame.handlers related.frame
      rw [handlers] at origin
      exact match_closure_execution related (.same _) origin
    | data op =>
      have projected := folded_fetch (selected := selected) fetched
      rw [LiftGuard.source_fetch_data runtime _ _ projected]
      apply Results.matchProgress (LiftGuard.source_fetch_data runtime _ _ (fetchedRaw fetched))
      simp only [LiftGuard.SourceData.step, related.frame]
      cases (do
        let operands ← op.args.mapM (FullBeam.Src.read folded.frame.regs)
        let results ← op.op.eval operands
        folded.frame.regs.writeMany op.writes results) with
      | none => exact .stuck
      | some regs => exact .next (related.advance.withRegs regs)
    | select op =>
      have projected := folded_fetch (selected := selected) fetched
      rw [LiftGuard.source_fetch_select runtime _ _ projected]
      apply Results.matchProgress (LiftGuard.source_fetch_select runtime _ _ (fetchedRaw fetched))
      simp only [LiftGuard.SourceSelect.step, related.frame]
      cases op.operand.read folded.frame.regs <;> cases op.readCases folded.frame.regs
      case some.some => exact related.jump runtime _
      all_goals exact Results.stuck
    | trim op =>
      have projected := folded_fetch (selected := selected) fetched
      rw [LiftGuard.source_fetch_trim runtime _ _ projected]
      apply Results.matchProgress (LiftGuard.source_fetch_trim runtime _ _ (fetchedRaw fetched))
      simp only [LiftGuard.SourceTrim.step]
      exact .next ⟨congrArg op.shift related.advance.frame, related.advance.process, related.advance.stack⟩
    | raise op =>
      have projected := folded_fetch (selected := selected) fetched
      rw [LiftGuard.source_fetch_raise runtime _ _ projected]
      apply Results.matchProgress (LiftGuard.source_fetch_raise runtime _ _ (fetchedRaw fetched))
      simp only [LiftGuard.SourceRaise.step, related.frame]
      cases op.reason folded.frame.regs with
      | none => exact .stuck
      | some reason => exact related.raise _
    | guard op =>
      have projected := folded_fetch (selected := selected) fetched
      rw [LiftGuard.source_fetch_guard runtime _ _ projected]
      apply Results.matchProgress (LiftGuard.source_fetch_guard runtime _ _ (fetchedRaw fetched))
      simp only [LiftGuard.SourceGuard.step, related.frame]
      cases op.subject.read folded.frame.regs with
      | none => exact .stuck
      | some value =>
        dsimp only
        by_cases defined : op.guard.defined value = true
        swap
        · simp only [defined, Bool.false_eq_true, ↓reduceIte]
          exact .stuck
        simp only [defined, ↓reduceIte]
        by_cases passes : op.guard.test value = true
        · simp only [ite_eq_left passes]
          exact .next related.advance
        · simp only [ite_eq_right passes]
          exact related.jump runtime _
    | reference ins =>
      cases ins with
      | jump target =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        exact Results.matchProgress (LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched))
          (related.jump runtime _)
      | exec op args dsts fail =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        exact Results.matchProgress (LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched))
          (primitive_results related runtime _ _ _ _ _ _)
      | redsCheck cost =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        have origin := LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched)
        apply Results.matchProgress origin
        have ⟨events, charged⟩ := related.charge runtime cost
        change Results source (.next (raw.charge runtime cost).1 (raw.charge runtime cost).2.advance)
          (.next (folded.charge runtime cost).1 (folded.charge runtime cost).2.advance)
        rw [events]
        exact .next charged.advance
      | ret arg =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        have sourceStep := LiftGuard.source_fetch_reference runtime source raw (fetchedRaw fetched)
        simp only [FullBeam.exec] at sourceStep ⊢
        split
        · rename_i value read
          rw [related.frame, read] at sourceStep
          simpa only [prepend_empty] using
            return_progress [] related (by simpa only [prepend_empty] using sourceStep)
        · rename_i unread
          refine Match.of_stuck ?_ rfl
          rw [sourceStep, related.frame, unread]
      | callLocal target args mode =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        have sourceStep := LiftGuard.source_fetch_reference runtime source raw (fetchedRaw fetched)
        simp only [FullBeam.exec, related.frame] at sourceStep ⊢
        split
        · rename_i values read
          rw [read] at sourceStep
          obtain ⟨events, charged⟩ := related.charge runtime 1
          have points : (raw.charge runtime 1).2.currentModule =
              (folded.charge runtime 1).2.currentModule :=
            congrArg (fun f : Frame => f.point.modAtom) charged.frame
          apply Results.matchProgress sourceStep
          unfold callLocal
          dsimp only
          rw [events, points]
          exact (charged.enter_keep _ _ _).prepend _
        · rename_i unread
          refine Match.of_stuck ?_ rfl
          rw [sourceStep, unread]
      | callFun fn args mode =>
        obtain ⟨chosen, modes, targetStep⟩ := folded_call_modes (runtime := runtime)
          (selected := selected) fetched
        rw [targetStep]
        have origin := LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched)
        have relatedModes : CallModes source raw.frame mode chosen := by rw [related.frame]; exact modes
        exact match_closure_execution related relatedModes origin
      | callExt m f args mode =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        have origin := LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched)
        simp only [FullBeam.exec, related.frame] at origin ⊢
        split
        · rename_i values read
          rw [read] at origin
          obtain ⟨same, charged⟩ := related.charge runtime 1
          simp only [callExt, same] at origin
          exact export_matches _ (.same _) charged _ _ values origin
        · rename_i unread
          refine Match.of_stuck ?_ rfl
          rw [origin, unread]
      | apply m f args mode =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        have origin := LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched)
        simp only [FullBeam.exec, related.frame] at origin ⊢
        split
        · rename_i module function values readMod readFun readArgs
          rw [readMod, readFun, readArgs] at origin
          obtain ⟨same, charged⟩ := related.charge runtime 1
          simp only [FullMachine.apply, same] at origin
          simp only [FullMachine.apply]
          cases module <;> try exact Results.matchProgress origin ((charged.raise badarg).prepend _)
          case atom m =>
            cases function <;> try exact Results.matchProgress origin ((charged.raise badarg).prepend _)
            case atom f =>
              simp only [prepend_append] at origin ⊢
              exact export_matches _ (.same _) charged m f values origin
        · rename_i unread
          refine Match.of_stuck ?_ rfl
          rw [origin]
          split
          · rename_i readMod readFun readArgs
            exact (unread _ _ _ readMod readFun readArgs).elim
          · rfl
      | nifStart m f args =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        have origin := LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched)
        simp only [FullBeam.exec, related.frame, related.process, nifTarget] at origin ⊢
        split
        · rename_i loaded
          simp only [loaded, ↓reduceIte] at origin
          split
          · rename_i empty
            simp only [empty, ↓reduceIte] at origin
            split
            · rename_i values target read
              simp only [Option.some.injEq, Prod.mk.injEq] at target
              obtain ⟨rfl, rfl⟩ := target
              rw [read] at origin
              obtain ⟨same, charged⟩ := related.charge runtime 1
              simp only [nifCall, FullMachine.apply, same] at origin
              simp only [nifCall, FullMachine.apply]
              simp only [prepend_append] at origin ⊢
              exact export_matches _ (.same _) charged _ _ values origin
            · refine Match.of_stuck ?_ rfl
              first
              | (rw [origin]; split <;> simp_all)
              | simp_all
          · rename_i nonempty
            refine Match.of_stuck ?_ rfl
            first
            | simpa [nonempty] using origin
            | simp_all
        · rename_i loaded
          simp only [loaded, Bool.false_eq_true, ↓reduceIte] at origin
          exact Results.matchProgress origin (.next related.advance)
      | waitTimeout resume time =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        apply Results.matchProgress (LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched))
        simp only [FullBeam.exec, related.frame]
        split
        · exact wait_results related runtime _ _
        · exact .stuck
      | wait resume =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        apply Results.matchProgress (LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched))
        simp only [FullBeam.exec]
        exact wait_results related runtime _ _

      | tryEnter | tryEnd | tryCase | tryCaseEnd | catchEnter | catchEnd | raise =>
        have projected := folded_fetch (selected := selected) fetched
        rw [LiftGuard.source_fetch_reference runtime _ _ projected]
        apply Results.matchProgress (LiftGuard.source_fetch_reference runtime _ _ (fetchedRaw fetched))
        apply handler_results related runtime
        constructor

theorem match_folded_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {selected : Point → Bool} {raw folded : State World} (related : States source raw folded) :
    MatchStep (LiftGuard.sourceStep runtime source) (States source (World := World)) raw
      (LiftGuard.sourceStep runtime (foldClosureTails selected source) folded) :=
  (match_folded_progress (runtime := runtime) (selected := selected) related).toMatchStep

/-- All finite observations of a folded-source execution have a
corresponding original execution. Returns may consume zero or more
checked forwarding frames before the matching observable boundary. -/
theorem folded_trace_refines {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {selected : Point → Bool} (initial : State World) :
    BeamcProofs.Opt.FullPassSound.ObservableTraceRefines
      (fun events => ∃ fuel, (TracedStep.run
        (LiftGuard.sourceStep runtime (foldClosureTails selected source)) fuel initial).1 = events)
      (fun events => ∃ fuel, (TracedStep.run (LiftGuard.sourceStep runtime source) fuel initial).1 = events) := by
  open BeamcProofs.Opt.FullPassSound in
  have matchRun (fuel : Nat) (raw folded : State World)
      (related : States source raw folded) :
      ∃ total, eraseInternalEvents (TracedStep.run (LiftGuard.sourceStep runtime source) total raw).1 =
        eraseInternalEvents (TracedStep.run
          (LiftGuard.sourceStep runtime (foldClosureTails selected source)) fuel folded).1 := by
    induction fuel generalizing raw folded with
    | zero => exact ⟨0, rfl⟩
    | succ fuel ih =>
      have one := match_folded_progress (runtime := runtime) (selected := selected) related
      cases outcome : LiftGuard.sourceStep runtime (foldClosureTails selected source) folded with
      | stuck => exact ⟨0, by simp only [TracedStep.run, outcome]⟩
      | next observed targetNext =>
        rw [outcome] at one
        obtain ⟨_, actual, sourceNext, steps, events, next⟩ := one
        obtain ⟨rest, restEvents⟩ := ih sourceNext targetNext next
        obtain ⟨total, run⟩ := (segment_steps steps).run_before rest
        exact ⟨total, by simp only [TracedStep.run, outcome, run, eraseInternalEvents_append,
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
  obtain ⟨total, same⟩ := matchRun fuel initial initial (States.refl source initial)
  exact ⟨_, ⟨total, rfl⟩, same.trans ((congrArg _ run).trans projection)⟩

end BeamcProofs.Sim.BeamToSsa.LiftTailSource
