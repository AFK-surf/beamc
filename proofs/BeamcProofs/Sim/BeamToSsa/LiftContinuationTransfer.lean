import BeamcProofs.Sim.BeamToSsa.LiftOptimizedSavedUnwind

namespace BeamcProofs.Sim.BeamToSsa.LiftReachableFrames

open BeamcCore.Opt Spec FullMachine LiftMixed
open BeamcProofs.Opt.Extracted.ProgramSimulation (Relocation SameProcess Steps)

variable {World : Type} {core : ssa.SsaProgram} {Origin : Continuation → Continuation → Prop}
  {original program : LiftSsaExt.Program} {layouts : List Relocation}

/-- A pair keeps the same saved-frame history across returns and raises.
The active frames are checked by the instruction site at each step. -/
structure ContinuationStates (Origin : Continuation → Continuation → Prop)
    (original program : LiftSsaExt.Program) (layouts : List Relocation) (s t : State World) : Prop where
  saved : List.Forall₂ (SavedFramesAcross Origin original layouts program) s.stack t.stack
  process : SameProcess s.process t.process

inductive ContinuationAction
  | returning (value : FullVal)
  | raising (exception : Exception)

/-- Both sites consume the same stack relation. Returns use the original
emission witness, and raises use the handler part of that witness. -/
inductive ContinuationSite (core : ssa.SsaProgram) (Origin : Continuation → Continuation → Prop)
    (original program : LiftSsaExt.Program) (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (s t : State World) : ContinuationAction → Prop where
  | returning {operand : FullSsa.Operand} {value : FullVal}
      (initial : ∀ {left right}, Origin left right → SavedFramesAgree core original left right)
      (sourceAt : source.fetch s.frame.point = some (.reference (.ret (.reg 0))))
      (targetAt : program.fetch t.frame.point = some (.reference (.control (.retMany [operand]))))
      (sourceRead : s.frame.regs 0 = some value) (targetRead : operand.read t.frame.regs = some value)
      (nonempty : s.stack ≠ []) :
      ContinuationSite core Origin original program runtime source s t (.returning value)
  | raising {exc : Exception}
      (initial : ∀ {left right}, Origin left right → SavedCallProtection left right)
      (sourceStep : LiftGuard.sourceStep runtime source s = s.raise exc)
      (targetStep : LiftSsaExt.step runtime program t = t.raise exc)
      (sourceClear : s.frame.handlers = []) (targetClear : t.frame.handlers = []) :
      ContinuationSite core Origin original program runtime source s t (.raising exc)

/-- After a return the caller resumes with its result. After a raise there
is a precise saved-frame selection and a landing chain for that selection. -/
def AfterContinuation (core : ssa.SsaProgram) (Origin : Continuation → Continuation → Prop)
    (original program : LiftSsaExt.Program) (layouts : List Relocation)
    (s t s' t' : State World) : ContinuationAction → Prop
  | .returning value => ∃ sourceCaller sourceRest caller rest dst,
      s.stack = sourceCaller :: sourceRest ∧
      s' = ⟨withResult sourceCaller.frame 0 value, sourceRest, s.process⟩ ∧
      t.stack = caller :: rest ∧ caller.workerDsts.getD [caller.dst] = [dst] ∧
      t' = ⟨withResult (program.returnCaller caller).frame dst value, rest, t.process⟩ ∧
      ResumeAcross core s'.frame layouts t'.frame
  | .raising exc => ∃ index,
      UnwindLanding (SavedFramesAcross Origin original layouts program)
        s.stack t.stack s.process t.process exc [] index s' t' ∧
      ∀ {chosen : Continuation}, s.stack[index]? = some chosen →
        ∃ (first : Continuation) (handler : Handler) (slots : Nat → Option Nat),
          Origin chosen first ∧ first.frame.handlers = [handler] ∧
          LandingChain (LiftSsaExt.handlerLanding first.frame handler [] exc) layouts slots t'.frame

/-- An ordinary return consumes exactly one frame on each side. -/
theorem AfterContinuation.return_depth {s t s' t' : State World} {value : FullVal}
    (returned : AfterContinuation core Origin original program layouts s t s' t' (.returning value)) :
    s.stack.length = s'.stack.length + 1 ∧ t.stack.length = t'.stack.length + 1 := by
  obtain ⟨_, _, _, _, _, before, rest, target, _, resumed, _⟩ := returned
  rw [before, rest, target, resumed]
  exact ⟨rfl, rfl⟩

/-- Match one actual continuing return or unwind. In both cases the entire
remaining stack and the process relation are ready for another step. -/
theorem ContinuationSite.match_step {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {s t s' : State World} {trace : Trace} {action : ContinuationAction}
    (site : ContinuationSite core Origin original program runtime source s t action)
    (paired : ContinuationStates Origin original program layouts s t)
    (ran : LiftGuard.sourceStep runtime source s = .next trace s') :
    ∃ t', trace = [] ∧ LiftSsaExt.step runtime program t = .next [] t' ∧
      ContinuationStates Origin original program layouts s' t' ∧
      AfterContinuation core Origin original program layouts s t s' t' action := by
  cases site with
  | @returning operand value initial sourceAt targetAt sourceRead targetRead nonempty =>
    cases sourceStack : s.stack with
    | nil => exact (nonempty sourceStack).elim
    | cons left leftRest =>
      have saved := paired.saved
      rw [sourceStack] at saved
      cases targetStack : t.stack with
      | nil => rw [targetStack] at saved; cases saved
      | cons right rightRest =>
        rw [targetStack] at saved
        obtain ⟨head, suffix⟩ := List.forall₂_cons.mp saved
        obtain ⟨ordinary, slot, dst, destination, restored⟩ := (head.map_origin initial).resume
        have normalized : s.stack = ⟨left.frame, 0, none⟩ :: leftRest := by
          rw [sourceStack]
          cases left
          simp_all only
        obtain ⟨leftStep, rightStep⟩ := return_to_caller runtime source program s t sourceAt targetAt
          sourceRead targetRead normalized targetStack destination
        obtain ⟨rfl, rfl⟩ := TracedStep.next_deterministic ran leftStep
        exact ⟨_, rfl, rightStep, ⟨suffix, paired.process⟩, left, leftRest, right, rightRest, dst,
          sourceStack, rfl, targetStack, destination, rfl, restored value⟩
  | @raising exc initial sourceStep targetStep sourceClear targetClear =>
    obtain ⟨landed, index, unwound, matchLanding⟩ := SavedFramesAcross.unwind initial paired.saved
      sourceClear targetClear (sourceStep.symm.trans ran)
    have processes : SameProcess s'.process landed.process := by
      rw [matchLanding.sourceProcess, matchLanding.targetProcess]
      exact paired.process
    have silent := matchLanding.silent
    subst trace
    exact ⟨landed, rfl, targetStep.trans unwound,
      ⟨matchLanding.suffix, processes⟩, index, matchLanding, matchLanding.saved_landing⟩

/-- Identify the selected frame index from the known source and surviving
stack depths, independently of the optimizer's layout. -/
theorem UnwindLanding.index_of_depth {Agree : Continuation → Continuation → Prop} {left right : List Continuation}
    {leftProcess rightProcess : Process World} {exc : Exception} {trace : Trace} {index expected : Nat}
    {arrived targetArrival : State World}
    (landing : UnwindLanding Agree left right leftProcess rightProcess exc trace index arrived targetArrival)
    (depth : expected + 1 + arrived.stack.length = left.length) : index = expected := by
  have actual := landing.depth
  omega

/-- A silent prefix keeps the saved stack at every step. The two machines
can take different numbers of these steps before the next matched site. -/
inductive SavedStackSteps (step : State World → TracedStep (State World)) :
    State World → State World → Prop where
  | refl : SavedStackSteps step s s
  | next (run : step s = .next [] t) (stack : t.stack = s.stack)
      (rest : SavedStackSteps step t u) : SavedStackSteps step s u

theorem SavedStackSteps.steps {step : State World → TracedStep (State World)} {s t : State World}
    (ran : SavedStackSteps step s t) : Steps step s [] t := by
  induction ran with
  | refl => exact .refl _
  | next run _ _ rest => exact .next run rest

theorem SavedStackSteps.stack {step : State World → TracedStep (State World)} {s t : State World}
    (ran : SavedStackSteps step s t) : t.stack = s.stack := by
  induction ran with
  | refl => rfl
  | next _ step _ rest => exact rest.trans step

/-- A transfer guard is tied to these exact states and destinations. Its
frame certificate identifies where the target suffix begins. -/
structure GuardedContinuationStep (core : ssa.SsaProgram) (Origin : Continuation → Continuation → Prop)
    (original program : LiftSsaExt.Program) (layouts : List Relocation) (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (before after : State World × State World) (action : ContinuationAction) : Prop where
  site : ContinuationSite core Origin original program runtime source before.1 before.2 action
  sourceStep : LiftGuard.sourceStep runtime source before.1 = .next [] after.1
  destination : ∀ {next}, AfterContinuation core Origin original program layouts before.1 before.2 after.1 next action →
    next = after.2

/-- Each checked link retains the restored or unwound frames. -/
structure PairedContinuationStep (core : ssa.SsaProgram) (Origin : Continuation → Continuation → Prop)
    (original program : LiftSsaExt.Program) (layouts : List Relocation)
    (runtime : Runtime World) (source : LiftGuard.SourceProgram)
    (before after : State World × State World) (action : ContinuationAction) : Prop where
  sourceStep : LiftGuard.sourceStep runtime source before.1 = .next [] after.1
  targetStep : LiftSsaExt.step runtime program before.2 = .next [] after.2
  paired : ContinuationStates Origin original program layouts after.1 after.2
  frames : AfterContinuation core Origin original program layouts before.1 before.2 after.1 after.2 action

/-- A top-level return is checked at the actual BEAM and SSA instructions. -/
def TerminalReturnSite (source : LiftGuard.SourceProgram) (program : LiftSsaExt.Program)
    (current : State World × State World) (value : FullVal) : Prop :=
  ∃ operand : FullSsa.Operand,
    source.fetch current.1.frame.point = some (.reference (.ret (.reg 0))) ∧
    program.fetch current.2.frame.point = some (.reference (.control (.retMany [operand]))) ∧
    current.1.frame.regs 0 = some value ∧ operand.read current.2.frame.regs = some value ∧ current.1.stack = []

def TerminalReturns (source target : State World → TracedStep (State World))
    (current : State World × State World) (value : FullVal) : Prop :=
  source current.1 = .done [.evReturn value] (.returned value) ∧
  target current.2 = .done [.evReturn value] (.returned value)

/-- A finite chain fixes the exact boundaries between silent prefixes and
transfers. A terminal return is recorded as the last action when present. -/
inductive ContinuationChain
    (source target : State World → TracedStep (State World))
    (Transfer : (State World × State World) → (State World × State World) → ContinuationAction → Prop)
    (Return : (State World × State World) → FullVal → Prop) :
    (State World × State World) → (State World × State World) → List ContinuationAction → Option FullVal → Prop where
  | stop : ContinuationChain source target Transfer Return current current [] none
  | finish (returns : Return current value) :
      ContinuationChain source target Transfer Return current current [.returning value] (some value)
  | silent {before middle after : State World × State World}
      (left : SavedStackSteps source before.1 middle.1) (right : SavedStackSteps target before.2 middle.2)
      (process : SameProcess middle.1.process middle.2.process)
      (rest : ContinuationChain source target Transfer Return middle after actions result) :
      ContinuationChain source target Transfer Return before after actions result
  | transfer (step : Transfer before middle action)
      (rest : ContinuationChain source target Transfer Return middle after actions result) :
      ContinuationChain source target Transfer Return before after (action :: actions) result

/-- Concatenate chains at a continuing boundary, with the order of
transfers and the suffix's result recorded in the conclusion. -/
theorem ContinuationChain.append {source target : State World → TracedStep (State World)}
    {Transfer : (State World × State World) → (State World × State World) → ContinuationAction → Prop}
    {Return : (State World × State World) → FullVal → Prop}
    {before middle : State World × State World} {firstActions : List ContinuationAction} {firstResult : Option FullVal}
    (first : ContinuationChain source target Transfer Return before middle firstActions firstResult) :
    firstResult = none → ∀ {after restActions result},
      ContinuationChain source target Transfer Return middle after restActions result →
      ContinuationChain source target Transfer Return before after (firstActions ++ restActions) result := by
  induction first with
  | stop => intro _ _ _ _ suffix; exact suffix
  | finish _ => intro impossible; cases impossible
  | silent left right process _ ih => intro openEnd _ _ _ suffix; exact .silent left right process (ih openEnd suffix)
  | transfer step _ ih => intro openEnd _ _ _ suffix; exact .transfer step (ih openEnd suffix)

theorem ContinuationChain.terminal {source target : State World → TracedStep (State World)}
    {Transfer : (State World × State World) → (State World × State World) → ContinuationAction → Prop}
    {Return : (State World × State World) → FullVal → Prop}
    {before after : State World × State World} {actions : List ContinuationAction} {result : Option FullVal}
    (path : ContinuationChain source target Transfer Return before after actions result) :
    ∀ {value}, result = some value → Return after value := by
  induction path with
  | stop => intro _ impossible; cases impossible
  | finish returns =>
    intro _ same
    obtain rfl := Option.some.inj same
    exact returns
  | silent _ _ _ _ ih | transfer _ _ ih => exact ih

/-- Replay a concrete chain and keep the frame evidence at every transfer.
Each guard is required only at its own site, after the relevant prefixes. -/
theorem continuation_steps {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {before after : State World × State World} {actions : List ContinuationAction} {result : Option FullVal}
    (path : ContinuationChain (LiftGuard.sourceStep runtime source) (LiftSsaExt.step runtime program)
      (GuardedContinuationStep core Origin original program layouts runtime source) (TerminalReturnSite source program)
      before after actions result)
    (paired : ContinuationStates Origin original program layouts before.1 before.2) :
    Steps (LiftGuard.sourceStep runtime source) before.1 [] after.1 ∧
    Steps (LiftSsaExt.step runtime program) before.2 [] after.2 ∧
    ContinuationStates Origin original program layouts after.1 after.2 ∧
    ContinuationChain (LiftGuard.sourceStep runtime source) (LiftSsaExt.step runtime program)
      (PairedContinuationStep core Origin original program layouts runtime source)
      (TerminalReturns (LiftGuard.sourceStep runtime source) (LiftSsaExt.step runtime program))
      before after actions result := by
  induction path with
  | stop => exact ⟨.refl _, .refl _, paired, .stop⟩
  | finish site =>
    obtain ⟨_, sourceAt, targetAt, sourceRead, targetRead, empty⟩ := site
    have saved := paired.saved
    rw [empty] at saved
    have returns := LiftMixed.top_return runtime source program _ _ sourceAt targetAt sourceRead targetRead
      empty (List.forall₂_nil_left_iff.mp saved)
    exact ⟨.refl _, .refl _, paired, .finish returns⟩
  | silent left right process _ ih =>
    have saved := paired.saved
    rw [← left.stack, ← right.stack] at saved
    obtain ⟨s, t, final, suffix⟩ := ih ⟨saved, process⟩
    exact ⟨left.steps.append s, right.steps.append t, final, .silent left right process suffix⟩
  | transfer guard _ ih =>
    obtain ⟨next, _, targetRun, related, frame⟩ := guard.site.match_step paired guard.sourceStep
    have same := guard.destination frame
    rw [same] at related frame targetRun
    obtain ⟨s, t, final, suffix⟩ := ih related
    exact ⟨.next guard.sourceStep s, .next targetRun t, final,
      .transfer ⟨guard.sourceStep, targetRun, related, frame⟩ suffix⟩

end BeamcProofs.Sim.BeamToSsa.LiftReachableFrames
