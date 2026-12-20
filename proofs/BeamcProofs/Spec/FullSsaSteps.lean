import BeamcProofs.Spec.FullSsaExtTargets
/-!
# Machine steps of a full-form program, by row kind

The step classification of `FullSsa.step` for any program, including the extended rows of
`CoreToFullSsa.programExt` (`ExtBlock`) and installed exception handlers. It makes no claim
about which program produced the rows, so every consumer on the `programExt` domain can share
it: the register typing invariant, the `lower_rt` stages, the optimizer stage barriers and the
lifter adapters.

* `unwind_next` / `Unwound`: where a successful `unwind` lands: a handler of the raising frame,
  or the exception edge (`callHandler`) of a saved caller below frames without handlers.
* `ExtTransition` / `ext_transition_next`: every `.next` step is a local step of the active
  activation (same stack and module; `Block.isLocal` rows), an exception that left the activation
  (`raised`, with the raising state and exception: `RaisedFrom`), a direct call, a re-entry, an
  import, closure or apply call (`Invocation`, `ClosureInvocation`, `ApplyInvocation`, each with
  its raise branch), a return, or a protected call (`caughtCall`, with the inner call and the
  restored stack). The kinds are not exclusive: a raise that lands on a handler of the same frame
  keeps the stack and module, so it is a `localStep` and, as an unwind, also a `RaisedFrom`
  (`localOrRaised_exec` reports it as the former).
* `ext_step_blocked`: only a wait row blocks (a protected call never does).
-/

namespace BeamcProofs.Spec.FullSsa.Steps

open FullMachine

variable {World : Type}

/-- The rows that run inside the active activation: every row but the calls, returns, the
local re-entry, the protected call and `nif_start` (a loaded NIF's call leaves the activation). -/
def _root_.BeamcProofs.Spec.FullSsa.Block.isLocal : Block → Bool
  | .control (.callDirect ..) | .control (.reenterLocal ..) | .control (.callWorker ..)
  | .control (.callImport ..) | .control (.callClosure ..) | .control (.callApply ..)
  | .control (.ret ..) | .control (.retMany ..) | .ext (.caughtCall ..)
  | .ext (.nifStart ..) => false
  | _ => true

-- The row-kind proofs share one `repeat' first | …` closer list; not every closer fires in every row.
set_option linter.unusedTactic false

/-! ## Unwinding -/

/-- Landing on a handler of the raising frame. -/
def landHere (process : Process World) (exc : Exception) (frame : Frame) (stack : List Continuation)
    (handler : Handler) (handlers : List Handler) : State World :=
  let point : Point := { frame.point with pc := handler.target }
  ⟨{ frame with point, handlers, caught := some (handler, exc) }, stack, process⟩

/-- Landing on the exception edge of a saved caller. -/
def landCaller (process : Process World) (exc : Exception) (saved : Continuation)
    (rest : List Continuation) (handler : Handler) : State World :=
  let point : Point := { saved.frame.point with pc := handler.target }
  ⟨{ saved.frame with point, caught := some (handler, exc) }, rest, process⟩

/-- The states a successful `unwind` of `exc` from `frame` over `stack` lands in. -/
inductive Unwound (process : Process World) (exc : Exception) :
    Frame → List Continuation → State World → Prop where
  /-- A handler installed in the raising frame. -/
  | here {frame : Frame} {stack : List Continuation} {handler : Handler} {handlers : List Handler} :
      frame.handlers = handler :: handlers →
      Unwound process exc frame stack (landHere process exc frame stack handler handlers)
  /-- The exception edge of the first saved caller. -/
  | caller {frame : Frame} {saved : Continuation} {rest : List Continuation} {handler : Handler} :
      frame.handlers = [] → saved.callHandler = some handler →
      Unwound process exc frame (saved :: rest) (landCaller process exc saved rest handler)
  /-- A saved caller without an exception edge is popped. -/
  | pass {frame : Frame} {saved : Continuation} {rest : List Continuation} {after : State World} :
      frame.handlers = [] → saved.callHandler = none →
      Unwound process exc saved.frame rest after →
      Unwound process exc frame (saved :: rest) after

theorem unwind_next {process : Process World} {exc : Exception} :
    ∀ {frame : Frame} {stack : List Continuation} {trace : Trace} {after : State World},
      unwind process exc frame stack = .next trace after → trace = [] ∧ Unwound process exc frame stack after
  | frame, stack, trace, after, run => by
    unfold unwind at run
    cases found : frame.handlers with
    | cons handler handlers =>
      rw [found] at run
      obtain ⟨rfl, rfl⟩ := TracedStep.next.inj run
      exact ⟨rfl, .here found⟩
    | nil =>
      rw [found] at run
      cases stack with
      | nil => cases run
      | cons saved rest =>
        dsimp only at run
        cases edge : saved.callHandler with
        | some handler =>
          rw [edge] at run
          obtain ⟨rfl, rfl⟩ := TracedStep.next.inj run
          exact ⟨rfl, .caller found edge⟩
        | none =>
          rw [edge] at run
          obtain ⟨empty, landed⟩ := unwind_next run
          exact ⟨empty, .pass found edge landed⟩
termination_by _ stack => stack.length

/-- A raise that left the source of a step. `t` is the state at the raise: the step's frame and
stack, with the effects that preceded the raise (a charged reduction, a primitive's process
update); `exc` is the exception. The raise itself emits nothing, so the step's trace is the
trace of those effects. -/
def RaisedFrom (frame : Frame) (stack : List Continuation) (after : State World) : Prop :=
  ∃ (t : State World) (exc : Exception), t.frame = frame ∧ t.stack = stack ∧
    t.raise exc = .next [] after ∧ Unwound t.process exc frame stack after

theorem raisedFrom_of_raise {s after : State World} {exc : Exception} {trace : Trace}
    (run : s.raise exc = .next trace after) : trace = [] ∧ RaisedFrom s.frame s.stack after := by
  obtain ⟨empty, landed⟩ := unwind_next run
  subst empty
  exact ⟨rfl, s, exc, rfl, rfl, run, landed⟩

theorem RaisedFrom.of_raise {before s after : State World} {exc : Exception} {trace : Trace}
    (frame : s.frame = before.frame) (stack : s.stack = before.stack)
    (run : s.raise exc = .next trace after) : RaisedFrom before.frame before.stack after := by
  have raised := (raisedFrom_of_raise run).2
  rw [frame, stack] at raised
  exact raised

/-- Without a handler in the frame or an exception edge on the stack, an exception never lands. -/
theorem Unwound.false_of_clear {process : Process World} {exc : Exception} {frame : Frame}
    {stack : List Continuation} {after : State World} (landed : Unwound process exc frame stack after)
    (clear : frame.handlers = [])
    (saved : ∀ c ∈ stack, c.frame.handlers = [] ∧ c.callHandler = none) : False := by
  induction landed with
  | here found => rw [clear] at found; cases found
  | caller _ edge =>
    rw [(saved _ List.mem_cons_self).2] at edge
    cases edge
  | pass _ _ _ ih =>
    exact ih (saved _ List.mem_cons_self).1 (fun c member => saved c (List.mem_cons_of_mem _ member))

theorem RaisedFrom.false_of_clear {frame : Frame} {stack : List Continuation} {after : State World}
    (raised : RaisedFrom frame stack after) (clear : frame.handlers = [])
    (saved : ∀ c ∈ stack, c.frame.handlers = [] ∧ c.callHandler = none) : False := by
  obtain ⟨_, _, _, _, _, landed⟩ := raised
  exact landed.false_of_clear clear saved

/-! ## Rows of the active activation -/

/-- The outcome of a row of the active activation: a continuing step keeps the stack and
module, or an exception left the activation. -/
def LocalOrRaised (before : State World) : TracedStep (State World) → Prop
  | .next _ after =>
    (before.stack = after.stack ∧ before.currentModule = after.currentModule) ∨
      RaisedFrom before.frame before.stack after
  | _ => True

theorem LocalOrRaised.prepend {before : State World} {result : TracedStep (State World)}
    (known : LocalOrRaised before result) (trace : Trace) :
    LocalOrRaised before (result.prepend trace) := by
  cases result <;> exact known

/-- A step that, if it continues, keeps the stack and module. -/
def Stays (before : State World) : TracedStep (State World) → Prop
  | .next _ after => after.stack = before.stack ∧ after.currentModule = before.currentModule
  | _ => True

theorem Stays.prepend {before : State World} {result : TracedStep (State World)}
    (known : Stays before result) (trace : Trace) : Stays before (result.prepend trace) := by
  cases result <;> exact known

theorem stays_jump_of (runtime : Runtime World) {before : State World} (t : State World)
    (stack : t.stack = before.stack) (moduleEq : t.currentModule = before.currentModule) (target : Nat) :
    Stays before (jump runtime t target) := by
  cases run : jump runtime t target with
  | next trace after =>
    obtain ⟨-, stack', -, moduleEq'⟩ := jump_next run
    exact ⟨stack'.trans stack, moduleEq'.trans moduleEq⟩
  | _ => trivial

theorem Stays.localOrRaised {before : State World} {result : TracedStep (State World)}
    (known : Stays before result) : LocalOrRaised before result := by
  cases result with
  | next trace after => exact .inl ⟨known.1.symm, known.2.symm⟩
  | _ => trivial

theorem localOrRaised_jump_of (runtime : Runtime World) {before : State World} (t : State World)
    (stack : t.stack = before.stack) (moduleEq : t.currentModule = before.currentModule) (target : Nat) :
    LocalOrRaised before (jump runtime t target) := by
  cases run : jump runtime t target with
  | next trace after =>
    obtain ⟨-, stack', -, moduleEq'⟩ := jump_next run
    exact .inl ⟨(stack'.trans stack).symm, (moduleEq'.trans moduleEq).symm⟩
  | _ => trivial

theorem localOrRaised_raise_of {before : State World} (t : State World)
    (frame : t.frame = before.frame) (stack : t.stack = before.stack) (exc : Exception) :
    LocalOrRaised before (t.raise exc) := by
  cases run : t.raise exc with
  | next trace after => exact .inr (RaisedFrom.of_raise frame stack run)
  | _ => trivial

theorem localOrRaised_edge_of (runtime : Runtime World) {before : State World} (t : State World)
    (stack : t.stack = before.stack) (moduleEq : t.currentModule = before.currentModule) (edge : Edge) :
    LocalOrRaised before (execEdge runtime t edge) := by
  cases run : execEdge runtime t edge with
  | next trace after =>
    obtain ⟨-, stack', -, moduleEq'⟩ := execEdge_next run
    exact .inl ⟨(stack'.trans stack).symm, (moduleEq'.trans moduleEq).symm⟩
  | _ => trivial

theorem localOrRaised_waitTimeout (runtime : Runtime World) (before : State World)
    (resume : Nat) (timeout : FullVal) :
    LocalOrRaised before (waitTimeout runtime before resume timeout) := by
  unfold waitTimeout
  repeat' first
    | exact localOrRaised_raise_of _ rfl rfl _
    | exact localOrRaised_jump_of runtime _ rfl rfl resume
    | exact .inl ⟨rfl, rfl⟩
    | trivial
    | apply LocalOrRaised.prepend
    | dsimp (config := {failIfUnchanged := true}) only
    | split

/-- A wait with a valid timeout does not raise: it keeps the stack and module. -/
theorem waitTimeout_valid_stays {runtime : Runtime World} {s : State World} {resume : Nat}
    {timeout : FullVal} {duration : Option Nat}
    (valid : timeoutValue runtime timeout = some duration) :
    Stays s (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  rw [valid]
  repeat' first
    | exact stays_jump_of runtime _ rfl rfl resume
    | exact ⟨rfl, rfl⟩
    | trivial
    | apply Stays.prepend
    | dsimp (config := {failIfUnchanged := true}) only
    | split

theorem waitTimeout_valid_local {runtime : Runtime World} {s after : State World} {resume : Nat}
    {timeout : FullVal} {duration : Option Nat} {trace : Trace}
    (valid : timeoutValue runtime timeout = some duration)
    (run : waitTimeout runtime s resume timeout = .next trace after) :
    after.stack = s.stack ∧ after.currentModule = s.currentModule := by
  have known := waitTimeout_valid_stays (s := s) (resume := resume) valid
  rw [run] at known
  exact known

private theorem localOrRaised_execWait (runtime : Runtime World) (before : State World)
    (value : FullVal) (timedOut : Option Nat) (resume : Edge) :
    LocalOrRaised before (execWait runtime before value timedOut resume) := by
  unfold execWait
  have waited := localOrRaised_waitTimeout runtime before before.advance.frame.point.pc value
  cases run : waitTimeout runtime before before.advance.frame.point.pc value with
  | next trace next =>
    rw [run] at waited
    dsimp only
    cases valid : timeoutValue runtime value with
    | none => simpa only [valid, Option.isNone_none, ite_true] using waited
    | some duration =>
      obtain ⟨stack, moduleEq⟩ := waitTimeout_valid_local valid run
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      split
      · exact .inl ⟨stack.symm, moduleEq.symm⟩
      · apply LocalOrRaised.prepend
        cases stepped : execEdge runtime next resume with
        | next trace' after =>
          obtain ⟨-, stack', -, moduleEq'⟩ := execEdge_next stepped
          exact .inl ⟨stack.symm.trans stack'.symm, moduleEq.symm.trans moduleEq'.symm⟩
        | _ => trivial
  | _ => trivial

/-- Every row of the active activation (`Block.isLocal`) continues in it or raises out of it. -/
theorem localOrRaised_exec (runtime : Runtime World) (program : Program) (before : State World)
    {block : Block} (localBlock : Block.isLocal block = true) :
    LocalOrRaised before (exec runtime program before block) := by
  cases block with
  | prim body =>
    simp only [exec, execPrim]
    repeat' first
      | exact .inl ⟨rfl, rfl⟩
      | trivial
      | exact localOrRaised_jump_of runtime _ rfl rfl _
      | exact localOrRaised_raise_of _ rfl rfl _
      | apply LocalOrRaised.prepend
      | dsimp (config := {failIfUnchanged := true}) only
      | split
  | control term =>
    cases term <;> simp only [Block.isLocal, Bool.false_eq_true] at localBlock
    all_goals simp only [exec, execTerm]
    all_goals
      repeat' first
        | exact .inl ⟨rfl, rfl⟩
        | trivial
        | exact localOrRaised_jump_of runtime _ rfl rfl _
        | exact localOrRaised_raise_of _ rfl rfl _
        | exact localOrRaised_edge_of runtime _ rfl rfl _
        | exact localOrRaised_waitTimeout runtime before _ _
        | apply LocalOrRaised.prepend
        | unfold pushHandler
        | unfold tryEnd popHandler
        | unfold tryCase
        | unfold catchEnd popHandler
        | unfold tryCaseEnd
        | dsimp (config := {failIfUnchanged := true}) only
        | split
  | ext body =>
    cases body <;> simp only [Block.isLocal, Bool.false_eq_true] at localBlock
    all_goals simp only [exec, execExt]
    all_goals
      repeat' first
        | exact .inl ⟨rfl, rfl⟩
        | trivial
        | exact localOrRaised_jump_of runtime _ rfl rfl _
        | exact localOrRaised_raise_of _ rfl rfl _
        | exact localOrRaised_edge_of runtime _ rfl rfl _
        | exact localOrRaised_execWait runtime before _ _ _
        | apply LocalOrRaised.prepend
        | unfold execExtPrimitive
        | unfold exceptionEdge
        | dsimp (config := {failIfUnchanged := true}) only
        | split

/-! ## Calls -/

/-- An entered call carries no trace. -/
theorem enterCall_next_nil {s after : State World} {point : Point} {args : List FullVal}
    {mode : CallMode} {trace : Trace} (run : enterCall s point args mode = .next trace after) :
    enterCall s point args mode = .next [] after := by
  cases mode <;> simp_all [enterCall]

/-- A successful invocation of an export or builtin from `before` (`invokeResolved`): it enters the
function, writes a builtin's result into the caller, returns it through a builtin tail call, or
raises from `before`'s frame and stack (an undefined function, a builtin that raised). -/
inductive Invocation (runtime : Runtime World) (exports : Exports) (before : State World)
    (m n : Nat) (args : List FullVal) (mode : CallMode) : State World → Prop where
  | enter {pc : Nat} {trace : Trace} {after : State World} :
      exports m n args.length = .function pc →
      enterCall before ⟨m, pc⟩ args mode = .next trace after →
      Invocation runtime exports before m n args mode after
  | write {dst : Nat} {value : FullVal} {process : Process World} {event : Trace} :
      exports m n args.length = .builtin →
      runtime.callBif before.process before.currentModule m n args = (.returned value, process, event) →
      (mode = .keep dst ∨ mode = .keepMany [dst]) →
      Invocation runtime exports before m n args mode
        ({ before with process }.advance.withRegs (before.frame.regs.write dst value))
  | tail {value : FullVal} {process : Process World} {event : Trace} {trace : Trace}
      {after : State World} :
      exports m n args.length = .builtin →
      runtime.callBif before.process before.currentModule m n args = (.returned value, process, event) →
      mode = .tail →
      returnValues { before with process } [value] = .next trace after →
      Invocation runtime exports before m n args mode after
  | raised {after : State World} :
      RaisedFrom before.frame before.stack after →
      Invocation runtime exports before m n args mode after

theorem invokeResolved_next {runtime : Runtime World} {exports : Exports} {before after : State World}
    {m n : Nat} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (taken : invokeResolved runtime exports before m n args mode = .next trace after) :
    Invocation runtime exports before m n args mode after := by
  unfold invokeResolved at taken
  cases resolved : exports m n args.length <;> rw [resolved] at taken
  case function pc => exact .enter resolved taken
  case undefined => exact .raised (RaisedFrom.of_raise rfl rfl taken)
  case builtin =>
    cases called : runtime.callBif before.process before.currentModule m n args with
    | mk outcome rest =>
      obtain ⟨process, event⟩ := rest
      rw [called] at taken
      obtain ⟨_, inner⟩ := prepend_next taken
      cases outcome with
      | raised exc =>
        exact .raised (RaisedFrom.of_raise (s := { before with process }) rfl rfl inner)
      | returned value =>
        cases mode with
        | tail => exact .tail resolved called rfl inner
        | keep dst =>
          simp only [returnCall, TracedStep.next.injEq] at inner
          obtain ⟨-, rfl⟩ := inner
          exact .write resolved called (.inl rfl)
        | keepMany dsts =>
          rcases dsts with _ | ⟨dst, _ | ⟨other, rest⟩⟩
          · simp [returnCall] at inner
          · simp only [returnCall, TracedStep.next.injEq] at inner
            obtain ⟨-, rfl⟩ := inner
            exact .write resolved called (.inr rfl)
          · simp [returnCall] at inner

/-- A successful `M:F(Args)` call from `before` (`invokeExport`): not `erlang:apply/2,3`, the
export-table invocation from `before`; an `apply` that unwraps to `M':F'(Args')`, that
invocation from the state charged for the unwrapped levels; an `apply` of a local fun, its entry
from that state; or it raised from `before`'s frame and stack. -/
inductive ExtInvocation (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (before : State World) (m n : Nat) (args : List FullVal) (mode : CallMode) :
    State World → Prop where
  | resolved {after : State World} :
      runtime.isApply m n args.length = false →
      Invocation runtime exports before m n args mode after →
      ExtInvocation runtime exports funs before m n args mode after
  | unwrapped {m' n' : Nat} {args' : List FullVal} {evs : Trace} {cost : Nat} {after : State World} :
      runtime.isApply m n args.length = true →
      unwrapApply runtime m n args = .call m' n' args' evs cost →
      Invocation runtime exports (before.charge runtime cost).2 m' n' args' mode after →
      ExtInvocation runtime exports funs before m n args mode after
  | localFun {funVal : FullVal} {m' index arity : Nat} {captures args' : List FullVal} {evs : Trace}
      {cost : Nat} {trace : Trace} {after : State World} :
      runtime.isApply m n args.length = true →
      unwrapApply runtime m n args = .localFun funVal m' index arity captures args' evs cost →
      enterLocalFun runtime funs (before.charge runtime cost).2 funVal m' index arity captures args' mode =
        .next trace after →
      ExtInvocation runtime exports funs before m n args mode after
  | raised {after : State World} :
      RaisedFrom before.frame before.stack after →
      ExtInvocation runtime exports funs before m n args mode after

theorem invokeExport_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World} {m n : Nat} {args : List FullVal} {mode : CallMode}
    {trace : Trace} (taken : invokeExport runtime exports funs before m n args mode = .next trace after) :
    ExtInvocation runtime exports funs before m n args mode after := by
  unfold invokeExport at taken
  split at taken
  · rename_i isApp
    split at taken
    · rename_i unw
      obtain ⟨_, taken⟩ := prepend_next taken
      obtain ⟨_, taken⟩ := prepend_next taken
      exact .unwrapped isApp unw (invokeResolved_next taken)
    · rename_i unw
      obtain ⟨_, taken⟩ := prepend_next taken
      obtain ⟨_, taken⟩ := prepend_next taken
      exact .localFun isApp unw taken
    · obtain ⟨_, taken⟩ := prepend_next taken
      obtain ⟨_, taken⟩ := prepend_next taken
      exact .raised (RaisedFrom.of_raise (charge_state _ runtime _).1 (charge_state _ runtime _).2 taken)
  · rename_i notApp
    exact .resolved (by simpa using notApp) (invokeResolved_next taken)

/-- The charged state of a call has the frame and stack of the caller. -/
theorem charged_frame (runtime : Runtime World) (s : State World) :
    (s.charge runtime 1).2.frame = s.frame ∧ (s.charge runtime 1).2.stack = s.stack :=
  charge_state s runtime 1

/-- An import call runs the invocation from the charged state. -/
theorem callExt_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World} {m n : Nat} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (taken : callExt runtime exports funs before m n args mode = .next trace after) :
    ExtInvocation runtime exports funs (before.charge runtime 1).2 m n args mode after := by
  unfold callExt at taken
  split at taken
  rename_i tr next heq
  have same : (before.charge runtime 1).2 = next := by rw [heq]
  rw [same]
  obtain ⟨_, inner⟩ := prepend_next taken
  exact invokeExport_next inner

/-- A successful closure call from `before` (`callFun`, from the charged state `charged`): a local
closure enters its verified entry with the arguments and captures, an exported one invokes the
export, or the call raises (`badfun`, `badarity`, or inside the invocation). -/
inductive ClosureInvocation (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (charged : State World) (closure : FullVal) (args : List FullVal) (mode : CallMode) :
    State World → Prop where
  | localFunction {m index arity : Nat} {captures : List FullVal} {entry : LocalFunEntry}
      {trace : Trace} {after : State World} :
      closure = .fn (.local m index arity) captures →
      args.length = arity →
      funs m index = some entry →
      entry.signature = ⟨arity, captures.length⟩ →
      enterCall charged ⟨m, entry.pc⟩ (args ++ captures) mode = .next trace after →
      ClosureInvocation runtime exports funs charged closure args mode after
  | exported {m n : Nat} {captures : List FullVal} {after : State World} :
      closure = .fn (.exported m n args.length) captures →
      ExtInvocation runtime exports funs charged m n args mode after →
      ClosureInvocation runtime exports funs charged closure args mode after
  | raised {after : State World} :
      RaisedFrom charged.frame charged.stack after →
      ClosureInvocation runtime exports funs charged closure args mode after

theorem callFun_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World} {closure : FullVal} {args : List FullVal} {mode : CallMode}
    {trace : Trace}
    (taken : callFun runtime exports funs before closure args mode = .next trace after) :
    ClosureInvocation runtime exports funs (before.charge runtime 1).2 closure args mode after := by
  unfold callFun at taken
  split at taken
  rename_i tr next heq
  have same : (before.charge runtime 1).2 = next := by rw [heq]
  rw [same]
  obtain ⟨_, taken⟩ := prepend_next taken
  split at taken
  · obtain ⟨_, taken⟩ := prepend_next taken
    split at taken
    · -- a local closure
      split at taken
      · exact .raised (RaisedFrom.of_raise rfl rfl taken)
      · rename_i different
        split at taken
        · rename_i entry found
          split at taken
          · rename_i signature
            exact .localFunction rfl (by omega) found signature taken
          · exact .raised (RaisedFrom.of_raise rfl rfl taken)
        · exact .raised (RaisedFrom.of_raise rfl rfl taken)
    · -- an exported closure
      split at taken
      · rename_i matched
        exact .exported (by subst matched; rfl) (invokeExport_next taken)
      · exact .raised (RaisedFrom.of_raise rfl rfl taken)
    · exact .raised (RaisedFrom.of_raise rfl rfl taken)
  · exact .raised (RaisedFrom.of_raise rfl rfl taken)

/-- A successful apply from `before` (from the charged state `charged`): atoms invoke the export,
anything else raises `badarg`. -/
inductive ApplyInvocation (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (charged : State World) (modValue funValue : FullVal) (args : List FullVal) (mode : CallMode) :
    State World → Prop where
  | invoke {m n : Nat} {after : State World} :
      modValue = .atom m → funValue = .atom n →
      ExtInvocation runtime exports funs charged m n args mode after →
      ApplyInvocation runtime exports funs charged modValue funValue args mode after
  | raised {after : State World} :
      RaisedFrom charged.frame charged.stack after →
      ApplyInvocation runtime exports funs charged modValue funValue args mode after

theorem apply_next {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {before after : State World} {modValue funValue : FullVal} {args : List FullVal} {mode : CallMode}
    {trace : Trace}
    (taken : FullMachine.apply runtime exports funs before modValue funValue args mode = .next trace after) :
    ApplyInvocation runtime exports funs (before.charge runtime 1).2 modValue funValue args mode after := by
  unfold FullMachine.apply at taken
  split at taken
  rename_i tr next heq
  have same : (before.charge runtime 1).2 = next := by rw [heq]
  rw [same]
  obtain ⟨_, taken⟩ := prepend_next taken
  split at taken
  · obtain ⟨_, inner⟩ := prepend_next taken
    exact .invoke rfl rfl (invokeExport_next inner)
  · exact .raised (RaisedFrom.of_raise rfl rfl taken)

/-! ## Every step -/

/-- The saved callers of a protected call's callee, marked with the call's exception edge
(`finishCaughtCall`). -/
def markCaught (handler : Handler) (saved : Continuation) : Continuation :=
  { saved with frame := { saved.frame with handlers := [] }, callHandler := some handler }

/-- **The classification of a continuing step.** The kinds are not exclusive (see the module
documentation). -/
inductive ExtTransition (runtime : Runtime World) (program : Program)
    (before after : State World) : Prop where
  /-- A row of the active activation (`Block.isLocal`) that keeps the stack and module. -/
  | localStep {block : Block} {trace : Trace} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some block →
      Block.isLocal block = true →
      step runtime program before = .next trace after →
      before.stack = after.stack → before.currentModule = after.currentModule →
      ExtTransition runtime program before after
  /-- A row of the active activation whose exception left it. -/
  | raised {block : Block} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some block →
      Block.isLocal block = true →
      RaisedFrom before.frame before.stack after →
      ExtTransition runtime program before after
  /-- A direct or worker call of a function of the same module. -/
  | direct {term : Term} {pc : Nat} {args : List Operand} {mode : CallMode} {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term) →
      (term = .callDirect pc args mode ∨
        ∃ reps, term = .callWorker pc reps args mode ∧ CallRep.acceptsAll reps values = true) →
      args.mapM (Operand.read before.frame.regs) = some values →
      enterCall (before.charge runtime 1).2 ⟨before.currentModule, pc⟩ values mode = .next [] after →
      ExtTransition runtime program before after
  /-- A local re-entry: a fresh frame at `target` with the arguments, the stack kept. -/
  | reenter {target : Nat} {args : List Operand} {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? =
        some (.control (.reenterLocal target args)) →
      args.mapM (Operand.read before.frame.regs) = some values →
      after = { (before.charge runtime 1).2 with
        frame := ⟨⟨before.currentModule, target⟩, fun slot => values[slot]?, [], none⟩ } →
      ExtTransition runtime program before after
  /-- An import call. -/
  | importCall {m n : Nat} {args : List Operand} {mode : CallMode} {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? =
        some (.control (.callImport m n args mode)) →
      args.mapM (Operand.read before.frame.regs) = some values →
      ExtInvocation runtime program.exports program.funs (before.charge runtime 1).2 m n values mode after →
      ExtTransition runtime program before after
  /-- A closure call. -/
  | closureCall {closure : Operand} {args : List Operand} {mode : CallMode} {handle : FullVal}
      {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? =
        some (.control (.callClosure closure args mode)) →
      closure.read before.frame.regs = some handle →
      args.mapM (Operand.read before.frame.regs) = some values →
      ClosureInvocation runtime program.exports program.funs (before.charge runtime 1).2 handle values
        mode after →
      ExtTransition runtime program before after
  /-- A dynamic apply. -/
  | applyCall {m n : Operand} {args : List Operand} {mode : CallMode} {modValue funValue : FullVal}
      {values : List FullVal} :
      (program.blocks before.currentModule)[before.frame.point.pc]? =
        some (.control (.callApply m n args mode)) →
      m.read before.frame.regs = some modValue →
      n.read before.frame.regs = some funValue →
      args.mapM (Operand.read before.frame.regs) = some values →
      ApplyInvocation runtime program.exports program.funs (before.charge runtime 1).2 modValue funValue values mode
        after →
      ExtTransition runtime program before after
  /-- A return of the read values. -/
  | returned {term : Term} {operands : List Operand} {values : List FullVal} {trace : Trace} :
      (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term) →
      (term = .retMany operands ∨ ∃ operand, term = .ret operand ∧ operands = [operand]) →
      operands.mapM (Operand.read before.frame.regs) = some values →
      returnValues before values = .next trace after →
      ExtTransition runtime program before after
  /-- A protected call: the call runs from a frame holding only the call's handler and an empty
  stack, and the step restores the caller's stack below the callee's saved callers, marked with
  the call's exception edge. -/
  | caughtCall {call : Term} {handler : ExceptionTarget} {events : Trace} {next : State World} :
      (program.blocks before.currentModule)[before.frame.point.pc]? =
        some (.ext (.caughtCall call handler)) →
      before.frame.handlers = [] →
      call.protectable = true →
      execTerm runtime program
          { before with frame := { before.frame with handlers := [handler.handler] }, stack := [] } call =
        .next events next →
      after = ⟨{ next.frame with handlers := [] },
        next.stack.map (markCaught handler.handler) ++ before.stack, next.process⟩ →
      ExtTransition runtime program before after
  /-- A `nif_start` row: no NIF is loaded (the next row, the stack and module kept), or the loaded
  NIF's tail call (`nifCall`, an `apply` through `nifExports`) from a frame with no handler. -/
  | nifStart {modOp funOp arityOp : Operand} {args : List Operand} {writes : List Nat} {boxed : Bool} :
      (program.blocks before.currentModule)[before.frame.point.pc]? =
        some (.ext (.nifStart modOp funOp arityOp args writes boxed)) →
      (before.stack = after.stack ∧ before.currentModule = after.currentModule) ∨
        (before.frame.handlers = [] ∧ ∃ modAtom funAtom values,
          ApplyInvocation runtime nifExports nifFuns (before.charge runtime 1).2 (.atom modAtom) (.atom funAtom)
            values .tail after) →
      ExtTransition runtime program before after

private theorem local_call_enters {runtime : Runtime World} {before after : State World}
    {pc : Nat} {values : List FullVal} {mode : CallMode} {trace : Trace}
    (taken : callLocal runtime before pc values mode = .next trace after) :
    enterCall (before.charge runtime 1).2 ⟨before.currentModule, pc⟩ values mode = .next [] after := by
  cases mode <;> exact (TracedStep.next.inj taken).2 ▸ rfl

/-- The non-local control terms (calls, returns, re-entry) as `ExtTransition` kinds. -/
private theorem control_transition {runtime : Runtime World} {program : Program}
    {before after : State World} {trace : Trace} {term : Term}
    (fetched : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term))
    (nonLocal : Block.isLocal (.control term) = false)
    (taken : execTerm runtime program before term = .next trace after) :
    ExtTransition runtime program before after := by
  cases term <;> simp only [Block.isLocal, Bool.true_eq_false] at nonLocal
  all_goals rw [execTerm] at taken
  case callDirect pc args mode =>
    cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
    · cases taken
    · exact .direct fetched (.inl rfl) read (local_call_enters taken)
  case reenterLocal target args =>
    cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
    · cases taken
    · obtain ⟨-, rfl⟩ := TracedStep.next.inj taken
      exact .reenter fetched read rfl
  case callWorker pc reps args mode =>
    cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
    · cases taken
    · rename_i values
      change (if CallRep.acceptsAll reps values then _ else _) = TracedStep.next trace after at taken
      split at taken
      · rename_i accepted
        exact .direct fetched (.inr ⟨reps, rfl, accepted⟩) read (local_call_enters taken)
      · cases taken
  case callImport m n args mode =>
    cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
    · cases taken
    · exact .importCall fetched read (callExt_next taken)
  case callClosure closure args mode =>
    cases funRead : closure.read before.frame.regs <;> rw [funRead] at taken
    · cases taken
    · cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
      · cases taken
      · exact .closureCall fetched funRead read (callFun_next taken)
  case callApply modOperand funOperand args mode =>
    cases modRead : modOperand.read before.frame.regs <;> rw [modRead] at taken
    · cases taken
    · cases funRead : funOperand.read before.frame.regs <;> rw [funRead] at taken
      · cases taken
      · cases read : args.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
        · cases taken
        · exact .applyCall fetched modRead funRead read (apply_next taken)
  case ret operand =>
    cases read : operand.read before.frame.regs <;> rw [read] at taken
    · cases taken
    · exact .returned fetched (.inr ⟨operand, rfl, rfl⟩)
        (by simp only [List.mapM_cons, List.mapM_nil, read]; rfl) taken
  case retMany operands =>
    cases read : operands.mapM (Operand.read before.frame.regs) <;> rw [read] at taken
    · cases taken
    · exact .returned fetched (.inl rfl) read taken

theorem ext_transition_next {runtime : Runtime World} {program : Program}
    {before after : State World} {trace : Trace}
    (taken : step runtime program before = .next trace after) :
    ExtTransition runtime program before after := by
  cases fetched : (program.blocks before.currentModule)[before.frame.point.pc]? with
  | none => rw [step, fetched] at taken; cases taken
  | some block =>
    simp only [step, fetched] at taken
    cases localBlock : Block.isLocal block with
    | true =>
      have outcome := localOrRaised_exec runtime program before localBlock
      rw [taken] at outcome
      rcases outcome with ⟨stack, moduleEq⟩ | raised
      · exact .localStep fetched localBlock (by simp only [step, fetched]; exact taken) stack moduleEq
      · exact .raised fetched localBlock raised
    | false =>
      cases block with
      | prim body => simp [Block.isLocal] at localBlock
      | control term => exact control_transition fetched localBlock taken
      | ext body =>
        cases body <;> simp only [Block.isLocal, reduceCtorEq] at localBlock
        case nifStart =>
          simp only [exec, execExt] at taken
          refine .nifStart fetched ?_
          rcases execNifStart_next taken with ⟨-, regs, -, rfl⟩ | ⟨empty, modAtom, funAtom, values, call⟩
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr ⟨empty, modAtom, funAtom, values, apply_next call⟩
        rename_i call handler
        simp only [exec, execExt] at taken
        split at taken
        · cases taken
        · rename_i guard
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at guard
          have empty : before.frame.handlers = [] := by
            simpa [List.isEmpty_iff] using guard.1
          cases inner : execTerm runtime program
              { before with frame := { before.frame with handlers := [handler.handler] }, stack := [] }
              call with
          | next events next =>
            rw [inner] at taken
            simp only [finishCaughtCall, TracedStep.next.injEq] at taken
            obtain ⟨-, rfl⟩ := taken
            exact .caughtCall fetched empty guard.2 inner rfl
          | _ => rw [inner] at taken; cases taken

/-! ## Blocking steps -/

/-- A step that does not block. -/
def NoBlock : TracedStep (State World) → Prop
  | .blocked .. => False
  | _ => True

theorem NoBlock.prepend {result : TracedStep (State World)} (known : NoBlock result) (trace : Trace) :
    NoBlock (result.prepend trace) := by
  cases result <;> exact known

theorem noBlock_unwind (process : Process World) (exc : Exception) :
    ∀ (frame : Frame) (stack : List Continuation), NoBlock (unwind process exc frame stack)
  | frame, stack => by
    unfold unwind
    split
    · trivial
    · split
      · trivial
      · split
        · trivial
        · exact noBlock_unwind process exc _ _
termination_by _ stack => stack.length

theorem noBlock_raise (s : State World) (exc : Exception) : NoBlock (s.raise exc) :=
  noBlock_unwind _ _ _ _

theorem noBlock_jump (runtime : Runtime World) (s : State World) (target : Nat) :
    NoBlock (jump runtime s target) := by
  unfold jump
  split <;> trivial

theorem noBlock_returnValues (s : State World) (values : List FullVal) :
    NoBlock (returnValues s values) := by
  unfold returnValues
  split <;> split <;> trivial

theorem noBlock_invokeExport (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (m n : Nat) (args : List FullVal) (mode : CallMode) :
    NoBlock (invokeExport runtime exports funs s m n args mode) := by
  unfold invokeExport invokeResolved enterLocalFun
  repeat' first
    | trivial
    | exact noBlock_raise _ _
    | exact noBlock_returnValues _ _
    | apply NoBlock.prepend
    | unfold returnCall returnValue
    | unfold enterCall
    | dsimp (config := {failIfUnchanged := true}) only
    | split

/-- Every control term other than a wait continues, ends or is stuck, without blocking. -/
theorem noBlock_execTerm (runtime : Runtime World) (p : Program) (s : State World) {term : Term}
    (notWait : ∀ resume timeout, term ≠ .recvWait resume timeout)
    (notForever : ∀ resume, term ≠ .recvWaitForever resume) :
    NoBlock (execTerm runtime p s term) := by
  cases term
  case recvWait resume timeout => exact (notWait resume timeout rfl).elim
  case recvWaitForever resume => exact (notForever resume rfl).elim
  all_goals simp only [execTerm]
  all_goals
    repeat' first
      | trivial
      | exact noBlock_raise _ _
      | exact noBlock_jump _ _ _
      | exact noBlock_returnValues _ _
      | exact noBlock_invokeExport _ _ _ _ _ _ _ _
      | apply NoBlock.prepend
      | unfold execEdge
      | unfold callLocal callExt
      | unfold FullMachine.apply
      | unfold callFun
      | unfold returnValue
      | unfold pushHandler
      | unfold tryEnd popHandler
      | unfold tryCase
      | unfold catchEnd popHandler
      | unfold tryCaseEnd
      | unfold enterCall
      | dsimp (config := {failIfUnchanged := true}) only
      | split

/-- The rows that can block: the waits. -/
def WaitRow : Block → Prop
  | .control (.recvWait ..) | .control (.recvWaitForever ..) | .ext (.recvWait ..)
  | .ext (.recvWaitForever ..) => True
  | _ => False

/-- **Only a wait row blocks.** -/
theorem ext_step_blocked {runtime : Runtime World} {program : Program}
    {before after : State World} {trace : Trace}
    (taken : step runtime program before = .blocked trace after) :
    ∃ block, (program.blocks before.currentModule)[before.frame.point.pc]? = some block ∧ WaitRow block := by
  cases fetched : (program.blocks before.currentModule)[before.frame.point.pc]? with
  | none => rw [step, fetched] at taken; cases taken
  | some block =>
    refine ⟨block, rfl, ?_⟩
    simp only [step, fetched] at taken
    have never (result : TracedStep (State World)) (known : NoBlock result)
        (equal : result = .blocked trace after) : False := by
      rw [equal] at known
      exact known
    cases block with
    | prim body =>
      refine never _ ?_ taken
      simp only [exec, execPrim]
      repeat' first
        | trivial
        | exact noBlock_raise _ _
        | exact noBlock_jump _ _ _
        | apply NoBlock.prepend
        | dsimp (config := {failIfUnchanged := true}) only
        | split
    | control term =>
      change execTerm runtime program before term = .blocked trace after at taken
      cases term
      case recvWait => trivial
      case recvWaitForever => trivial
      all_goals
        exact never _ (noBlock_execTerm runtime program before (by intro _ _ impossible; cases impossible)
          (by intro _ impossible; cases impossible)) taken
    | ext body =>
      cases body
      case recvWait => trivial
      case recvWaitForever => trivial
      case caughtCall call handler =>
        refine never _ ?_ taken
        simp only [exec, execExt]
        split
        · trivial
        · rename_i guard
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at guard
          have known := noBlock_execTerm runtime program
            { before with frame := { before.frame with handlers := [handler.handler] }, stack := [] }
            (term := call) (by
              intro resume timeout equal
              have prot := guard.2
              rw [equal] at prot
              simp [Term.protectable] at prot) (by
              intro resume equal
              have prot := guard.2
              rw [equal] at prot
              simp [Term.protectable] at prot)
          cases inner : execTerm runtime program
              { before with frame := { before.frame with handlers := [handler.handler] }, stack := [] } call
          all_goals rw [inner] at known
          all_goals simp only [finishCaughtCall]
          all_goals exact known
      case nifStart =>
        refine never _ ?_ taken
        simp only [exec, execExt]
        unfold execNifStart
        repeat' first
          | trivial
          | (rw [nifCall_eq_execTerm runtime program]
             exact noBlock_execTerm _ _ _ (by intro _ _ impossible; cases impossible)
               (by intro _ impossible; cases impossible))
          | split
      all_goals refine never _ ?_ taken
      all_goals simp only [exec, execExt]
      all_goals
        repeat' first
          | trivial
          | exact noBlock_raise _ _
          | exact noBlock_jump _ _ _
          | apply NoBlock.prepend
          | unfold execExtPrimitive
          | unfold exceptionEdge
          | unfold execEdge
          | dsimp (config := {failIfUnchanged := true}) only
          | split

end BeamcProofs.Spec.FullSsa.Steps
