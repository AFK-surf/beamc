import BeamcProofs.Spec.FullSsaSteps

/-!
# How a continuing step changes the stack

Every continuing step of a full-form program (extended rows and handlers included) either keeps
the stack, saves the stepping frame as one new caller resumed at its next row, or resumes the
`k`-th saved caller: at its saved point, at its call's exception edge, or at a handler of its
frame (`StackShape`, `step_stackShape`). A stack invariant over reachable states then only has to
rule out or follow the `push` case: a program none of whose rows saves a return point keeps the
empty stack of its entry, and a frame-relocation invariant reduces to where each landing point is.
-/

namespace BeamcProofs.Spec.FullSsa.Steps

open FullMachine

variable {World : Type}

/-- Where a resumed caller `caller` continues. -/
def ResumesAt (caller : Continuation) (point : Point) : Prop :=
  point.modAtom = caller.frame.point.modAtom ∧
    (point.pc = caller.frame.point.pc ∨
      (∃ handler, caller.callHandler = some handler ∧ point.pc = handler.target) ∨
      ∃ handler ∈ caller.frame.handlers, point.pc = handler.target)

/-- The three stack shapes of a continuing step. -/
inductive StackShape (s s' : State World) : Prop
  /-- The stack is kept (a row of the activation, a handler of its frame, re-entry, a tail call,
  a builtin call returning in place, a protected call that did not save a caller). -/
  | level : s'.stack = s.stack → StackShape s s'
  /-- The stepping frame is saved, to resume at its next row. -/
  | push (caller : Continuation) : s'.stack = caller :: s.stack →
      caller.frame.point = ⟨s.currentModule, s.frame.point.pc + 1⟩ → StackShape s s'
  /-- The `k`-th saved caller resumes. -/
  | pop (k : Nat) (caller : Continuation) : s.stack.drop k = caller :: s'.stack →
      ResumesAt caller s'.frame.point → StackShape s s'

/-- An unwinding lands on a handler of the raising frame, keeping the stack, or resumes a saved
caller. -/
theorem Unwound.shape {process : Process World} {exc : Exception} :
    ∀ {frame : Frame} {stack : List Continuation} {after : State World},
      Unwound process exc frame stack after →
      (after.stack = stack ∧ after.frame.point.modAtom = frame.point.modAtom ∧
          ∃ handler ∈ frame.handlers, after.frame.point.pc = handler.target) ∨
        ∃ k caller, stack.drop k = caller :: after.stack ∧ ResumesAt caller after.frame.point
  | _, _, _, .here installed => by
    refine .inl ⟨rfl, rfl, _, ?_, rfl⟩
    rw [installed]
    exact List.mem_cons_self
  | _, _, _, .caller _ edge =>
    .inr ⟨0, _, rfl, rfl, .inr (.inl ⟨_, edge, rfl⟩)⟩
  | _, _, _, .pass (saved := saved) _ _ inner => by
    rcases Unwound.shape inner with ⟨level, modAtom, handler, installed, landed⟩ |
        ⟨k, caller, dropped, resumes⟩
    · exact .inr ⟨0, saved, by simp [level], modAtom, .inr (.inr ⟨handler, installed, landed⟩)⟩
    · exact .inr ⟨k + 1, caller, by simpa using dropped, resumes⟩

/-! ## The shapes of the machine operations -/

/-- A shape of a charged state (same frame and stack) is a shape of the state. -/
theorem StackShape.of_charged {s c s' : State World} (frame : c.frame = s.frame)
    (stack : c.stack = s.stack) (shape : StackShape c s') : StackShape s s' := by
  cases shape with
  | level kept => exact .level (kept.trans stack)
  | push caller saved point =>
    refine .push caller (stack ▸ saved) ?_
    rw [point]
    simp only [State.currentModule, frame]
  | pop k caller dropped resumes => exact .pop k caller (stack ▸ dropped) resumes

theorem enterCall_shape {c after : State World} {point : Point} {args : List FullVal}
    {mode : CallMode} {trace : Trace} (run : enterCall c point args mode = .next trace after) :
    StackShape c after := by
  unfold enterCall at run
  obtain ⟨-, rfl⟩ := TracedStep.next.inj run
  cases mode with
  | tail => exact .level rfl
  | keep dst => exact .push _ rfl rfl
  | keepMany dsts => exact .push _ rfl rfl

theorem returnValues_shape {s after : State World} {values : List FullVal} {trace : Trace}
    (run : returnValues s values = .next trace after) : StackShape s after := by
  unfold returnValues at run
  cases stack : s.stack with
  | nil =>
    simp only [stack] at run
    split at run <;> cases run
  | cons caller rest =>
    simp only [stack] at run
    split at run
    · obtain ⟨-, rfl⟩ := TracedStep.next.inj run
      exact .pop 0 caller (by rw [stack]; rfl) ⟨rfl, .inl rfl⟩
    · cases run

theorem RaisedFrom.shape {s after : State World} (raised : RaisedFrom s.frame s.stack after) :
    StackShape s after := by
  obtain ⟨_, _, -, -, -, landed⟩ := raised
  rcases Unwound.shape landed with ⟨kept, -, -⟩ | ⟨k, caller, dropped, resumes⟩
  · exact .level kept
  · exact .pop k caller dropped resumes

theorem Invocation.shape {runtime : Runtime World} {exports : Exports} {c after : State World}
    {m n : Nat} {args : List FullVal} {mode : CallMode}
    (invocation : Invocation runtime exports c m n args mode after) : StackShape c after := by
  cases invocation with
  | enter _ run => exact enterCall_shape run
  | write _ _ _ => exact .level rfl
  | tail _ _ _ run =>
    have shape := returnValues_shape run
    refine StackShape.of_charged ?_ ?_ shape <;> rfl
  | raised raised => exact RaisedFrom.shape raised

theorem enterLocalFun_shape {runtime : Runtime World} {funs : FunEntries} {c after : State World} {funVal : FullVal}
    {m index arity : Nat} {captures args : List FullVal} {mode : CallMode} {trace : Trace}
    (run : enterLocalFun runtime funs c funVal m index arity captures args mode = .next trace after) :
    StackShape c after := by
  unfold enterLocalFun at run
  split at run
  · exact RaisedFrom.shape (RaisedFrom.of_raise rfl rfl run)
  · split at run
    · split at run
      · exact enterCall_shape run
      · exact RaisedFrom.shape (RaisedFrom.of_raise rfl rfl run)
    · exact RaisedFrom.shape (RaisedFrom.of_raise rfl rfl run)

theorem ExtInvocation.shape {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {c after : State World} {m n : Nat} {args : List FullVal} {mode : CallMode}
    (invocation : ExtInvocation runtime exports funs c m n args mode after) : StackShape c after := by
  cases invocation with
  | resolved _ inner => exact inner.shape
  | unwrapped _ _ inner =>
    exact StackShape.of_charged (charge_state _ runtime _).1 (charge_state _ runtime _).2 inner.shape
  | localFun _ _ run =>
    exact StackShape.of_charged (charge_state _ runtime _).1 (charge_state _ runtime _).2
      (enterLocalFun_shape run)
  | raised raised => exact RaisedFrom.shape raised

theorem ClosureInvocation.shape {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {c after : State World} {closure : FullVal} {args : List FullVal} {mode : CallMode}
    (invocation : ClosureInvocation runtime exports funs c closure args mode after) :
    StackShape c after := by
  cases invocation with
  | localFunction _ _ _ _ run => exact enterCall_shape run
  | exported _ inner => exact inner.shape
  | raised raised => exact RaisedFrom.shape raised

theorem ApplyInvocation.shape {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {c after : State World} {modValue funValue : FullVal} {args : List FullVal} {mode : CallMode}
    (invocation : ApplyInvocation runtime exports funs c modValue funValue args mode after) :
    StackShape c after := by
  cases invocation with
  | invoke _ _ inner => exact inner.shape
  | raised raised => exact RaisedFrom.shape raised

theorem callLocal_shape {runtime : Runtime World} {s after : State World} {pc : Nat}
    {values : List FullVal} {mode : CallMode} {trace : Trace}
    (run : callLocal runtime s pc values mode = .next trace after) : StackShape s after := by
  unfold callLocal at run
  split at run
  rename_i tr next heq
  have same : (s.charge runtime 1).2 = next := by rw [heq]
  obtain ⟨_, inner⟩ := prepend_next run
  have charged := charge_state s runtime 1
  rw [same] at charged
  exact StackShape.of_charged charged.1 charged.2 (enterCall_shape inner)

/-- The call term a protected call runs. -/
theorem execTerm_call_shape {runtime : Runtime World} {p : Program} {s next : State World}
    {call : Term} {events : Trace} (protect : call.protectable = true)
    (run : execTerm runtime p s call = .next events next) : StackShape s next := by
  have charged := charge_state s runtime 1
  cases call with
  | callDirect target args mode =>
    simp only [execTerm] at run
    split at run
    · exact callLocal_shape run
    · cases run
  | callWorker target params args mode =>
    simp only [execTerm] at run
    split at run
    · split at run
      · exact callLocal_shape run
      · cases run
    · cases run
  | callImport m n args mode =>
    simp only [execTerm] at run
    split at run
    · exact StackShape.of_charged charged.1 charged.2 (callExt_next run).shape
    · cases run
  | callClosure closure args mode =>
    simp only [execTerm] at run
    split at run
    · exact StackShape.of_charged charged.1 charged.2 (callFun_next run).shape
    · cases run
  | callApply modOperand funOperand args mode =>
    simp only [execTerm] at run
    split at run
    · exact StackShape.of_charged charged.1 charged.2 (apply_next run).shape
    · cases run
  | _ => simp [Term.protectable] at protect

/-! ## Every step -/

/-- **The stack shape of every continuing step.** -/
theorem step_stackShape {runtime : Runtime World} {p : Program} {s s' : State World}
    {trace : Trace} (taken : FullSsa.step runtime p s = .next trace s') : StackShape s s' := by
  have charged := charge_state s runtime 1
  cases ext_transition_next taken with
  | localStep _ _ _ stack _ => exact .level stack.symm
  | raised _ _ raised => exact RaisedFrom.shape raised
  | direct _ _ _ enter => exact StackShape.of_charged charged.1 charged.2 (enterCall_shape enter)
  | reenter _ _ after =>
    subst after
    exact .level charged.2
  | importCall _ _ invocation => exact StackShape.of_charged charged.1 charged.2 invocation.shape
  | closureCall _ _ _ invocation => exact StackShape.of_charged charged.1 charged.2 invocation.shape
  | applyCall _ _ _ _ invocation => exact StackShape.of_charged charged.1 charged.2 invocation.shape
  | returned _ _ _ run => exact returnValues_shape run
  | nifStart _ outcome =>
    rcases outcome with ⟨stack, -⟩ | ⟨-, _, _, _, invocation⟩
    · exact .level stack.symm
    · exact StackShape.of_charged charged.1 charged.2 invocation.shape
  | caughtCall fetched empty protect inner after =>
    rename_i call handler events next
    subst after
    rcases execTerm_call_shape protect inner with kept | ⟨caller, saved, point⟩ |
        ⟨k, caller, dropped, -⟩
    · refine .level ?_
      simp only [kept, List.map_nil, List.nil_append]
    · refine .push (markCaught handler.handler caller) ?_ ?_
      · simp only [saved, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      · simpa only [markCaught, State.currentModule] using point
    · simp only [List.drop_nil, reduceCtorEq] at dropped

end BeamcProofs.Spec.FullSsa.Steps
