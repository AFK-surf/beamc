import BeamcProofs.Spec.FullSsaSpec

/-!
# Local successors of extended rows

A step of an extended row that stays in the same frame, keeps the call
stack and keeps the handler stack continues at one of the row's `targets`.
Steps that unwind to a handler, enter a callee or return change the stack
or the handlers, so the statement leaves them to the frame semantics.
-/

namespace BeamcProofs.Spec.FullSsa

open FullMachine

theorem jump_next {runtime : Runtime World} {s t : State World} {target : Nat} {trace : Trace}
    (run : jump runtime s target = .next trace t) :
    t.frame.point.pc = target ∧ t.stack = s.stack ∧ t.frame.handlers = s.frame.handlers ∧
      t.frame.point.modAtom = s.frame.point.modAtom := by
  unfold jump at run
  split at run <;> (simp only [TracedStep.next.injEq] at run; obtain ⟨-, rfl⟩ := run)
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

theorem execEdge_next {runtime : Runtime World} {s t : State World} {edge : Edge} {trace : Trace}
    (run : execEdge runtime s edge = .next trace t) :
    t.frame.point.pc = edge.target ∧ t.stack = s.stack ∧ t.frame.handlers = s.frame.handlers ∧
      t.frame.point.modAtom = s.frame.point.modAtom := by
  unfold execEdge at run
  split at run
  · cases run
  · simp only at run
    have out := jump_next run
    exact out

/-- Unwinding never leaves both the handler stack and the call stack as they were. -/
theorem unwind_changes {process : Process World} {exc : Exception} :
    ∀ {frame : Frame} {stack : List Continuation} {trace : Trace} {t : State World},
      unwind process exc frame stack = .next trace t →
        t.stack.length < stack.length ∨ (t.stack = stack ∧ t.frame.handlers.length < frame.handlers.length)
  | frame, stack, trace, t, run => by
    unfold unwind at run
    split at run
    · rename_i handler handlers shape
      simp only [TracedStep.next.injEq] at run
      obtain ⟨-, rfl⟩ := run
      right
      refine ⟨rfl, ?_⟩
      simp [shape]
    · split at run
      · cases run
      · rename_i caller rest
        split at run
        · simp only [TracedStep.next.injEq] at run
          obtain ⟨-, rfl⟩ := run
          left
          simp
        · rcases unwind_changes run with shorter | ⟨same, _⟩
          · left
            simp only [List.length_cons]
            omega
          · left
            rw [same]
            simp

theorem raise_local {s t : State World} {exc : Exception} {trace : Trace}
    (run : s.raise exc = .next trace t) (stack : t.stack = s.stack)
    (handlers : t.frame.handlers = s.frame.handlers) : False := by
  rcases unwind_changes run with shorter | ⟨_, fewer⟩
  · rw [stack] at shorter
    exact Nat.lt_irrefl _ shorter
  · rw [handlers] at fewer
    exact Nat.lt_irrefl _ fewer

theorem prepend_next {x : TracedStep (State World)} {tr tr' : Trace} {t : State World}
    (run : x.prepend tr = .next tr' t) : ∃ tr'', x = .next tr'' t := by
  cases x <;> simp only [TracedStep.prepend, reduceCtorEq, TracedStep.next.injEq] at run
  obtain ⟨-, rfl⟩ := run
  exact ⟨_, rfl⟩

private theorem charge_state' (s : State World) (runtime : Runtime World) (cost : Nat) :
    (s.charge runtime cost).2.frame = s.frame ∧ (s.charge runtime cost).2.stack = s.stack := by
  unfold State.charge
  split
  exact ⟨rfl, rfl⟩

/-- The export-table call of a loaded NIF (every key a builtin) in tail position that continues
returned to a saved caller or unwound. -/
theorem nifResolved_shrinks {runtime : Runtime World} {s t : State World} {modAtom funAtom : Nat}
    {args : List FullVal} {trace : Trace}
    (run : invokeResolved runtime nifExports s modAtom funAtom args .tail = .next trace t) :
    t.stack.length < s.stack.length ∨
      (t.stack = s.stack ∧ t.frame.handlers.length < s.frame.handlers.length) := by
  simp only [invokeResolved, nifExports] at run
  generalize runtime.callBif s.process s.currentModule modAtom funAtom args = call at run
  obtain ⟨outcome, process, ev⟩ := call
  simp only at run
  obtain ⟨_, run⟩ := prepend_next run
  cases outcome with
  | returned value =>
    simp only [returnCall, returnValue, returnValues] at run
    split at run
    · cases run
    · rename_i caller rest shape
      split at run
      · simp only [TracedStep.next.injEq] at run
        obtain ⟨-, rfl⟩ := run
        left
        have stackIs : s.stack = caller :: rest := shape
        rw [stackIs]
        simp
      · cases run
  | raised exc =>
    simp only at run
    exact unwind_changes run

/-- Transport a shrink across a charge (which keeps the frame and the stack). -/
private theorem shrinks_charged {runtime : Runtime World} {s t : State World} {cost : Nat}
    (h : t.stack.length < (s.charge runtime cost).2.stack.length ∨
      (t.stack = (s.charge runtime cost).2.stack ∧
        t.frame.handlers.length < (s.charge runtime cost).2.frame.handlers.length)) :
    t.stack.length < s.stack.length ∨
      (t.stack = s.stack ∧ t.frame.handlers.length < s.frame.handlers.length) := by
  obtain ⟨hf, hs⟩ := charge_state' s runtime cost
  rw [hf, hs] at h
  exact h

/-- A loaded NIF's call (`nifCall`) that continues returned to a saved caller or unwound: it
shrank the call stack or the frame's handlers. -/
theorem nifCall_shrinks {runtime : Runtime World} {s t : State World} {modAtom funAtom : Nat}
    {args : List FullVal} {trace : Trace} (run : nifCall runtime s modAtom funAtom args = .next trace t) :
    t.stack.length < s.stack.length ∨
      (t.stack = s.stack ∧ t.frame.handlers.length < s.frame.handlers.length) := by
  unfold nifCall apply at run
  split at run
  rename_i tr next charged
  have keeps : next.frame = s.frame ∧ next.stack = s.stack := by
    have := charge_state' s runtime 1
    rw [charged] at this
    exact this
  rw [← keeps.1, ← keeps.2]
  obtain ⟨_, run⟩ := prepend_next run
  simp only at run
  obtain ⟨_, run⟩ := prepend_next run
  unfold invokeExport at run
  split at run
  · split at run
    · obtain ⟨_, run⟩ := prepend_next run
      obtain ⟨_, run⟩ := prepend_next run
      exact shrinks_charged (nifResolved_shrinks run)
    · obtain ⟨_, run⟩ := prepend_next run
      obtain ⟨_, run⟩ := prepend_next run
      unfold enterLocalFun at run
      split at run
      · exact shrinks_charged (unwind_changes run)
      · all_goals first
          | exact shrinks_charged (unwind_changes run)
          | (split at run <;> first | exact shrinks_charged (unwind_changes run) | simp_all [nifFuns])
    · obtain ⟨_, run⟩ := prepend_next run
      obtain ⟨_, run⟩ := prepend_next run
      exact shrinks_charged (unwind_changes run)
  · exact nifResolved_shrinks run

/-- The outcome of a protected call run from an empty call stack under one
handler: it entered a callee, returned to the next row, or landed on the handler. -/
def CallOut (frame : Frame) (before : List Continuation) (writes : List Nat) (handler : Handler)
    (t : State World) : Prop :=
  (t.stack ≠ [] ∧ ∀ saved ∈ t.stack, saved ∈ before ∨
      (saved.frame.handlers = frame.handlers ∧ saved.frame.point.modAtom = frame.point.modAtom)) ∨
    (t.stack = before ∧ t.frame.point.modAtom = frame.point.modAtom ∧
    ((t.frame.point.pc = frame.point.pc + 1 ∧ (∀ slot ∉ writes, t.frame.regs slot = frame.regs slot) ∧
        ∀ slot ∈ writes, ∃ value, t.frame.regs slot = some value) ∨
      (t.frame.point.pc = handler.target ∧ t.frame.regs = frame.regs)))

theorem raise_single {s t : State World} {handler : Handler} {exc : Exception} {trace : Trace}
    {writes : List Nat} (handlers : s.frame.handlers = [handler]) (run : s.raise exc = .next trace t) :
    CallOut s.frame s.stack writes handler t := by
  unfold State.raise unwind at run
  simp only [handlers, TracedStep.next.injEq] at run
  obtain ⟨-, rfl⟩ := run
  exact .inr ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩

/-- A call mode that returns to the caller. -/
def Returns : CallMode → Prop
  | .tail => False
  | _ => True

theorem enterCall_out {s t : State World} {point : Point} {args : List FullVal} {mode : CallMode}
    {trace : Trace} {writes : List Nat} (handler : Handler) (keep : Returns mode)
    (run : enterCall s point args mode = .next trace t) : CallOut s.frame s.stack writes handler t := by
  cases mode
  · simp only [enterCall, TracedStep.next.injEq] at run
    obtain ⟨-, rfl⟩ := run
    refine .inl ⟨by simp, fun saved member => ?_⟩
    rcases List.mem_cons.mp member with rfl | old
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl old
  · simp only [enterCall, TracedStep.next.injEq] at run
    obtain ⟨-, rfl⟩ := run
    refine .inl ⟨by simp, fun saved member => ?_⟩
    rcases List.mem_cons.mp member with rfl | old
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl old
  · exact keep.elim


theorem charge_state (s : State World) (runtime : Runtime World) (cost : Nat) :
    (s.charge runtime cost).2.frame = s.frame ∧ (s.charge runtime cost).2.stack = s.stack := by
  unfold State.charge
  split
  exact ⟨rfl, rfl⟩

theorem invokeResolved_out {runtime : Runtime World} {exports : Exports} {s t : State World}
    {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handler : Handler) (handlers : s.frame.handlers = [handler]) (keep : Returns mode)
    (run : invokeResolved runtime exports s modAtom funAtom args mode = .next trace t) :
    CallOut s.frame s.stack mode.writes handler t := by
  unfold invokeResolved at run
  split at run
  · exact enterCall_out handler keep run
  · split at run
    obtain ⟨_, run⟩ := prepend_next run
    split at run
    · rcases returnCall_next _ _ _ run with tail | ⟨point, sameStack, -, regsOutside, regsInside⟩
      · subst tail
        exact keep.elim
      · exact .inr ⟨sameStack, by rw [point]; rfl, .inl ⟨by rw [point]; rfl, regsOutside, regsInside⟩⟩
    · have out := raise_single (s := { s with process := _ }) (writes := mode.writes) (by exact handlers) run
      exact out
  · exact raise_single handlers run

/-- Charging reductions keeps the frame and the call stack. -/
theorem charged_out {runtime : Runtime World} {s next t : State World} {cost : Nat} {tr : Trace}
    {handler : Handler} {writes : List Nat} (heq : s.charge runtime cost = (tr, next))
    (out : CallOut next.frame next.stack writes handler t) : CallOut s.frame s.stack writes handler t := by
  have same := charge_state s runtime cost
  rw [heq] at same
  rw [← same.1, ← same.2]
  exact out

theorem charged_handlers {runtime : Runtime World} {s next : State World} {cost : Nat} {tr : Trace}
    (heq : s.charge runtime cost = (tr, next)) : next.frame.handlers = s.frame.handlers := by
  have same := charge_state s runtime cost
  rw [heq] at same
  rw [same.1]

theorem enterLocalFun_out {runtime : Runtime World} {funs : FunEntries} {s t : State World} {funVal : FullVal}
    {modAtom index arity : Nat} {captures args : List FullVal} {mode : CallMode} {trace : Trace}
    (handler : Handler) (handlers : s.frame.handlers = [handler]) (keep : Returns mode)
    (run : enterLocalFun runtime funs s funVal modAtom index arity captures args mode = .next trace t) :
    CallOut s.frame s.stack mode.writes handler t := by
  unfold enterLocalFun at run
  split at run
  · exact raise_single handlers run
  · split at run
    · split at run
      · exact enterCall_out handler keep run
      · exact raise_single handlers run
    · exact raise_single handlers run

theorem invokeExport_out {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {s t : State World} {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode}
    {trace : Trace} (handler : Handler) (handlers : s.frame.handlers = [handler])
    (keep : Returns mode)
    (run : invokeExport runtime exports funs s modAtom funAtom args mode = .next trace t) :
    CallOut s.frame s.stack mode.writes handler t := by
  unfold invokeExport at run
  split at run
  · split at run
    · split at run
      rename_i tr next heq
      obtain ⟨_, run⟩ := prepend_next run
      obtain ⟨_, run⟩ := prepend_next run
      exact charged_out heq (invokeResolved_out handler ((charged_handlers heq).trans handlers) keep run)
    · split at run
      rename_i tr next heq
      obtain ⟨_, run⟩ := prepend_next run
      obtain ⟨_, run⟩ := prepend_next run
      exact charged_out heq (enterLocalFun_out handler ((charged_handlers heq).trans handlers) keep run)
    · split at run
      rename_i tr next heq
      obtain ⟨_, run⟩ := prepend_next run
      obtain ⟨_, run⟩ := prepend_next run
      exact charged_out heq (raise_single ((charged_handlers heq).trans handlers) run)
  · exact invokeResolved_out handler handlers keep run

theorem callExt_out {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {s t : State World}
    {modAtom funAtom : Nat} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handler : Handler) (handlers : s.frame.handlers = [handler]) (keep : Returns mode)
    (run : callExt runtime exports funs s modAtom funAtom args mode = .next trace t) :
    CallOut s.frame s.stack mode.writes handler t := by
  unfold callExt at run
  split at run
  rename_i tr next heq
  obtain ⟨_, run⟩ := prepend_next run
  exact charged_out heq (invokeExport_out handler ((charged_handlers heq).trans handlers) keep run)

theorem callLocal_out {runtime : Runtime World} {s t : State World} {pc : Nat}
    {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handler : Handler) (keep : Returns mode)
    (run : callLocal runtime s pc args mode = .next trace t) :
    CallOut s.frame s.stack mode.writes handler t := by
  unfold callLocal at run
  split at run
  rename_i tr next heq
  obtain ⟨_, run⟩ := prepend_next run
  exact charged_out heq (enterCall_out handler keep run)

theorem apply_out {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {s t : State World}
    {modVal funVal : FullVal} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handler : Handler) (handlers : s.frame.handlers = [handler]) (keep : Returns mode)
    (run : apply runtime exports funs s modVal funVal args mode = .next trace t) :
    CallOut s.frame s.stack mode.writes handler t := by
  unfold apply at run
  split at run
  rename_i tr next heq
  have handlers' := (charged_handlers heq).trans handlers
  obtain ⟨_, run⟩ := prepend_next run
  refine charged_out heq ?_
  split at run
  · obtain ⟨_, run⟩ := prepend_next run
    exact invokeExport_out handler handlers' keep run
  · exact raise_single handlers' run

theorem callFun_out {runtime : Runtime World} {exports : Exports} {funs : FunEntries}
    {s t : State World} {funVal : FullVal} {args : List FullVal} {mode : CallMode} {trace : Trace}
    (handler : Handler) (handlers : s.frame.handlers = [handler]) (keep : Returns mode)
    (run : callFun runtime exports funs s funVal args mode = .next trace t) :
    CallOut s.frame s.stack mode.writes handler t := by
  unfold callFun at run
  split at run
  rename_i tr next heq
  have handlers' := (charged_handlers heq).trans handlers
  obtain ⟨_, run⟩ := prepend_next run
  refine charged_out heq ?_
  split at run
  · obtain ⟨_, run⟩ := prepend_next run
    split at run
    · split at run
      · exact raise_single handlers' run
      · split at run
        · split at run
          · exact enterCall_out handler keep run
          · exact raise_single handlers' run
        · exact raise_single handlers' run
    · split at run
      · exact invokeExport_out handler handlers' keep run
      · exact raise_single handlers' run
    · exact raise_single handlers' run
  · exact raise_single handlers' run

/-- A protected call run from an empty call stack under one handler. -/
theorem protected_out {runtime : Runtime World} {p : Program} {s t : State World} {term : Term}
    {trace : Trace} (handler : Handler) (handlers : s.frame.handlers = [handler])
    (prot : term.protectable = true) (run : execTerm runtime p s term = .next trace t) :
    CallOut s.frame s.stack term.callWrites handler t := by
  cases term <;> simp only [Term.protectable, reduceCtorEq] at prot
  all_goals
    rename_i mode
    have keep : Returns mode := by cases mode <;> simp_all [Returns]
    simp only [execTerm] at run
  · split at run
    · exact callLocal_out handler keep run
    · cases run
  · split at run
    · split at run
      · exact callLocal_out handler keep run
      · cases run
    · cases run
  · split at run
    · exact callExt_out handler handlers keep run
    · cases run
  · split at run
    · exact callFun_out handler handlers keep run
    · cases run
  · split at run
    · exact apply_out handler handlers keep run
    · cases run

theorem selectDestination_mem {α : Type} (kind : SelectKind) (value : FullVal)
    (cases : List (FullVal × α)) (fallback : α) :
    selectDestination kind value cases fallback = fallback ∨
      selectDestination kind value cases fallback ∈ cases.map Prod.snd := by
  unfold selectDestination
  cases found : cases.find? (fun (key, _) => kind.matches value key) with
  | none => exact .inl rfl
  | some entry =>
    right
    exact List.mem_map.mpr ⟨entry, List.mem_of_find?_eq_some found, rfl⟩

/-- Selecting among mapped edges selects the mapped edge. -/
theorem selectDestination_map {α β : Type} (f : α → β) (kind : SelectKind) (value : FullVal)
    (cases : List (FullVal × α)) (fallback : α) :
    selectDestination kind value (cases.map fun (key, edge) => (key, f edge)) (f fallback) =
      f (selectDestination kind value cases fallback) := by
  unfold selectDestination
  induction cases with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, edge⟩ := entry
    by_cases hit : kind.matches value key = true
    · simp [List.find?_cons, hit]
    · simp only [Bool.not_eq_true] at hit
      simpa [List.find?_cons, hit] using ih

/-- A local wait step continues at the next row. -/
theorem waitTimeout_local {runtime : Runtime World} {s t : State World} {resume : Nat}
    {value : FullVal} {trace : Trace} (run : waitTimeout runtime s resume value = .next trace t)
    (stack : t.stack = s.stack) (handlers : t.frame.handlers = s.frame.handlers) :
    t.frame.point.modAtom = s.frame.point.modAtom ∧
      (t.frame.point.pc = resume ∨ t.frame.point.pc = s.frame.point.pc + 1) := by
  unfold waitTimeout at run
  split at run
  · exact (raise_local run stack handlers).elim
  · split at run
    · obtain ⟨pc, -, -, module⟩ := jump_next run
      exact ⟨module, .inl pc⟩
    · split at run
      · simp only [TracedStep.next.injEq] at run
        obtain ⟨-, rfl⟩ := run
        exact ⟨rfl, .inr rfl⟩
      · split at run
        split at run
        · obtain ⟨_, run⟩ := prepend_next run
          obtain ⟨pc, -, -, module⟩ := jump_next run
          exact ⟨module, .inl pc⟩
        · split at run
          · simp only [TracedStep.next.injEq] at run
            obtain ⟨-, rfl⟩ := run
            exact ⟨rfl, .inr rfl⟩
          · cases run
        · cases run

/-- A wait with a well-formed timeout does not raise: it stays in its frame,
keeps its registers and continues at the resume row or the next row. -/
theorem waitTimeout_frame {runtime : Runtime World} {s t : State World} {resume : Nat}
    {value : FullVal} {trace : Trace} (valid : (timeoutValue runtime value).isSome)
    (run : waitTimeout runtime s resume value = .next trace t) :
    t.frame.point.modAtom = s.frame.point.modAtom ∧ t.frame.regs = s.frame.regs ∧
      (t.frame.point.pc = resume ∨ t.frame.point.pc = s.frame.point.pc + 1) := by
  unfold waitTimeout at run
  split at run
  · rename_i none
    rw [none] at valid
    cases valid
  · split at run
    · unfold jump at run
      split at run <;> (simp only [TracedStep.next.injEq] at run; obtain ⟨-, rfl⟩ := run)
      all_goals exact ⟨rfl, rfl, .inl rfl⟩
    · split at run
      · simp only [TracedStep.next.injEq] at run
        obtain ⟨-, rfl⟩ := run
        exact ⟨rfl, rfl, .inr rfl⟩
      · split at run
        split at run
        · obtain ⟨_, run⟩ := prepend_next run
          unfold jump at run
          split at run <;> (simp only [TracedStep.next.injEq] at run; obtain ⟨-, rfl⟩ := run)
          all_goals exact ⟨rfl, rfl, .inl rfl⟩
        · split at run
          · simp only [TracedStep.next.injEq] at run
            obtain ⟨-, rfl⟩ := run
            exact ⟨rfl, rfl, .inr rfl⟩
          · cases run
        · cases run

theorem execWait_local {runtime : Runtime World} {s t : State World} {value : FullVal}
    {timedOut : Option Nat} {resume : Edge} {trace : Trace} {targets : List Nat}
    (run : execWait runtime s value timedOut resume = .next trace t)
    (stack : t.stack = s.stack) (handlers : t.frame.handlers = s.frame.handlers)
    (next : s.frame.point.pc + 1 ∈ targets) (expired : ∀ pc, timedOut = some pc → pc ∈ targets)
    (resumed : resume.target ∈ targets) :
    t.frame.point.modAtom = s.frame.point.modAtom ∧ t.frame.point.pc ∈ targets := by
  unfold execWait at run
  split at run
  · rename_i trace' mid waited
    split at run
    · simp only [TracedStep.next.injEq] at run
      obtain ⟨-, rfl⟩ := run
      obtain ⟨module, pc⟩ := waitTimeout_local waited stack handlers
      refine ⟨module, ?_⟩
      rcases pc with pc | pc <;> (rw [pc]; exact next)
    · split at run
      · simp only [TracedStep.next.injEq] at run
        obtain ⟨-, rfl⟩ := run
        have midLocal := waitTimeout_local waited stack handlers
        refine ⟨midLocal.1, ?_⟩
        cases timedOut with
        | some pc => exact expired pc rfl
        | none =>
          rcases midLocal.2 with pc | pc <;> (simp only [State.atPc, Option.getD]; rw [pc]; exact next)
      · obtain ⟨_, run⟩ := prepend_next run
        obtain ⟨pc, stack', handlers', module⟩ := execEdge_next run
        have midLocal := waitTimeout_local waited (stack'.symm.trans stack)
          (handlers'.symm.trans handlers)
        exact ⟨module.trans midLocal.1, by rw [pc]; exact resumed⟩
  · rename_i other _
    cases other <;> simp_all

/-- A step of an extended row that keeps the call stack and the handler stack
stays in its module and continues at one of the row's `targets`. -/
theorem execExt_local {runtime : Runtime World} {p : Program} {s t : State World}
    {block : ExtBlock} {trace : Trace} (run : execExt runtime p s block = .next trace t)
    (stack : t.stack = s.stack) (handlers : t.frame.handlers = s.frame.handlers) :
    t.frame.point.modAtom = s.frame.point.modAtom ∧
      t.frame.point.pc ∈ block.targets s.frame.point.pc := by
  cases block with
  | primitive op args writes failure =>
    simp only [execExt, execExtPrimitive] at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · simp only [TracedStep.next.injEq] at run
          obtain ⟨-, rfl⟩ := run
          exact ⟨rfl, by simp [ExtBlock.targets, State.advance, State.atPc, State.withRegs]⟩
      · obtain ⟨_, run⟩ := prepend_next run
        cases failure with
        | some target =>
          obtain ⟨pc, -, -, module⟩ := jump_next run
          exact ⟨module, by simp [ExtBlock.targets, pc]⟩
        | none =>
          have := raise_local (s := { s with process := _ }) run stack handlers
          exact this.elim
  | caughtPrimitive op args writes handler =>
    simp only [execExt, execExtPrimitive] at run
    split at run
    · cases run
    · split at run
      · cases run
      · split at run
        · cases run
        · simp only [TracedStep.next.injEq] at run
          obtain ⟨-, rfl⟩ := run
          exact ⟨rfl, by simp [ExtBlock.targets, State.advance, State.atPc, State.withRegs]⟩
      · obtain ⟨_, run⟩ := prepend_next run
        simp only [exceptionEdge, TracedStep.next.injEq] at run
        obtain ⟨-, rfl⟩ := run
        exact ⟨rfl, by simp [ExtBlock.targets, State.atPc]⟩
  | caughtCall call handler =>
    simp only [execExt] at run
    split at run
    · cases run
    · rename_i guard
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at guard
      cases inner : execTerm runtime p
          { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call with
      | next events next =>
        rw [inner] at run
        simp only [finishCaughtCall, TracedStep.next.injEq] at run
        obtain ⟨-, rfl⟩ := run
        have empty : next.stack = [] := by
          simpa using stack
        rcases protected_out handler.handler rfl guard.2 inner with entered | ⟨-, module, pc⟩
        · exact (entered.1 empty).elim
        · refine ⟨module, ?_⟩
          rcases pc with pc | pc
          · simp [ExtBlock.targets, pc]
          · simp [ExtBlock.targets, pc, ExceptionTarget.handler]
      | done _ _ => rw [inner] at run; cases run
      | blocked _ _ => rw [inner] at run; cases run
      | stuck => rw [inner] at run; cases run
  | select kind operand cases fallback =>
    simp only [execExt] at run
    split at run
    · cases run
    · rename_i value _
      obtain ⟨pc, -, -, module⟩ := execEdge_next run
      refine ⟨module, ?_⟩
      rw [pc]
      rcases selectDestination_mem kind value cases fallback with same | mem
      · simp [ExtBlock.targets, same]
      · simp only [ExtBlock.targets, List.mem_cons, List.mem_map]
        right
        obtain ⟨entry, entryMem, entryEq⟩ := List.mem_map.mp mem
        exact ⟨entry, entryMem, by rw [entryEq]⟩
  | recvPeek message flag =>
    simp only [execExt, TracedStep.next.injEq] at run
    obtain ⟨-, rfl⟩ := run
    exact ⟨rfl, by simp [ExtBlock.targets, State.advance, State.atPc, State.withRegs]⟩
  | recvWait duration timedOut resume =>
    simp only [execExt] at run
    split at run
    · exact execWait_local run stack handlers (by simp [ExtBlock.targets])
        (by simp [ExtBlock.targets]) (by simp [ExtBlock.targets])
    · cases run
  | recvWaitForever resume =>
    simp only [execExt] at run
    exact execWait_local run stack handlers (by simp [ExtBlock.targets])
      (by simp [ExtBlock.targets]) (by simp [ExtBlock.targets])
  | nifStart modOp funOp arityOp args writes boxed =>
    simp only [execExt] at run
    rcases execNifStart_next run with ⟨-, regs, -, rfl⟩ | ⟨-, _, _, _, call⟩
    · exact ⟨rfl, by simp [ExtBlock.targets, State.advance, State.atPc, State.withRegs]⟩
    · rcases nifCall_shrinks call with shorter | ⟨-, fewer⟩
      · rw [stack] at shorter; exact absurd shorter (Nat.lt_irrefl _)
      · rw [handlers] at fewer; exact absurd fewer (Nat.lt_irrefl _)
  | landing kind writes =>
    simp only [execExt] at run
    split at run
    · split at run
      · split at run
        · simp only [TracedStep.next.injEq] at run
          obtain ⟨-, rfl⟩ := run
          exact ⟨rfl, by simp [ExtBlock.targets, State.advance, State.atPc]⟩
        · cases run
      · cases run
    · cases run

/-- A protected call step that stays in its activation continues after the
call with only the call's result registers written, or lands on the call's
exception edge with the registers unchanged. -/
theorem caughtCall_local {runtime : Runtime World} {p : Program} {s t : State World}
    {call : Term} {handler : ExceptionTarget} {trace : Trace}
    (run : execExt runtime p s (.caughtCall call handler) = .next trace t)
    (stack : t.stack = s.stack) :
    (t.frame.point.pc = s.frame.point.pc + 1 ∧
        (∀ slot ∉ call.callWrites, t.frame.regs slot = s.frame.regs slot) ∧
        ∀ slot ∈ call.callWrites, ∃ value, t.frame.regs slot = some value) ∨
      (t.frame.point.pc = handler.pc ∧ t.frame.regs = s.frame.regs) := by
  simp only [execExt] at run
  split at run
  · cases run
  · rename_i guard
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at guard
    cases inner : execTerm runtime p
        { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call with
    | next events next =>
      rw [inner] at run
      simp only [finishCaughtCall, TracedStep.next.injEq] at run
      obtain ⟨-, rfl⟩ := run
      have empty : next.stack = [] := by
        simpa using stack
      rcases protected_out handler.handler rfl guard.2 inner with entered | ⟨-, -, out | out⟩
      · exact (entered.1 empty).elim
      · exact .inl out
      · exact .inr out
    | done _ _ => rw [inner] at run; cases run
    | blocked _ _ => rw [inner] at run; cases run
    | stuck => rw [inner] at run; cases run

/-- A protected call's step saves only callers of the protected frame: each
saved continuation the step adds lives in the caller's module and records
the call's exception edge. -/
theorem caughtCall_saved {runtime : Runtime World} {p : Program} {s t : State World}
    {call : Term} {handler : ExceptionTarget} {trace : Trace}
    (run : execExt runtime p s (.caughtCall call handler) = .next trace t) :
    ∀ saved ∈ t.stack, saved ∈ s.stack ∨
      (saved.callHandler = some handler.handler ∧ saved.frame.point.modAtom = s.frame.point.modAtom) := by
  simp only [execExt] at run
  split at run
  · cases run
  · rename_i guard
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at guard
    cases inner : execTerm runtime p
        { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call with
    | next events next =>
      rw [inner] at run
      simp only [finishCaughtCall, TracedStep.next.injEq] at run
      obtain ⟨-, rfl⟩ := run
      intro saved member
      rcases List.mem_append.mp member with marked | old
      · obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp marked
        right
        refine ⟨rfl, ?_⟩
        rcases protected_out handler.handler rfl guard.2 inner with ⟨-, all⟩ | ⟨empty, -⟩
        · rcases all original originalMember with nothing | ⟨-, module⟩
          · cases nothing
          · exact module
        · rw [empty] at originalMember
          cases originalMember
      · exact .inl old
    | done _ _ => rw [inner] at run; cases run
    | blocked _ _ => rw [inner] at run; cases run
    | stuck => rw [inner] at run; cases run

end BeamcProofs.Spec.FullSsa
