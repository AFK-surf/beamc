import BeamcProofs.Spec.FullSsaExtTargets

/-!
# Protected calls: scope of the call's exception edge

A caught call records its exception edge on the caller's continuation.
A normal return restores a clean caller frame, a raise in the callee lands
on the edge, and a nested caught call returning normally hands later
raises to the outer edge.
-/

namespace BeamcProofs.Spec.FullSsa

open FullMachine

variable {World : Type}

/-- The state entered by a protected direct call. -/
theorem caughtCall_enter (runtime : Runtime World) (p : Program) (s : State World)
    (target : Nat) (args : List Operand) (values : List FullVal) (dst : Nat) (edge : ExceptionTarget)
    (clear : s.frame.handlers = []) (reads : args.mapM (Operand.read s.frame.regs) = some values) :
    execExt runtime p s (.caughtCall (.callDirect target args (.keep dst)) edge) =
      .next (s.charge runtime 1).1
        ⟨⟨⟨s.frame.point.modAtom, target⟩, fun reg => values[reg]?, [], none⟩,
          ⟨{ s.advance.frame with handlers := [] }, dst, none, some edge.handler⟩ :: s.stack,
          (s.charge runtime 1).2.process⟩ := by
  simp only [execExt, clear, List.isEmpty_nil, Bool.not_true, Term.protectable, Bool.not_false,
    Bool.or_self, Bool.false_eq_true, ite_false, execTerm, reads, callLocal]
  cases charged : Spec.charge runtime.sliceReds s.process.reds 1 with
  | mk tr reds =>
    simp only [State.charge, charged, enterCall, TracedStep.prepend, finishCaughtCall,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil]
    rfl

/-- Example 1: after a protected call returns normally, the caller's frame
holds no handler and execution continues after the call. -/
theorem caughtCall_return_clears (runtime : Runtime World) (p : Program) (s : State World)
    (target : Nat) (args : List Operand) (values : List FullVal) (dst : Nat) (edge : ExceptionTarget)
    (clear : s.frame.handlers = []) (reads : args.mapM (Operand.read s.frame.regs) = some values)
    (callee : State World) (trace : Trace)
    (entered : execExt runtime p s (.caughtCall (.callDirect target args (.keep dst)) edge) =
      .next trace callee)
    (value : FullVal) :
    ∃ back, returnValue callee value = .next [] back ∧ back.frame.handlers = [] ∧
      back.frame.point = s.advance.frame.point ∧ back.stack = s.stack := by
  rw [caughtCall_enter runtime p s target args values dst edge clear reads] at entered
  obtain ⟨-, rfl⟩ := TracedStep.next.inj entered
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Example 2: a raise in the callee lands on the call's exception edge
in the caller's frame, with the caller's own stack. -/
theorem caughtCall_raise_lands (runtime : Runtime World) (p : Program) (s : State World)
    (target : Nat) (args : List Operand) (values : List FullVal) (dst : Nat) (edge : ExceptionTarget)
    (clear : s.frame.handlers = []) (reads : args.mapM (Operand.read s.frame.regs) = some values)
    (callee : State World) (trace : Trace)
    (entered : execExt runtime p s (.caughtCall (.callDirect target args (.keep dst)) edge) =
      .next trace callee)
    (exc : Exception) :
    ∃ landed, callee.raise exc = .next [] landed ∧ landed.frame.point = ⟨s.frame.point.modAtom, edge.pc⟩ ∧
      landed.frame.caught = some (edge.handler, exc) ∧ landed.frame.handlers = [] ∧
      landed.stack = s.stack := by
  rw [caughtCall_enter runtime p s target args values dst edge clear reads] at entered
  obtain ⟨-, rfl⟩ := TracedStep.next.inj entered
  simp only [State.raise]
  rw [unwind]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Example 4: a protected call of a builtin that raises synchronously lands
on the call's exception edge in the caller's own frame, with the caller's
stack unchanged and no handler left on the frame. -/
theorem caughtCall_builtin_raise_lands (runtime : Runtime World) (p : Program) (s : State World)
    (modAtom funAtom : Nat) (args : List Operand) (values : List FullVal) (dst : Nat)
    (edge : ExceptionTarget)
    (clear : s.frame.handlers = []) (reads : args.mapM (Operand.read s.frame.regs) = some values)
    (builtin : p.exports modAtom funAtom values.length = .builtin)
    (notApply : runtime.isApply modAtom funAtom values.length = false)
    (exc : Exception) (process : Process World) (ev : Trace)
    (raised : runtime.callBif { s.process with reds := (Spec.charge runtime.sliceReds s.process.reds 1).2 }
      s.frame.point.modAtom modAtom funAtom values = (.raised exc, process, ev)) :
    ∃ trace landed,
      execExt runtime p s (.caughtCall (.callImport modAtom funAtom args (.keep dst)) edge) =
        .next trace landed ∧
      landed.frame.point = ⟨s.frame.point.modAtom, edge.pc⟩ ∧
      landed.frame.caught = some (edge.handler, exc) ∧ landed.frame.handlers = [] ∧
      landed.stack = s.stack := by
  simp only [execExt, clear, List.isEmpty_nil, Bool.not_true, Term.protectable, Bool.not_false,
    Bool.or_self, Bool.false_eq_true, ite_false, execTerm, reads, callExt]
  cases charged : Spec.charge runtime.sliceReds s.process.reds 1 with
  | mk tr reds =>
    rw [charged] at raised
    simp only [State.charge, charged, invokeExport, notApply, Bool.false_eq_true, ite_false,
      invokeResolved, State.currentModule, builtin, raised,
      State.raise, unwind, TracedStep.prepend, finishCaughtCall, List.map_nil, List.nil_append]
    exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Example 3: a callee makes its own protected call, which returns
normally; a later raise in the callee lands on the outer edge. -/
theorem caughtCall_nested (runtime : Runtime World) (p : Program) (s : State World)
    (target : Nat) (args : List Operand) (values : List FullVal) (dst : Nat) (outer : ExceptionTarget)
    (clear : s.frame.handlers = []) (reads : args.mapM (Operand.read s.frame.regs) = some values)
    (callee : State World) (trace : Trace)
    (entered : execExt runtime p s (.caughtCall (.callDirect target args (.keep dst)) outer) =
      .next trace callee)
    (target' : Nat) (args' : List Operand) (values' : List FullVal) (dst' : Nat) (inner : ExceptionTarget)
    (reads' : args'.mapM (Operand.read callee.frame.regs) = some values')
    (nested : State World) (trace' : Trace)
    (enteredAgain : execExt runtime p callee (.caughtCall (.callDirect target' args' (.keep dst')) inner) =
      .next trace' nested)
    (value : FullVal) (back : State World) (returned : returnValue nested value = .next [] back)
    (exc : Exception) :
    ∃ landed, back.raise exc = .next [] landed ∧ landed.frame.point = ⟨s.frame.point.modAtom, outer.pc⟩ ∧
      landed.frame.caught = some (outer.handler, exc) ∧ landed.stack = s.stack := by
  rw [caughtCall_enter runtime p s target args values dst outer clear reads] at entered
  obtain ⟨-, rfl⟩ := TracedStep.next.inj entered
  rw [caughtCall_enter runtime p _ target' args' values' dst' inner rfl reads'] at enteredAgain
  obtain ⟨-, rfl⟩ := TracedStep.next.inj enteredAgain
  simp only [returnValue, returnValues, RegFile.writeMany, Option.getD, TracedStep.next.injEq] at returned
  obtain ⟨-, rfl⟩ := returned
  simp only [State.raise]
  rw [unwind]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

end BeamcProofs.Spec.FullSsa
