import BeamcProofs.Opt.FullPassSound.ReachingDefs

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa

theorem independent_register_writes (regs : RegFile) (x y : Nat) (lhs rhs : FullVal)
    (different : x ≠ y) : (regs.write x lhs).write y rhs = (regs.write y rhs).write x lhs := by
  funext slot
  by_cases atX : x = slot
  · subst slot
    simp [RegFile.write, Ne.symm different]
  · simp [RegFile.write, atX]

private theorem simultaneous_writes_commute (regs : RegFile) (moves : List (Nat × FullVal))
    (slot : Nat) (value : FullVal) (fresh : slot ∉ moves.map Prod.fst) :
    moves.foldl (fun r pair => r.write pair.1 pair.2) (regs.write slot value) =
      (moves.foldl (fun r pair => r.write pair.1 pair.2) regs).write slot value := by
  induction moves generalizing regs with
  | nil => rfl
  | cons move moves ih =>
    have rest : slot ∉ moves.map Prod.fst := fun found => fresh (by simp [found])
    have different : slot ≠ move.1 := fun eq => fresh (by simp [eq])
    simp only [List.foldl_cons, independent_register_writes regs slot move.1 value move.2 different]
    exact ih _ rest

private def edgeValues (regs : RegFile) (arguments : List (Nat × Operand)) :
    Option (List (Nat × FullVal)) :=
  arguments.mapM fun (dst, operand) => (operand.read regs).map (dst, ·)

private theorem edgeValues_unaffected (regs : RegFile) (arguments : List (Nat × Operand))
    (slot : Nat) (value : FullVal)
    (unused : ∀ arg ∈ arguments, slot ∉ operandSlots arg.2) :
    edgeValues (regs.write slot value) arguments = edgeValues regs arguments := by
  induction arguments with
  | nil => rfl
  | cons arg args ih =>
    have agrees := operand_read_of_agreement arg.2 (regs.write slot value) regs (by
      intro index used
      have ne : slot ≠ index := fun eq => unused arg (by simp) (eq.symm ▸ used)
      simp [RegFile.write, ne])
    have tail := ih (fun arg found => unused arg (by simp [found]))
    simp only [edgeValues, List.mapM_cons, agrees] at tail ⊢
    rw [tail]

/-- A fresh value can cross the actual parallel parameter copies of a
branch. The branch's reduction event and ensuing process remain identical. -/
theorem execEdge_commute_write (runtime : Runtime World) (state : State World) (edge : Edge)
    (slot : Nat) (value : FullVal)
    (notRead : ∀ arg ∈ edge.arguments, slot ∉ operandSlots arg.2)
    (notWritten : slot ∉ edge.arguments.map Prod.fst)
    (takes : execEdge runtime state edge = .next trace after) :
    execEdge runtime (state.withRegs (state.frame.regs.write slot value)) edge =
      .next trace (after.withRegs (after.frame.regs.write slot value)) := by
  have reads := edgeValues_unaffected state.frame.regs edge.arguments slot value notRead
  unfold execEdge at takes ⊢
  change (match edgeValues state.frame.regs edge.arguments with
    | none => (TracedStep.stuck : TracedStep (State World))
    | some args => jump runtime
      (state.withRegs (args.foldl (fun regs (pair : Nat × FullVal) => regs.write pair.1 pair.2) state.frame.regs))
      edge.target) = .next trace after at takes
  change (match edgeValues (state.frame.regs.write slot value) edge.arguments with
    | none => (TracedStep.stuck : TracedStep (State World))
    | some args => jump runtime (state.withRegs
        (args.foldl (fun regs (pair : Nat × FullVal) => regs.write pair.1 pair.2) (state.frame.regs.write slot value)))
      edge.target) = .next trace (after.withRegs (after.frame.regs.write slot value))
  rw [reads]
  cases result : edgeValues state.frame.regs edge.arguments with
  | none => simp [result] at takes
  | some values =>
    have fresh : slot ∉ values.map Prod.fst := by
      rwa [readEdgeArgs_destinations state.frame.regs result]
    simp only [result] at takes
    simp only [simultaneous_writes_commute _ _ _ _ fresh]
    by_cases backward : edge.target ≤ state.frame.point.pc
    · simp only [jump, State.withRegs, backward, ite_true, TracedStep.next.injEq] at takes
      obtain ⟨rfl, rfl⟩ := takes
      simp only [jump, State.withRegs, backward, ite_true]
      rfl
    · simp only [jump, State.withRegs, backward, ite_false, TracedStep.next.injEq] at takes
      obtain ⟨rfl, rfl⟩ := takes
      simp only [jump, State.withRegs, backward, ite_false]
      rfl

/-- Moving a definition across a conditional preserves the selected edge
when its destination is absent from the condition and both edge copies. -/
theorem condBr_commute_write (runtime : Runtime World) (program : Program) (state : State World)
    (condition : Operand) (yes no : Edge) (slot : Nat) (value : FullVal)
    (notCondition : slot ∉ operandSlots condition)
    (notRead : ∀ edge ∈ [yes, no], ∀ arg ∈ edge.arguments, slot ∉ operandSlots arg.2)
    (notWritten : ∀ edge ∈ [yes, no], slot ∉ edge.arguments.map Prod.fst)
    (takes : execTerm runtime program state (.condBr condition yes no) = .next trace after) :
    execTerm runtime program (state.withRegs (state.frame.regs.write slot value))
      (.condBr condition yes no) = .next trace (after.withRegs (after.frame.regs.write slot value)) := by
  have same := operand_read_of_agreement condition (state.frame.regs.write slot value)
    state.frame.regs (by
      intro other used
      exact (RegisterEffect.write _ _ _).unchanged other (by
        intro written
        have equal : other = slot := by simpa using written
        exact notCondition (equal ▸ used)))
  simp only [execTerm, State.withRegs, same]
  cases read : condition.read state.frame.regs with
  | none => simp [execTerm, read] at takes
  | some test =>
    cases test <;> simp only [execTerm, read, reduceCtorEq] at takes
    case bool cond =>
      let edge := if cond then yes else no
      have listed : edge ∈ [yes, no] := by
        cases cond <;> simp [edge]
      exact execEdge_commute_write runtime state edge slot value
        (notRead edge listed) (notWritten edge listed) takes

private theorem jump_preserves_context (runtime : Runtime World) (state : State World) (target : Nat)
    (takes : jump runtime state target = .next trace after) :
    after.currentModule = state.currentModule ∧ after.process.heap = state.process.heap := by
  by_cases backward : target ≤ state.frame.point.pc
  · simp only [jump, ite_eq_left backward, State.charge, TracedStep.next.injEq] at takes
    obtain ⟨_, rfl⟩ := takes
    exact ⟨rfl, rfl⟩
  · simp only [jump, ite_eq_right backward, TracedStep.next.injEq] at takes
    obtain ⟨_, rfl⟩ := takes
    exact ⟨rfl, rfl⟩

private theorem execEdge_preserves_context (runtime : Runtime World) (state : State World)
    (edge : Edge) (takes : execEdge runtime state edge = .next trace after) :
    after.currentModule = state.currentModule ∧ after.process.heap = state.process.heap := by
  change (match edgeValues state.frame.regs edge.arguments with
    | none => TracedStep.stuck
    | some moves => jump runtime (state.withRegs
      (moves.foldl (fun regs (pair : Nat × FullVal) => regs.write pair.1 pair.2) state.frame.regs))
      edge.target) = .next trace after at takes
  cases result : edgeValues state.frame.regs edge.arguments with
  | none => simp [result] at takes
  | some _ =>
    simp only [result] at takes
    have same := jump_preserves_context runtime _ edge.target takes
    exact same

/-- A pure expression can be moved onto an edge that keeps its inputs.
BoxI64 and FloatBox are instances with a single raw input. -/
theorem replay_pure_after_edge (runtime : Runtime World) (state : State World)
    (edge : Edge) (op : Prim) (args : List Operand)
    (reads : args.mapM (Operand.read state.frame.regs) = some inputs)
    (computes : ∀ process : Process World, op.eval runtime state.currentModule process inputs =
      .values [value] process [])
    (keepsInputs : ∀ slot ∈ args.flatMap operandSlots, slot ∉ edge.arguments.map Prod.fst)
    (takes : execEdge runtime state edge = .next trace after) :
    args.mapM (Operand.read after.frame.regs) = some inputs ∧
      op.eval runtime after.currentModule after.process inputs = .values [value] after.process [] := by
  obtain ⟨_, effect⟩ := execEdge_effect runtime state edge takes
  have sameModule := (execEdge_preserves_context runtime state edge takes).1
  exact ⟨(effect.unaffectedOperands args keepsInputs).trans reads, by
    rw [sameModule]
    exact computes after.process⟩

/-- A successful pure calculation can be placed on the selected edge
when the parallel copies preserve its inputs. Replaying it there
computes the same value even if the branch charges a reduction. -/
theorem replay_numbered_after_edge (runtime : Runtime World) (state : State World)
    (edge : Edge) (op : Prim) (args : List Operand) (eligible : op.valueNumberable = true)
    (reads : args.mapM (Operand.read state.frame.regs) = some inputs)
    (computes : op.eval runtime state.currentModule state.process inputs =
      .values [value] state.process [])
    (keepsInputs : ∀ slot ∈ args.flatMap operandSlots, slot ∉ edge.arguments.map Prod.fst)
    (takes : execEdge runtime state edge = .next trace after) :
    args.mapM (Operand.read after.frame.regs) = some inputs ∧
      op.eval runtime after.currentModule after.process inputs =
        .values [value] after.process [] :=
  replay_pure_after_edge runtime state edge op args reads
    (fun process => op.replay_numbered_success eligible runtime state.currentModule state.process
      process inputs [value] computes) keepsInputs takes

/-- BsGetPosition can move past an edge that preserves the reference.
The branch does not change the live context or advance its cursor. -/
theorem cursor_position_after_edge (runtime : Runtime World) (state : State World)
    (edge : Edge) (operand : Operand)
    (reads : operand.read state.frame.regs = some (.matchCtx address))
    (live : state.process.heap[address]? = some ctx)
    (keepsOperand : ∀ slot ∈ operandSlots operand, slot ∉ edge.arguments.map Prod.fst)
    (takes : execEdge runtime state edge = .next trace after) :
    operand.read after.frame.regs = some (.matchCtx address) ∧
      Prim.eval runtime after.currentModule after.process .bsGetPosition [.matchCtx address] =
        .values [.int ctx.position] after.process [] := by
  obtain ⟨_, effect⟩ := execEdge_effect runtime state edge takes
  have same := operand_read_of_agreement operand after.frame.regs state.frame.regs
    (fun slot used => effect.unchanged slot (keepsOperand slot used))
  refine ⟨same.trans reads, ?_⟩
  have heap := (execEdge_preserves_context runtime state edge takes).2
  change (match after.process.heap[address]?.map (address, ·) with
    | some (_, context) => PrimOutcome.values [.int context.position] after.process []
    | none => .failed badarg after.process []) = _
  simp [heap, live]

end BeamcProofs.Opt.FullPassSound
