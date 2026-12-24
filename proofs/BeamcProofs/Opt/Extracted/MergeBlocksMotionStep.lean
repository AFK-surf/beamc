import BeamcProofs.Opt.Extracted.MergeBlocksMotionProgram
import BeamcProofs.Opt.FullPassSound.Licm.Budget
/-
  Lockstep execution of moved code.

  Two states are `Moved` when the second is the first with every PC moved
  by a map, its process equal up to the reduction budget, and no exception
  handler installed. One FullSsa step of identical code, whose control
  targets move by the same map, takes such states to such states with the
  same observable trace, or ends both runs the same way.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents eraseInternalEvents_append)
open BeamcProofs.Opt.Extracted.ProgramSimulation (SameProcess)
open BeamcProofs.Opt.FullPassSound.Gvn (ReferenceBlock)

open Lean Elab Tactic in
/-- Unfold the machine's private return of a call result. -/
local elab "unfold_return_call" : tactic => do
  let moduleName := `BeamcProofs.Spec.FullMachine
  let decl := mkIdent `BeamcProofs.Spec.FullMachine.returnCall
  evalTactic (← `(tactic| simp only [$decl:ident]))

section Moves

variable {World : Type} (move : Nat → Nat → Nat)

def moveFrame (frame : Frame) : Frame :=
  { frame with point := ⟨frame.point.modAtom, move frame.point.modAtom frame.point.pc⟩ }

def moveContinuation (caller : Continuation) : Continuation :=
  { caller with frame := moveFrame move caller.frame }

/-- The second state is the first with its PCs moved. -/
structure Moved (s t : State World) : Prop where
  frame : t.frame = moveFrame move s.frame
  stack : t.stack = s.stack.map (moveContinuation move)
  process : SameProcess s.process t.process
  handlers : s.frame.handlers = []
  saved : ∀ caller ∈ s.stack, caller.frame.handlers = [] ∧ caller.callHandler = none

/-- One step of each run: the same observable trace and moved states, the
same end, or both runs stuck. -/
def LockStep : TracedStep (State World) → TracedStep (State World) → Prop
  | .next a s', .next b t' => eraseInternalEvents a = eraseInternalEvents b ∧ Moved move s' t'
  | .done a f, .done b g => eraseInternalEvents a = eraseInternalEvents b ∧ f = g
  | .blocked a s', .blocked b t' => eraseInternalEvents a = eraseInternalEvents b ∧ Moved move s' t'
  | .stuck, .stuck => True
  | _, _ => False

variable {move}

theorem LockStep.prepend {x y : TracedStep (State World)} (lock : LockStep move x y) {a b : Trace}
    (same : eraseInternalEvents a = eraseInternalEvents b) : LockStep move (x.prepend a) (y.prepend b) := by
  cases x <;> cases y <;> simp only [LockStep, TracedStep.prepend] at lock ⊢ <;>
    first
    | trivial
    | exact lock.elim
    | exact ⟨by rw [eraseInternalEvents_append, eraseInternalEvents_append, same, lock.1], lock.2⟩

theorem LockStep.stuck : LockStep move (.stuck : TracedStep (State World)) .stuck := trivial

/-- A stuck second run is matched by a stuck first run. -/
theorem LockStep.stuck_left {x : TracedStep (State World)} (lock : LockStep move x .stuck) : x = .stuck := by
  cases x <;> first | rfl | exact (lock : False).elim

theorem charge_erased {World : Type} (runtime : Runtime World) (s : State World) (cost : Nat) :
    eraseInternalEvents (s.charge runtime cost).1 = [] := by
  have erased : eraseInternalEvents (charge runtime.sliceReds s.process.reds cost).1 = [] := by
    unfold charge
    split <;> simp [yieldTrace, eraseInternalEvents]
  simpa only [State.charge] using erased

theorem Moved.charge {runtime : Runtime World} {s t : State World} (moved : Moved move s t) (cost : Nat) :
    Moved move (s.charge runtime cost).2 (t.charge runtime cost).2 :=
  ⟨moved.frame, moved.stack, by
    have same := moved.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [← same], moved.handlers, moved.saved⟩

theorem Moved.chargeSource {runtime : Runtime World} {s t : State World} (moved : Moved move s t)
    (cost : Nat) : Moved move (s.charge runtime cost).2 t :=
  ⟨moved.frame, moved.stack, by
    have same := moved.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [same], moved.handlers, moved.saved⟩

theorem Moved.chargeTarget {runtime : Runtime World} {s t : State World} (moved : Moved move s t)
    (cost : Nat) : Moved move s (t.charge runtime cost).2 :=
  ⟨moved.frame, moved.stack, by
    have same := moved.process
    unfold SameProcess at same ⊢
    simp only [State.charge] at same ⊢
    rw [same], moved.handlers, moved.saved⟩

theorem Moved.withProcess {s t : State World} (moved : Moved move s t) {p q : Process World}
    (same : SameProcess p q) : Moved move { s with process := p } { t with process := q } :=
  ⟨moved.frame, moved.stack, same, moved.handlers, moved.saved⟩

theorem Moved.withRegs {s t : State World} (moved : Moved move s t) (regs : RegFile) :
    Moved move (s.withRegs regs) (t.withRegs regs) :=
  ⟨by simp [State.withRegs, moved.frame, moveFrame], moved.stack, moved.process, moved.handlers, moved.saved⟩

theorem Moved.atPc {s t : State World} (moved : Moved move s t) {pc pc' : Nat}
    (landed : move s.currentModule pc = pc') : Moved move (s.atPc pc) (t.atPc pc') :=
  ⟨by simp [State.atPc, moved.frame, moveFrame, ← landed, State.currentModule], moved.stack, moved.process,
    moved.handlers, moved.saved⟩

theorem Moved.module {s t : State World} (moved : Moved move s t) : t.currentModule = s.currentModule := by
  simp [State.currentModule, moved.frame, moveFrame]

theorem Moved.pc {s t : State World} (moved : Moved move s t) :
    t.frame.point.pc = move s.currentModule s.frame.point.pc := by
  simp [State.currentModule, moved.frame, moveFrame]

theorem Moved.regs {s t : State World} (moved : Moved move s t) : t.frame.regs = s.frame.regs := by
  simp [moved.frame, moveFrame]

theorem Moved.advance {s t : State World} (moved : Moved move s t)
    (next : move s.currentModule (s.frame.point.pc + 1) = t.frame.point.pc + 1) :
    Moved move s.advance t.advance :=
  moved.atPc next

theorem jump_eq (runtime : Runtime World) (s : State World) (pc : Nat) :
    FullMachine.jump runtime s pc = if pc ≤ s.frame.point.pc then
      .next (s.charge runtime 1).1 ((s.charge runtime 1).2.atPc pc) else .next [] (s.atPc pc) := by
  unfold FullMachine.jump
  split <;> rfl

theorem Moved.jump (runtime : Runtime World) {s t : State World} (moved : Moved move s t) {pc pc' : Nat}
    (landed : move s.currentModule pc = pc') :
    LockStep move (FullMachine.jump runtime s pc) (FullMachine.jump runtime t pc') := by
  rw [jump_eq, jump_eq]
  split <;> split <;> simp only [LockStep, charge_erased]
  · exact ⟨trivial, ((moved.chargeSource 1).chargeTarget 1).atPc landed⟩
  · exact ⟨by simp [eraseInternalEvents], (moved.chargeSource 1).atPc landed⟩
  · exact ⟨by simp [eraseInternalEvents], (moved.chargeTarget 1).atPc landed⟩
  · exact ⟨trivial, moved.atPc landed⟩

theorem unwind_handlerless (process : Process World) (exc : Exception) (frame : Frame)
    (stack : List Continuation) (here : frame.handlers = [])
    (saved : ∀ c ∈ stack, c.frame.handlers = [] ∧ c.callHandler = none) :
    unwind process exc frame stack = .done [.evExit exc] (.exited exc) := by
  induction stack generalizing frame with
  | nil => rw [unwind, here]
  | cons caller rest ih =>
    simp only [unwind, here, (saved caller List.mem_cons_self).2]
    exact ih caller.frame (saved caller List.mem_cons_self).1
      (fun c member => saved c (List.mem_cons_of_mem _ member))

theorem Moved.raise {s t : State World} (moved : Moved move s t) (exc : Exception) :
    LockStep move (s.raise exc) (t.raise exc) := by
  have targetHandlers : t.frame.handlers = [] := by rw [moved.frame]; exact moved.handlers
  have targetSaved : ∀ c ∈ t.stack, c.frame.handlers = [] ∧ c.callHandler = none := by
    rw [moved.stack]
    intro c member
    obtain ⟨original, inStack, rfl⟩ := List.mem_map.mp member
    exact moved.saved original inStack
  simp only [State.raise, unwind_handlerless _ _ _ _ moved.handlers moved.saved,
    unwind_handlerless _ _ _ _ targetHandlers targetSaved, LockStep, and_self]

/-- The frame the caller resumes in moves with it. -/
def AdvanceMoved (move : Nat → Nat → Nat) (s t : State World) : Prop :=
  t.advance.frame = moveFrame move s.advance.frame

theorem Moved.advanceMoved {s t : State World} (moved : Moved move s t)
    (next : move s.currentModule (s.frame.point.pc + 1) = t.frame.point.pc + 1) : AdvanceMoved move s t :=
  (moved.advance next).frame

theorem Moved.enterCall {s t : State World} (moved : Moved move s t) {m pc : Nat} (fixed : move m pc = pc)
    (args : List FullVal) (mode : CallMode) (advanced : mode ≠ .tail → AdvanceMoved move s t) :
    LockStep move (enterCall s ⟨m, pc⟩ args mode) (enterCall t ⟨m, pc⟩ args mode) := by
  have entry : (⟨⟨m, pc⟩, fun reg => args[reg]?, [], none⟩ : Frame) =
      moveFrame move ⟨⟨m, pc⟩, fun reg => args[reg]?, [], none⟩ := by
    simp [moveFrame, fixed]
  have resumed : s.advance.frame.handlers = [] := moved.handlers
  cases mode with
  | tail => exact ⟨rfl, entry, moved.stack, moved.process, rfl, moved.saved⟩
  | keep dst =>
    refine ⟨rfl, entry, ?_, moved.process, rfl, ?_⟩
    · simp only [List.map_cons, moveContinuation, moved.stack]
      rw [advanced (by simp)]
    · intro caller member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨resumed, rfl⟩
      · exact moved.saved caller later
  | keepMany dsts =>
    refine ⟨rfl, entry, ?_, moved.process, rfl, ?_⟩
    · simp only [List.map_cons, moveContinuation, moved.stack]
      rw [advanced (by simp)]
    · intro caller member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨resumed, rfl⟩
      · exact moved.saved caller later

theorem Moved.returnValues {s t : State World} (moved : Moved move s t) (values : List FullVal) :
    LockStep move (returnValues s values) (returnValues t values) := by
  unfold FullMachine.returnValues
  rw [moved.stack]
  cases stack : s.stack with
  | nil =>
    simp only [List.map_nil]
    split <;> simp [LockStep]
  | cons caller rest =>
    simp only [List.map_cons, moveContinuation, moveFrame]
    split
    · rename_i regs written
      simp only [LockStep, true_and]
      have handled : caller.frame.handlers = [] := (moved.saved caller (by rw [stack]; exact List.mem_cons_self)).1
      exact ⟨rfl, rfl, moved.process, handled,
        fun c member => moved.saved c (by rw [stack]; exact List.mem_cons_of_mem _ member)⟩
    · exact LockStep.stuck

theorem callBif_same (runtime : Runtime World) {p q : Process World} (worlds : p.world = q.world)
    (heaps : p.heap = q.heap)
    {cm cm' : Nat} (callers : cm = cm') (m n : Nat) (args : List FullVal) :
    (runtime.callBif p cm m n args).1 = (runtime.callBif q cm' m n args).1 ∧
      (runtime.callBif p cm m n args).2.2 = (runtime.callBif q cm' m n args).2.2 ∧
      (runtime.callBif p cm m n args).2.1.world = (runtime.callBif q cm' m n args).2.1.world ∧
      (runtime.callBif p cm m n args).2.1 = { p with world := (runtime.callBif p cm m n args).2.1.world } ∧
      (runtime.callBif q cm' m n args).2.1 = { q with world := (runtime.callBif q cm' m n args).2.1.world } := by
  subst callers
  rw [Runtime.callBif_bifStep, Runtime.callBif_bifStep, Runtime.bifCall_congr worlds heaps]
  rcases runtime.bifCall q cm m n args with ⟨o, w, t⟩
  simp

theorem Moved.invokeResolved (runtime : Runtime World) (exports : Exports) {s t : State World}
    (moved : Moved move s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (fixed : ∀ pc, exports m n args.length = .function pc → move m pc = pc)
    (advanced : mode ≠ .tail → AdvanceMoved move s t) :
    LockStep move (invokeResolved runtime exports s m n args mode)
      (invokeResolved runtime exports t m n args mode) := by
  unfold FullMachine.invokeResolved
  split
  · rename_i pc found
    exact moved.enterCall (fixed pc found) args mode advanced
  · have same := moved.process
    unfold SameProcess at same
    have worlds : s.process.world = t.process.world := by
      simpa using congrArg Process.world same
    have heaps : s.process.heap = t.process.heap := by
      simpa using congrArg Process.heap same
    have called := callBif_same runtime worlds heaps moved.module.symm m n args
    generalize runtime.callBif s.process s.currentModule m n args = left at called ⊢
    generalize runtime.callBif t.process t.currentModule m n args = right at called ⊢
    obtain ⟨outcome, sp, event⟩ := left
    obtain ⟨outcome', tp, event'⟩ := right
    obtain ⟨rfl, rfl, sameWorld, sourceOnly, targetOnly⟩ := called
    have next : Moved move { s with process := sp } { t with process := tp } := by
      refine moved.withProcess ?_
      unfold SameProcess
      simp only at sameWorld sourceOnly targetOnly
      obtain ⟨_, _, _, _, _⟩ := sp
      obtain ⟨_, _, _, _, _⟩ := tp
      simp only [Process.mk.injEq] at sourceOnly targetOnly sameWorld same ⊢
      simp_all
    simp only
    apply LockStep.prepend _ rfl
    cases outcome with
    | returned value =>
      unfold_return_call
      cases mode with
      | tail => exact next.returnValues [value]
      | keep dst =>
        have resumed := advanced (by simp)
        refine ⟨rfl, ?_⟩
        exact ⟨by
          simpa [State.advance, State.atPc, State.withRegs, AdvanceMoved, moveFrame, moved.regs] using resumed,
          moved.stack, next.process, moved.handlers, moved.saved⟩
      | keepMany dsts =>
        match dsts with
        | [dst] =>
          have resumed := advanced (by simp)
          refine ⟨rfl, ?_⟩
          exact ⟨by
          simpa [State.advance, State.atPc, State.withRegs, AdvanceMoved, moveFrame, moved.regs] using resumed,
            moved.stack, next.process, moved.handlers, moved.saved⟩
        | [] => exact LockStep.stuck
        | _ :: _ :: _ => exact LockStep.stuck
    | raised exc => exact next.raise exc
  · exact moved.raise _

theorem Moved.enterLocalFun {runtime : Runtime World} (funs : FunEntries) {s t : State World}
    (moved : Moved move s t) {funVal : FullVal} {m i a : Nat} {captures args : List FullVal}
    {mode : CallMode}
    (fixedFuns : ∀ m i entry, funs m i = some entry → move m entry.pc = entry.pc)
    (advanced : mode ≠ .tail → AdvanceMoved move s t) :
    LockStep move (enterLocalFun runtime funs s funVal m i a captures args mode)
      (enterLocalFun runtime funs t funVal m i a captures args mode) := by
  unfold FullMachine.enterLocalFun
  split
  · exact moved.raise _
  · split
    · rename_i entry found
      split
      · exact moved.enterCall (fixedFuns _ _ entry found) _ mode advanced
      · exact moved.raise _
    · exact moved.raise _

/-- An external call, `erlang:apply/2,3` unwrapping included: both sides unwrap alike. -/
theorem Moved.invokeExport (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    {s t : State World} (moved : Moved move s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (fixedExports : ∀ m n k pc, exports m n k = .function pc → move m pc = pc)
    (fixedFuns : ∀ m i entry, funs m i = some entry → move m entry.pc = entry.pc)
    (advanced : mode ≠ .tail → AdvanceMoved move s t) :
    LockStep move (invokeExport runtime exports funs s m n args mode)
      (invokeExport runtime exports funs t m n args mode) := by
  unfold FullMachine.invokeExport
  split
  · cases unwrapApply runtime m n args with
    | call m' f' xs evs cost =>
      exact (((moved.charge (runtime := runtime) cost).invokeResolved runtime exports
        (fixedExports _ _ _) advanced).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
    | localFun funVal m' i a captures xs evs cost =>
      exact (((moved.charge (runtime := runtime) cost).enterLocalFun funs fixedFuns
        advanced).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
    | raise exc evs cost =>
      exact (((moved.charge (runtime := runtime) cost).raise exc).prepend rfl).prepend
        ((charge_erased runtime s cost).trans (charge_erased runtime t cost).symm)
  · exact moved.invokeResolved runtime exports (fixedExports _ _ _) advanced

theorem Moved.callExt (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    {s t : State World} (moved : Moved move s t) {m n : Nat} {args : List FullVal} {mode : CallMode}
    (fixedExports : ∀ m n k pc, exports m n k = .function pc → move m pc = pc)
    (fixedFuns : ∀ m i entry, funs m i = some entry → move m entry.pc = entry.pc)
    (advanced : mode ≠ .tail → AdvanceMoved move s t) :
    LockStep move (callExt runtime exports funs s m n args mode)
      (callExt runtime exports funs t m n args mode) :=
  ((moved.charge (runtime := runtime) 1).invokeExport runtime exports funs fixedExports fixedFuns
    advanced).prepend ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)

theorem Moved.callLocal (runtime : Runtime World) {s t : State World} (moved : Moved move s t) {pc : Nat}
    (fixed : move s.currentModule pc = pc) (args : List FullVal) (mode : CallMode)
    (advanced : mode ≠ .tail → AdvanceMoved move s t) :
    LockStep move (callLocal runtime s pc args mode) (callLocal runtime t pc args mode) := by
  have entered := (moved.charge (runtime := runtime) 1).enterCall (m := s.currentModule) fixed args mode advanced
  have sameModule : (t.charge runtime 1).2.currentModule = s.currentModule := moved.module
  show LockStep move ((FullMachine.enterCall (s.charge runtime 1).2 ⟨(s.charge runtime 1).2.currentModule, pc⟩
      args mode).prepend (s.charge runtime 1).1)
    ((FullMachine.enterCall (t.charge runtime 1).2 ⟨(t.charge runtime 1).2.currentModule, pc⟩
      args mode).prepend (t.charge runtime 1).1)
  rw [sameModule]
  exact entered.prepend ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)

theorem Moved.apply (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    {s t : State World} (moved : Moved move s t) (modVal funVal : FullVal) {args : List FullVal}
    {mode : CallMode}
    (fixedExports : ∀ m n k pc, exports m n k = .function pc → move m pc = pc)
    (fixedFuns : ∀ m i entry, funs m i = some entry → move m entry.pc = entry.pc)
    (advanced : mode ≠ .tail → AdvanceMoved move s t) :
    LockStep move (apply runtime exports funs s modVal funVal args mode)
      (apply runtime exports funs t modVal funVal args mode) := by
  have charged := moved.charge (runtime := runtime) 1
  show LockStep move (TracedStep.prepend (s.charge runtime 1).1 _) (TracedStep.prepend (t.charge runtime 1).1 _)
  apply LockStep.prepend _ ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)
  split
  · exact (charged.invokeExport runtime exports funs fixedExports fixedFuns advanced).prepend rfl
  · exact charged.raise _

theorem Moved.callFun (runtime : Runtime World) (exports : Exports) (funs : FunEntries) {s t : State World}
    (moved : Moved move s t) (funVal : FullVal) {args : List FullVal} {mode : CallMode}
    (fixedExports : ∀ m n k pc, exports m n k = .function pc → move m pc = pc)
    (fixedFuns : ∀ m i entry, funs m i = some entry → move m entry.pc = entry.pc)
    (advanced : mode ≠ .tail → AdvanceMoved move s t) :
    LockStep move (callFun runtime exports funs s funVal args mode)
      (callFun runtime exports funs t funVal args mode) := by
  have charged := moved.charge (runtime := runtime) 1
  show LockStep move (TracedStep.prepend (s.charge runtime 1).1 _) (TracedStep.prepend (t.charge runtime 1).1 _)
  apply LockStep.prepend _ ((charge_erased runtime s 1).trans (charge_erased runtime t 1).symm)
  split
  · apply LockStep.prepend _ rfl
    split
    · split
      · exact charged.raise _
      · split
        · rename_i entry found
          split
          · exact charged.enterCall (fixedFuns _ _ entry found) _ mode advanced
          · exact charged.raise _
        · exact charged.raise _
    · split
      · exact charged.invokeExport runtime exports funs fixedExports fixedFuns advanced
      · exact charged.raise _
    · exact charged.raise _
  · exact charged.raise _

/-- The tables of two programs whose code moved: the same tables, whose
entries do not move. -/
structure MovedTables (move : Nat → Nat → Nat) (source target : Program) : Prop where
  exports : target.exports = source.exports
  funs : target.funs = source.funs
  exportsFixed : ∀ m n arity pc, source.exports m n arity = .function pc → move m pc = pc
  funsFixed : ∀ m i entry, source.funs m i = some entry → move m entry.pc = entry.pc

/-- A terminator continues at the next PC only through a non-tail call or a
reduction check. -/
def ResumesNext : Term → Prop
  | .checkReductions _ => True
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode | .callClosure _ _ mode
  | .callApply _ _ _ mode => mode ≠ .tail
  | _ => False

theorem Moved.plainTerm (runtime : Runtime World) {source target : Program} (tables : MovedTables move source target)
    {s t : State World} (moved : Moved move s t) (term : Term) (shape : ReferenceBlock (.control term))
    (plain : ∀ c y n, term ≠ .condBr c y n) (calls : CallsFixed move s.currentModule (.control term))
    (advanced : ResumesNext term → AdvanceMoved move s t) :
    LockStep move (execTerm runtime source s term) (execTerm runtime target t term) := by
  have regs := moved.regs
  cases term <;> simp only [ReferenceBlock] at shape
  case condBr c y n => exact (plain c y n rfl).elim
  case checkReductions cost =>
    simp only [FullSsa.execTerm]
    show LockStep move (.next (s.charge runtime cost).1 (s.charge runtime cost).2.advance)
      (.next (t.charge runtime cost).1 (t.charge runtime cost).2.advance)
    have charged := moved.charge (runtime := runtime) cost
    exact ⟨(charge_erased runtime s cost).trans (charge_erased runtime t cost).symm,
      advanced trivial, charged.stack, charged.process, charged.handlers, charged.saved⟩
  case ret value =>
    simp only [FullSsa.execTerm, regs]
    split
    · exact moved.returnValues _
    · exact LockStep.stuck
  case retMany values =>
    simp only [FullSsa.execTerm, regs]
    split
    · exact moved.returnValues _
    · exact LockStep.stuck
  case callDirect pc args mode =>
    simp only [FullSsa.execTerm, regs]
    split
    · exact moved.callLocal runtime calls _ mode advanced
    · exact LockStep.stuck
  case callWorker pc params args mode =>
    simp only [FullSsa.execTerm, regs]
    split
    · split
      · exact moved.callLocal runtime calls _ mode advanced
      · exact LockStep.stuck
    · exact LockStep.stuck
  case callImport m n args mode =>
    simp only [FullSsa.execTerm, regs, tables.exports, tables.funs]
    split
    · exact moved.callExt runtime _ _ tables.exportsFixed tables.funsFixed advanced
    · exact LockStep.stuck
  case callClosure funOperand args mode =>
    simp only [FullSsa.execTerm, regs, tables.exports, tables.funs]
    split
    · exact moved.callFun runtime _ _ _ tables.exportsFixed tables.funsFixed advanced
    · exact LockStep.stuck
  case callApply modOperand funOperand args mode =>
    simp only [FullSsa.execTerm, regs, tables.exports, tables.funs]
    split
    · exact moved.apply runtime _ _ _ _ tables.exportsFixed tables.funsFixed advanced
    · exact LockStep.stuck

/-- A conditional whose edges carry the same arguments to moved targets. -/
theorem Moved.conditional (runtime : Runtime World) {source target : Program} {s t : State World}
    (moved : Moved move s t) (condition : Operand) {yes no yes' no' : Edge}
    (yesMoved : yes'.arguments = yes.arguments ∧ move s.currentModule yes.target = yes'.target)
    (noMoved : no'.arguments = no.arguments ∧ move s.currentModule no.target = no'.target) :
    LockStep move (execTerm runtime source s (.condBr condition yes no))
      (execTerm runtime target t (.condBr condition yes' no')) := by
  simp only [FullSsa.execTerm, moved.regs]
  split
  · rename_i value _
    have edge (e e' : Edge) (relocated : e'.arguments = e.arguments ∧ move s.currentModule e.target = e'.target) :
        LockStep move (execEdge runtime s e) (execEdge runtime t e') := by
      simp only [execEdge, relocated.1, moved.regs]
      split <;> first
        | exact LockStep.stuck
        | exact (moved.withRegs _).jump runtime relocated.2
    cases value
    · exact edge no no' noMoved
    · exact edge yes yes' yesMoved
  · exact LockStep.stuck

theorem same_process_reds {p q : Process World} (same : SameProcess p q) : p = { q with reds := p.reds } := by
  cases p; cases q
  simp only [SameProcess, Process.mk.injEq] at same
  obtain ⟨rfl, _, rfl, rfl, rfl⟩ := same
  rfl

/-- A primitive whose failure continuation moves. -/
theorem Moved.primitive (runtime : Runtime World) {s t : State World} (moved : Moved move s t)
    {body body' : PrimBlock} (sameOp : body'.op = body.op) (sameArgs : body'.args = body.args)
    (sameReplacements : body'.replacements = body.replacements)
    (failure : body'.failBlock = body.failBlock.map (move s.currentModule))
    (advanced : AdvanceMoved move s t) :
    LockStep move (execPrim runtime s body) (execPrim runtime t body') := by
  have budget := BeamcProofs.Opt.FullPassSound.Licm.primitive_budget runtime s.currentModule t.process
    s.process.reds body.op
  rw [← same_process_reds moved.process] at budget
  simp only [execPrim, sameOp, sameArgs, sameReplacements, failure, moved.regs, moved.module]
  cases reads : body.args.mapM (Operand.read s.frame.regs) with
  | none => exact LockStep.stuck
  | some args =>
    simp only [budget args]
    cases evaluated : body.op.eval runtime s.currentModule t.process args with
    | malformed => exact LockStep.stuck
    | values defs process trace =>
      simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget]
      split
      · rename_i params bound
        have sameBound : bindResults s.frame.regs body.replacements defs = some params := bound
        simp only [LockStep, true_and]
        have process' : SameProcess { process with reds := s.process.reds } process := by
          simp [SameProcess]
        have resumed := advanced
        simp only [AdvanceMoved, State.advance, State.atPc, moveFrame] at resumed
        exact ⟨by simp [State.advance, State.atPc, State.withRegs, moveFrame, resumed], moved.stack, process',
          moved.handlers, moved.saved⟩
      · exact LockStep.stuck
    | failed exc process trace =>
      simp only [BeamcProofs.Opt.FullPassSound.Licm.outcomeBudget]
      have next : Moved move { s with process := { process with reds := s.process.reds } } { t with process } :=
        moved.withProcess (by simp [SameProcess])
      apply LockStep.prepend _ rfl
      cases body.failBlock with
      | none => exact next.raise exc
      | some exit => exact next.jump runtime rfl

end Moves

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
