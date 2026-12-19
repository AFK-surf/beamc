import BeamcProofs.Opt.FullPassSound.ReachingDefs
import BeamcProofs.Spec.FullSsaExtTargets

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa

abbrev PcLayout := Nat → Nat → Nat

/-- A call that saves the caller's continuation at the following pc (not a tail call). -/
def _root_.BeamcProofs.Spec.FullMachine.CallMode.Keeps : CallMode → Prop
  | .tail => False
  | .keep _ | .keepMany _ => True

def PcLayout.point (layout : PcLayout) (point : Point) : Point :=
  { point with pc := layout point.modAtom point.pc }

def PcLayout.handler (layout : PcLayout) (modAtom : Nat) (handler : Handler) : Handler :=
  { handler with target := layout modAtom handler.target }

def PcLayout.frame (layout : PcLayout) (frame : Frame) : Frame :=
  { frame with
    point := layout.point frame.point
    handlers := frame.handlers.map (layout.handler frame.point.modAtom)
    caught := frame.caught.map fun (handler, exc) => (layout.handler frame.point.modAtom handler, exc) }

def PcLayout.continuation (layout : PcLayout) (saved : Continuation) : Continuation :=
  { saved with frame := layout.frame saved.frame,
               callHandler := saved.callHandler.map (layout.handler saved.frame.point.modAtom) }

def PcLayout.state (layout : PcLayout) (state : State World) : State World :=
  { state with frame := layout.frame state.frame, stack := state.stack.map layout.continuation }

def PcLayout.result (layout : PcLayout) : TracedStep (State World) → TracedStep (State World)
  | .next trace state => .next trace (layout.state state)
  | .blocked trace state => .blocked trace (layout.state state)
  | .done trace exit => .done trace exit
  | .stuck => .stuck

theorem PcLayout.initial (layout : PcLayout) (point : Point) (process : Process World)
    (args : List FullVal) :
    layout.state (State.initial point process args) = State.initial (layout.point point) process args :=
  rfl

theorem PcLayout.state_rightInverse (layout inverse : PcLayout)
    (points : ∀ modAtom pc, layout modAtom (inverse modAtom pc) = pc) (state : State World) :
    layout.state (inverse.state state) = state := by
  have handlers (modAtom : Nat) (handler : Handler) :
      layout.handler modAtom (inverse.handler modAtom handler) = handler := by
    cases handler
    simp [PcLayout.handler, points]
  have frames (frame : Frame) : layout.frame (inverse.frame frame) = frame := by
    rcases frame with ⟨⟨modAtom, pc⟩, regs, stack, caught⟩
    have restoredHandlers :
        (stack.map (inverse.handler modAtom)).map (layout.handler modAtom) = stack := by
      induction stack with
      | nil => rfl
      | cons handler rest ih => simp only [List.map_cons, handlers, ih]
    cases caught with
    | none => simp only [PcLayout.frame, PcLayout.point, points, restoredHandlers, Option.map_none]
    | some value =>
      obtain ⟨handler, exception⟩ := value
      simp only [PcLayout.frame, PcLayout.point, points, restoredHandlers, handlers, Option.map_some]
  have continuations (saved : Continuation) :
      layout.continuation (inverse.continuation saved) = saved := by
    rcases saved with ⟨frame, dst, workers, edge⟩
    cases edge with
    | none => simp [PcLayout.continuation, frames]
    | some handler =>
      have restored := frames frame
      simp only [PcLayout.continuation, Option.map_some]
      rw [restored]
      simp only [PcLayout.frame, PcLayout.point, handlers]
  have restoredStack :
      (state.stack.map inverse.continuation).map layout.continuation = state.stack := by
    induction state.stack with
    | nil => rfl
    | cons saved rest ih => simp only [List.map_cons, continuations, ih]
  simp only [PcLayout.state, frames, restoredStack]

/-- For a continuation-stack suffix, equality after relocation is the
same as equality in the original layout. -/
theorem PcLayout.stack_eq_of_suffix (layout : PcLayout) (before after : State World)
    (suffix : ∃ discarded, before.stack = discarded ++ after.stack) :
    (layout.state before).stack = (layout.state after).stack ↔ before.stack = after.stack := by
  constructor
  · intro mapped
    have depth := congrArg List.length mapped
    obtain ⟨discarded, popped⟩ := suffix
    have lengthEq : before.stack.length = after.stack.length := by
      simpa only [PcLayout.state, List.length_map] using depth
    rw [popped, List.length_append] at lengthEq
    cases discarded with
    | nil => simpa only [List.nil_append] using popped
    | cons first rest => simp only [List.length_cons] at lengthEq; omega
  · intro same
    exact congrArg (List.map layout.continuation) same

theorem PcLayout.advance (layout : PcLayout) (state : State World)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    (layout.state state).advance = layout.state state.advance := by
  change layout state.frame.point.modAtom (state.frame.point.pc + 1) =
    layout state.frame.point.modAtom state.frame.point.pc + 1 at adjacent
  simp [State.advance, State.atPc, PcLayout.state, PcLayout.frame, PcLayout.point, adjacent]

/-- Keep the reduction behavior of jumps when compacting instructions.
The target may use different PCs, but it must distinguish forward edges
from backedges in the same way as the source. -/
theorem PcLayout.jump (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (dest : Nat)
    (direction : layout state.currentModule dest ≤ layout state.currentModule state.frame.point.pc ↔
      dest ≤ state.frame.point.pc) :
    FullMachine.jump runtime (layout.state state) (layout state.currentModule dest) =
      layout.result (FullMachine.jump runtime state dest) := by
  change (if layout state.currentModule dest ≤ layout state.currentModule state.frame.point.pc then
      let (trace, after) := (layout.state state).charge runtime 1
      TracedStep.next trace (after.atPc (layout state.currentModule dest))
    else TracedStep.next [] ((layout.state state).atPc (layout state.currentModule dest))) = _
  by_cases backward : dest ≤ state.frame.point.pc
  · rw [ite_eq_left (direction.mpr backward), FullMachine.jump, ite_eq_left backward]
    rfl
  · rw [ite_eq_right (mt direction.mp backward), FullMachine.jump, ite_eq_right backward]
    rfl

/-- Relocation leaves all returned values intact and maps the saved
caller PC, even for a worker writing several result registers. -/
theorem PcLayout.returnValues (layout : PcLayout) (state : State World) (values : List FullVal) :
    FullMachine.returnValues (layout.state state) values =
      layout.result (FullMachine.returnValues state values) := by
  cases stack : state.stack with
  | nil =>
    cases values with
    | nil => simp [FullMachine.returnValues, PcLayout.state, PcLayout.result, stack]
    | cons value values =>
      cases values <;> simp [FullMachine.returnValues, PcLayout.state, PcLayout.result, stack]
  | cons saved rest =>
    cases write : saved.frame.regs.writeMany (saved.workerDsts.getD [saved.dst]) values with
    | none =>
      simp [FullMachine.returnValues, PcLayout.state, PcLayout.continuation, PcLayout.frame,
        PcLayout.result, stack, write]
    | some regs =>
      simp only [FullMachine.returnValues, PcLayout.state, PcLayout.continuation, PcLayout.frame,
        PcLayout.result, stack, List.map_cons, write]

/-- Exception propagation traverses the same frames and installs the same
caught exception, with the landing pad and saved continuations relocated. -/
theorem PcLayout.unwind (layout : PcLayout) (process : Process World) (exception : Exception)
    (frame : Frame) (stack : List Continuation) :
    FullMachine.unwind process exception (layout.frame frame) (stack.map layout.continuation) =
      layout.result (FullMachine.unwind process exception frame stack) := by
  induction stack generalizing frame with
  | nil =>
    cases handlers : frame.handlers <;>
      simp [FullMachine.unwind, handlers, PcLayout.frame, PcLayout.handler, PcLayout.point,
        PcLayout.result, PcLayout.state]
  | cons saved stack ih =>
    cases handlers : frame.handlers with
    | nil =>
      cases edge : saved.callHandler with
      | none =>
        have lhs : FullMachine.unwind process exception (layout.frame frame)
            ((saved :: stack).map layout.continuation) =
            FullMachine.unwind process exception (layout.frame saved.frame) (stack.map layout.continuation) := by
          conv_lhs => rw [FullMachine.unwind.eq_def]
          simp [PcLayout.frame, handlers, PcLayout.continuation, edge]
        have rhs : FullMachine.unwind process exception frame (saved :: stack) =
            FullMachine.unwind process exception saved.frame stack := by
          conv_lhs => rw [FullMachine.unwind.eq_def]
          simp [handlers, edge]
        rw [lhs, rhs]
        exact ih saved.frame
      | some handler =>
        simp [FullMachine.unwind, handlers, edge, PcLayout.frame, PcLayout.handler, PcLayout.point,
          PcLayout.continuation, PcLayout.result, PcLayout.state]
    | cons handler rest =>
      simp [FullMachine.unwind, handlers, PcLayout.frame, PcLayout.handler, PcLayout.point,
        PcLayout.continuation, PcLayout.result, PcLayout.state]

theorem PcLayout.raise (layout : PcLayout) (state : State World) (exception : Exception) :
    (layout.state state).raise exception = layout.result (state.raise exception) :=
  layout.unwind state.process exception state.frame state.stack

private theorem PcLayout.advanceHandlers (layout : PcLayout) (state : State World)
    (handlers : List Handler)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    TracedStep.next [] { (layout.state state).advance with frame :=
        { (layout.state state).advance.frame with handlers := handlers.map (layout.handler state.currentModule) } } =
      layout.result (TracedStep.next [] { state.advance with frame := { state.advance.frame with handlers } }) :=
  congrArg (fun next => TracedStep.next [] { next with frame :=
      { next.frame with handlers := handlers.map (layout.handler state.currentModule) } })
    (layout.advance state adjacent)

theorem PcLayout.pushHandler (layout : PcLayout) (state : State World) (slot target : Nat)
    (kind : HandlerKind)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.pushHandler (layout.state state) slot (layout state.currentModule target) kind =
      layout.result (FullMachine.pushHandler state slot target kind) :=
  layout.advanceHandlers state (⟨slot, target, kind⟩ :: state.frame.handlers) adjacent

private theorem PcLayout.popHandler (layout : PcLayout) (state : State World)
    (slot : Nat) (kind : HandlerKind)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    (match (layout.state state).frame.handlers with
    | handler :: rest =>
      if handler.slot == slot && handler.kind == kind then
        TracedStep.next [] { (layout.state state).advance with frame :=
          { (layout.state state).advance.frame with handlers := rest } }
      else .stuck
    | [] => .stuck) =
    layout.result (match state.frame.handlers with
    | handler :: rest =>
      if handler.slot == slot && handler.kind == kind then
        TracedStep.next [] { state.advance with frame := { state.advance.frame with handlers := rest } }
      else .stuck
    | [] => .stuck) := by
  have relocated : (layout.state state).frame.handlers = state.frame.handlers.map (layout.handler state.currentModule) :=
    rfl
  rw [relocated]
  cases state.frame.handlers with
  | nil => rfl
  | cons handler rest =>
    change (if handler.slot == slot && handler.kind == kind then
      TracedStep.next [] { (layout.state state).advance with frame :=
        { (layout.state state).advance.frame with handlers := rest.map (layout.handler state.currentModule) } }
      else .stuck) = _
    by_cases sameHandler : (handler.slot == slot && handler.kind == kind) = true
    · simp only [ite_eq_left sameHandler]
      exact layout.advanceHandlers state rest adjacent
    · simp only [ite_eq_right sameHandler, PcLayout.result]

theorem PcLayout.tryEnd (layout : PcLayout) (state : State World) (slot : Nat)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.tryEnd (layout.state state) slot = layout.result (FullMachine.tryEnd state slot) :=
  layout.popHandler state slot .tryHandler adjacent

private theorem PcLayout.resumeCaught (layout : PcLayout) (state : State World) (regs : RegFile)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    TracedStep.next [] { (layout.state state).advance with frame :=
        { (layout.state state).advance.frame with regs, caught := none } } =
      layout.result (TracedStep.next [] { state.advance with frame :=
        { state.advance.frame with regs, caught := none } }) :=
  congrArg (fun next => TracedStep.next [] { next with frame :=
    { next.frame with regs, caught := none } }) (layout.advance state adjacent)

theorem PcLayout.tryCase (layout : PcLayout) (state : State World) (slot : Nat)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.tryCase (layout.state state) slot = layout.result (FullMachine.tryCase state slot) := by
  have relocated : (layout.state state).frame.caught =
      state.frame.caught.map (fun (handler, exc) => (layout.handler state.currentModule handler, exc)) :=
    rfl
  simp only [FullMachine.tryCase, relocated]
  cases state.frame.caught with
  | none => rfl
  | some caught =>
    obtain ⟨handler, exc⟩ := caught
    by_cases sameHandler : (handler.slot == slot && handler.kind == .tryHandler) = true
    · let regs := ((state.frame.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1 exc.reason).write 2
        (.rawStacktrace exc.cls exc.stacktrace)
      simp only [Option.map_some, PcLayout.handler, ite_eq_left sameHandler]
      exact layout.resumeCaught state regs adjacent
    · simp only [Option.map_some, PcLayout.handler, ite_eq_right sameHandler, PcLayout.result]

theorem PcLayout.catchEnd (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (slot : Nat)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.catchEnd runtime (layout.state state) slot =
      layout.result (FullMachine.catchEnd runtime state slot) := by
  have relocated : (layout.state state).frame.caught =
      state.frame.caught.map (fun (handler, exc) => (layout.handler state.currentModule handler, exc)) :=
    rfl
  simp only [FullMachine.catchEnd, relocated]
  cases state.frame.caught with
  | none => exact layout.popHandler state slot .catchHandler adjacent
  | some caught =>
    obtain ⟨handler, exc⟩ := caught
    by_cases sameHandler : (handler.slot == slot && handler.kind == .catchHandler) = true
    · let value : FullVal := match exc.cls with
        | .throw => exc.reason
        | .exit => .tuple [.atom runtime.exceptionExitAtom, exc.reason]
        | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, exc.stacktrace]]
      simp only [Option.map_some, PcLayout.handler, ite_eq_left sameHandler]
      exact layout.resumeCaught state (state.frame.regs.write 0 value) adjacent
    · simp only [Option.map_some, PcLayout.handler, ite_eq_right sameHandler, PcLayout.result]

/-- A kept call saves the relocated continuation at the following PC.
Passes that remove intervening instructions must establish this adjacency
for each surviving non-tail call. -/
theorem PcLayout.enterCall (layout : PcLayout) (state : State World) (point : Point)
    (args : List FullVal) (mode : CallMode)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.enterCall (layout.state state) (layout.point point) args mode =
      layout.result (FullMachine.enterCall state point args mode) := by
  cases mode with
  | tail =>
    simp [FullMachine.enterCall, PcLayout.result, PcLayout.state, PcLayout.continuation,
      PcLayout.frame, PcLayout.point]
  | keep dst =>
    have adjacent := adjacent trivial
    change layout state.frame.point.modAtom (state.frame.point.pc + 1) =
      layout state.frame.point.modAtom state.frame.point.pc + 1 at adjacent
    simp [FullMachine.enterCall, PcLayout.result, PcLayout.state, PcLayout.continuation,
      PcLayout.frame, PcLayout.point, State.advance, State.atPc, adjacent]
  | keepMany dsts =>
    have adjacent := adjacent trivial
    change layout state.frame.point.modAtom (state.frame.point.pc + 1) =
      layout state.frame.point.modAtom state.frame.point.pc + 1 at adjacent
    simp [FullMachine.enterCall, PcLayout.result, PcLayout.state, PcLayout.continuation,
      PcLayout.frame, PcLayout.point, State.advance, State.atPc, adjacent]

theorem PcLayout.prepend (layout : PcLayout) (trace : Trace) (step : TracedStep (State World)) :
    layout.result (step.prepend trace) = (layout.result step).prepend trace := by
  cases step <;> rfl

theorem PcLayout.callLocal (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (pc : Nat) (args : List FullVal) (mode : CallMode)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.callLocal runtime (layout.state state) (layout state.currentModule pc) args mode =
      layout.result (FullMachine.callLocal runtime state pc args mode) := by
  let charged := (state.charge runtime 1).2
  let trace := (state.charge runtime 1).1
  change (FullMachine.enterCall (layout.state charged)
      (layout.point ⟨state.currentModule, pc⟩) args mode).prepend trace =
    layout.result ((FullMachine.enterCall charged ⟨state.currentModule, pc⟩ args mode).prepend trace)
  rw [layout.prepend, layout.enterCall charged _ args mode adjacent]

/-- Kept primitives see the same arguments, trace and process, while their
normal and exceptional control successors follow the new layout. -/
theorem PcLayout.execPrim (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (body : PrimBlock) (read : Operand → Operand)
    (sameReads : (body.args.map read).mapM (Operand.read (layout.state state).frame.regs) =
      body.args.mapM (Operand.read state.frame.regs))
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1)
    (failDirection : ∀ target ∈ body.failBlock,
      layout state.currentModule target ≤ layout state.currentModule state.frame.point.pc ↔
        target ≤ state.frame.point.pc) :
    FullSsa.execPrim runtime (layout.state state)
      { body with args := body.args.map read, failBlock := body.failBlock.map (layout state.currentModule) } =
    layout.result (FullSsa.execPrim runtime state body) := by
  simp only [FullSsa.execPrim, sameReads]
  cases inputs : body.args.mapM (Operand.read state.frame.regs) with
  | none => rfl
  | some args =>
    have sameEval : body.op.eval runtime (layout.state state).currentModule
        (layout.state state).process args = body.op.eval runtime state.currentModule state.process args := rfl
    have sameRegs : (layout.state state).frame.regs = state.frame.regs := rfl
    simp only [sameEval, sameRegs]
    cases evaluates : body.op.eval runtime state.currentModule state.process args with
    | malformed => rfl
    | values defs process trace =>
      cases bind : bindResults state.frame.regs body.replacements defs with
      | none => simp only [bind, PcLayout.result]
      | some regs =>
        simp only [bind]
        let updated : State World := { state with process }
        exact congrArg (fun s => TracedStep.next trace (s.withRegs regs))
          (layout.advance updated adjacent)
    | failed exception process trace =>
      let updated : State World := { state with process }
      cases failure : body.failBlock with
      | none =>
        change ((layout.state updated).raise exception).prepend trace =
          layout.result ((updated.raise exception).prepend trace)
        rw [layout.prepend, layout.raise]
      | some target =>
        change (FullMachine.jump runtime (layout.state updated)
            (layout state.currentModule target)).prepend trace =
          layout.result ((FullMachine.jump runtime updated target).prepend trace)
        rw [layout.prepend]
        exact congrArg (fun output => output.prepend trace)
          (layout.jump runtime updated target (failDirection target (by simp [failure])))

def PcLayout.exports (layout : PcLayout) (exports : Exports) : Exports :=
  fun modAtom funAtom arity =>
    match exports modAtom funAtom arity with
    | .function pc => .function (layout modAtom pc)
    | other => other

def PcLayout.closures (layout : PcLayout) (funs : FunEntries) : FunEntries :=
  fun modAtom index => (funs modAtom index).map fun entry =>
    { entry with pc := layout modAtom entry.pc }

theorem PcLayout.invokeFunction (layout : PcLayout) (runtime : Runtime World) (exports : Exports)
    (state : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode)
    (found : exports modAtom funAtom args.length = .function target)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    invokeResolved runtime (layout.exports exports) (layout.state state) modAtom funAtom args mode =
      layout.result (invokeResolved runtime exports state modAtom funAtom args mode) := by
  simpa only [invokeResolved, PcLayout.exports, PcLayout.point, found] using
    layout.enterCall state ⟨modAtom, target⟩ args mode adjacent

/-- Export dispatch commutes with relocation on resolved calls, BIFs and
undefined exports. The BIF sees the original caller module and arguments. -/
theorem PcLayout.invokeResolved (layout : PcLayout) (runtime : Runtime World) (exports : Exports)
    (state : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.invokeResolved runtime (layout.exports exports) (layout.state state) modAtom funAtom args mode =
      layout.result (FullMachine.invokeResolved runtime exports state modAtom funAtom args mode) := by
  cases found : exports modAtom funAtom args.length with
  | function target =>
    exact layout.invokeFunction runtime exports state modAtom funAtom args mode found adjacent
  | undefined =>
    simp only [FullMachine.invokeResolved, PcLayout.exports, found]
    exact layout.raise state ⟨.error, .atom atomUndef, .nil⟩
  | builtin =>
    have evaluates :
        runtime.callBif (layout.state state).process (layout.state state).currentModule modAtom funAtom args =
          runtime.callBif state.process state.currentModule modAtom funAtom args := rfl
    simp only [FullMachine.invokeResolved, PcLayout.exports, found, evaluates]
    obtain ⟨outcome, process, event⟩ := runtime.callBif state.process state.currentModule modAtom funAtom args
    let updated := { state with process }
    rw [layout.prepend]
    apply congrArg (TracedStep.prepend event)
    cases outcome with
    | raised exception => exact layout.raise updated exception
    | returned value =>
      have kept (next : layout state.currentModule (state.frame.point.pc + 1) =
          layout state.currentModule state.frame.point.pc + 1) (dst : Nat) :
          TracedStep.next [] ((layout.state updated).advance.withRegs (updated.frame.regs.write dst value)) =
            TracedStep.next [] (layout.state (updated.advance.withRegs (updated.frame.regs.write dst value))) :=
        congrArg (fun next => TracedStep.next [] (next.withRegs (updated.frame.regs.write dst value)))
          (layout.advance updated next)
      cases mode with
      | tail => exact layout.returnValues updated [value]
      | keep dst => exact kept (adjacent trivial) dst
      | keepMany dsts =>
        cases dsts with
        | nil => rfl
        | cons dst rest =>
          cases rest with
          | nil => exact kept (adjacent trivial) dst
          | cons _ _ => rfl

/-- Entering a local fun (`apply(Fun, As)` after unwrapping) moves the callee's PC and keeps the
arity and signature checks. -/
theorem PcLayout.enterLocalFun (layout : PcLayout) (runtime : Runtime World) (funs : FunEntries) (state : State World)
    (funVal : FullVal) (modAtom index arity : Nat) (captures args : List FullVal) (mode : CallMode)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.enterLocalFun runtime (layout.closures funs) (layout.state state) funVal modAtom index arity
      captures args mode =
    layout.result (FullMachine.enterLocalFun runtime funs state funVal modAtom index arity captures args mode) := by
  by_cases count : args.length = arity
  · simp only [FullMachine.enterLocalFun, count, ne_eq, not_true_eq_false, ite_false]
    cases found : funs modAtom index with
    | none =>
      simp only [PcLayout.closures, found, Option.map_none]
      exact layout.raise state _
    | some entry =>
      simp only [PcLayout.closures, found, Option.map_some]
      by_cases signature : entry.signature = ⟨arity, captures.length⟩
      · simp only [signature, ite_true]
        exact layout.enterCall state ⟨modAtom, entry.pc⟩ (args ++ captures) mode adjacent
      · simp only [signature, ite_false]
        exact layout.raise state _
  · simp only [FullMachine.enterLocalFun, count, ne_eq, not_false_eq_true, ite_true]
    exact layout.raise state _

/-- Export dispatch, `erlang:apply/2,3` unwrapping included, commutes with relocation: the unwrap
reads only the runtime and the arguments. -/
theorem PcLayout.invokeExport (layout : PcLayout) (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (state : State World) (modAtom funAtom : Nat) (args : List FullVal)
    (mode : CallMode)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.invokeExport runtime (layout.exports exports) (layout.closures funs) (layout.state state)
      modAtom funAtom args mode =
      layout.result (FullMachine.invokeExport runtime exports funs state modAtom funAtom args mode) := by
  unfold FullMachine.invokeExport
  split
  · cases unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      let charged := (state.charge runtime cost).2
      let trace := (state.charge runtime cost).1
      change TracedStep.prepend trace (TracedStep.prepend evs
          (FullMachine.invokeResolved runtime (layout.exports exports) (layout.state charged) m f xs mode)) =
        layout.result (TracedStep.prepend trace (TracedStep.prepend evs
          (FullMachine.invokeResolved runtime exports charged m f xs mode)))
      rw [layout.prepend, layout.prepend, layout.invokeResolved runtime exports charged m f xs mode adjacent]
    | localFun funVal m index arity captures xs evs cost =>
      let charged := (state.charge runtime cost).2
      let trace := (state.charge runtime cost).1
      change TracedStep.prepend trace (TracedStep.prepend evs
          (FullMachine.enterLocalFun runtime (layout.closures funs) (layout.state charged) funVal m index arity
            captures xs mode)) =
        layout.result (TracedStep.prepend trace (TracedStep.prepend evs
          (FullMachine.enterLocalFun runtime funs charged funVal m index arity captures xs mode)))
      rw [layout.prepend, layout.prepend,
        layout.enterLocalFun runtime funs charged funVal m index arity captures xs mode adjacent]
    | raise exc evs cost =>
      let charged := (state.charge runtime cost).2
      let trace := (state.charge runtime cost).1
      change TracedStep.prepend trace (TracedStep.prepend evs ((layout.state charged).raise exc)) =
        layout.result (TracedStep.prepend trace (TracedStep.prepend evs (charged.raise exc)))
      rw [layout.prepend, layout.prepend, layout.raise charged exc]
  · exact layout.invokeResolved runtime exports state modAtom funAtom args mode adjacent

theorem PcLayout.callExt (layout : PcLayout) (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (state : State World) (modAtom funAtom : Nat) (args : List FullVal)
    (mode : CallMode)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.callExt runtime (layout.exports exports) (layout.closures funs) (layout.state state)
      modAtom funAtom args mode =
      layout.result (FullMachine.callExt runtime exports funs state modAtom funAtom args mode) := by
  let charged := (state.charge runtime 1).2
  let trace := (state.charge runtime 1).1
  change (FullMachine.invokeExport runtime (layout.exports exports) (layout.closures funs)
      (layout.state charged) modAtom funAtom args mode).prepend trace =
    layout.result ((FullMachine.invokeExport runtime exports funs charged
      modAtom funAtom args mode).prepend trace)
  rw [layout.prepend, layout.invokeExport runtime exports funs charged modAtom funAtom args mode adjacent]

/-- A local closure call still reports the same logical function identity
and appends the same capture values after moving the callee's PC. -/
theorem PcLayout.callLocalClosure (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (exports : Exports) (funs : FunEntries) (modAtom index arity : Nat)
    (captures args : List FullVal) (mode : CallMode)
    (found : funs modAtom index = some entry) (count : args.length = arity)
    (signature : entry.signature = ⟨arity, captures.length⟩)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    callFun runtime (layout.exports exports) (layout.closures funs) (layout.state state)
      (.fn (.local modAtom index arity) captures) args mode =
    layout.result (callFun runtime exports funs state (.fn (.local modAtom index arity) captures) args mode) := by
  simp only [callFun, count, ne_eq, not_true_eq_false, ite_false, PcLayout.closures, found,
    Option.map_some, signature, ite_true]
  let charged := (state.charge runtime 1).2
  let event : Trace := [.evFunCall (.local modAtom index arity) args]
  let trace := (state.charge runtime 1).1
  change ((FullMachine.enterCall (layout.state charged) (layout.point ⟨modAtom, entry.pc⟩)
      (args ++ captures) mode).prepend event).prepend trace =
    layout.result (((FullMachine.enterCall charged ⟨modAtom, entry.pc⟩
      (args ++ captures) mode).prepend event).prepend trace)
  rw [layout.prepend, layout.prepend, layout.enterCall charged _ _ mode adjacent]

/-- Closure lookup and dynamic dispatch preserve their events and failures,
including arity and capture checks before entering the relocated body. -/
theorem PcLayout.callFun (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (exports : Exports) (funs : FunEntries) (funVal : FullVal) (args : List FullVal)
    (mode : CallMode)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.callFun runtime (layout.exports exports) (layout.closures funs)
      (layout.state state) funVal args mode =
    layout.result (FullMachine.callFun runtime exports funs state funVal args mode) := by
  let charged := (state.charge runtime 1).2
  let trace := (state.charge runtime 1).1
  have charge_trace : ((layout.state state).charge runtime 1).1 = trace := rfl
  have charge_state : ((layout.state state).charge runtime 1).2 = layout.state charged := rfl
  simp only [FullMachine.callFun, charge_trace, charge_state, layout.prepend]
  apply congrArg (TracedStep.prepend trace)
  cases funVal <;> try exact layout.raise charged _
  case fn target captures =>
    rw [layout.prepend]
    apply congrArg (TracedStep.prepend [.evFunCall target args])
    cases target with
    | legacy _ => exact layout.raise charged _
    | exported modAtom funAtom arity =>
      by_cases count : args.length = arity
      · simp only [count, ite_true]
        exact layout.invokeExport runtime exports funs charged modAtom funAtom args mode adjacent
      · simp only [count, ite_false]
        exact layout.raise charged _
    | «local» modAtom index arity =>
      by_cases count : args.length = arity
      · simp only [count, ne_eq, not_true_eq_false, ite_false]
        cases found : funs modAtom index with
        | none =>
          simp only [PcLayout.closures, found, Option.map_none]
          exact layout.raise charged _
        | some entry =>
          simp only [PcLayout.closures, found, Option.map_some]
          by_cases signature : entry.signature = ⟨arity, captures.length⟩
          · simp only [signature, ite_true]
            exact layout.enterCall charged ⟨modAtom, entry.pc⟩ (args ++ captures) mode adjacent
          · simp only [signature, ite_false]
            exact layout.raise charged _
      · simp only [count, ne_eq, not_false_eq_true, ite_true]
        exact layout.raise charged _

theorem PcLayout.applyCall (layout : PcLayout) (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (state : State World) (modVal funVal : FullVal) (args : List FullVal)
    (mode : CallMode)
    (adjacent : mode.Keeps → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.apply runtime (layout.exports exports) (layout.closures funs) (layout.state state)
      modVal funVal args mode =
      layout.result (FullMachine.apply runtime exports funs state modVal funVal args mode) := by
  let charged := (state.charge runtime 1).2
  let trace := (state.charge runtime 1).1
  have charge_trace : ((layout.state state).charge runtime 1).1 = trace := rfl
  have charge_state : ((layout.state state).charge runtime 1).2 = layout.state charged := rfl
  simp only [FullMachine.apply, charge_trace, charge_state, layout.prepend]
  apply congrArg (TracedStep.prepend trace)
  cases modVal <;> try exact layout.raise charged _
  case atom modAtom =>
    cases funVal <;> try exact layout.raise charged _
    case atom funAtom =>
      rw [layout.prepend]
      exact congrArg (TracedStep.prepend [.evApply modAtom funAtom args])
        (layout.invokeExport runtime exports funs charged modAtom funAtom args mode adjacent)

/-- A relocated receive uses the same mailbox and world. It resumes at
the relocated edge or advances at the relocated timeout continuation. -/
theorem PcLayout.waitTimeout (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (resume : Nat) (timeout : FullVal)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1)
    (direction : layout state.currentModule resume ≤ layout state.currentModule state.frame.point.pc ↔
      resume ≤ state.frame.point.pc) :
    FullMachine.waitTimeout runtime (layout.state state) (layout state.currentModule resume) timeout =
      layout.result (FullMachine.waitTimeout runtime state resume timeout) := by
  have samePeek : (layout.state state).process.mailbox.peek = state.process.mailbox.peek := rfl
  have sameWait (duration : Option Nat) :
      runtime.wait (layout.state state).process.world (layout.state state).process.pid duration =
        runtime.wait state.process.world state.process.pid duration := rfl
  have resetMailbox (process : Process World) (events : Trace) :
      let next := { state with process }
      let reset := { process with mailbox := process.mailbox.reset }
      TracedStep.next events { (layout.state next).advance with process := reset } =
        layout.result (TracedStep.next events { next.advance with process := reset }) :=
    congrArg (fun next => TracedStep.next events
      { next with process := { process with mailbox := process.mailbox.reset } })
      (layout.advance { state with process } adjacent)
  simp only [FullMachine.waitTimeout, samePeek, sameWait]
  cases FullMachine.timeoutValue runtime timeout with
  | none => exact layout.raise state _
  | some duration =>
    by_cases pending : state.process.mailbox.peek.isSome
    · simp only [ite_eq_left pending]
      exact layout.jump runtime state resume direction
    · simp only [ite_eq_right pending]
      by_cases immediate : duration = some 0
      · simp only [ite_eq_left immediate]
        exact resetMailbox state.process []
      · simp only [ite_eq_right immediate]
        cases waited : runtime.wait state.process.world state.process.pid duration with
        | mk outcome world =>
          simp only [waited]
          cases outcome with
          | blocked => rfl
          | timedOut =>
            by_cases finite : duration.isSome
            · simp only [ite_eq_left finite]
              exact resetMailbox { state.process with world } [.evYield]
            · simp only [ite_eq_right finite]
              rfl
          | arrived messages =>
            let mailbox := messages.foldl (fun mb (priority, message) => mb.enqueue priority message)
              state.process.mailbox
            let next := { state with process := { state.process with world, mailbox } }
            rw [layout.prepend]
            exact congrArg (TracedStep.prepend [.evYield]) (layout.jump runtime next resume direction)

/-- Closure identities and arities come from the linked function table.
Only the executable PC moves with the new layout. -/
theorem PcLayout.closure_signatures (layout : PcLayout) (funs : FunEntries) :
    funSignatures (layout.closures funs) = funSignatures funs := by
  funext modAtom index
  cases found : funs modAtom index <;> simp [funSignatures, PcLayout.closures, found]

theorem PcLayout.exportedCall_entry (layout : PcLayout) (call : ExportedCall)
    {source target : Program} (relocated : target.exports = layout.exports source.exports) :
    call.entry target = (call.entry source).map layout.point := by
  unfold ExportedCall.entry
  rw [relocated]
  by_cases boxed : call.args.all (CallRep.accepts .term)
  · cases found : source.exports call.modAtom call.funAtom call.args.length <;>
      simp [boxed, PcLayout.exports, PcLayout.point, found]
  · simp [boxed]

private def rewriteEdge (pc : Nat → Nat) (read : Operand → Operand) (edge : Edge) : Edge :=
  ⟨pc edge.target, edge.arguments.map fun (slot, value) => (slot, read value)⟩

private theorem edgeOperands_agree (regs : RegFile) (read : Operand → Operand)
    (arguments : List (Nat × Operand))
    (unchanged : ∀ arg ∈ arguments, (read arg.2).read regs = arg.2.read regs) :
    (arguments.map fun (dst, operand) => (dst, read operand)).mapM
        (fun (dst, operand) => (operand.read regs).map (dst, ·)) =
      arguments.mapM (fun (dst, operand) => (operand.read regs).map (dst, ·)) := by
  induction arguments with
  | nil => rfl
  | cons argument arguments ih =>
    rcases argument with ⟨dst, operand⟩
    have head := unchanged (dst, operand) (by simp)
    have rest := ih (fun arg member => unchanged arg (by simp [member]))
    simp only [List.map_cons, List.mapM_cons, head, rest]

theorem PcLayout.execEdge (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (edge : Edge) (read : Operand → Operand)
    (unchanged : ∀ arg ∈ edge.arguments, (read arg.2).read state.frame.regs = arg.2.read state.frame.regs)
    (direction : layout state.currentModule edge.target ≤ layout state.currentModule state.frame.point.pc ↔
      edge.target ≤ state.frame.point.pc) :
    FullSsa.execEdge runtime (layout.state state) (rewriteEdge (layout state.currentModule) read edge) =
      layout.result (FullSsa.execEdge runtime state edge) := by
  have regs : (layout.state state).frame.regs = state.frame.regs := rfl
  simp only [FullSsa.execEdge, rewriteEdge, regs,
    edgeOperands_agree state.frame.regs read edge.arguments unchanged]
  cases reads : edge.arguments.mapM
      (fun (dst, operand) => (operand.read state.frame.regs).map (dst, ·)) with
  | none => rfl
  | some values =>
    let copied := values.foldl (fun regs (pair : Nat × FullVal) => regs.write pair.1 pair.2) state.frame.regs
    exact layout.jump runtime (state.withRegs copied) edge.target direction

private def rewriteControl (pc : Nat → Nat) (read : Operand → Operand) : Term → Term
  | .branch target => .branch (pc target)
  | .condBr condition yes no => .condBr (read condition) (rewriteEdge pc read yes) (rewriteEdge pc read no)
  | .installHandler slot target kind => .installHandler slot (pc target) kind
  | .raiseTryClause value => .raiseTryClause (read value)
  | .throwException cls reason trace => .throwException cls (read reason) (read trace)
  | .callDirect target args mode => .callDirect (pc target) (args.map read) mode
  | .reenterLocal target args => .reenterLocal (pc target) (args.map read)
  | .callWorker target params args mode => .callWorker (pc target) params (args.map read) mode
  | .callImport m f args mode => .callImport m f (args.map read) mode
  | .callClosure closure args mode => .callClosure (read closure) (args.map read) mode
  | .callApply m f args mode => .callApply (read m) (read f) (args.map read) mode
  | .recvWait resume timeout => .recvWait (pc resume) (read timeout)
  | .recvWaitForever resume => .recvWaitForever (pc resume)
  | .ret value => .ret (read value)
  | .retMany values => .retMany (values.map read)
  | term@(.removeTry ..) | term@(.landingPad ..) | term@(.finishCatch ..) |
    term@(.checkReductions ..) => term

theorem PcLayout.conditional (layout : PcLayout) (runtime : Runtime World)
    (source target : Program) (state : State World) (condition : Operand) (yes no : Edge)
    (read : Operand → Operand)
    (test : (read condition).read state.frame.regs = condition.read state.frame.regs)
    (unchanged : ∀ edge ∈ [yes, no], ∀ arg ∈ edge.arguments,
      (read arg.2).read state.frame.regs = arg.2.read state.frame.regs)
    (direction : ∀ edge ∈ [yes, no],
      layout state.currentModule edge.target ≤ layout state.currentModule state.frame.point.pc ↔
        edge.target ≤ state.frame.point.pc) :
    execTerm runtime target (layout.state state) (rewriteControl (layout state.currentModule) read
        (.condBr condition yes no)) =
      layout.result (execTerm runtime source state (.condBr condition yes no)) := by
  have regs : (layout.state state).frame.regs = state.frame.regs := rfl
  simp only [execTerm, rewriteControl, regs, test]
  generalize condition.read state.frame.regs = evaluated
  cases evaluated with
  | none => rfl
  | some value =>
    cases value <;> try rfl
    case bool choosesYes =>
      cases choosesYes
      · exact layout.execEdge runtime state no read (unchanged no (by simp)) (direction no (by simp))
      · exact layout.execEdge runtime state yes read (unchanged yes (by simp)) (direction yes (by simp))

/-- Operands read by control instructions, including each parallel edge copy. -/
def controlOperands : Term → List Operand
  | .condBr condition yes no =>
    condition :: [yes, no].flatMap fun edge => edge.arguments.map Prod.snd
  | .raiseTryClause value | .recvWait _ value | .ret value => [value]
  | .throwException _ reason trace => [reason, trace]
  | .callDirect _ args _ | .reenterLocal _ args | .callWorker _ _ args _ |
    .callImport _ _ args _ | .retMany args => args
  | .callClosure closure args _ => closure :: args
  | .callApply modOperand funOperand args _ => modOperand :: funOperand :: args
  | .branch .. | .installHandler .. | .removeTry .. | .landingPad .. |
    .finishCatch .. | .checkReductions .. | .recvWaitForever .. => []

private theorem mapM_read_congr (regs : RegFile) (read : Operand → Operand) (operands : List Operand)
    (unchanged : ∀ operand ∈ operands, (read operand).read regs = operand.read regs) :
    (operands.map read).mapM (Operand.read regs) = operands.mapM (Operand.read regs) := by
  induction operands with
  | nil => rfl
  | cons operand operands ih =>
    have first := unchanged operand (by simp)
    have rest := ih (fun value member => unchanged value (by simp [member]))
    simp only [List.map_cons, List.mapM_cons, first, rest]

/-- Whether a control row can continue at the physical row after it: handler bookkeeping,
receive timeouts, reduction checks, and calls that save a return address (`mode.Keeps`). A
tail call, a jump, a return or a raise never does. -/
def _root_.BeamcProofs.Spec.FullSsa.Term.HasFallthrough : Term → Prop
  | .installHandler .. | .removeTry .. | .landingPad .. | .finishCatch .. | .checkReductions ..
  | .recvWait .. | .recvWaitForever .. => True
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode | .callClosure _ _ mode
  | .callApply _ _ _ mode => mode.Keeps
  | _ => False

/-- The jump destinations whose direction (backward or forward) a control row inspects. -/
def _root_.BeamcProofs.Spec.FullSsa.Term.JumpTarget (term : Term) (destination : Nat) : Prop :=
  match term with
  | .branch target | .recvWait target _ | .recvWaitForever target => destination = target
  | .condBr _ yes no => destination = yes.target ∨ destination = no.target
  | _ => False

/-- Whether a row can continue at the physical row after it. Only these rows need their
successor to stay adjacent under a relocation, so rows may be inserted after a row that never
falls through (a jump, a return, a tail call, a select). -/
def HasFallthrough : Block → Prop
  | .prim _ => True
  | .control term => term.HasFallthrough
  | .ext (.caughtCall term _) => term.HasFallthrough
  | .ext (.select ..) => False
  | .ext _ => True

/-- The jump destinations whose direction a row inspects. A wait's timeout continues at the
next row, whose direction follows from adjacency, and its resume edge is measured from the
next row (`RowLayout`'s third part); handler targets are relocated, never compared. -/
def JumpTarget (row : Block) (destination : Nat) : Prop :=
  match row with
  | .prim body => destination ∈ body.failBlock
  | .control term => term.JumpTarget destination
  | .ext (.primitive _ _ _ failure) => destination ∈ failure
  | .ext (.caughtCall term _) => term.JumpTarget destination
  | .ext (.select _ _ cases fallback) =>
    ∃ edge, (edge = fallback ∨ edge ∈ cases.map Prod.snd) ∧ destination = edge.target
  | .ext _ => False

/-- What a relocation must keep for one row at `point`: its successor adjacent if it falls
through, the direction of every jump it inspects, and, for a wait, the direction of its resume
edge from the next row. -/
def RowLayout (layout : PcLayout) (point : Point) (row : Block) : Prop :=
  (HasFallthrough row → layout point.modAtom (point.pc + 1) = layout point.modAtom point.pc + 1) ∧
  (∀ dest, JumpTarget row dest →
    (layout point.modAtom dest ≤ layout point.modAtom point.pc ↔ dest ≤ point.pc)) ∧
  ∀ body, row = .ext body → body.waits → ∀ dest,
    (layout point.modAtom dest ≤ layout point.modAtom (point.pc + 1) ↔ dest ≤ point.pc + 1)

/-- Executing a control instruction commutes with relocating its program
points and substituting operands whose read results agree. -/
theorem PcLayout.execControl (layout : PcLayout) (runtime : Runtime World)
    (source target : Program) (state : State World) (term : Term) (read : Operand → Operand)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    (reads : ∀ operand ∈ controlOperands term, (read operand).read state.frame.regs = operand.read state.frame.regs)
    (adjacent : term.HasFallthrough → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1)
    (direction : ∀ pc, term.JumpTarget pc →
      (layout state.currentModule pc ≤ layout state.currentModule state.frame.point.pc ↔
        pc ≤ state.frame.point.pc)) :
    execTerm runtime target (layout.state state) (rewriteControl (layout state.currentModule) read term) =
      layout.result (execTerm runtime source state term) := by
  have regs : (layout.state state).frame.regs = state.frame.regs := rfl
  have arguments (args : List Operand) (members : args ⊆ controlOperands term) :
      (args.map read).mapM (Operand.read state.frame.regs) = args.mapM (Operand.read state.frame.regs) :=
    mapM_read_congr state.frame.regs read args (fun operand member => reads operand (members member))
  cases term with
  | branch pc => exact layout.jump runtime state pc (direction pc rfl)
  | condBr condition yes no =>
    refine layout.conditional runtime source target state condition yes no read
      (reads condition (by simp [controlOperands])) ?_ ?_
    · intro edge member arg argMember
      exact reads arg.2 (by
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨edge, member, List.mem_map.mpr ⟨arg, argMember, rfl⟩⟩)
    · intro edge member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact direction _ (Or.inl rfl)
      · exact direction _ (Or.inr rfl)
  | installHandler slot pc kind => exact layout.pushHandler state slot pc kind (adjacent trivial)
  | removeTry slot => exact layout.tryEnd state slot (adjacent trivial)
  | landingPad slot => exact layout.tryCase state slot (adjacent trivial)
  | finishCatch slot => exact layout.catchEnd runtime state slot (adjacent trivial)
  | raiseTryClause operand =>
    have same := reads operand (by simp [controlOperands])
    simp only [execTerm, rewriteControl, regs, same]
    cases operand.read state.frame.regs with
    | none => rfl
    | some value => exact layout.raise state ⟨.error, .tuple [.atom runtime.tryClauseAtom, value], .nil⟩
  | throwException cls reason stacktrace =>
    have sameReason := reads reason (by simp [controlOperands])
    have sameTrace := reads stacktrace (by simp [controlOperands])
    simp only [execTerm, rewriteControl, regs, sameReason, sameTrace]
    cases reason.read state.frame.regs <;> cases stacktrace.read state.frame.regs
    all_goals first | rfl | exact layout.raise state _
  | callDirect pc args mode =>
    have same := arguments args (fun _ member => member)
    simp only [execTerm, rewriteControl, regs, same]
    cases args.mapM (Operand.read state.frame.regs) with
    | none => rfl
    | some values => exact layout.callLocal runtime state pc values mode adjacent
  | reenterLocal pc args =>
    have same := arguments args (fun _ member => member)
    simp only [execTerm, rewriteControl, regs, same]
    cases args.mapM (Operand.read state.frame.regs) <;> rfl
  | callWorker pc params args mode =>
    have same := arguments args (fun _ member => member)
    simp only [execTerm, rewriteControl, regs, same]
    cases args.mapM (Operand.read state.frame.regs) with
    | none => rfl
    | some values =>
      by_cases accepted : CallRep.acceptsAll params values
      · simp only [ite_eq_left accepted]
        exact layout.callLocal runtime state pc values mode adjacent
      · simp only [ite_eq_right accepted, PcLayout.result]
  | callImport modAtom funAtom args mode =>
    have same := arguments args (fun _ member => member)
    simp only [execTerm, rewriteControl, regs, same, exports, funs]
    cases args.mapM (Operand.read state.frame.regs) with
    | none => rfl
    | some values =>
      exact layout.callExt runtime source.exports source.funs state modAtom funAtom values mode adjacent
  | callClosure closure args mode =>
    have sameClosure := reads closure (by simp [controlOperands])
    have sameArgs := arguments args (fun _ member => List.mem_cons_of_mem _ member)
    simp only [execTerm, rewriteControl, regs, sameClosure, sameArgs, exports, funs]
    cases closure.read state.frame.regs <;> cases args.mapM (Operand.read state.frame.regs)
    all_goals first | rfl | exact layout.callFun runtime state source.exports source.funs _ _ mode adjacent
  | callApply modOperand funOperand args mode =>
    have sameModule := reads modOperand (by simp [controlOperands])
    have sameFunction := reads funOperand (by simp [controlOperands])
    have sameArgs := arguments args (fun _ member => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))
    simp only [execTerm, rewriteControl, regs, sameModule, sameFunction, sameArgs, exports, funs]
    cases modOperand.read state.frame.regs <;> cases funOperand.read state.frame.regs <;>
      cases args.mapM (Operand.read state.frame.regs)
    all_goals first | rfl | exact layout.applyCall runtime source.exports source.funs state _ _ _ mode adjacent
  | recvWait resume timeout =>
    have same := reads timeout (by simp [controlOperands])
    simp only [execTerm, rewriteControl, regs, same]
    cases timeout.read state.frame.regs with
    | none => rfl
    | some value => exact layout.waitTimeout runtime state resume value (adjacent trivial) (direction resume rfl)
  | recvWaitForever resume =>
    simp only [execTerm, rewriteControl]
    exact layout.waitTimeout runtime state resume _ (adjacent trivial) (direction resume rfl)
  | checkReductions cost =>
    exact congrArg (TracedStep.next (state.charge runtime cost).1)
      (layout.advance (state.charge runtime cost).2 (adjacent trivial))
  | ret operand =>
    have same := reads operand (by simp [controlOperands])
    simp only [execTerm, rewriteControl, regs, same]
    cases operand.read state.frame.regs with
    | none => rfl
    | some value => exact layout.returnValues state [value]
  | retMany values =>
    have same := arguments values (fun _ member => member)
    simp only [execTerm, rewriteControl, regs, same]
    cases values.mapM (Operand.read state.frame.regs) with
    | none => rfl
    | some results => exact layout.returnValues state results

private theorem rewriteControl_protectable (pc : Nat → Nat) (read : Operand → Operand) (term : Term) :
    (rewriteControl pc read term).protectable = term.protectable := by
  cases term <;> rfl

/-- Operands an extended row reads, including those of its protected call. -/
def extOperands : ExtBlock → List Operand
  | .caughtCall term _ => controlOperands term
  | body => body.operands

theorem PcLayout.finishCaughtCall (layout : PcLayout) (state : State World) (handler : Handler)
    (step : TracedStep (State World))
    (modules : ∀ events next, step = .next events next →
      ∀ saved ∈ next.stack, saved.frame.point.modAtom = state.currentModule) :
    FullSsa.finishCaughtCall (layout.state state) (layout.handler state.currentModule handler)
        (layout.result step) =
      layout.result (FullSsa.finishCaughtCall state handler step) := by
  cases step with
  | next events next =>
    simp only [FullSsa.finishCaughtCall, PcLayout.result, PcLayout.state, List.map_append, List.map_map]
    congr 2
    all_goals first
      | (simp [PcLayout.frame]; done)
      | (congr 1
         apply List.map_congr_left
         intro saved member
         have module := modules events next rfl saved member
         simp [Function.comp_def, PcLayout.continuation, PcLayout.frame, PcLayout.point, module,
           State.currentModule])
  | done => rfl
  | blocked events suspended =>
    simp [FullSsa.finishCaughtCall, PcLayout.result, PcLayout.state, List.map_append]
  | stuck => rfl

/-- A relocated wait resumes along the relocated edge from the relocated next row. -/
theorem PcLayout.execWait (layout : PcLayout) (runtime : Runtime World) (state : State World)
    (value : FullVal) (timedOut : Option Nat) (resume : Edge) (read : Operand → Operand)
    (unchanged : ∀ arg ∈ resume.arguments, (read arg.2).read state.frame.regs = arg.2.read state.frame.regs)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1)
    (directionNext : ∀ pc, layout state.currentModule pc ≤ layout state.currentModule (state.frame.point.pc + 1) ↔
      pc ≤ state.frame.point.pc + 1) :
    FullSsa.execWait runtime (layout.state state) value (timedOut.map (layout state.currentModule))
        (resume.relocate (layout state.currentModule) read) =
      layout.result (FullSsa.execWait runtime state value timedOut resume) := by
  have next : (layout.state state).advance.frame.point.pc =
      layout state.currentModule state.advance.frame.point.pc := by
    simp only [State.advance, State.atPc, PcLayout.state, PcLayout.frame, PcLayout.point]
    exact adjacent.symm
  have forward : layout state.currentModule state.advance.frame.point.pc ≤
      layout state.currentModule state.frame.point.pc ↔ state.advance.frame.point.pc ≤ state.frame.point.pc := by
    change layout state.currentModule (state.frame.point.pc + 1) ≤
      layout state.currentModule state.frame.point.pc ↔ state.frame.point.pc + 1 ≤ state.frame.point.pc
    rw [adjacent]
    omega
  unfold FullSsa.execWait
  rw [next, layout.waitTimeout runtime state state.advance.frame.point.pc value adjacent forward]
  cases waited : FullMachine.waitTimeout runtime state state.advance.frame.point.pc value with
  | next trace mid =>
    simp only [PcLayout.result]
    by_cases absent : (timeoutValue runtime value).isNone = true
    · simp only [absent, ite_true, PcLayout.result]
    · have valid : (timeoutValue runtime value).isSome := by
        cases h : timeoutValue runtime value <;> simp_all
      obtain ⟨module, sameRegs, pc⟩ := waitTimeout_frame valid waited
      have midPc : mid.frame.point.pc = state.frame.point.pc + 1 := by
        rcases pc with h | h <;> exact h
      have sameLayout : layout state.currentModule = layout mid.currentModule := by
        simp only [State.currentModule, module]
      have expires : FullSsa.waitExpires runtime (layout.state state) value =
          FullSsa.waitExpires runtime state value := rfl
      simp only [absent, Bool.false_eq_true, ite_false, expires]
      by_cases expired : FullSsa.waitExpires runtime state value = true
      · simp only [expired, ite_true, PcLayout.result]
        cases timedOut with
        | none => rfl
        | some t =>
          simp only [Option.map, Option.getD, sameLayout]
          rfl
      · simp only [expired, Bool.false_eq_true, ite_false]
        change _ = layout.result (TracedStep.prepend trace (FullSsa.execEdge runtime mid resume))
        rw [layout.prepend, sameLayout]
        congr 1
        refine layout.execEdge runtime mid resume read ?_ ?_
        · intro arg member
          rw [sameRegs]
          exact unchanged arg member
        · rw [midPc, ← sameLayout]
          exact directionNext _
  | done trace exit => rfl
  | blocked trace suspended => rfl
  | stuck => rfl

/-- Relocating an extended row commutes with its step. The protected call
is relocated as a control term. -/
theorem PcLayout.execExt (layout : PcLayout) (runtime : Runtime World)
    (source target : Program) (state : State World) (body : ExtBlock) (read : Operand → Operand)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    (reads : ∀ operand ∈ extOperands body,
      (read operand).read state.frame.regs = operand.read state.frame.regs)
    (adjacent : HasFallthrough (.ext body) → layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1)
    (direction : ∀ pc, JumpTarget (.ext body) pc →
      (layout state.currentModule pc ≤ layout state.currentModule state.frame.point.pc ↔
        pc ≤ state.frame.point.pc))
    (directionNext : body.waits → ∀ pc, layout state.currentModule pc ≤ layout state.currentModule (state.frame.point.pc + 1) ↔
      pc ≤ state.frame.point.pc + 1) :
    FullSsa.execExt runtime target (layout.state state)
        (body.relocate (layout state.currentModule) read (rewriteControl (layout state.currentModule) read)) =
      layout.result (FullSsa.execExt runtime source state body) := by
  have regs : (layout.state state).frame.regs = state.frame.regs := rfl
  have arguments (args : List Operand) (members : ∀ operand ∈ args, operand ∈ extOperands body) :
      (args.map read).mapM (Operand.read state.frame.regs) = args.mapM (Operand.read state.frame.regs) :=
    mapM_read_congr state.frame.regs read args (fun operand member => reads operand (members operand member))
  cases body with
  | primitive op args writes failure =>
    have same := arguments args (fun _ member => member)
    simp only [FullSsa.execExt, ExtBlock.relocate, FullSsa.execExtPrimitive, regs, same]
    cases inputs : args.mapM (Operand.read state.frame.regs) with
    | none => rfl
    | some values =>
      have sameEval : op.eval runtime (layout.state state).currentModule (layout.state state).process values =
          op.eval runtime state.currentModule state.process values := rfl
      simp only [sameEval]
      cases evaluates : op.eval runtime state.currentModule state.process values with
      | malformed => rfl
      | values defs process trace =>
        dsimp only
        cases bind : bindResults state.frame.regs writes defs with
        | none => rfl
        | some written =>
          dsimp only
          rw [layout.advance state (adjacent trivial)]
          rfl
      | failed exception process trace =>
        let updated : State World := { state with process }
        cases failure with
        | none =>
          change ((layout.state updated).raise exception).prepend trace =
            layout.result ((updated.raise exception).prepend trace)
          rw [layout.prepend, layout.raise]
        | some target =>
          change (FullMachine.jump runtime (layout.state updated) (layout state.currentModule target)).prepend trace =
            layout.result ((FullMachine.jump runtime updated target).prepend trace)
          rw [layout.prepend]
          exact congrArg (fun output => output.prepend trace)
            (layout.jump runtime updated target (direction target rfl))
  | caughtPrimitive op args writes handler =>
    have same := arguments args (fun _ member => member)
    simp only [FullSsa.execExt, ExtBlock.relocate, FullSsa.execExtPrimitive, regs, same]
    cases inputs : args.mapM (Operand.read state.frame.regs) with
    | none => rfl
    | some values =>
      have sameEval : op.eval runtime (layout.state state).currentModule (layout.state state).process values =
          op.eval runtime state.currentModule state.process values := rfl
      simp only [sameEval]
      cases evaluates : op.eval runtime state.currentModule state.process values with
      | malformed => rfl
      | values defs process trace =>
        dsimp only
        cases bind : bindResults state.frame.regs writes defs with
        | none => rfl
        | some written =>
          dsimp only
          rw [layout.advance state (adjacent trivial)]
          rfl
      | failed exception process trace =>
        rw [layout.prepend]
        rfl
  | caughtCall term handler =>
    have empty : (layout.state state).frame.handlers.isEmpty = state.frame.handlers.isEmpty := by
      simp [PcLayout.state, PcLayout.frame]
    simp only [FullSsa.execExt, ExtBlock.relocate, rewriteControl_protectable, empty]
    by_cases guard : (!state.frame.handlers.isEmpty || !term.protectable) = true
    · rw [if_pos guard, if_pos guard]
      rfl
    · rw [if_neg guard, if_neg guard]
      let inner : State World :=
        { state with frame := { state.frame with handlers := [handler.handler] }, stack := [] }
      have call := layout.execControl runtime source target inner term read exports funs reads adjacent
        direction
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at guard
      have modules : ∀ events next, execTerm runtime source inner term = .next events next →
          ∀ saved ∈ next.stack, saved.frame.point.modAtom = state.currentModule := by
        intro events next result saved member
        rcases protected_out handler.handler rfl guard.2 result with ⟨-, all⟩ | ⟨empty, -⟩
        · rcases all saved member with nothing | ⟨-, module⟩
          · cases nothing
          · exact module
        · rw [empty] at member
          cases member
      exact (congrArg (FullSsa.finishCaughtCall (layout.state state) _) call).trans
        (layout.finishCaughtCall state handler.handler _ modules)
  | select kind operand cases fallback =>
    have same := reads operand (by simp [extOperands, ExtBlock.operands])
    simp only [FullSsa.execExt, ExtBlock.relocate, regs, same]
    cases operand.read state.frame.regs with
    | none => rfl
    | some value =>
      simp only
      rw [selectDestination_map (Edge.relocate (layout state.currentModule) read)]
      refine layout.execEdge runtime state _ read ?_
        (direction _ ⟨_, selectDestination_mem kind value cases fallback, rfl⟩)
      intro arg member
      apply reads
      have chosen := selectDestination_mem kind value cases fallback
      simp only [extOperands, ExtBlock.operands, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      rcases chosen with same | inCases
      · exact ⟨_, .inl same, arg, member, rfl⟩
      · exact ⟨_, .inr (List.mem_map.mp inCases), arg, member, rfl⟩
  | recvPeek message flag =>
    simp only [FullSsa.execExt, ExtBlock.relocate]
    rw [layout.advance state (adjacent trivial)]
    rfl
  | recvWait duration timedOut resume =>
    have same := reads duration (by simp [extOperands, ExtBlock.operands])
    simp only [FullSsa.execExt, ExtBlock.relocate, regs, same]
    cases duration.read state.frame.regs with
    | none => rfl
    | some value =>
      exact layout.execWait runtime state value (some timedOut) resume read
        (fun arg member => reads arg.2 (by
          simp only [extOperands, ExtBlock.operands, List.mem_cons, List.mem_map]
          exact .inr ⟨arg, member, rfl⟩)) (adjacent trivial) (directionNext trivial)
  | recvWaitForever resume =>
    simp only [FullSsa.execExt, ExtBlock.relocate]
    exact layout.execWait runtime state _ none resume read
      (fun arg member => reads arg.2 (by
        simp only [extOperands, ExtBlock.operands, List.mem_map]
        exact ⟨arg, member, rfl⟩)) (adjacent trivial) (directionNext trivial)
  | nifStart modOp funOp arityOp args writes boxed =>
    have sameModule := reads modOp (by simp [extOperands, ExtBlock.operands])
    have sameFunction := reads funOp (by simp [extOperands, ExtBlock.operands])
    have sameArity := reads arityOp (by simp [extOperands, ExtBlock.operands])
    have sameArgs := arguments args (fun _ member => by
      simp [extOperands, ExtBlock.operands, member])
    have handlers : (layout.state state).frame.handlers.isEmpty = state.frame.handlers.isEmpty := by
      simp [PcLayout.state, PcLayout.frame]
    have world : (layout.state state).process = state.process := rfl
    have nifs : layout.exports nifExports = nifExports := by
      funext m f a
      rfl
    have nifClosures : layout.closures nifFuns = nifFuns := by
      funext m i
      rfl
    simp only [FullSsa.execExt, ExtBlock.relocate, FullSsa.execNifStart, regs, sameModule,
      sameFunction, sameArity, sameArgs, handlers, world]
    cases modOp.read state.frame.regs <;> cases funOp.read state.frame.regs <;>
      cases arityOp.read state.frame.regs
    all_goals try rfl
    rename_i modVal funVal arityVal
    cases loaded : nifLoadedAt runtime state.process.world modVal funVal arityVal <;>
      cases empty : state.frame.handlers.isEmpty <;>
      simp only [loaded, empty, Bool.false_eq_true, ↓reduceIte]
    all_goals first
      | rfl
      | (cases bind : bindResults state.frame.regs writes (writes.map fun _ => nifFalse boxed) with
          | none => rfl
          | some written =>
            dsimp only
            rw [layout.advance state (adjacent trivial)]
            rfl)
      | (cases nifTarget modVal funVal with
          | none => rfl
          | some target =>
            obtain ⟨m, f⟩ := target
            cases args.mapM (Operand.read state.frame.regs) with
            | none => rfl
            | some values =>
              have call := layout.applyCall runtime nifExports nifFuns state (.atom m)
                (.atom f) values .tail (fun keeps => by simp [CallMode.Keeps] at keeps)
              rw [nifs, nifClosures] at call
              exact call)
  | landing kind writes =>
    simp only [FullSsa.execExt, ExtBlock.relocate, regs]
    cases caught : state.frame.caught with
    | none =>
      have shifted : (layout.state state).frame.caught = none := by
        simp [PcLayout.state, PcLayout.frame, caught]
      rw [shifted]
      rfl
    | some pair =>
      obtain ⟨handler, exc⟩ := pair
      have shifted : (layout.state state).frame.caught =
          some (layout.handler state.currentModule handler, exc) := by
        simp [PcLayout.state, PcLayout.frame, caught, State.currentModule]
      rw [shifted]
      simp only [PcLayout.handler]
      by_cases kindMatch : handler.kind = kind
      · simp only [kindMatch, ite_true]
        cases bindResults state.frame.regs writes (landingValues runtime kind exc) with
        | none => rfl
        | some written =>
          rw [layout.advance state (adjacent trivial)]
          rfl
      · simp only [kindMatch, ite_false]
        rfl

/-- Relocate all control addresses and rewrite operand uses. Definition
slots and logical closure identities keep their original meaning. -/
def rewriteBlock (pc : Nat → Nat) (read : Operand → Operand) : Block → Block
  | .prim body => .prim { body with args := body.args.map read, failBlock := body.failBlock.map pc }
  | .control term => .control (rewriteControl pc read term)
  | .ext body => .ext (body.relocate pc read (rewriteControl pc read))

/-- The identity rewrite leaves every row unchanged. -/
theorem rewriteBlock_id_id (row : Block) : rewriteBlock id id row = row := by
  cases row with
  | ext body =>
    have edgeIdentity (edge : Edge) : edge.relocate id id = edge := by
      cases edge
      simp [Edge.relocate]
    cases body with
    | caughtCall call handler =>
      cases call <;> simp [rewriteBlock, ExtBlock.relocate, ExceptionTarget.relocate, rewriteControl]
      case condBr condition yes no =>
        cases yes
        cases no
        simp [rewriteEdge]
    | select kind value cases fallback =>
      simp [rewriteBlock, ExtBlock.relocate, edgeIdentity]
    | recvWait duration timedOut resume =>
      simp [rewriteBlock, ExtBlock.relocate, edgeIdentity]
    | recvWaitForever resume =>
      simp [rewriteBlock, ExtBlock.relocate, edgeIdentity]
    | _ => simp [rewriteBlock, ExtBlock.relocate, ExceptionTarget.relocate]
  | prim body => simp [rewriteBlock]
  | control term =>
    cases term <;> simp [rewriteBlock, rewriteControl]
    case condBr condition yes no =>
      cases yes
      cases no
      simp [rewriteEdge]

theorem rewriteBlock_local (pc : Nat → Nat) (read : Operand → Operand) (block : Block) :
    ssaLocalBlock (rewriteBlock pc read block) = ssaLocalBlock block := by
  cases block with
  | prim _ => rfl
  | control term => cases term <;> rfl
  | ext body => cases body <;> rfl

namespace Compaction

/-- The new address of an instruction counts the retained instructions
strictly before it. The same map relocates edges entering removed code. -/
def position (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | pc + 1 => (if keep 0 then 1 else 0) + position (fun i => keep (i + 1)) pc

def compact (keep : Nat → Bool) : List α → List α
  | [] => []
  | head :: tail =>
    let rest := compact (fun i => keep (i + 1)) tail
    if keep 0 then head :: rest else rest

theorem compact_length (code : List α) (keep : Nat → Bool) :
    (Compaction.compact keep code).length = Compaction.position keep code.length := by
  induction code generalizing keep with
  | nil => rfl
  | cons head rest ih =>
    simp only [Compaction.compact, Compaction.position, List.length_cons]
    split <;> simp_all [Nat.add_comm]

/-- The new code lookup finds the original instruction at every
retained program point. -/
theorem compact_lookup (keep : Nat → Bool) (code : List α) (pc : Nat)
    (retained : keep pc = true) :
    (compact keep code)[position keep pc]? = code[pc]? := by
  induction code generalizing keep pc with
  | nil => simp [compact]
  | cons head tail ih =>
    cases pc with
    | zero => simp [compact, position, retained]
    | succ pc =>
      have rest := ih (fun i => keep (i + 1)) pc retained
      by_cases first : keep 0
      · simpa [compact, position, first, Nat.one_add] using rest
      · simpa [compact, position, first] using rest

theorem compact_preimage (keep : Nat → Bool) (code : List α) (target : Nat)
    (found : (compact keep code)[target]? = some instruction) :
    ∃ source, keep source = true ∧ position keep source = target ∧ code[source]? = some instruction := by
  induction code generalizing keep target with
  | nil => simp [compact] at found
  | cons head tail ih =>
    by_cases first : keep 0
    · cases target with
      | zero =>
        exact ⟨0, first, rfl, by simpa only [compact, first, ite_true, List.getElem?_cons_zero] using found⟩
      | succ target =>
        have next : (compact (fun i => keep (i + 1)) tail)[target]? = some instruction := by
          simpa only [compact, first, ite_true, List.getElem?_cons_succ] using found
        obtain ⟨source, retained, mapped, original⟩ := ih _ _ next
        refine ⟨source + 1, retained, ?_, original⟩
        simp [position, first, mapped, Nat.one_add]
    · have rest : (compact (fun i => keep (i + 1)) tail)[target]? = some instruction := by
        simpa only [compact, ite_eq_right first] using found
      obtain ⟨source, retained, mapped, original⟩ := ih _ _ rest
      exact ⟨source + 1, retained, by simp [position, first, mapped], original⟩

theorem position_next (keep : Nat → Bool) (pc : Nat) :
    position keep (pc + 1) = position keep pc + if keep pc then 1 else 0 := by
  induction pc generalizing keep with
  | zero => simp [position]
  | succ pc ih =>
    change (if keep 0 then 1 else 0) + position (fun i => keep (i + 1)) (pc + 1) =
      (if keep 0 then 1 else 0) + position (fun i => keep (i + 1)) pc +
        (if keep (pc + 1) then 1 else 0)
    rw [ih]
    omega

private theorem position_omitted_prefix (keep : Nat → Bool) (start count : Nat)
    (omitted : ∀ i < count, keep (start + i) = false) :
    position keep (start + count) = position keep start := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have first : ∀ i < count, keep (start + i) = false :=
      fun i inPrefix => omitted i (Nat.lt_trans inPrefix (Nat.lt_succ_self _))
    change position keep (start + count + 1) = position keep start
    simp only [position_next, omitted count (Nat.lt_succ_self _), Bool.false_eq_true, ite_false, Nat.add_zero]
    exact ih first

private theorem first_retained_after (keep : Nat → Bool) (start : Nat)
    (existsLater : ∃ n, keep (start + n) = true) :
    ∃ distance, keep (start + distance) = true ∧ ∀ i < distance, keep (start + i) = false := by
  obtain ⟨distance, retained, least⟩ := exists_least_nat existsLater
  refine ⟨distance, retained, ?_⟩
  intro i earlier
  cases found : keep (start + i) with
  | false => rfl
  | true => exact (Nat.not_le_of_gt earlier (least i found)).elim

private theorem retained_after (keep : Nat → Bool) (start : Nat) (existsLater : ∃ n, keep (start + n) = true) :
    ∃ pc, keep pc = true ∧ position keep pc = position keep start := by
  obtain ⟨distance, retained, earlier⟩ := first_retained_after keep start existsLater
  exact ⟨start + distance, retained, position_omitted_prefix keep start distance earlier⟩

/-- Retaining all indices past the finite code ensures that every compacted
point has a retained original representative. -/
theorem retained_preimage (keep : Nat → Bool) (size : Nat)
    (outside : ∀ pc, size ≤ pc → keep pc = true) (target : Nat) :
    ∃ pc, keep pc = true ∧ position keep pc = target := by
  have later (start : Nat) : ∃ n, keep (start + n) = true :=
    ⟨size, outside _ (Nat.le_add_left _ _)⟩
  induction target with
  | zero => exact retained_after keep 0 (later 0)
  | succ target ih =>
    obtain ⟨pc, retained, atTarget⟩ := ih
    obtain ⟨next, nextKept, nextPos⟩ := retained_after keep (pc + 1) (later (pc + 1))
    exact ⟨next, nextKept, by simpa only [position_next, retained, ite_true, atTarget] using nextPos⟩

theorem state_preimage (keep : Nat → Nat → Bool) (program : Program)
    (outside : ∀ modAtom pc, (program.blocks modAtom).size ≤ pc → keep modAtom pc = true)
    (target : State World) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    ∃ source, keep source.currentModule source.frame.point.pc = true ∧ layout.state source = target := by
  classical
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  have found (modAtom pc : Nat) : ∃ original,
      keep modAtom original = true ∧ layout modAtom original = pc :=
    retained_preimage (keep modAtom) (program.blocks modAtom).size (outside modAtom) pc
  let inverse : PcLayout := fun modAtom pc => (found modAtom pc).choose
  refine ⟨inverse.state target, ?_, layout.state_rightInverse inverse ?_ target⟩
  · exact (found target.currentModule target.frame.point.pc).choose_spec.1
  · exact fun modAtom pc => (found modAtom pc).choose_spec.2

theorem position_mono (keep : Nat → Bool) {lower upper : Nat} (ordered : lower ≤ upper) :
    position keep lower ≤ position keep upper := by
  induction ordered with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [position_next]
    omega

/-- Layout compaction preserves the jump's reduction behavior at a
retained branch, even when its destination is a removed instruction. -/
theorem jump_direction (keep : Nat → Bool) (source target : Nat) (branch : keep source = true) :
    position keep target ≤ position keep source ↔ target ≤ source := by
  refine ⟨fun ordered => ?_, position_mono keep⟩
  by_cases beyond : target ≤ source
  · exact beyond
  · have ahead : source + 1 ≤ target := by omega
    have later := position_mono keep ahead
    simp only [position_next, branch, ite_true] at later
    omega

/-- Compact each module once after use substitutions are known, and
update the locations referenced by exports, lambdas, and instructions. -/
def apply (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (program : Program) : Program :=
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  { program with
    blocks := fun modAtom =>
      let rewritten := (program.blocks modAtom).mapIdx fun pc =>
        rewriteBlock (layout modAtom) (use modAtom pc)
      (compact (keep modAtom) rewritten.toList).toArray
    exports := layout.exports program.exports
    funs := layout.closures program.funs }

theorem apply_lookup (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (program : Program) (modAtom pc : Nat) (retained : keep modAtom pc = true) :
    ((apply keep use program).blocks modAtom)[position (keep modAtom) pc]? =
      ((program.blocks modAtom)[pc]?).map (rewriteBlock (position (keep modAtom)) (use modAtom pc)) := by
  simp only [apply, List.getElem?_toArray, compact_lookup _ _ _ retained,
    Array.getElem?_toList, Array.getElem?_mapIdx]

private theorem relocated_block (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (program : Program) (state : State World) (block : Block)
    (retained : keep state.currentModule state.frame.point.pc = true)
    (lookup : (program.blocks state.currentModule)[state.frame.point.pc]? = some block) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    ((apply keep use program).blocks (layout.state state).currentModule)[(layout.state state).frame.point.pc]? =
      some (rewriteBlock (layout state.currentModule) (use state.currentModule state.frame.point.pc) block) := by
  have relocated := apply_lookup keep use program state.currentModule state.frame.point.pc retained
  rw [lookup, Option.map_some] at relocated
  exact relocated

/-- Surviving primitive instructions execute at their compacted index,
including both explicit side exits and stack-unwinding failures. -/
theorem keptPrimitive_step (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (runtime : Runtime World) (program : Program) (state : State World) (body : PrimBlock)
    (retained : keep state.currentModule state.frame.point.pc = true)
    (lookup : (program.blocks state.currentModule)[state.frame.point.pc]? = some (.prim body))
    (sameReads : (body.args.map (use state.currentModule state.frame.point.pc)).mapM
        (Operand.read state.frame.regs) = body.args.mapM (Operand.read state.frame.regs)) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    step runtime (apply keep use program) (layout.state state) =
      layout.result (step runtime program state) := by
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  have relocated :
      ((apply keep use program).blocks (layout.state state).currentModule)[(layout.state state).frame.point.pc]? =
        some (rewriteBlock (layout state.currentModule) (use state.currentModule state.frame.point.pc) (.prim body)) :=
    relocated_block keep use program state (.prim body) retained lookup
  change step runtime (apply keep use program) (layout.state state) =
    layout.result (step runtime program state)
  simp only [step, relocated, lookup, exec, rewriteBlock]
  apply layout.execPrim runtime state body _ sameReads
  · simp only [layout, position_next, retained, ite_true]
  · intro target _
    exact jump_direction (keep state.currentModule) _ target retained

/-- Every surviving control instruction runs at the compacted address,
with its operand reads and destination behavior preserved. -/
theorem keptControl_step (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (runtime : Runtime World) (program : Program) (state : State World) (term : Term)
    (retained : keep state.currentModule state.frame.point.pc = true)
    (lookup : (program.blocks state.currentModule)[state.frame.point.pc]? = some (.control term))
    (sameReads : ∀ operand ∈ controlOperands term,
      (use state.currentModule state.frame.point.pc operand).read state.frame.regs =
        operand.read state.frame.regs) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    step runtime (apply keep use program) (layout.state state) = layout.result (step runtime program state) := by
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  have relocated :
      ((apply keep use program).blocks (layout.state state).currentModule)[(layout.state state).frame.point.pc]? =
        some (rewriteBlock (layout state.currentModule) (use state.currentModule state.frame.point.pc) (.control term)) :=
    relocated_block keep use program state (.control term) retained lookup
  change step runtime (apply keep use program) (layout.state state) =
    layout.result (step runtime program state)
  simp only [step, relocated, lookup, exec, rewriteBlock]
  apply layout.execControl runtime program (apply keep use program) state term _ rfl rfl sameReads
  · intro _
    simp only [layout, position_next, retained, ite_true]
  · intro target _
    exact jump_direction (keep state.currentModule) _ target retained

def blockOperands : Block → List Operand
  | .prim body => body.args
  | .control term => controlOperands term
  | .ext body => extOperands body

/-- A wait row resumes from the row after it, so a compaction keeps that row. Only wait rows
(`ExtBlock.waits`) constrain the compaction: no other row resumes at the next row. -/
def WaitNextKept (keep : Nat → Nat → Bool) (program : Program) : Prop :=
  ∀ m pc body, (program.blocks m)[pc]? = some (Block.ext body) → body.waits →
    keep m pc = true → keep m (pc + 1) = true

/-- A program without extended rows constrains no compaction. -/
theorem WaitNextKept.of_no_ext {keep : Nat → Nat → Bool} {program : Program}
    (none : ∀ (m pc : Nat) (body : ExtBlock), (program.blocks m)[pc]? ≠ some (Block.ext body)) : WaitNextKept keep program :=
  fun m pc body found _ _ => (none m pc body found).elim

theorem kept_step (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (runtime : Runtime World) (program : Program) (state : State World)
    (retained : keep state.currentModule state.frame.point.pc = true)
    (waitNext : WaitNextKept keep program)
    (sameReads : ∀ block, (program.blocks state.currentModule)[state.frame.point.pc]? = some block →
      ∀ operand ∈ blockOperands block,
        (use state.currentModule state.frame.point.pc operand).read state.frame.regs =
          operand.read state.frame.regs) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    step runtime (apply keep use program) (layout.state state) = layout.result (step runtime program state) := by
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  cases lookup : (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none =>
    have relocated :
        ((apply keep use program).blocks (layout.state state).currentModule)[(layout.state state).frame.point.pc]? =
          none := by
      have result := apply_lookup keep use program state.currentModule state.frame.point.pc retained
      rw [lookup, Option.map_none] at result
      exact result
    change step runtime (apply keep use program) (layout.state state) =
      layout.result (step runtime program state)
    simp only [step, relocated, lookup, PcLayout.result]
  | some block =>
    cases block with
    | prim body =>
      exact keptPrimitive_step keep use runtime program state body retained lookup
        (mapM_read_congr state.frame.regs _ body.args (sameReads (.prim body) lookup))
    | control term =>
      exact keptControl_step keep use runtime program state term retained lookup
        (sameReads (.control term) lookup)
    | ext body =>
      have relocated :
          ((apply keep use program).blocks (layout.state state).currentModule)[(layout.state state).frame.point.pc]? =
            some (rewriteBlock (layout state.currentModule) (use state.currentModule state.frame.point.pc) (.ext body)) :=
        relocated_block keep use program state (.ext body) retained lookup
      change step runtime (apply keep use program) (layout.state state) =
        layout.result (step runtime program state)
      simp only [step, relocated, lookup, exec, rewriteBlock]
      apply layout.execExt runtime program (apply keep use program) state body _ rfl rfl
        (sameReads (.ext body) lookup)
      · intro _
        simp only [layout, position_next, retained, ite_true]
      · intro target _
        exact jump_direction (keep state.currentModule) _ target retained
      · intro waits target
        exact jump_direction (keep state.currentModule) _ target
          (waitNext state.currentModule state.frame.point.pc body lookup waits retained)

theorem kept_localPoint (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (program : Program) (state : State World)
    (retained : keep state.currentModule state.frame.point.pc = true) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    ssaLocalPoint (apply keep use program) (layout.state state) = ssaLocalPoint program state := by
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  have relocated :
      ((apply keep use program).blocks (layout.state state).currentModule)[(layout.state state).frame.point.pc]? =
        ((program.blocks state.currentModule)[state.frame.point.pc]?).map
          (rewriteBlock (layout state.currentModule) (use state.currentModule state.frame.point.pc)) :=
    apply_lookup keep use program state.currentModule state.frame.point.pc retained
  change ssaLocalPoint (apply keep use program) (layout.state state) = ssaLocalPoint program state
  simp only [ssaLocalPoint, relocated]
  cases (program.blocks state.currentModule)[state.frame.point.pc]? with
  | none => rfl
  | some block => exact rewriteBlock_local _ _ block

/-- A retained local point preserves the activation boundary even when
relocation can identify distinct original continuation PCs. A local
instruction may keep its stack or unwind to a proper suffix. -/
theorem kept_localStep (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (runtime : Runtime World) (program : Program) (state : State World)
    (retained : keep state.currentModule state.frame.point.pc = true)
    (waitNext : WaitNextKept keep program)
    (sameReads : ∀ block, (program.blocks state.currentModule)[state.frame.point.pc]? = some block →
      ∀ operand ∈ blockOperands block,
        (use state.currentModule state.frame.point.pc operand).read state.frame.regs =
          operand.read state.frame.regs) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    ssaLocalStep runtime (apply keep use program) (layout.state state) =
      layout.result (ssaLocalStep runtime program state) := by
  classical
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  have relocatedStep :
      step runtime (apply keep use program) (layout.state state) = layout.result (step runtime program state) :=
    kept_step keep use runtime program state retained waitNext sameReads
  have relocatedPoint :
      ssaLocalPoint (apply keep use program) (layout.state state) = ssaLocalPoint program state :=
    kept_localPoint keep use program state retained
  change ssaLocalStep runtime (apply keep use program) (layout.state state) =
    layout.result (ssaLocalStep runtime program state)
  simp only [ssaLocalStep, scopedStep, relocatedStep]
  cases takes : step runtime program state with
  | stuck | done | blocked => rfl
  | next trace after =>
    have scope :
        ActivationLocal (ssaLocalPoint (apply keep use program)) (layout.state state) (layout.state after) ↔
          ActivationLocal (ssaLocalPoint program) state after := by
      constructor
      · rintro ⟨localPoint, stack, moduleEq⟩
        have sourceLocal := relocatedPoint.symm.trans localPoint
        have suffix := fullStep_local_stack_suffix runtime program state sourceLocal takes
        exact ⟨sourceLocal,
          (layout.stack_eq_of_suffix state after suffix).mp stack,
          moduleEq⟩
      · rintro ⟨localPoint, stack, moduleEq⟩
        exact ⟨relocatedPoint.trans localPoint, congrArg (List.map layout.continuation) stack, moduleEq⟩
    by_cases activation : ActivationLocal (ssaLocalPoint program) state after
    · simp only [PcLayout.result, ite_eq_left activation, ite_eq_left (scope.mpr activation)]
    · simp only [PcLayout.result, ite_eq_right activation, ite_eq_right (mt scope.mp activation)]

/-- The next original PC has the same compacted address when the current
instruction is omitted. Any other frame or process component stays equal. -/
theorem omitted_advance (keep : Nat → Nat → Bool) (state : State World)
    (omitted : keep state.currentModule state.frame.point.pc = false) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    layout.state state.advance = layout.state state := by
  change keep state.frame.point.modAtom state.frame.point.pc = false at omitted
  have samePc : position (keep state.frame.point.modAtom) (state.frame.point.pc + 1) =
      position (keep state.frame.point.modAtom) state.frame.point.pc := by
    simp only [position_next, omitted, Bool.false_eq_true, ite_false, Nat.add_zero]
  simp only [PcLayout.state, PcLayout.frame, PcLayout.point, State.advance, State.atPc, samePc]

/-- Reaching the next retained instruction replays the finite interval of
omitted source instructions in order. Each omission preserves the projected
state while advancing the concrete source PC. -/
theorem replayOmitted (source : StepFn (State World)) (keep : Nat → Nat → Bool)
    (project : State World → State World) (valid : State World → Prop)
    (erase : ∀ state, valid state → keep state.currentModule state.frame.point.pc = false →
      ∃ after, source state = .next [] after ∧ valid after ∧ project after = project state ∧
        after.currentModule = state.currentModule ∧ after.frame.point.pc = state.frame.point.pc + 1)
    (steps : Nat) (state : State World) (validBefore : valid state)
    (omitted : ∀ i < steps, keep state.currentModule (state.frame.point.pc + i) = false) :
    ∃ ready, Segment source state steps [] ready ∧ valid ready ∧ project ready = project state ∧
      ready.currentModule = state.currentModule ∧ ready.frame.point.pc = state.frame.point.pc + steps := by
  induction steps generalizing state with
  | zero => exact ⟨state, .nil state, validBefore, rfl, rfl, rfl⟩
  | succ steps ih =>
    have first := omitted 0 (Nat.zero_lt_succ _)
    obtain ⟨middle, step, validMiddle, projected, sameModule, nextPc⟩ := erase state validBefore first
    have remaining : ∀ i < steps, keep middle.currentModule (middle.frame.point.pc + i) = false := by
      intro i inside
      rw [sameModule, nextPc, Nat.add_assoc, Nat.add_comm 1 i]
      exact omitted (i + 1) (by omega)
    obtain ⟨ready, rest, validReady, sameProject, atModule, readyPc⟩ := ih middle validMiddle remaining
    refine ⟨ready, .cons step rest, validReady, sameProject.trans projected, atModule.trans sameModule, ?_⟩
    omega

private theorem replayAdvances (source : StepFn (State World)) (keep : Nat → Nat → Bool)
    (program : Program) (valid : State World → Prop)
    (outside : ∀ modAtom pc, (program.blocks modAtom).size ≤ pc → keep modAtom pc = true)
    (omissions : ∀ before, valid before → keep before.currentModule before.frame.point.pc = false →
      source before = .next [] before.advance ∧ valid before.advance)
    (state : State World) (validState : valid state) :
    let layout : PcLayout := fun modAtom => position (keep modAtom)
    ∃ distance ready, Segment source state distance [] ready ∧ valid ready ∧
      layout.state ready = layout.state state ∧ keep ready.currentModule ready.frame.point.pc = true := by
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  have someKept : ∃ distance, keep state.currentModule (state.frame.point.pc + distance) = true :=
    ⟨(program.blocks state.currentModule).size, outside _ _ (Nat.le_add_left _ _)⟩
  obtain ⟨distance, hereKept, earlierOmitted⟩ :=
    first_retained_after (keep state.currentModule) state.frame.point.pc someKept
  have erase (before : State World) (validBefore : valid before)
      (omitted : keep before.currentModule before.frame.point.pc = false) :
      ∃ after, source before = .next [] after ∧ valid after ∧
        layout.state after = layout.state before ∧ after.currentModule = before.currentModule ∧
        after.frame.point.pc = before.frame.point.pc + 1 := by
    obtain ⟨takes, validAfter⟩ := omissions before validBefore omitted
    exact ⟨before.advance, takes, validAfter, omitted_advance keep before omitted, rfl, rfl⟩
  obtain ⟨ready, path, validReady, projected, sameModule, samePc⟩ :=
    replayOmitted source keep layout.state valid erase distance state validState earlierOmitted
  exact ⟨distance, ready, path, validReady, projected, by simpa only [sameModule, samePc] using hereKept⟩

end Compaction

/-- Exact replay of a retained instruction may first skip any number of
silent source instructions. Each continuing target step still executes a
retained source instruction, so an infinite target run has an infinite source run. -/
def StutteringSimulation.ofSourceReplay {sourceFn targetFn : StepFn (State World)}
    (project : State World → State World) (valid : State World → Prop)
    (replay : ∀ state, valid state →
      ∃ steps ready, Segment sourceFn state steps [] ready ∧
        match sourceFn ready with
        | .next trace after => targetFn (project state) = .next trace (project after) ∧ valid after
        | .done trace final => targetFn (project state) = .done trace final
        | .blocked trace after => targetFn (project state) = .blocked trace (project after) ∧ valid after
        | .stuck => targetFn (project state) = .stuck) :
    StutteringSimulation targetFn sourceFn where
  related := fun target source => target = project source ∧ valid source
  rank := fun _ _ => 0
  continuing := by
    rintro _ source ⟨rfl, validBefore⟩ observed targetAfter takes
    obtain ⟨count, ready, silentPath, agrees⟩ := replay source validBefore
    cases step : sourceFn ready <;>
      simp only [step, takes, reduceCtorEq, false_and, TracedStep.next.injEq] at agrees
    case next trace after =>
      obtain ⟨⟨sameTrace, sameTarget⟩, validAfter⟩ := agrees
      refine ⟨count + 1, trace, after, ?_, ⟨sameTarget, validAfter⟩,
        congrArg eraseInternalEvents sameTrace.symm, by omega⟩
      have retained : Segment sourceFn ready 1 trace after := by
        simpa only [List.append_nil] using Segment.cons step (.nil after)
      exact silentPath.append retained
  finished := by
    rintro _ source ⟨rfl, validBefore⟩ observed targetFinal takes
    obtain ⟨count, ready, silentPath, agrees⟩ := replay source validBefore
    cases step : sourceFn ready <;>
      simp only [step, takes, reduceCtorEq, false_and, TracedStep.done.injEq] at agrees
    case done trace final =>
      obtain ⟨sameTrace, sameFinal⟩ := agrees
      exact ⟨count, [], trace, ready, silentPath, by simpa only [sameFinal] using step,
        congrArg eraseInternalEvents sameTrace.symm⟩
  suspended := by
    rintro _ source ⟨rfl, validBefore⟩ observed targetAfter takes
    obtain ⟨count, ready, silentPath, agrees⟩ := replay source validBefore
    cases step : sourceFn ready <;>
      simp only [step, takes, reduceCtorEq, false_and, TracedStep.blocked.injEq] at agrees
    case blocked trace after =>
      obtain ⟨⟨sameTrace, sameTarget⟩, validAfter⟩ := agrees
      exact ⟨count, [], trace, ready, after, silentPath, step, ⟨sameTarget, validAfter⟩,
        congrArg eraseInternalEvents sameTrace.symm⟩

namespace Compaction

/-- A finite run of omitted, register-preserving instructions can be
skipped before a retained step. The simulation starts from any invariant
state and also handles a retained PC beyond the end of its module. -/
noncomputable def silentSimulation (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (runtime : Runtime World) (program : Program) (valid : State World → Prop)
    (outside : ∀ modAtom pc, (program.blocks modAtom).size ≤ pc → keep modAtom pc = true)
    (closed : ∀ state, valid state →
      match step runtime program state with
      | .next _ after | .blocked _ after => valid after
      | _ => True)
    (omissions : ∀ state, valid state → keep state.currentModule state.frame.point.pc = false →
      step runtime program state = .next [] state.advance)
    (substitutions : ∀ state, valid state → keep state.currentModule state.frame.point.pc = true →
      ∀ block, (program.blocks state.currentModule)[state.frame.point.pc]? = some block →
        ∀ operand ∈ blockOperands block,
          (use state.currentModule state.frame.point.pc operand).read state.frame.regs =
            operand.read state.frame.regs)
    (waitNext : WaitNextKept keep program) :
    StutteringSimulation (step runtime (apply keep use program)) (step runtime program) := by
  classical
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  refine StutteringSimulation.ofSourceReplay layout.state valid ?_
  intro state validState
  have advances (before : State World) (validBefore : valid before)
      (omitted : keep before.currentModule before.frame.point.pc = false) :
      step runtime program before = .next [] before.advance ∧ valid before.advance := by
    have takes := omissions before validBefore omitted
    exact ⟨takes, by simpa only [takes] using closed before validBefore⟩
  obtain ⟨distance, ready, path, validReady, projected, retained⟩ :=
    replayAdvances (step runtime program) keep program valid outside advances state validState
  have matched := kept_step keep use runtime program ready retained waitNext
    (substitutions ready validReady retained)
  change step runtime (apply keep use program) (layout.state ready) =
    layout.result (step runtime program ready) at matched
  rw [projected] at matched
  have preserves := closed ready validReady
  refine ⟨distance, ready, path, ?_⟩
  cases takes : step runtime program ready with
  | next _ _ =>
    exact ⟨by simpa only [takes, PcLayout.result] using matched, by simpa only [takes] using preserves⟩
  | blocked _ _ =>
    exact ⟨by simpa only [takes, PcLayout.result] using matched, by simpa only [takes] using preserves⟩
  | done _ _ => simpa only [takes, PcLayout.result] using matched
  | stuck => simpa only [takes, PcLayout.result] using matched

/-- When all omitted steps are silent advances and retained reads agree,
compaction transfers the local reduction certificate to the new code. -/
noncomputable def silentPreemption (keep : Nat → Nat → Bool) (use : Nat → Nat → Operand → Operand)
    (runtime : Runtime World) (program : Program)
    (outside : ∀ modAtom pc, (program.blocks modAtom).size ≤ pc → keep modAtom pc = true)
    (omissions : ∀ (before : State World), keep before.currentModule before.frame.point.pc = false →
      ssaLocalStep runtime program before = .next [] before.advance)
    (substitutions : ∀ (state : State World), keep state.currentModule state.frame.point.pc = true →
      ∀ block, (program.blocks state.currentModule)[state.frame.point.pc]? = some block →
        ∀ operand ∈ blockOperands block,
          (use state.currentModule state.frame.point.pc operand).read state.frame.regs =
            operand.read state.frame.regs)
    (cert : PreemptionCertificate (ssaLocalStep runtime program))
    (waitNext : WaitNextKept keep program) :
    PreemptionCertificate (ssaLocalStep runtime (apply keep use program)) := by
  let layout : PcLayout := fun modAtom => position (keep modAtom)
  let related := fun (target source : State World) => target = layout.state source
  have covered (state : State World) : ∃ origin, related state origin := by
    obtain ⟨origin, _, mapped⟩ := state_preimage keep program outside state
    exact ⟨origin, mapped.symm⟩
  refine .ofRelationalQuietReplay cert related covered (fun same => congrArg (·.process.reds) same.symm)
    (fun _ => 0) 0 (fun _ => by simp) ?_
  intro before trace after original takes quiet same
  change before = layout.state original at same
  subst before
  obtain ⟨count, ready, path, _, projected, retained⟩ :=
    replayAdvances (ssaLocalStep runtime program) keep program (fun _ => True) outside
      (fun before _ dropped => ⟨omissions before dropped, trivial⟩) original trivial
  have matched := kept_localStep keep use runtime program ready retained waitNext
    (substitutions ready retained)
  change ssaLocalStep runtime (apply keep use program) (layout.state ready) =
    layout.result (ssaLocalStep runtime program ready) at matched
  rw [projected, takes] at matched
  cases replay : ssaLocalStep runtime program ready with
  | stuck | done | blocked => simp [replay, PcLayout.result] at matched
  | next events sourceAfter =>
    simp only [replay, PcLayout.result, TracedStep.next.injEq] at matched
    obtain ⟨sameEvents, sameAfter⟩ := matched
    exact ⟨count + 1, sourceAfter, sameAfter,
      path.quiet_followed rfl replay (sameEvents ▸ quiet) cert.pointId cert.edges cert.checks,
      fun impossible => (Nat.succ_ne_zero _ impossible).elim⟩

end Compaction

end BeamcProofs.Opt.FullPassSound
