import BeamcProofs.Opt.FullPassSound.Pipeline

namespace BeamcProofs.Opt.FullPassSound

open Spec FullMachine FullSsa

abbrev PcLayout := Nat → Nat → Nat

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
  { saved with frame := layout.frame saved.frame }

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
      simpa [FullMachine.unwind, handlers, PcLayout.frame, PcLayout.continuation] using ih saved.frame
    | cons handler rest =>
      simp [FullMachine.unwind, handlers, PcLayout.frame, PcLayout.handler, PcLayout.point,
        PcLayout.continuation, PcLayout.result, PcLayout.state]

/-- A kept call saves the relocated continuation at the following PC.
Passes that remove intervening instructions must establish this adjacency
for each surviving non-tail call. -/
theorem PcLayout.enterCall (layout : PcLayout) (state : State World) (point : Point)
    (args : List FullVal) (mode : CallMode)
    (adjacent : layout state.currentModule (state.frame.point.pc + 1) =
      layout state.currentModule state.frame.point.pc + 1) :
    FullMachine.enterCall (layout.state state) (layout.point point) args mode =
      layout.result (FullMachine.enterCall state point args mode) := by
  change layout state.frame.point.modAtom (state.frame.point.pc + 1) =
    layout state.frame.point.modAtom state.frame.point.pc + 1 at adjacent
  cases mode <;>
    simp [FullMachine.enterCall, PcLayout.result, PcLayout.state, PcLayout.continuation,
      PcLayout.frame, PcLayout.point, State.advance, State.atPc, adjacent]

def PcLayout.exports (layout : PcLayout) (exports : Exports) : Exports :=
  fun modAtom funAtom arity =>
    match exports modAtom funAtom arity with
    | .function pc => .function (layout modAtom pc)
    | other => other

def PcLayout.closures (layout : PcLayout) (funs : FunEntries) : FunEntries :=
  fun modAtom index => (funs modAtom index).map fun entry =>
    { entry with pc := layout modAtom entry.pc }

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

end BeamcProofs.Opt.FullPassSound
