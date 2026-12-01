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

private def rewriteEdge (pc : Nat → Nat) (read : Operand → Operand) (edge : Edge) : Edge :=
  ⟨pc edge.target, edge.arguments.map fun (slot, value) => (slot, read value)⟩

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
  | .ret value => .ret (read value)
  | .retMany values => .retMany (values.map read)
  | term@(.removeTry ..) | term@(.landingPad ..) | term@(.finishCatch ..) |
    term@(.checkReductions ..) => term

/-- Relocate all control addresses and rewrite operand uses. Definition
slots and logical closure identities keep their original meaning. -/
def rewriteBlock (pc : Nat → Nat) (read : Operand → Operand) : Block → Block
  | .prim body => .prim { body with args := body.args.map read, failBlock := body.failBlock.map pc }
  | .control term => .control (rewriteControl pc read term)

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

end Compaction

end BeamcProofs.Opt.FullPassSound
