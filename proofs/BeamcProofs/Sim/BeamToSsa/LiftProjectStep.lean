import BeamcProofs.Refine.Resumable
import BeamcProofs.Refine.SyncCommutes
import BeamcProofs.Sim.BeamToSsa.LiftProjectExt
import BeamcProofs.Spec.FullSsaFrame

/-!
# The step of an extended lifted program and the step of its projection

`LiftVertical.step_project` equates the two steps on the same state, for a program whose rows all have a
standard form (`Representable`). With a protected call that is false: while the callee runs, the lifted
machine keeps the handler in the saved caller's frame and drops it at the return
(`LiftSsaExt.Program.returnCaller`), and the reference machine records it as the caller's `callHandler`.
`savedCaller` maps the first form to the second. `step_projectState` proves that the two steps commute
with it, for every program whose rows run (`LiftProjectExt.Runs`, a theorem about every linked program),
and `projectHop` is the resumable hop this gives.

The proof reads each step as the outcome of the active frame handed to the callers
(`FullSsa.Frame.FrameOut`), so only a return and an unwinding look at the saved callers.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftProjectStep

set_option maxHeartbeats 2000000

open Spec FullMachine
open LiftProjectExt (Runs RowRuns)
open FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (Segment StutteringSimulation)
open BeamcProofs.Top (ResumableHop)
open private execPrimitive installCallHandler finishCaughtCall execCaughtCall from
  BeamcProofs.Sim.BeamToSsa.LiftSsaExt

variable {World : Type}

/-! ## Saved callers -/

/-- The handler of the protected call that the saved caller waits for: the one handler of its frame,
where the row before its return point is a protected call with that handler. -/
def caughtHandler (p : LiftSsaExt.Program) (c : Continuation) : Option Handler :=
  match c.frame.handlers with
  | [handler] =>
    match c.frame.point.pc with
    | 0 => none
    | pc + 1 =>
      match p.fetch ⟨c.frame.point.modAtom, pc⟩ with
      | some (.caughtCall _ registered) =>
        if handler.slot = registered.handler.slot ∧ handler.target = registered.pc ∧
            handler.kind = registered.kind then some handler else none
      | _ => none
  | _ => none

/-- The saved caller as the reference machine keeps it. -/
def savedCaller (p : LiftSsaExt.Program) (c : Continuation) : Continuation :=
  match caughtHandler p c with
  | some handler => { c with frame := { c.frame with handlers := [] }, callHandler := some handler }
  | none => c

theorem handlers_of_caught {p : LiftSsaExt.Program} {c : Continuation} {handler : Handler}
    (caught : caughtHandler p c = some handler) : c.frame.handlers = [handler] := by
  unfold caughtHandler at caught
  split at caught
  · rename_i single
    rw [single]
    repeat' split at caught
    all_goals first
      | (cases caught; done)
      | (cases caught; rfl)
  · cases caught

theorem returnCaller_eq (p : LiftSsaExt.Program) (c : Continuation) :
    p.returnCaller c = match caughtHandler p c with
      | some _ => { c with frame := { c.frame with handlers := [] } }
      | none => c := by
  rcases c with ⟨⟨⟨m, pc⟩, regs, handlers, caught⟩, dst, worker, edge⟩
  rcases handlers with _ | ⟨handler, _ | ⟨second, rest⟩⟩
  · cases pc <;> rfl
  · cases pc with
    | zero => rfl
    | succ pc =>
      simp only [LiftSsaExt.Program.returnCaller, caughtHandler]
      cases p.fetch ⟨m, pc⟩ with
      | none => rfl
      | some block =>
        cases block
        case caughtCall call registered =>
          dsimp only
          by_cases same : handler.slot = registered.handler.slot ∧ handler.target = registered.pc ∧
              handler.kind = registered.kind
          · simp only [if_pos same]
          · simp only [if_neg same]
        all_goals rfl
  · cases pc <;> rfl

theorem savedCaller_frame (p : LiftSsaExt.Program) (c : Continuation) :
    (savedCaller p c).frame = (p.returnCaller c).frame := by
  rw [returnCaller_eq]
  unfold savedCaller
  cases caughtHandler p c <;> rfl

theorem savedCaller_dsts (p : LiftSsaExt.Program) (c : Continuation) :
    (savedCaller p c).workerDsts = c.workerDsts ∧ (savedCaller p c).dst = c.dst := by
  unfold savedCaller
  cases caughtHandler p c <;> exact ⟨rfl, rfl⟩

theorem returnCaller_regs (p : LiftSsaExt.Program) (c : Continuation) :
    (p.returnCaller c).frame.regs = c.frame.regs := by
  rw [returnCaller_eq]
  cases caughtHandler p c <;> rfl

theorem returnCaller_setRegs (p : LiftSsaExt.Program) (c : Continuation) (regs : RegFile) :
    (p.returnCaller { c with frame := { c.frame with regs } }).frame =
      { (p.returnCaller c).frame with regs } := by
  rw [returnCaller_eq, returnCaller_eq]
  have same : caughtHandler p { c with frame := { c.frame with regs } } = caughtHandler p c := rfl
  rw [same]
  cases caughtHandler p c <;> rfl

/-- A caller saved by a row that is not a protected call is kept as it is. -/
theorem savedCaller_of_row {p : LiftSsaExt.Program} {c : Continuation} {point : Point}
    (after : c.frame.point = ⟨point.modAtom, point.pc + 1⟩)
    (row : ∀ call target, p.fetch point ≠ some (.caughtCall call target)) : savedCaller p c = c := by
  have none_ : caughtHandler p c = none := by
    unfold caughtHandler
    rw [after]
    split
    · dsimp only
      split
      · rename_i fetched
        exact absurd fetched (row _ _)
      · rfl
    · rfl
  unfold savedCaller
  rw [none_]

/-- A caller saved by a protected call is the marked caller. -/
theorem savedCaller_of_call {p : LiftSsaExt.Program} {c : Continuation} {point : Point}
    {call : FullSsa.Term} {target : FullSsa.ExceptionTarget}
    (after : c.frame.point = ⟨point.modAtom, point.pc + 1⟩) (handlers : c.frame.handlers = [target.handler])
    (row : p.fetch point = some (.caughtCall call target)) :
    savedCaller p c =
      { c with frame := { c.frame with handlers := [] }, callHandler := some target.handler } := by
  have found : caughtHandler p c = some target.handler := by
    unfold caughtHandler
    rw [handlers, after]
    dsimp only
    rw [show (⟨point.modAtom, point.pc⟩ : Point) = point from rfl, row]
    exact if_pos ⟨rfl, rfl, rfl⟩
  unfold savedCaller
  rw [found]

/-! ## States and results -/

/-- The state as the reference machine keeps it. -/
def projectState (p : LiftSsaExt.Program) (s : State World) : State World :=
  { s with stack := s.stack.map (savedCaller p) }

def mapStep (f : State World → State World) : TracedStep (State World) → TracedStep (State World)
  | .next trace s => .next trace (f s)
  | .done trace final => .done trace final
  | .blocked trace s => .blocked trace (f s)
  | .stuck => .stuck

theorem mapStep_prepend (f : State World → State World) (trace : Trace)
    (result : TracedStep (State World)) :
    mapStep f (result.prepend trace) = (mapStep f result).prepend trace := by
  cases result <;> rfl

/-! ## What a frame hands to its callers -/

/-- The callers with the handler of the first one's protected call dropped, as a return finds them. -/
def clearHead (p : LiftSsaExt.Program) : List Continuation → List Continuation
  | [] => []
  | caller :: rest => p.returnCaller caller :: rest

/-- The lifted machine's `FrameOut.resume`: a return drops the handler of the caller's call. -/
def handOver (p : LiftSsaExt.Program) (stack : List Continuation) :
    FrameOut World → TracedStep (State World)
  | .ret trace values process => pre trace (returnInto process values (clearHead p stack))
  | out => out.resume stack

/-- The shape of an outcome of a frame that continues in `after`: every caller it saves is `after`
with no exception edge, it suspends with no saved caller, it returns only if `returns`, and it raises
only if not. -/
def Shape (after : Frame) (returns : Bool) : FrameOut World → Prop
  | .next _ _ pushed _ => ∀ c ∈ pushed, c.frame = after ∧ c.callHandler = none
  | .blocked _ _ pushed _ => pushed = []
  | .ret .. => returns = true
  | .raise .. => returns = false
  | _ => True

theorem shape_prepend {after : Frame} {returns : Bool} {out : FrameOut World} (trace : Trace)
    (shape : Shape after returns out) : Shape after returns (out.prepend trace) := by
  cases out <;> exact shape

theorem unwind_project (p : LiftSsaExt.Program) (process : Process World) (exc : Exception)
    (stack : List Continuation) : ∀ frame, Plain stack →
      unwind process exc frame (stack.map (savedCaller p)) =
        mapStep (projectState p) (unwind process exc frame stack) := by
  induction stack with
  | nil =>
    intro frame _
    rw [List.map_nil, unwind.eq_def]
    dsimp only
    split <;> rfl
  | cons caller rest ih =>
    intro frame plain
    rw [List.map_cons, unwind.eq_def, unwind.eq_def process exc frame (caller :: rest)]
    dsimp only
    split
    · rfl
    · rw [plain caller (by simp)]
      dsimp only
      unfold savedCaller
      cases found : caughtHandler p caller with
      | none =>
        dsimp only
        rw [plain caller (by simp)]
        exact ih caller.frame plain.tail
      | some handler =>
        dsimp only
        rw [unwind.eq_def]
        dsimp only
        rw [handlers_of_caught found]
        rfl

theorem unwindCallers_project (p : LiftSsaExt.Program) (process : Process World) (exc : Exception)
    {stack : List Continuation} (plain : Plain stack) :
    unwindCallers process exc (stack.map (savedCaller p)) =
      mapStep (projectState p) (unwindCallers process exc stack) := by
  have whole := unwind_project p process exc stack ⟨⟨0, 0⟩, fun _ => none, [], none⟩ plain
  rw [unwind_eq, unwind_eq] at whole
  exact whole

/-- **A frame's outcome handed to the reference machine's callers** is the image of the one handed to
the lifted machine's. -/
theorem handOver_project {p : LiftSsaExt.Program} {after : Frame} {returns : Bool} {out : FrameOut World}
    {stack : List Continuation} (shape : Shape after returns out) (plain : Plain stack)
    (kept : ∀ c : Continuation, c.frame = after → savedCaller p c = c) :
    out.resume (stack.map (savedCaller p)) = mapStep (projectState p) (handOver p stack out) := by
  cases out with
  | next trace frame pushed process =>
    have same : pushed.map (savedCaller p) = pushed := by
      conv_rhs => rw [← List.map_id pushed]
      exact List.map_congr_left fun c member => kept c (shape c member).1
    simp only [handOver, FrameOut.resume, mapStep, projectState, List.map_append, same]
  | blocked trace frame pushed process =>
    obtain rfl : pushed = [] := shape
    rfl
  | ret trace values process =>
    simp only [handOver, FrameOut.resume, pre_eq, mapStep_prepend]
    congr 1
    cases stack with
    | nil =>
      simp only [List.map_nil, clearHead, returnInto]
      split <;> rfl
    | cons caller rest =>
      simp only [List.map_cons, clearHead, returnInto, savedCaller_frame, (savedCaller_dsts p caller).1,
        (savedCaller_dsts p caller).2, LiftSsaExt.Program.returnCaller_workerDsts,
        LiftSsaExt.Program.returnCaller_dst]
      split <;> rfl
  | raise trace exc process =>
    simp only [handOver, FrameOut.resume, pre_eq, mapStep_prepend, unwindCallers_project p process exc plain]
  | final => rfl
  | stuck => rfl

theorem handOver_plain {p : LiftSsaExt.Program} {after : Frame} {returns : Bool} {out : FrameOut World}
    {stack : List Continuation} (shape : Shape after returns out) (plain : Plain stack) :
    PlainResult (handOver p stack out) := by
  cases out with
  | next trace frame pushed process =>
    intro c member
    rcases List.mem_append.mp member with new | old
    · exact (shape c new).2
    · exact plain c old
  | blocked trace frame pushed process =>
    obtain rfl : pushed = [] := shape
    exact plain
  | ret trace values process =>
    simp only [handOver, pre_eq, PlainResult.prepend]
    cases stack with
    | nil =>
      simp only [clearHead, returnInto]
      split <;> trivial
    | cons caller rest =>
      simp only [clearHead, returnInto]
      split
      · exact plain.tail
      · trivial
  | raise trace exc process =>
    simp only [handOver, FrameOut.resume, pre_eq, PlainResult.prepend]
    have whole := plain_unwind process exc stack ⟨⟨0, 0⟩, fun _ => none, [], none⟩ plain
    rw [unwind_eq] at whole
    exact whole
  | final => trivial
  | stuck => trivial

theorem handOver_eq_resume {p : LiftSsaExt.Program} {after : Frame} {out : FrameOut World}
    {stack : List Continuation} (shape : Shape after false out) :
    handOver p stack out = out.resume stack := by
  cases out <;> first | rfl | cases shape

/-- A tail call that returns drops the handler of the caller's call (`finishTailCall`). -/
theorem finishTailCall_resume {p : LiftSsaExt.Program} {s : State World} {after : Frame} {returns : Bool}
    {out : FrameOut World} (shape : Shape after returns out) :
    p.finishTailCall s returns (out.resume s.stack) = handOver p s.stack out := by
  cases returns with
  | false => rw [LiftSsaExt.Program.finishTailCall_false, handOver_eq_resume shape]
  | true =>
    cases out with
    | next trace frame pushed process =>
      simp only [handOver, FrameOut.resume, LiftSsaExt.Program.finishTailCall]
      split
      · rename_i caller rest _ stackEq
        rw [if_neg (by rw [stackEq]; simp only [List.length_append, List.length_cons]; omega)]
      · rfl
    | blocked => rfl
    | ret trace values process =>
      simp only [handOver, FrameOut.resume, pre_eq]
      cases stackEq : s.stack with
      | nil =>
        simp only [clearHead, returnInto]
        split <;> rfl
      | cons caller rest =>
        simp only [clearHead, returnInto, returnCaller_regs, LiftSsaExt.Program.returnCaller_workerDsts,
          LiftSsaExt.Program.returnCaller_dst]
        cases caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values with
        | none => rfl
        | some regs =>
          simp only [TracedStep.prepend, LiftSsaExt.Program.finishTailCall, stackEq, if_true,
            returnCaller_setRegs]
    | raise => cases shape
    | final => rfl
    | stuck => rfl

/-! ## The shape of each row's outcome -/

/-- A fact about a call that matters only in tail position. -/
def inTail (mode : CallMode) (returns : Bool) : Bool :=
  match mode with
  | .tail => returns
  | _ => false

theorem inTail_false (mode : CallMode) : inTail mode false = false := by
  cases mode <;> rfl

theorem shape_state {after : Frame} {returns : Bool} (trace : Trace) (s : State World) :
    Shape after returns (.ofState trace s) := by
  intro c member
  cases member

theorem shape_unwind {after : Frame} (process : Process World) (exc : Exception) (frame : Frame) :
    Shape after false (unwindFrame process exc frame) := by
  unfold unwindFrame
  split
  · intro c member
    cases member
  · rfl

theorem shape_jump {after : Frame} {returns : Bool} (runtime : Runtime World) (s : State World)
    (target : Nat) : Shape after returns (fJump runtime s target) := by
  unfold fJump
  split <;> exact shape_state _ _

theorem shape_edge {after : Frame} {returns : Bool} (runtime : Runtime World) (s : State World)
    (edge : FullSsa.Edge) : Shape after returns (fExecEdge runtime s edge) := by
  unfold fExecEdge
  split
  · trivial
  · exact shape_jump _ _ _

theorem shape_enter {returns : Bool} (s : State World) (point : Point) (args : List FullVal)
    (mode : CallMode) : Shape s.advance.frame returns (fEnterCall s point args mode) := by
  cases mode with
  | tail =>
    intro c member
    cases member
  | keep | keepMany =>
    intro c member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, rfl⟩

theorem shape_local (runtime : Runtime World) (s : State World) (pc : Nat) (args : List FullVal)
    (mode : CallMode) : Shape s.advance.frame false (fCallLocal runtime s pc args mode) :=
  shape_prepend _ (shape_enter (s.charge runtime 1).2 _ args mode)

theorem shape_returnCall {after : Frame} (s : State World) (mode : CallMode) (val : FullVal) :
    Shape after (inTail mode true) (fReturnCall s mode val) := by
  cases mode with
  | tail => rfl
  | keep => exact shape_state _ _
  | keepMany dsts =>
    rcases dsts with _ | ⟨d, _ | ⟨d2, rest⟩⟩
    · trivial
    · exact shape_state _ _
    · trivial

theorem shape_resolved (runtime : Runtime World) (exports : Exports) (s : State World)
    (m f : Nat) (args : List FullVal) (mode : CallMode) :
    Shape s.advance.frame (inTail mode (LiftSsaExt.resolvedReturns runtime exports s m f args))
      (fInvokeResolved runtime exports s m f args mode) := by
  unfold fInvokeResolved LiftSsaExt.resolvedReturns
  cases exports m f args.length with
  | function pc => exact shape_enter s _ args mode
  | builtin =>
    rcases runtime.callBif s.process s.currentModule m f args with ⟨outcome, process, trace⟩
    refine shape_prepend trace ?_
    cases outcome with
    | returned val => exact shape_returnCall _ mode val
    | raised exc =>
      dsimp only
      rw [inTail_false]
      exact shape_unwind _ _ _
  | undefined =>
    dsimp only
    rw [inTail_false]
    exact shape_unwind _ _ _

theorem shape_localFun (runtime : Runtime World) (funs : FunEntries) (s : State World) (funVal : FullVal)
    (m index arity : Nat) (captures args : List FullVal) (mode : CallMode) :
    Shape s.advance.frame false (fEnterLocalFun runtime funs s funVal m index arity captures args mode) := by
  unfold fEnterLocalFun
  repeat' split
  all_goals first
    | exact shape_unwind _ _ _
    | exact shape_enter s _ _ mode

theorem shape_export (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (m f : Nat) (args : List FullVal) (mode : CallMode) :
    Shape s.advance.frame (inTail mode (LiftSsaExt.builtinReturns runtime exports s m f args))
      (fInvokeExport runtime exports funs s m f args mode) := by
  unfold fInvokeExport LiftSsaExt.builtinReturns
  split
  · cases unwrapApply runtime m f args with
    | call m' f' xs evs cost =>
      exact shape_prepend _ (shape_prepend _
        (shape_resolved runtime exports (s.charge runtime cost).2 m' f' xs mode))
    | localFun funVal m' index arity captures xs evs cost =>
      dsimp only
      rw [inTail_false]
      exact shape_prepend _ (shape_prepend _
        (shape_localFun runtime funs (s.charge runtime cost).2 funVal m' index arity captures xs mode))
    | raise exc evs cost =>
      dsimp only
      rw [inTail_false]
      exact shape_prepend _ (shape_prepend _ (shape_unwind _ _ _))
  · exact shape_resolved runtime exports s m f args mode

theorem shape_callExt (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (m f : Nat) (args : List FullVal) (mode : CallMode) :
    Shape s.advance.frame
      (inTail mode (LiftSsaExt.builtinReturns runtime exports (s.charge runtime 1).2 m f args))
      (fCallExt runtime exports funs s m f args mode) :=
  shape_prepend _ (shape_export runtime exports funs (s.charge runtime 1).2 m f args mode)

/-- Whether an `apply` returns from a builtin. -/
def applyReturns (runtime : Runtime World) (exports : Exports) (next : State World)
    (modVal funVal : FullVal) (values : List FullVal) : Bool :=
  match modVal, funVal with
  | .atom m, .atom f => LiftSsaExt.builtinReturns runtime exports next m f values
  | _, _ => false

theorem shape_apply (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (modVal funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    Shape s.advance.frame
      (inTail mode (applyReturns runtime exports (s.charge runtime 1).2 modVal funVal args))
      (fApply runtime exports funs s modVal funVal args mode) := by
  refine shape_prepend _ ?_
  have other : Shape s.advance.frame (inTail mode false)
      (unwindFrame (s.charge runtime 1).2.process badarg (s.charge runtime 1).2.frame) := by
    rw [inTail_false]
    exact shape_unwind _ _ _
  cases modVal
  case atom m =>
    cases funVal
    case atom f =>
      exact shape_prepend _ (shape_export runtime exports funs (s.charge runtime 1).2 m f args mode)
    all_goals exact other
  all_goals exact other

/-- Whether a fun call returns from a builtin. -/
def funReturns (runtime : Runtime World) (exports : Exports) (next : State World)
    (funVal : FullVal) (values : List FullVal) : Bool :=
  match funVal with
  | .fn (.exported m f arity) _ =>
    values.length == arity && LiftSsaExt.builtinReturns runtime exports next m f values
  | _ => false

theorem shape_callFun (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    Shape s.advance.frame
      (inTail mode (funReturns runtime exports (s.charge runtime 1).2 funVal args))
      (fCallFun runtime exports funs s funVal args mode) := by
  refine shape_prepend _ ?_
  cases funVal
  case fn target captures =>
    refine shape_prepend _ ?_
    cases target with
    | «local» m index arity =>
      dsimp only [funReturns]
      rw [inTail_false]
      repeat' split
      all_goals first
        | exact shape_unwind _ _ _
        | exact shape_enter (s.charge runtime 1).2 _ _ mode
    | exported m f arity =>
      dsimp only [funReturns]
      split
      · rename_i same
        rw [show (args.length == arity) = true from beq_iff_eq.mpr same, Bool.true_and]
        exact shape_export runtime exports funs (s.charge runtime 1).2 m f args mode
      · rename_i other
        rw [show (args.length == arity) = false from beq_eq_false_iff_ne.mpr other, Bool.false_and,
          inTail_false]
        exact shape_unwind _ _ _
    | legacy _ =>
      dsimp only [funReturns]
      rw [inTail_false]
      exact shape_unwind _ _ _
  all_goals
    dsimp only [funReturns]
    rw [inTail_false]
    exact shape_unwind _ _ _

theorem shape_wait {after : Frame} (runtime : Runtime World) (s : State World) (resume : Nat)
    (timeout : FullVal) : Shape after false (fWaitTimeout runtime s resume timeout) := by
  unfold fWaitTimeout
  split
  · exact shape_unwind _ _ _
  · split
    · exact shape_state _ _
    · split
      · exact shape_prepend _ (shape_jump _ _ _)
      · exact shape_state _ _
      · rfl

theorem shape_execWait {after : Frame} (runtime : Runtime World) (s : State World) (value : FullVal)
    (timedOut : Option Nat) (resume : FullSsa.Edge) :
    Shape after false (fExecWait runtime s value timedOut resume) := by
  have waits := shape_wait (after := after) runtime s s.advance.frame.point.pc value
  unfold fExecWait
  split
  · dsimp only
    split
    · exact shape_state _ _
    · split
      · exact shape_state _ _
      · exact shape_prepend _ (shape_edge _ _ _)
  · exact waits

theorem shape_prim {after : Frame} (runtime : Runtime World) (s : State World) (block : FullSsa.PrimBlock) :
    Shape after false (fExecPrim runtime s block) := by
  unfold fExecPrim
  split
  · trivial
  · split
    · trivial
    · dsimp only
      split
      · exact shape_state _ _
      · trivial
    · refine shape_prepend _ ?_
      split
      · exact shape_jump _ _ _
      · exact shape_unwind _ _ _

theorem shape_popHandler {after : Frame} {returns : Bool} (s : State World) (slot : Nat)
    (kind : HandlerKind) : Shape after returns (fPopHandler s slot kind) := by
  unfold fPopHandler
  repeat' split
  all_goals first
    | exact shape_state _ _
    | trivial

/-- Whether the step of a row returns to the caller. -/
def rowReturns (runtime : Runtime World) (p : LiftSsaExt.Program) (s : State World) : FullSsa.Block → Bool
  | .control (.ret _) | .control (.retMany _) => true
  | .control term => p.tailBuiltinReturns runtime s term
  | .ext (.nifStart modOp funOp _ args _ _) => LiftSsaExt.nifReturns runtime s modOp funOp args
  | _ => false

theorem shape_term (runtime : Runtime World) (p : LiftSsaExt.Program) (s : State World)
    (term : FullSsa.Term) :
    Shape s.advance.frame (rowReturns runtime p s (.control term)) (fExecTerm runtime p.tables s term) := by
  cases term
  case branch => exact shape_jump _ _ _
  case condBr =>
    simp only [fExecTerm]
    split
    · exact shape_edge _ _ _
    · trivial
  case installHandler => exact shape_state _ _
  case removeTry => exact shape_popHandler _ _ _
  case landingPad =>
    unfold fExecTerm fTryCase
    repeat' split
    all_goals first
      | exact shape_state _ _
      | trivial
  case raiseTryClause =>
    simp only [fExecTerm]
    split
    · exact shape_unwind _ _ _
    · trivial
  case finishCatch =>
    simp only [fExecTerm]
    unfold fCatchEnd
    split
    · split
      · exact shape_state _ _
      · trivial
    · exact shape_popHandler _ _ _
  case throwException =>
    simp only [fExecTerm]
    split
    · exact shape_unwind _ _ _
    · trivial
  case callDirect target args mode =>
    have never : rowReturns runtime p s (.control (.callDirect target args mode)) = false := by
      cases mode <;> rfl
    rw [never]
    simp only [fExecTerm]
    split
    · exact shape_local _ _ _ _ _
    · trivial
  case reenterLocal =>
    simp only [fExecTerm]
    split
    · trivial
    · exact shape_state _ _
  case callWorker target params args mode =>
    have never : rowReturns runtime p s (.control (.callWorker target params args mode)) = false := by
      cases mode <;> rfl
    rw [never]
    simp only [fExecTerm]
    split
    · split
      · exact shape_local _ _ _ _ _
      · trivial
    · trivial
  case callImport m f args mode =>
    simp only [fExecTerm]
    cases reads : args.mapM (FullSsa.Operand.read s.frame.regs) with
    | none => trivial
    | some values =>
      have same : rowReturns runtime p s (.control (.callImport m f args mode)) =
          inTail mode (LiftSsaExt.builtinReturns runtime p.tables.exports (s.charge runtime 1).2 m f values) := by
        cases mode <;> simp only [rowReturns, LiftSsaExt.Program.tailBuiltinReturns, inTail, reads]
      rw [same]
      exact shape_callExt runtime _ _ s m f values mode
  case callClosure fn args mode =>
    simp only [fExecTerm]
    cases fnRead : fn.read s.frame.regs with
    | none => trivial
    | some funVal =>
      cases reads : args.mapM (FullSsa.Operand.read s.frame.regs) with
      | none => trivial
      | some values =>
        have same : rowReturns runtime p s (.control (.callClosure fn args mode)) =
            inTail mode (funReturns runtime p.tables.exports (s.charge runtime 1).2 funVal values) := by
          cases mode
          case tail =>
            simp only [rowReturns, LiftSsaExt.Program.tailBuiltinReturns, inTail, fnRead, reads]
            cases funVal
            case fn target captures => cases target <;> rfl
            all_goals rfl
          all_goals rfl
        rw [same]
        exact shape_callFun runtime _ _ s funVal values mode
  case callApply modOp funOp args mode =>
    simp only [fExecTerm]
    cases modRead : modOp.read s.frame.regs with
    | none => trivial
    | some modVal =>
      cases funRead : funOp.read s.frame.regs with
      | none => trivial
      | some funVal =>
        cases reads : args.mapM (FullSsa.Operand.read s.frame.regs) with
        | none => trivial
        | some values =>
          have same : rowReturns runtime p s (.control (.callApply modOp funOp args mode)) =
              inTail mode (applyReturns runtime p.tables.exports (s.charge runtime 1).2 modVal funVal values) := by
            cases mode
            case tail =>
              simp only [rowReturns, LiftSsaExt.Program.tailBuiltinReturns, inTail, modRead, funRead, reads]
              cases modVal <;> cases funVal <;> rfl
            all_goals rfl
          rw [same]
          exact shape_apply runtime _ _ s modVal funVal values mode
  case recvWait =>
    simp only [fExecTerm]
    split
    · exact shape_wait _ _ _ _
    · trivial
  case recvWaitForever => exact shape_wait _ _ _ _
  case checkReductions => exact shape_state _ _
  case ret =>
    simp only [fExecTerm]
    split
    · exact rfl
    · trivial
  case retMany =>
    simp only [fExecTerm]
    split
    · exact rfl
    · trivial

theorem shape_extPrimitive {after : Frame} (runtime : Runtime World) (s : State World)
    (op : FullSsa.ExtPrim) (args : List FullSsa.Operand) (writes : List Nat)
    (fail : State World → Exception → FrameOut World)
    (failShape : ∀ next exc, Shape after false (fail next exc)) :
    Shape after false (fExecExtPrimitive runtime s op args writes fail) := by
  unfold fExecExtPrimitive
  split
  · trivial
  · split
    · trivial
    · split
      · trivial
      · exact shape_state _ _
    · exact shape_prepend _ (failShape _ _)

/-- **The shape of the outcome of every row** but a protected call. -/
theorem shape_exec (runtime : Runtime World) (p : LiftSsaExt.Program) (s : State World)
    (block : FullSsa.Block) (row : ∀ call target, block ≠ .ext (.caughtCall call target)) :
    Shape s.advance.frame (rowReturns runtime p s block) (fExec runtime p.tables s block) := by
  cases block with
  | prim block => exact shape_prim _ _ _
  | control term => exact shape_term _ _ _ _
  | ext block =>
    cases block with
    | caughtCall call target => exact absurd rfl (row call target)
    | primitive op args writes failure =>
      show Shape s.advance.frame false (fExecExt runtime p.tables s (.primitive op args writes failure))
      simp only [fExecExt]
      refine shape_extPrimitive _ _ _ _ _ _ fun next exc => ?_
      split
      · exact shape_jump _ _ _
      · exact shape_unwind _ _ _
    | caughtPrimitive op args writes handler =>
      show Shape s.advance.frame false (fExecExt runtime p.tables s (.caughtPrimitive op args writes handler))
      simp only [fExecExt]
      refine shape_extPrimitive _ _ _ _ _ _ fun next exc => ?_
      exact shape_state _ _
    | select kind operand cases fallback =>
      simp only [fExec, fExecExt]
      split
      · trivial
      · exact shape_edge _ _ _
    | recvPeek message flag => exact shape_state _ _
    | recvWait duration timedOut resume =>
      simp only [fExec, fExecExt]
      split
      · exact shape_execWait _ _ _ _ _
      · trivial
    | recvWaitForever resume => exact shape_execWait _ _ _ _ _
    | landing kind writes =>
      simp only [fExec, fExecExt]
      repeat' split
      all_goals first
        | exact shape_state _ _
        | trivial
    | nifStart modOp funOp arityOp args writes boxed =>
      simp only [fExec, fExecExt]
      cases modRead : modOp.read s.frame.regs with
      | none => trivial
      | some modVal =>
        cases funRead : funOp.read s.frame.regs with
        | none => trivial
        | some funVal =>
          cases arityOp.read s.frame.regs with
          | none => trivial
          | some arityVal =>
            dsimp only
            split
            · split
              · cases target : nifTarget modVal funVal with
                | none => trivial
                | some pair =>
                  obtain ⟨m, f⟩ := pair
                  cases reads : args.mapM (FullSsa.Operand.read s.frame.regs) with
                  | none => trivial
                  | some values =>
                    have same : rowReturns runtime p s (.ext (.nifStart modOp funOp arityOp args writes boxed)) =
                        inTail .tail (applyReturns runtime nifExports (s.charge runtime 1).2 (.atom m) (.atom f)
                          values) := by
                      unfold nifTarget at target
                      split at target
                      · cases target
                        simp only [rowReturns, LiftSsaExt.nifReturns, inTail, applyReturns, modRead, funRead,
                          reads]
                      · cases target
                    rw [same]
                    exact shape_apply runtime nifExports nifFuns s (.atom m) (.atom f) values .tail
              · trivial
            · split
              · exact shape_state _ _
              · trivial

/-! ## The lifted step, row by row -/

theorem returnInput_eq (p : LiftSsaExt.Program) (s : State World) :
    p.returnInput s = { s with stack := clearHead p s.stack } := by
  rcases s with ⟨frame, stack, process⟩
  cases stack <;> rfl

/-- **A reference row of an extended program** hands the frame's outcome to the callers, dropping the
handler of the caller's call at a return. -/
theorem exec_reference {runtime : Runtime World} {p : LiftSsaExt.Program} {s : State World}
    {block : FullSsa.Block} (row : ∀ call target, block ≠ .ext (.caughtCall call target)) :
    LiftSsaExt.exec runtime p s (.reference block) =
      handOver p s.stack (fExec runtime p.tables s block) := by
  have shape := shape_exec runtime p s block row
  have plainRow : FullSsa.exec runtime p.tables s block = (fExec runtime p.tables s block).resume s.stack :=
    exec_eq _ _ _ _
  have keeps (none_ : rowReturns runtime p s block = false) :
      FullSsa.exec runtime p.tables s block = handOver p s.stack (fExec runtime p.tables s block) := by
    rw [none_] at shape
    rw [handOver_eq_resume shape, plainRow]
  cases block with
  | prim => exact keeps rfl
  | ext body =>
    cases body with
    | caughtCall call target => exact absurd rfl (row call target)
    | nifStart modOp funOp arityOp args writes boxed =>
      simp only [LiftSsaExt.exec]
      rw [plainRow]
      exact finishTailCall_resume shape
    | _ => exact keeps rfl
  | control term =>
    cases term
    case ret operand =>
      simp only [LiftSsaExt.exec]
      rw [execTerm_eq, returnInput_eq]
      simp only [fExec, fExecTerm]
      split <;> rfl
    case retMany operands =>
      simp only [LiftSsaExt.exec]
      rw [execTerm_eq, returnInput_eq]
      simp only [fExec, fExecTerm]
      split <;> rfl
    case callImport m f args mode =>
      cases mode with
      | tail =>
        simp only [LiftSsaExt.exec]
        rw [execTerm_eq]
        exact finishTailCall_resume shape
      | _ => exact keeps rfl
    case callApply m f args mode =>
      cases mode with
      | tail =>
        simp only [LiftSsaExt.exec]
        rw [execTerm_eq]
        exact finishTailCall_resume shape
      | _ => exact keeps rfl
    case callClosure fn args mode =>
      cases mode with
      | tail =>
        simp only [LiftSsaExt.exec]
        rw [execTerm_eq]
        exact finishTailCall_resume shape
      | _ => exact keeps rfl
    all_goals exact keeps rfl

theorem jump_forward {runtime : Runtime World} {s : State World} {target : Nat}
    (forward : ¬ target ≤ s.frame.point.pc) : jump runtime s target = .next [] (s.atPc target) :=
  if_neg forward

/-- A wait that neither faults nor expires continues at the next row. -/
theorem wait_point {runtime : Runtime World} {s t : State World} {value : FullVal} {trace : Trace}
    (valid : (timeoutValue runtime value).isNone = false)
    (run : waitTimeout runtime s s.advance.frame.point.pc value = .next trace t) :
    t.frame.point = s.advance.frame.point := by
  unfold waitTimeout at run
  split at run
  · rename_i none_
    rw [none_] at valid
    cases valid
  · split at run
    · cases run
      rfl
    · split at run
      · rw [jump_forward] at run
        · cases run
          rfl
        · exact Nat.not_succ_le_self _
      · cases run
        rfl
      · cases run

theorem execWait_eq_full {runtime : Runtime World} {p : LiftSsaExt.Program} {s : State World}
    {value : FullVal} {timedOut : Option Nat} {resume : FullSsa.Edge}
    (jumps : LiftVertical.resumeOf (p.fetch s.advance.frame.point) = some resume) :
    LiftSsaExt.execWait runtime p s value timedOut = FullSsa.execWait runtime s value timedOut resume := by
  unfold LiftSsaExt.execWait FullSsa.execWait
  cases run : waitTimeout runtime s s.advance.frame.point.pc value with
  | next trace next =>
    dsimp only
    cases valid : (timeoutValue runtime value).isNone with
    | true => rfl
    | false =>
      rw [show FullSsa.waitExpires runtime s value = LiftSsaExt.waitExpires runtime s value from rfl]
      cases LiftSsaExt.waitExpires runtime s value with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, if_false]
        rw [wait_point valid run]
        unfold LiftVertical.resumeOf at jumps
        split at jumps
        · rename_i fetched
          cases jumps
          simp only [fetched]
        · cases jumps
  | _ => rfl

theorem calm_lowerPrimitive (runtime : Runtime World) (p : LiftSsaExt.Program) (s : State World)
    (op : FullSsa.ExtPrim) (args : List FullSsa.Operand) (writes : List Nat) (failure : Option Nat) :
    rowReturns runtime p s (Opt.Extracted.CoreToFullSsa.lowerPrimitive op args writes failure) = false ∧
      ∀ call target, Opt.Extracted.CoreToFullSsa.lowerPrimitive op args writes failure ≠
        .ext (.caughtCall call target) := by
  unfold Opt.Extracted.CoreToFullSsa.lowerPrimitive
  split <;> exact ⟨rfl, fun _ _ same => by cases same⟩

theorem calm_lowerSelect (runtime : Runtime World) (p : LiftSsaExt.Program) (s : State World)
    (kind : FullSsa.SelectKind) (value : FullSsa.Operand) (cases_ : List (FullVal × FullSsa.Edge))
    (fallback : FullSsa.Edge) (pc : Nat) :
    rowReturns runtime p s (Opt.Extracted.CoreToFullSsa.lowerSelect kind value cases_ fallback pc) = false ∧
      ∀ call target, Opt.Extracted.CoreToFullSsa.lowerSelect kind value cases_ fallback pc ≠
        .ext (.caughtCall call target) := by
  unfold Opt.Extracted.CoreToFullSsa.lowerSelect
  repeat' split
  all_goals exact ⟨rfl, fun _ _ same => by cases same⟩

/-- **Every row but a protected call**: the lifted step hands over the outcome of the projected row. -/
theorem exec_rowOf {runtime : Runtime World} {p : LiftSsaExt.Program} {s : State World}
    {block : LiftSsaExt.Block} (runs : RowRuns block (p.fetch s.advance.frame.point))
    (row : ∀ call target, block ≠ .caughtCall call target) :
    ∃ returns,
      LiftSsaExt.exec runtime p s block = handOver p s.stack (fExec runtime p.tables s
        (LiftVertical.rowOf block s.frame.point.pc (p.fetch s.advance.frame.point))) ∧
      Shape s.advance.frame returns (fExec runtime p.tables s
        (LiftVertical.rowOf block s.frame.point.pc (p.fetch s.advance.frame.point))) := by
  have calm (full : FullSsa.Block) (quiet : rowReturns runtime p s full = false)
      (other : ∀ call target, full ≠ .ext (.caughtCall call target))
      (same : LiftSsaExt.exec runtime p s block = FullSsa.exec runtime p.tables s full) :
      ∃ returns, LiftSsaExt.exec runtime p s block = handOver p s.stack (fExec runtime p.tables s full) ∧
        Shape s.advance.frame returns (fExec runtime p.tables s full) := by
    have shape := shape_exec runtime p s full other
    rw [quiet] at shape
    exact ⟨false, by rw [handOver_eq_resume shape, same, exec_eq], shape⟩
  cases block with
  | reference full =>
    have other : ∀ call target, full ≠ .ext (.caughtCall call target) := by
      rintro call target rfl
      exact runs
    exact ⟨_, exec_reference other, shape_exec runtime p s full other⟩
  | primitive op args writes failure =>
    have rows := calm_lowerPrimitive runtime p s (Opt.Extracted.CoreToFullSsa.toExt op) args writes failure
    exact calm _ rows.1 rows.2 (LiftVertical.exec_lowerPrimitive runtime p p.tables s op args writes failure)
  | select kind operand cases_ fallback =>
    have rows := calm_lowerSelect runtime p s (Opt.Extracted.CoreToFullSsa.selectKind kind) operand cases_
      fallback s.frame.point.pc
    exact calm _ rows.1 rows.2 (LiftVertical.exec_lowerSelect runtime p p.tables s kind operand cases_ fallback)
  | landing kind writes => exact calm _ rfl (fun _ _ same => by cases same) rfl
  | caughtPrimitive op args writes handler =>
    rw [show LiftVertical.rowOf (.caughtPrimitive op args writes handler) s.frame.point.pc
        (p.fetch s.advance.frame.point) =
      .ext (.caughtPrimitive (Opt.Extracted.CoreToFullSsa.toExt op) args writes handler) from rfl]
    refine calm _ rfl (fun _ _ same => by cases same) ?_
    simp only [LiftSsaExt.exec, execPrimitive, FullSsa.exec, FullSsa.execExt, FullSsa.execExtPrimitive,
      LiftVertical.eval_toExt]
    rfl
  | caughtCall call target => exact absurd rfl (row call target)
  | recvPeek message flag => exact calm _ rfl (fun _ _ same => by cases same) rfl
  | recvWait duration timedOut =>
    obtain ⟨resume, jumps⟩ := runs
    have shown : LiftVertical.rowOf (.recvWait duration timedOut) s.frame.point.pc
        (p.fetch s.advance.frame.point) = .ext (.recvWait duration timedOut resume) := by
      simp only [LiftVertical.rowOf, LiftVertical.lowerBlock, LiftVertical.extRow, jumps, Option.getD_none]
    rw [shown]
    refine calm _ rfl (fun _ _ same => by cases same) ?_
    simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execExt]
    cases duration.read s.frame.regs with
    | none => rfl
    | some value => exact execWait_eq_full jumps
  | recvWaitForever =>
    obtain ⟨resume, jumps⟩ := runs
    have shown : LiftVertical.rowOf .recvWaitForever s.frame.point.pc
        (p.fetch s.advance.frame.point) = .ext (.recvWaitForever resume) := by
      simp only [LiftVertical.rowOf, LiftVertical.lowerBlock, LiftVertical.extRow, jumps, Option.getD_none]
    rw [shown]
    refine calm _ rfl (fun _ _ same => by cases same) ?_
    simp only [LiftSsaExt.exec, FullSsa.exec, FullSsa.execExt]
    exact execWait_eq_full jumps

/-- **A protected call** saves its caller with the handler in the lifted machine, and marked with the
exception edge in the reference machine. -/
theorem exec_caughtCall {runtime : Runtime World} {p : LiftSsaExt.Program} {s : State World}
    {call : FullSsa.Term} {target : FullSsa.ExceptionTarget} (protectable : call.protectable = true)
    (fetched : p.fetch s.frame.point = some (.caughtCall call target)) (plain : Plain s.stack) :
    FullSsa.exec runtime p.tables (projectState p s) (.ext (.caughtCall call target)) =
        mapStep (projectState p) (LiftSsaExt.exec runtime p s (.caughtCall call target)) ∧
      PlainResult (LiftSsaExt.exec runtime p s (.caughtCall call target)) := by
  simp only [FullSsa.exec, FullSsa.execExt, LiftSsaExt.exec, execCaughtCall, protectable, Bool.not_true,
    Bool.or_false]
  rw [show (projectState p s).frame = s.frame from rfl]
  split
  · exact ⟨rfl, trivial⟩
  · have shape := shape_term runtime p (installCallHandler s target) call
    rw [show ({ projectState p s with frame := { s.frame with handlers := [target.handler] }, stack := [] } :
      State World) = installCallHandler s target from rfl, execTerm_eq]
    rw [show (installCallHandler s target).stack = [] from rfl]
    generalize rowReturns runtime p (installCallHandler s target) (.control call) = returns at shape
    generalize fExecTerm runtime p.tables (installCallHandler s target) call = out at shape
    cases out with
    | next trace frame pushed process =>
      constructor
      · have marks : pushed.map (savedCaller p) = pushed.map (fun saved : Continuation =>
            { saved with frame := { saved.frame with handlers := [] }, callHandler := some target.handler }) :=
          List.map_congr_left fun c member =>
            savedCaller_of_call (point := s.frame.point) (by rw [(shape c member).1]; rfl)
              (by rw [(shape c member).1]; rfl) fetched
        simp only [FrameOut.resume, List.append_nil, FullSsa.finishCaughtCall, finishCaughtCall, mapStep,
          projectState, List.map_append, marks]
      · intro c member
        rcases List.mem_append.mp member with new | old
        · rw [List.append_nil] at new
          exact (shape c new).2
        · exact plain c old
    | blocked trace frame pushed process =>
      obtain rfl : pushed = [] := shape
      exact ⟨rfl, plain⟩
    | ret trace values process =>
      simp only [FrameOut.resume, pre_eq, returnInto]
      split <;> exact ⟨rfl, trivial⟩
    | raise trace exc process =>
      simp only [FrameOut.resume, pre_eq, unwindCallers]
      exact ⟨rfl, trivial⟩
    | final => exact ⟨rfl, trivial⟩
    | stuck => exact ⟨rfl, trivial⟩

/-- **The step of the projection commutes with `projectState`**, for an extended program whose rows run,
from a state whose saved callers carry no exception edge; and the lifted step keeps that. -/
theorem step_projectState (runtime : Runtime World) {tables : FullSsa.Program}
    {blocks : Nat → Array LiftSsaExt.Block} (runs : Runs (.extended tables blocks)) (s : State World)
    (plain : Plain s.stack) :
    FullSsa.step runtime (LiftVertical.project (.extended tables blocks))
        (projectState (.extended tables blocks) s) =
        mapStep (projectState (.extended tables blocks))
          (LiftSsaExt.step runtime (.extended tables blocks) s) ∧
      PlainResult (LiftSsaExt.step runtime (.extended tables blocks) s) := by
  generalize program : LiftSsaExt.Program.extended tables blocks = p at runs
  have tablesEq : p.tables = tables := by rw [← program]; rfl
  have fetchEq (point : Point) : p.fetch point = (blocks point.modAtom)[point.pc]? := by rw [← program]; rfl
  have atRow : ((LiftVertical.project p).blocks (projectState p s).currentModule)[
      (projectState p s).frame.point.pc]? = (p.fetch s.frame.point).map fun block =>
        LiftVertical.rowOf block s.frame.point.pc (p.fetch s.advance.frame.point) := by
    rw [fetchEq, fetchEq, ← program]
    exact Array.getElem?_mapIdx
  have execSame (row : FullSsa.Block) :
      FullSsa.exec runtime (LiftVertical.project p) (projectState p s) row =
        FullSsa.exec runtime p.tables (projectState p s) row := by
    have exports : (LiftVertical.project p).exports = p.tables.exports := by rw [← program]; rfl
    have funs : (LiftVertical.project p).funs = p.tables.funs := by rw [← program]; rfl
    cases row with
    | prim => rfl
    | control term => exact FullSsa.execTerm_congr runtime _ term exports funs
    | ext body => exact FullSsa.execExt_congr runtime _ body exports funs
  unfold FullSsa.step
  rw [atRow]
  cases fetched : p.fetch s.frame.point with
  | none =>
    have stuck : LiftSsaExt.step runtime p s = .stuck := by
      rw [fetchEq] at fetched
      rw [← program]
      simp only [LiftSsaExt.step, State.currentModule, fetched]
    rw [stuck]
    exact ⟨rfl, trivial⟩
  | some block =>
    rw [LiftSsaExt.step_of_fetch runtime p s fetched]
    simp only [Option.map_some]
    rw [execSame]
    have rowRuns : RowRuns block (p.fetch s.advance.frame.point) := runs _ _ _ fetched
    by_cases isCall : ∃ call target, block = .caughtCall call target
    · obtain ⟨call, target, rfl⟩ := isCall
      exact exec_caughtCall rowRuns fetched plain
    · have row : ∀ call target, block ≠ .caughtCall call target :=
        fun call target same => isCall ⟨call, target, same⟩
      obtain ⟨returns, lifted, shape⟩ := exec_rowOf (runtime := runtime) rowRuns row
      rw [lifted]
      refine ⟨?_, handOver_plain shape plain⟩
      rw [exec_eq]
      refine Eq.trans ?_ (handOver_project shape plain fun c frame =>
        savedCaller_of_row (point := s.frame.point) (by rw [frame]; rfl) fun call target same =>
          row call target (Option.some.inj (fetched.symm.trans same)))
      rcases s with ⟨frame, stack, process⟩
      exact congrArg (FrameOut.resume _) ((fExec_stack _ _ _ _ _ _).trans (fExec_stack _ _ _ _ _ _).symm)

/-! ## The hop -/

/-- **The projection of a linked program refines the lifted program resumably**, from every state whose
callers carry no exception edge. -/
theorem projectHop_extended (runtime : Runtime World) {tables : FullSsa.Program}
    {blocks : Nat → Array LiftSsaExt.Block} (runs : Runs (.extended tables blocks)) (start : State World)
    (plain : Plain start.stack) :
    Nonempty (ResumableHop (FullSsa.step runtime (LiftVertical.project (.extended tables blocks)))
      (LiftSsaExt.step runtime (.extended tables blocks))
      (projectState (.extended tables blocks) start) start) := by
  generalize program : LiftSsaExt.Program.extended tables blocks = p at runs
  have steps (s : State World) (plain : Plain s.stack) :
      FullSsa.step runtime (LiftVertical.project p) (projectState p s) =
          mapStep (projectState p) (LiftSsaExt.step runtime p s) ∧
        PlainResult (LiftSsaExt.step runtime p s) := by
    subst program
    exact step_projectState runtime runs s plain
  let sim : StutteringSimulation (FullSsa.step runtime (LiftVertical.project p)) (LiftSsaExt.step runtime p) := {
    related := fun t s => t = projectState p s ∧ Plain s.stack
    rank := fun _ _ => 0
    continuing := by
      rintro _ s ⟨rfl, plain⟩ output t' executed
      obtain ⟨same, kept⟩ := steps s plain
      rw [same] at executed
      cases lifted : LiftSsaExt.step runtime p s <;> rw [lifted] at executed kept <;>
        simp only [mapStep, reduceCtorEq, TracedStep.next.injEq] at executed
      obtain ⟨rfl, rfl⟩ := executed
      exact ⟨1, _, _, .cons lifted (.nil _), ⟨rfl, kept⟩, by rw [List.append_nil], fun zero => by omega⟩
    finished := by
      rintro _ s ⟨rfl, plain⟩ output final executed
      rw [(steps s plain).1] at executed
      cases lifted : LiftSsaExt.step runtime p s <;> rw [lifted] at executed <;>
        simp only [mapStep, reduceCtorEq, TracedStep.done.injEq] at executed
      obtain ⟨rfl, rfl⟩ := executed
      exact ⟨0, [], _, s, .nil s, lifted, rfl⟩
    suspended := by
      rintro _ s ⟨rfl, plain⟩ output t' executed
      obtain ⟨same, kept⟩ := steps s plain
      rw [same] at executed
      cases lifted : LiftSsaExt.step runtime p s <;> rw [lifted] at executed kept <;>
        simp only [mapStep, reduceCtorEq, TracedStep.blocked.injEq] at executed
      obtain ⟨rfl, rfl⟩ := executed
      exact ⟨0, [], _, s, _, .nil s, lifted, ⟨rfl, kept⟩, rfl⟩ }
  refine ⟨ResumableHop.ofStuttering sim ⟨rfl, plain⟩ ?_⟩
  rintro _ s ⟨rfl, plain⟩ stuck
  rw [(steps s plain).1] at stuck
  cases lifted : LiftSsaExt.step runtime p s <;> rw [lifted] at stuck <;>
    simp only [mapStep, reduceCtorEq] at stuck
  exact ⟨0, [], s, .nil s, lifted⟩

/-- **The full-form translation refines the linked lifted program resumably** from the entry of every
call, for any program both translations accept. -/
theorem projectHop {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable} {lifted : LiftSsaExt.Program}
    {input : FullSsa.Program} (runtime : Runtime World)
    (linked : LiftSsaExt.program core external funIndex = some lifted)
    (full : Opt.Extracted.CoreToFullSsa.programExt core external funIndex = some input)
    (point : Point) (process : Process World) (args : List FullVal) :
    Nonempty (ResumableHop (FullSsa.step runtime input) (LiftSsaExt.step runtime lifted)
      (State.initial point process args) (State.initial point process args)) := by
  rw [← LiftProjectExt.liftProject_ext linked full]
  cases lifted with
  | reference code => exact ⟨.refl _ _⟩
  | extended tables blocks =>
    exact projectHop_extended runtime (LiftProjectExt.runs_of_link linked full)
      (State.initial point process args) (fun c member => by cases member)

/-- `projectHop` preserving explicit `SyncStep` (`Wall 1 A2`, Lead Option 1). -/
theorem projectHopSync {core : BeamcCore.Opt.ssa.SsaProgram} {external : Exports}
    {funIndex : Option Opt.Extracted.CoreToFullSsa.FunIndexTable} {lifted : LiftSsaExt.Program}
    {input : FullSsa.Program} (runtime : Runtime World)
    {commutes : Nat → Nat → Nat → Prop}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (linked : LiftSsaExt.program core external funIndex = some lifted)
    (full : Opt.Extracted.CoreToFullSsa.programExt core external funIndex = some input)
    (point : Point) (process : Process World) (args : List FullVal) :
    Nonempty (BeamcProofs.Top.ResumableHopSync runtime commutes drainPrefix
      (FullSsa.step runtime input) (LiftSsaExt.step runtime lifted)
      (State.initial point process args) (State.initial point process args)) := by
  rw [← LiftProjectExt.liftProject_ext linked full]
  cases lifted with
  | reference code => exact ⟨.refl runtime commutes drainPrefix _ _⟩
  | extended tables blocks =>
    let p := LiftSsaExt.Program.extended tables blocks
    have runs : Runs p := LiftProjectExt.runs_of_link linked full
    have steps (s : State World) (plain : Plain s.stack) :
        FullSsa.step runtime (LiftVertical.project p) (projectState p s) =
            mapStep (projectState p) (LiftSsaExt.step runtime p s) ∧
          PlainResult (LiftSsaExt.step runtime p s) :=
      step_projectState runtime runs s plain
    let sim : StutteringSimulation (FullSsa.step runtime (LiftVertical.project p))
        (LiftSsaExt.step runtime p) := {
      related := fun t s => t = projectState p s ∧ Plain s.stack
      rank := fun _ _ => 0
      continuing := by
        rintro _ s ⟨rfl, plain⟩ output t' executed
        obtain ⟨same, kept⟩ := steps s plain
        rw [same] at executed
        cases lifted : LiftSsaExt.step runtime p s <;> rw [lifted] at executed kept <;>
          simp only [mapStep, reduceCtorEq, TracedStep.next.injEq] at executed
        obtain ⟨rfl, rfl⟩ := executed
        exact ⟨1, _, _, .cons lifted (.nil _), ⟨rfl, kept⟩, by rw [List.append_nil], fun zero => by omega⟩
      finished := by
        rintro _ s ⟨rfl, plain⟩ output final executed
        rw [(steps s plain).1] at executed
        cases lifted : LiftSsaExt.step runtime p s <;> rw [lifted] at executed <;>
          simp only [mapStep, reduceCtorEq, TracedStep.done.injEq] at executed
        obtain ⟨rfl, rfl⟩ := executed
        exact ⟨0, [], _, s, .nil s, lifted, rfl⟩
      suspended := by
        rintro _ s ⟨rfl, plain⟩ output t' executed
        obtain ⟨same, kept⟩ := steps s plain
        rw [same] at executed
        cases lifted : LiftSsaExt.step runtime p s <;> rw [lifted] at executed kept <;>
          simp only [mapStep, reduceCtorEq, TracedStep.blocked.injEq] at executed
        obtain ⟨rfl, rfl⟩ := executed
        exact ⟨0, [], _, s, _, .nil s, lifted, ⟨rfl, kept⟩, rfl⟩ }
    refine ⟨{
      hop := ResumableHop.ofStuttering sim ⟨rfl, fun c m => by cases m⟩ (by
        rintro _ s ⟨rfl, plain⟩ stuck
        rw [(steps s plain).1] at stuck
        cases lifted : LiftSsaExt.step runtime p s <;> rw [lifted] at stuck <;>
          simp only [mapStep, reduceCtorEq] at stuck
        exact ⟨0, [], s, .nil s, lifted⟩)
      sync := {
        pid_eq := by rintro _ s ⟨rfl, -⟩; rfl
        world_eq := by rintro _ s ⟨rfl, -⟩; rfl
        drain := by
          rintro _ s pending w' ⟨rfl, plain⟩ _
          exact ⟨rfl, plain⟩ } }⟩

end BeamcProofs.Sim.BeamToSsa.LiftProjectStep
