import BeamcProofs.Spec.FullSsaSpec

/-!
# One step of a frame, apart from its callers

`FullSsa.step` reads the saved callers of a state in exactly three ways: a call pushes the
stepping frame, a return writes into the first caller, and an exception that leaves the frame
unwinds through the callers. `frameStep` computes what one step does to the active frame and the
process alone (`FrameOut`); `FrameOut.resume` hands that outcome to any stack of callers. The
equation `step_eq_resume` says that every step of every full-form program is this composition, so
a simulation of one function can be stated on frames (`frameStep` of both sides) and composed
over a call stack, whatever the callers are.

The definitions mirror the specification row by row (`execPrim`, `execTerm`, `execExt`) and
differ only where the specification touches the stack.
-/

namespace BeamcProofs.Spec.FullSsa.Frame

open FullMachine

variable {World : Type}

/-- What one step does to the active frame and the process. -/
inductive FrameOut (World : Type) where
  /-- The step continues in `frame`, after saving `pushed` (outermost last) above the callers. -/
  | next (trace : Trace) (frame : Frame) (pushed : List Continuation) (process : Process World)
  /-- As `next`, but the process waits. -/
  | blocked (trace : Trace) (frame : Frame) (pushed : List Continuation) (process : Process World)
  /-- The frame returns `values` to its caller. -/
  | ret (trace : Trace) (values : List FullVal) (process : Process World)
  /-- An exception leaves the frame (no handler of the frame is left). -/
  | raise (trace : Trace) (exc : Exception) (process : Process World)
  /-- The process ends whatever the callers are. -/
  | final (trace : Trace) (final : Final)
  | stuck

namespace FrameOut

def prepend (initial : Trace) : FrameOut World → FrameOut World
  | .next tr frame pushed process => .next (initial ++ tr) frame pushed process
  | .blocked tr frame pushed process => .blocked (initial ++ tr) frame pushed process
  | .ret tr values process => .ret (initial ++ tr) values process
  | .raise tr exc process => .raise (initial ++ tr) exc process
  | .final tr fin => .final (initial ++ tr) fin
  | .stuck => .stuck

/-- A continuing outcome built from a state of the frame. -/
def ofState (trace : Trace) (s : State World) : FrameOut World :=
  .next trace s.frame [] s.process

end FrameOut

/-- Prepend a trace; the empty trace is literally nothing, so `pre [] x` reduces to `x`. -/
def pre {α : Type} (tr : Trace) (x : TracedStep α) : TracedStep α :=
  match tr with
  | [] => x
  | _ :: _ => x.prepend tr

theorem tprepend_nil {α : Type} (x : TracedStep α) : x.prepend [] = x := by
  cases x <;> rfl

theorem tprepend_prepend {α : Type} (x : TracedStep α) (a b : Trace) :
    (x.prepend a).prepend b = x.prepend (b ++ a) := by
  cases x <;> simp [TracedStep.prepend, List.append_assoc]

theorem pre_eq {α : Type} (tr : Trace) (x : TracedStep α) : pre tr x = x.prepend tr := by
  cases tr
  · exact (tprepend_nil x).symm
  · rfl

/-- Split the first `match` or `if` of the goal, and reduce the same one on the other side. -/
local macro "fsplit" : tactic => `(tactic| (split <;> try simp only [*]))

/-- An exception leaving a frame without handlers: the unwinding through the callers. -/
def unwindCallers (process : Process World) (exc : Exception) :
    List Continuation → TracedStep (State World)
  | [] => .done [.evExit exc] (.exited exc)
  | caller :: rest =>
    match caller.callHandler with
    | some handler =>
      let point : Point := { caller.frame.point with pc := handler.target }
      let landed : Frame := { caller.frame with point, caught := some (handler, exc) }
      .next [] ⟨landed, rest, process⟩
    | none => unwind process exc caller.frame rest

/-- A return into the callers. -/
def returnInto (process : Process World) (values : List FullVal) :
    List Continuation → TracedStep (State World)
  | [] =>
    match values with
    | [value] => .done [.evReturn value] (.returned value)
    | _ => .stuck
  | caller :: stack =>
    match caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values with
    | some regs => .next [] ⟨{ caller.frame with regs }, stack, process⟩
    | none => .stuck

namespace FrameOut

/-- Hand an outcome of the active frame to the callers `stack`. -/
def resume (stack : List Continuation) : FrameOut World → TracedStep (State World)
  | .next tr frame pushed process => .next tr ⟨frame, pushed ++ stack, process⟩
  | .blocked tr frame pushed process => .blocked tr ⟨frame, pushed ++ stack, process⟩
  | .ret tr values process => pre tr (returnInto process values stack)
  | .raise tr exc process => pre tr (unwindCallers process exc stack)
  | .final tr fin => .done tr fin
  | .stuck => .stuck

theorem resume_prepend (stack : List Continuation) (initial : Trace) (out : FrameOut World) :
    (out.prepend initial).resume stack = (out.resume stack).prepend initial := by
  cases out <;> first | rfl | simp only [prepend, resume, pre_eq, tprepend_prepend]

theorem resume_ofState (trace : Trace) (s : State World) :
    (ofState trace s).resume s.stack = .next trace s := by
  cases s
  rfl

end FrameOut

/-! ## The frame-local steps -/

/-- The state a frame step reads: the frame and process, no callers. -/
abbrev bare (frame : Frame) (process : Process World) : State World := ⟨frame, [], process⟩

/-- `unwind` from the active frame. -/
def unwindFrame (process : Process World) (exc : Exception) (frame : Frame) : FrameOut World :=
  match frame.handlers with
  | handler :: handlers =>
    .next [] { frame with point := { frame.point with pc := handler.target }, handlers,
                          caught := some (handler, exc) } [] process
  | [] => .raise [] exc process

theorem unwind_eq (process : Process World) (exc : Exception) (frame : Frame)
    (stack : List Continuation) :
    unwind process exc frame stack = (unwindFrame process exc frame).resume stack := by
  rcases frame with ⟨point, regs, handlers, caught⟩
  rw [unwind.eq_def]
  cases handlers with
  | cons handler handlers => rfl
  | nil =>
    cases stack with
    | nil => rfl
    | cons caller rest =>
      simp only [unwindFrame, FrameOut.resume, unwindCallers, TracedStep.prepend, List.nil_append]
      cases caller.callHandler with
      | some handler => rfl
      | none => cases unwind process exc caller.frame rest <;> rfl

theorem raise_eq (s : State World) (exc : Exception) :
    s.raise exc = (unwindFrame s.process exc s.frame).resume s.stack :=
  unwind_eq _ _ _ _

def fJump (runtime : Runtime World) (s : State World) (target : Nat) : FrameOut World :=
  if target ≤ s.frame.point.pc then
    let (tr, next) := s.charge runtime 1
    .ofState tr (next.atPc target)
  else .ofState [] (s.atPc target)

theorem jump_eq (runtime : Runtime World) (s : State World) (target : Nat) :
    jump runtime s target = (fJump runtime s target).resume s.stack := by
  unfold jump fJump
  fsplit <;> rfl

def fReturnValues (s : State World) (values : List FullVal) : FrameOut World :=
  .ret [] values s.process

theorem returnValues_eq (s : State World) (values : List FullVal) :
    returnValues s values = (fReturnValues s values).resume s.stack := by
  cases s with
  | mk frame stack process => cases stack <;> rfl

def fEnterCall (s : State World) (point : Point) (args : List FullVal) (mode : CallMode) :
    FrameOut World :=
  let pushed := match mode with
    | .tail => []
    | .keep dst => [⟨s.advance.frame, dst, none, none⟩]
    | .keepMany dsts => [⟨s.advance.frame, 0, some dsts, none⟩]
  .next [] ⟨point, fun reg => args[reg]?, [], none⟩ pushed s.process

theorem enterCall_eq (s : State World) (point : Point) (args : List FullVal) (mode : CallMode) :
    enterCall s point args mode = (fEnterCall s point args mode).resume s.stack := by
  cases mode <;> rfl

def fCallLocal (runtime : Runtime World) (s : State World) (pc : Nat)
    (args : List FullVal) (mode : CallMode) : FrameOut World :=
  let (tr, next) := s.charge runtime 1
  (fEnterCall next ⟨next.currentModule, pc⟩ args mode).prepend tr

theorem charge_stack (runtime : Runtime World) (s : State World) (cost : Nat) :
    (s.charge runtime cost).2.stack = s.stack := rfl

theorem callLocal_eq (runtime : Runtime World) (s : State World) (pc : Nat)
    (args : List FullVal) (mode : CallMode) :
    callLocal runtime s pc args mode = (fCallLocal runtime s pc args mode).resume s.stack := by
  unfold callLocal fCallLocal
  rw [FrameOut.resume_prepend, ← charge_stack runtime s 1, ← enterCall_eq]

def fReturnCall (s : State World) (mode : CallMode) (val : FullVal) : FrameOut World :=
  match mode with
  | .tail => fReturnValues s [val]
  | .keep dst => .ofState [] (s.advance.withRegs (s.frame.regs.write dst val))
  | .keepMany [dst] => .ofState [] (s.advance.withRegs (s.frame.regs.write dst val))
  | .keepMany _ => .stuck

theorem returnCall_eq (s : State World) (mode : CallMode) (val : FullVal) :
    returnCall s mode val = (fReturnCall s mode val).resume s.stack := by
  cases mode with
  | tail => exact returnValues_eq s [val]
  | keep => rfl
  | keepMany dsts => rcases dsts with _ | ⟨d, _ | ⟨d2, rest⟩⟩ <;> rfl

def fInvokeResolved (runtime : Runtime World) (exports : Exports) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) : FrameOut World :=
  match exports modAtom funAtom args.length with
  | .function pc => fEnterCall s ⟨modAtom, pc⟩ args mode
  | .builtin =>
    let (outcome, process, trace) := runtime.callBif s.process s.currentModule modAtom funAtom args
    let next := { s with process }
    FrameOut.prepend trace <| match outcome with
    | .returned val => fReturnCall next mode val
    | .raised exc => unwindFrame next.process exc next.frame
  | .undefined => unwindFrame s.process ⟨.error, .atom atomUndef, .nil⟩ s.frame

theorem invokeResolved_eq (runtime : Runtime World) (exports : Exports) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    invokeResolved runtime exports s modAtom funAtom args mode =
      (fInvokeResolved runtime exports s modAtom funAtom args mode).resume s.stack := by
  unfold invokeResolved fInvokeResolved
  cases exports modAtom funAtom args.length with
  | function pc => exact enterCall_eq _ _ _ _
  | builtin =>
    rcases runtime.callBif s.process s.currentModule modAtom funAtom args with
      ⟨outcome, process, trace⟩
    dsimp only
    rw [FrameOut.resume_prepend]
    congr 1
    cases outcome with
    | returned val => exact returnCall_eq _ _ _
    | raised exc => exact raise_eq _ _
  | undefined => exact raise_eq _ _

def fEnterLocalFun (runtime : Runtime World) (funs : FunEntries) (s : State World) (funVal : FullVal)
    (modAtom index arity : Nat) (captures args : List FullVal) (mode : CallMode) : FrameOut World :=
  if args.length ≠ arity then
    unwindFrame s.process
      ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, args.foldr FullVal.cons .nil]], .nil⟩ s.frame
  else match funs modAtom index with
    | some entry =>
      if entry.signature = ⟨arity, captures.length⟩ then
        fEnterCall s ⟨modAtom, entry.pc⟩ (args ++ captures) mode
      else unwindFrame s.process (unresolvedLocalExc runtime funVal modAtom args captures) s.frame
    | none => unwindFrame s.process (unresolvedLocalExc runtime funVal modAtom args captures) s.frame

theorem enterLocalFun_eq (runtime : Runtime World) (funs : FunEntries) (s : State World) (funVal : FullVal)
    (modAtom index arity : Nat) (captures args : List FullVal) (mode : CallMode) :
    enterLocalFun runtime funs s funVal modAtom index arity captures args mode =
      (fEnterLocalFun runtime funs s funVal modAtom index arity captures args mode).resume s.stack := by
  unfold enterLocalFun fEnterLocalFun
  split
  · exact raise_eq _ _
  · cases funs modAtom index with
    | none => exact raise_eq _ _
    | some entry =>
      dsimp only
      split
      · exact enterCall_eq _ _ _ _
      · exact raise_eq _ _

def fInvokeExport (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    FrameOut World :=
  if runtime.isApply modAtom funAtom args.length then
    match unwrapApply runtime modAtom funAtom args with
    | .call m f xs evs cost =>
      let (tr, next) := s.charge runtime cost
      FrameOut.prepend tr <| FrameOut.prepend evs <| fInvokeResolved runtime exports next m f xs mode
    | .localFun funVal m index arity captures xs evs cost =>
      let (tr, next) := s.charge runtime cost
      FrameOut.prepend tr <| FrameOut.prepend evs <|
        fEnterLocalFun runtime funs next funVal m index arity captures xs mode
    | .raise exc evs cost =>
      let (tr, next) := s.charge runtime cost
      FrameOut.prepend tr <| FrameOut.prepend evs <| unwindFrame next.process exc next.frame
  else fInvokeResolved runtime exports s modAtom funAtom args mode

theorem fInvokeExport_of_not_apply (runtime : Runtime World) (exports : Exports)
    (funs : FunEntries) (s : State World) {modAtom funAtom : Nat} {args : List FullVal}
    (mode : CallMode) (h : runtime.isApply modAtom funAtom args.length = false) :
    fInvokeExport runtime exports funs s modAtom funAtom args mode =
      fInvokeResolved runtime exports s modAtom funAtom args mode := by
  simp only [fInvokeExport, h, Bool.false_eq_true, ↓reduceIte]

theorem invokeExport_eq (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    invokeExport runtime exports funs s modAtom funAtom args mode =
      (fInvokeExport runtime exports funs s modAtom funAtom args mode).resume s.stack := by
  unfold invokeExport fInvokeExport
  split
  · cases unwrapApply runtime modAtom funAtom args with
    | call m f xs evs cost =>
      dsimp only
      rw [FrameOut.resume_prepend, FrameOut.resume_prepend, ← charge_stack runtime s cost,
        ← invokeResolved_eq]
    | localFun funVal m index arity captures xs evs cost =>
      dsimp only
      rw [FrameOut.resume_prepend, FrameOut.resume_prepend, ← charge_stack runtime s cost,
        ← enterLocalFun_eq]
    | raise exc evs cost =>
      dsimp only
      rw [FrameOut.resume_prepend, FrameOut.resume_prepend, ← charge_stack runtime s cost,
        ← raise_eq]
  · exact invokeResolved_eq _ _ _ _ _ _ _

def fCallExt (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) : FrameOut World :=
  let (tr, next) := s.charge runtime 1
  (fInvokeExport runtime exports funs next modAtom funAtom args mode).prepend tr

theorem callExt_eq (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    callExt runtime exports funs s modAtom funAtom args mode =
      (fCallExt runtime exports funs s modAtom funAtom args mode).resume s.stack := by
  unfold callExt fCallExt
  rw [FrameOut.resume_prepend, ← charge_stack runtime s 1, ← invokeExport_eq]

def fApply (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (modVal funVal : FullVal) (args : List FullVal) (mode : CallMode) : FrameOut World :=
  let (tr, next) := s.charge runtime 1
  FrameOut.prepend tr <| match modVal, funVal with
  | .atom modAtom, .atom funAtom =>
    (fInvokeExport runtime exports funs next modAtom funAtom args mode).prepend [.evApply modAtom funAtom args]
  | _, _ => unwindFrame next.process badarg next.frame

theorem apply_eq (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (modVal funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    apply runtime exports funs s modVal funVal args mode =
      (fApply runtime exports funs s modVal funVal args mode).resume s.stack := by
  unfold apply fApply
  rw [FrameOut.resume_prepend]
  rcases h : s.charge runtime 1 with ⟨tr, next⟩
  have hs : next.stack = s.stack := by rw [← charge_stack runtime s 1, h]
  dsimp only
  congr 1
  rw [← hs]
  clear hs h
  fsplit
  · rw [FrameOut.resume_prepend, ← invokeExport_eq]
  · exact raise_eq _ _

def fCallFun (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (funVal : FullVal) (args : List FullVal) (mode : CallMode) : FrameOut World :=
  let (tr, next) := s.charge runtime 1
  FrameOut.prepend tr <| match funVal with
  | .fn target captures =>
    let argList := args.foldr FullVal.cons .nil
    let badArity := unwindFrame next.process
      ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, argList]], .nil⟩ next.frame
    FrameOut.prepend [.evFunCall target args] <| match target with
    | .local modAtom index arity =>
      if args.length ≠ arity then badArity
      else match funs modAtom index with
        | some entry =>
          if entry.signature = ⟨arity, captures.length⟩ then
            fEnterCall next ⟨modAtom, entry.pc⟩ (args ++ captures) mode
          else unwindFrame next.process
            (unresolvedLocalExc runtime funVal modAtom args captures) next.frame
        | none => unwindFrame next.process
            (unresolvedLocalExc runtime funVal modAtom args captures) next.frame
    | .exported modAtom funAtom arity =>
      if args.length = arity then fInvokeExport runtime exports funs next modAtom funAtom args mode
      else badArity
    | .legacy _ => unwindFrame next.process (legacyFunExc funVal) next.frame
  | _ => unwindFrame next.process ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩ next.frame

theorem callFun_eq (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    callFun runtime exports funs s funVal args mode =
      (fCallFun runtime exports funs s funVal args mode).resume s.stack := by
  unfold callFun fCallFun
  rw [FrameOut.resume_prepend]
  rcases h : s.charge runtime 1 with ⟨tr, next⟩
  have hs : next.stack = s.stack := by rw [← charge_stack runtime s 1, h]
  dsimp only
  congr 1
  rw [← hs]
  clear hs h
  fsplit
  · rw [FrameOut.resume_prepend]
    congr 1
    fsplit
    · fsplit
      · exact raise_eq _ _
      · fsplit
        · fsplit
          · exact enterCall_eq _ _ _ _
          · exact raise_eq _ _
        · exact raise_eq _ _
    · fsplit
      · exact invokeExport_eq _ _ _ _ _ _ _ _
      · exact raise_eq _ _
    · exact raise_eq _ _
  · exact raise_eq _ _

def fWaitTimeout (runtime : Runtime World) (s : State World) (resume : Nat) (timeout : FullVal) :
    FrameOut World :=
  match timeoutValue runtime timeout with
  | none => unwindFrame s.process ⟨.error, .tuple [.atom runtime.timeoutValueAtom, timeout], .nil⟩ s.frame
  | some duration =>
    if s.process.mailbox.peek.isSome then fJump runtime s resume
    else if duration = some 0 then
      .ofState [] { s.advance with process := { s.process with mailbox := s.process.mailbox.reset } }
    else
      let (outcome, world) := runtime.wait s.process.world s.process.pid duration
      let next := { s with process := { s.process with world } }
      match outcome with
      | .arrived messages =>
        let mailbox := messages.foldl (fun mb (priority, msg) => mb.enqueue priority msg)
          s.process.mailbox
        let next := { next with process := { next.process with mailbox } }
        (fJump runtime next resume).prepend [.evYield]
      | .timedOut =>
        if duration.isSome then
          .ofState [.evYield] { next.advance with process := { next.process with
            mailbox := next.process.mailbox.reset } }
        else .blocked [.evYield] next.frame [] next.process
      | .blocked => .blocked [.evYield] next.frame [] next.process

theorem waitTimeout_eq (runtime : Runtime World) (s : State World) (resume : Nat)
    (timeout : FullVal) :
    waitTimeout runtime s resume timeout = (fWaitTimeout runtime s resume timeout).resume s.stack := by
  unfold waitTimeout fWaitTimeout
  repeat' fsplit
  all_goals first
    | rfl
    | exact raise_eq _ _
    | exact jump_eq _ _ _
    | (rw [FrameOut.resume_prepend]; congr 1; exact jump_eq _ _ _)
    | (dsimp only; rw [FrameOut.resume_prepend]; congr 1; exact jump_eq _ _ _)

/-! ## Rows -/

def fExecPrim (runtime : Runtime World) (s : State World) (block : PrimBlock) : FrameOut World :=
  match block.args.mapM (Operand.read s.frame.regs) with
  | none => .stuck
  | some args =>
    match block.op.eval runtime s.currentModule s.process args with
    | .malformed => .stuck
    | .values defs process tr =>
      let next := { s with process }
      match bindResults next.frame.regs block.replacements defs with
      | some params => .ofState tr (next.advance.withRegs params)
      | none => .stuck
    | .failed exception process tr =>
      let next := { s with process }
      let transition := match block.failBlock with
        | some target => fJump runtime next target
        | none => unwindFrame next.process exception next.frame
      transition.prepend tr

theorem execPrim_eq (runtime : Runtime World) (s : State World) (block : PrimBlock) :
    execPrim runtime s block = (fExecPrim runtime s block).resume s.stack := by
  unfold execPrim fExecPrim
  fsplit
  · rfl
  · fsplit
    · rfl
    · fsplit <;> rfl
    · rw [FrameOut.resume_prepend]
      congr 1
      fsplit
      · exact jump_eq _ _ _
      · exact raise_eq _ _

def fExecEdge (runtime : Runtime World) (s : State World) (edge : Edge) : FrameOut World :=
  match edge.arguments.mapM (fun (dst, operand) =>
      (operand.read s.frame.regs).map (dst, ·)) with
  | none => .stuck
  | some args =>
    let regs := args.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs
    fJump runtime (s.withRegs regs) edge.target

theorem execEdge_eq (runtime : Runtime World) (s : State World) (edge : Edge) :
    execEdge runtime s edge = (fExecEdge runtime s edge).resume s.stack := by
  unfold execEdge fExecEdge
  fsplit
  · rfl
  · exact jump_eq _ _ _

def fPushHandler (s : State World) (slot target : Nat) (kind : HandlerKind) : FrameOut World :=
  .ofState [] { s.advance with frame :=
    { s.advance.frame with handlers := ⟨slot, target, kind⟩ :: s.frame.handlers } }

def fPopHandler (s : State World) (slot : Nat) (kind : HandlerKind) : FrameOut World :=
  match s.frame.handlers with
  | handler :: rest =>
    if handler.slot == slot && handler.kind == kind then
      .ofState [] { s.advance with frame := { s.advance.frame with handlers := rest } }
    else .stuck
  | [] => .stuck

theorem popHandler_eq (s : State World) (slot : Nat) (kind : HandlerKind) :
    popHandler s slot kind = (fPopHandler s slot kind).resume s.stack := by
  unfold popHandler fPopHandler
  fsplit
  · fsplit <;> rfl
  · rfl

def fTryCase (s : State World) (slot : Nat) : FrameOut World :=
  match s.frame.caught with
  | some (handler, exc) =>
    if handler.slot == slot && handler.kind == .tryHandler then
      let regs := ((s.frame.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1
        exc.reason).write 2 (.rawStacktrace exc.cls exc.stacktrace)
      .ofState [] { s.advance with frame := { s.advance.frame with regs, caught := none } }
    else .stuck
  | none => .stuck

theorem tryCase_eq (s : State World) (slot : Nat) :
    tryCase s slot = (fTryCase s slot).resume s.stack := by
  unfold tryCase fTryCase
  fsplit
  · fsplit <;> rfl
  · rfl

def fCatchEnd (runtime : Runtime World) (s : State World) (slot : Nat) : FrameOut World :=
  match s.frame.caught with
  | some (handler, exc) =>
    if handler.slot == slot && handler.kind == .catchHandler then
      let value := match exc.cls with
        | .throw => exc.reason
        | .exit => .tuple [.atom runtime.exceptionExitAtom, exc.reason]
        | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, exc.stacktrace]]
      let regs := s.frame.regs.write 0 value
      .ofState [] { s.advance with frame := { s.advance.frame with regs, caught := none } }
    else .stuck
  | none => fPopHandler s slot .catchHandler

theorem catchEnd_eq (runtime : Runtime World) (s : State World) (slot : Nat) :
    catchEnd runtime s slot = (fCatchEnd runtime s slot).resume s.stack := by
  unfold catchEnd fCatchEnd
  fsplit
  · fsplit <;> rfl
  · exact popHandler_eq _ _ _

def fExecTerm (runtime : Runtime World) (p : Program) (s : State World) :
    Term → FrameOut World
  | .branch target => fJump runtime s target
  | .condBr condition yes no =>
    match condition.read s.frame.regs with
    | some (.bool value) => fExecEdge runtime s (if value then yes else no)
    | _ => .stuck
  | .installHandler slot target kind => fPushHandler s slot target kind
  | .removeTry slot => fPopHandler s slot .tryHandler
  | .landingPad slot => fTryCase s slot
  | .raiseTryClause operand =>
    match operand.read s.frame.regs with
    | some value => unwindFrame s.process ⟨.error, .tuple [.atom runtime.tryClauseAtom, value], .nil⟩ s.frame
    | none => .stuck
  | .finishCatch slot => fCatchEnd runtime s slot
  | .throwException cls reason stacktrace =>
    match reason.read s.frame.regs, stacktrace.read s.frame.regs with
    | some reason, some stacktrace => unwindFrame s.process ⟨cls, reason, stacktrace⟩ s.frame
    | _, _ => .stuck
  | .callDirect target args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values => fCallLocal runtime s target values mode
    | none => .stuck
  | .reenterLocal target args =>
    match args.mapM (Operand.read s.frame.regs) with
    | none => .stuck
    | some values =>
      let (trace, next) := s.charge runtime 1
      let frame : Frame := ⟨⟨s.currentModule, target⟩, fun slot => values[slot]?, [], none⟩
      .ofState trace { next with frame }
  | .callWorker target params args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values =>
      if CallRep.acceptsAll params values then fCallLocal runtime s target values mode else .stuck
    | none => .stuck
  | .callImport modAtom funAtom args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values => fCallExt runtime p.exports p.funs s modAtom funAtom values mode
    | none => .stuck
  | .callClosure funOperand args mode =>
    match funOperand.read s.frame.regs, args.mapM (Operand.read s.frame.regs) with
    | some funVal, some values => fCallFun runtime p.exports p.funs s funVal values mode
    | _, _ => .stuck
  | .callApply modOperand funOperand args mode =>
    match modOperand.read s.frame.regs, funOperand.read s.frame.regs,
          args.mapM (Operand.read s.frame.regs) with
    | some modVal, some funVal, some values => fApply runtime p.exports p.funs s modVal funVal values mode
    | _, _, _ => .stuck
  | .recvWait resume timeout =>
    match timeout.read s.frame.regs with
    | some val => fWaitTimeout runtime s resume val
    | none => .stuck
  | .recvWaitForever resume => fWaitTimeout runtime s resume (.atom runtime.infinityAtom)
  | .checkReductions cost =>
    let (tr, next) := s.charge runtime cost
    .ofState tr next.advance
  | .ret operand =>
    match operand.read s.frame.regs with
    | some val => fReturnValues s [val]
    | none => .stuck
  | .retMany operands =>
    match operands.mapM (Operand.read s.frame.regs) with
    | some values => fReturnValues s values
    | none => .stuck

theorem execTerm_eq (runtime : Runtime World) (p : Program) (s : State World) (term : Term) :
    execTerm runtime p s term = (fExecTerm runtime p s term).resume s.stack := by
  cases term <;> simp only [execTerm, fExecTerm, tryCaseEnd]
  case branch => exact jump_eq _ _ _
  case condBr => fsplit <;> first | rfl | exact execEdge_eq _ _ _
  case installHandler => rfl
  case removeTry => exact popHandler_eq _ _ _
  case landingPad => exact tryCase_eq _ _
  case raiseTryClause => fsplit <;> first | rfl | exact raise_eq _ _
  case finishCatch => exact catchEnd_eq _ _ _
  case throwException => fsplit <;> first | rfl | exact raise_eq _ _
  case callDirect => fsplit <;> first | rfl | exact callLocal_eq _ _ _ _ _
  case reenterLocal => fsplit <;> rfl
  case callWorker => fsplit <;> first | rfl | (split <;> first | rfl | exact callLocal_eq _ _ _ _ _)
  case callImport => fsplit <;> first | rfl | exact callExt_eq _ _ _ _ _ _ _ _
  case callClosure => fsplit <;> first | rfl | exact callFun_eq _ _ _ _ _ _ _
  case callApply => fsplit <;> first | rfl | exact apply_eq _ _ _ _ _ _ _ _
  case recvWait => fsplit <;> first | rfl | exact waitTimeout_eq _ _ _ _
  case recvWaitForever => exact waitTimeout_eq _ _ _ _
  case checkReductions => rfl
  case ret => fsplit <;> first | rfl | exact returnValues_eq _ _
  case retMany => fsplit <;> first | rfl | exact returnValues_eq _ _

def fExecExtPrimitive (runtime : Runtime World) (s : State World)
    (op : ExtPrim) (args : List Operand) (writes : List Nat)
    (fail : State World → Exception → FrameOut World) : FrameOut World :=
  match args.mapM (Operand.read s.frame.regs) with
  | none => .stuck
  | some values =>
    match op.eval runtime s.currentModule s.process values with
    | .malformed => .stuck
    | .values defs process events =>
      match bindResults s.frame.regs writes defs with
      | none => .stuck
      | some regs => .ofState events { s.advance.withRegs regs with process }
    | .failed exception process events => (fail { s with process } exception).prepend events

theorem execExtPrimitive_eq (runtime : Runtime World) (s : State World)
    (op : ExtPrim) (args : List Operand) (writes : List Nat)
    (fail : State World → Exception → TracedStep (State World))
    (fFail : State World → Exception → FrameOut World)
    (failEq : ∀ exc process, fail { s with process } exc =
      (fFail { s with process } exc).resume s.stack) :
    execExtPrimitive runtime s op args writes fail =
      (fExecExtPrimitive runtime s op args writes fFail).resume s.stack := by
  unfold execExtPrimitive fExecExtPrimitive
  fsplit
  · rfl
  · fsplit
    · rfl
    · fsplit <;> rfl
    · first | rfl | exact rfl | simp only [FrameOut.resume_prepend, failEq]

def fExceptionEdge (s : State World) (target : Nat) (handler : Handler) (exc : Exception) :
    FrameOut World :=
  let next := s.atPc target
  .ofState [] { next with frame := { next.frame with caught := some (handler, exc) } }

/-- The outcome of a protected call: the inner call ran with no callers. -/
def fFinishCaughtCall (handler : Handler) (inner : FrameOut World) : FrameOut World :=
  match inner.resume [] with
  | .next events next =>
    let frame : Frame := { next.frame with handlers := [] }
    let mark (saved : Continuation) : Continuation :=
      { saved with frame := { saved.frame with handlers := [] }, callHandler := some handler }
    .next events frame (next.stack.map mark) next.process
  | .done events value => .final events value
  | .blocked events suspended => .blocked events suspended.frame suspended.stack suspended.process
  | .stuck => .stuck

theorem finishCaughtCall_eq (s : State World) (handler : Handler) (inner : FrameOut World) :
    finishCaughtCall s handler (inner.resume []) =
      (fFinishCaughtCall handler inner).resume s.stack := by
  unfold fFinishCaughtCall
  cases inner.resume [] <;> rfl

theorem fJump_pushed {runtime : Runtime World} {s : State World} {target : Nat}
    {trace : Trace} {frame : Frame} {pushed : List Continuation} {process : Process World}
    (h : fJump runtime s target = .next trace frame pushed process) : pushed = [] := by
  unfold fJump FrameOut.ofState at h
  split at h <;> cases h <;> rfl

theorem prepend_next {i : Trace} {x : FrameOut World} {t : Trace} {f : Frame}
    {p : List Continuation} {q : Process World} (h : x.prepend i = .next t f p q) :
    ∃ t', x = .next t' f p q := by
  cases x <;> cases h <;> exact ⟨_, rfl⟩

theorem prepend_raise {i : Trace} {x : FrameOut World} {t : Trace} {e : Exception}
    {q : Process World} (h : x.prepend i = .raise t e q) : ∃ t', x = .raise t' e q := by
  cases x <;> cases h <;> exact ⟨_, rfl⟩

theorem prepend_ret {i : Trace} {x : FrameOut World} {t : Trace} {v : List FullVal}
    {q : Process World} (h : x.prepend i = .ret t v q) : ∃ t', x = .ret t' v q := by
  cases x <;> cases h <;> exact ⟨_, rfl⟩

theorem fJump_raise {runtime : Runtime World} {s : State World} {target : Nat}
    {trace : Trace} {exc : Exception} {process : Process World}
    (h : fJump runtime s target = .raise trace exc process) : False := by
  unfold fJump FrameOut.ofState at h
  split at h <;> cases h

theorem fJump_ret {runtime : Runtime World} {s : State World} {target : Nat}
    {trace : Trace} {values : List FullVal} {process : Process World}
    (h : fJump runtime s target = .ret trace values process) : False := by
  unfold fJump FrameOut.ofState at h
  split at h <;> cases h

theorem fWaitTimeout_pushed {runtime : Runtime World} {s : State World} {resume : Nat}
    {timeout : FullVal} {trace : Trace} {frame : Frame} {pushed : List Continuation}
    {process : Process World}
    (h : fWaitTimeout runtime s resume timeout = .next trace frame pushed process) : pushed = [] := by
  unfold fWaitTimeout at h
  split at h
  · unfold unwindFrame at h
    split at h <;> cases h
    rfl
  · split at h
    · exact fJump_pushed h
    · split at h
      · cases h; rfl
      · split at h
        split at h
        · obtain ⟨_, hx⟩ := prepend_next h
          exact fJump_pushed hx
        · split at h
          · cases h; rfl
          · cases h
        · cases h

/-- A wait that raises has a malformed timeout. -/
theorem fWaitTimeout_raise {runtime : Runtime World} {s : State World} {resume : Nat}
    {timeout : FullVal} {trace : Trace} {exc : Exception} {process : Process World}
    (h : fWaitTimeout runtime s resume timeout = .raise trace exc process) :
    timeoutValue runtime timeout = none := by
  unfold fWaitTimeout at h
  split at h
  · assumption
  · exfalso
    split at h
    · exact fJump_raise h
    · split at h
      · cases h
      · split at h
        split at h
        · obtain ⟨_, hx⟩ := prepend_raise h
          exact fJump_raise hx
        · split at h
          · cases h
          · cases h
        · cases h

/-- A wait never returns from the frame. -/
theorem fWaitTimeout_ret {runtime : Runtime World} {s : State World} {resume : Nat}
    {timeout : FullVal} {trace : Trace} {values : List FullVal} {process : Process World}
    (h : fWaitTimeout runtime s resume timeout = .ret trace values process) : False := by
  unfold fWaitTimeout at h
  split at h
  · unfold unwindFrame at h
    split at h <;> cases h
  · split at h
    · exact fJump_ret h
    · split at h
      · cases h
      · split at h
        split at h
        · obtain ⟨_, hx⟩ := prepend_ret h
          exact fJump_ret hx
        · split at h
          · cases h
          · cases h
        · cases h

def fExecWait (runtime : Runtime World) (s : State World)
    (value : FullVal) (timedOut : Option Nat) (resume : Edge) : FrameOut World :=
  match fWaitTimeout runtime s s.advance.frame.point.pc value with
  | .next trace frame _ process =>
    let next : State World := ⟨frame, [], process⟩
    if (timeoutValue runtime value).isNone then .ofState trace next
    else if waitExpires runtime s value then
      .ofState trace (next.atPc (timedOut.getD next.frame.point.pc))
    else (fExecEdge runtime next resume).prepend trace
  | other => other

theorem fExecEdge_frame (runtime : Runtime World) (frame : Frame) (process : Process World)
    (stack : List Continuation) (edge : Edge) :
    fExecEdge runtime ⟨frame, stack, process⟩ edge = fExecEdge runtime ⟨frame, [], process⟩ edge := by
  unfold fExecEdge fJump
  rfl

theorem execWait_eq (runtime : Runtime World) (s : State World)
    (value : FullVal) (timedOut : Option Nat) (resume : Edge) :
    execWait runtime s value timedOut resume =
      (fExecWait runtime s value timedOut resume).resume s.stack := by
  unfold execWait fExecWait
  rw [waitTimeout_eq]
  cases hw : fWaitTimeout runtime s s.advance.frame.point.pc value with
  | next trace frame pushed process =>
    obtain rfl := fWaitTimeout_pushed hw
    rw [show (FrameOut.next trace frame [] process : FrameOut World).resume s.stack =
      .next trace ⟨frame, s.stack, process⟩ from rfl]
    dsimp only
    fsplit
    · rfl
    · fsplit
      · rfl
      · rw [FrameOut.resume_prepend, execEdge_eq, fExecEdge_frame]
  | ret tr values process => exact (fWaitTimeout_ret hw).elim
  | raise tr exc process =>
    have hn := fWaitTimeout_raise hw
    dsimp only
    generalize (FrameOut.raise tr exc process : FrameOut World).resume s.stack = v
    cases v <;> simp [hn]
  | _ => rfl

def fExecExt (runtime : Runtime World) (p : Program) (s : State World) : ExtBlock → FrameOut World
  | .primitive op args writes failure =>
    fExecExtPrimitive runtime s op args writes fun next exc =>
      match failure with
      | some target => fJump runtime next target
      | none => unwindFrame next.process exc next.frame
  | .caughtPrimitive op args writes handler =>
    fExecExtPrimitive runtime s op args writes fun next exc =>
      fExceptionEdge next handler.pc handler.handler exc
  | .caughtCall call handler =>
    if !s.frame.handlers.isEmpty || !call.protectable then .stuck else
      fFinishCaughtCall handler.handler (fExecTerm runtime p
        { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call)
  | .select kind operand cases fallback =>
    match operand.read s.frame.regs with
    | none => .stuck
    | some value => fExecEdge runtime s (selectDestination kind value cases fallback)
  | .recvPeek message flag =>
    let peeked := s.process.mailbox.peek
    let regs : RegFile := fun slot =>
      if message = slot then peeked.map (·.value) else s.frame.regs slot
    .ofState [] { s.advance.withRegs (regs.write flag (.bool peeked.isSome)) with
      process := { s.process with mailbox := { s.process.mailbox with peeked } } }
  | .recvWait duration timedOut resume =>
    match duration.read s.frame.regs with
    | some value => fExecWait runtime s value (some timedOut) resume
    | none => .stuck
  | .recvWaitForever resume => fExecWait runtime s (.atom runtime.infinityAtom) none resume
  | .nifStart modOp funOp arityOp args writes boxed =>
    match modOp.read s.frame.regs, funOp.read s.frame.regs, arityOp.read s.frame.regs with
    | some modVal, some funVal, some arityVal =>
      if nifLoadedAt runtime s.process.world modVal funVal arityVal then
        if s.frame.handlers.isEmpty then
          match nifTarget modVal funVal, args.mapM (Operand.read s.frame.regs) with
          | some (modAtom, funAtom), some values =>
            fApply runtime nifExports nifFuns s (.atom modAtom) (.atom funAtom) values .tail
          | _, _ => .stuck
        else .stuck
      else
        match bindResults s.frame.regs writes (writes.map fun _ => nifFalse boxed) with
        | some regs => .ofState [] (s.advance.withRegs regs)
        | none => .stuck
    | _, _, _ => .stuck
  | .landing kind writes =>
    match s.frame.caught with
    | some (handler, exc) =>
      if handler.kind = kind then
        match bindResults s.frame.regs writes (landingValues runtime kind exc) with
        | some regs => .ofState [] { s.advance with frame := { s.advance.frame with regs, caught := none } }
        | none => .stuck
      else .stuck
    | none => .stuck

theorem execExt_eq (runtime : Runtime World) (p : Program) (s : State World) (block : ExtBlock) :
    execExt runtime p s block = (fExecExt runtime p s block).resume s.stack := by
  cases block <;> simp only [execExt, fExecExt]
  case primitive =>
    apply execExtPrimitive_eq
    intro exc process
    fsplit
    · exact jump_eq _ _ _
    · exact raise_eq _ _
  case caughtPrimitive =>
    apply execExtPrimitive_eq
    intro exc process
    rfl
  case caughtCall call handler =>
    fsplit
    · rfl
    · rw [execTerm_eq]
      exact finishCaughtCall_eq _ _ _
  case select => fsplit <;> first | rfl | exact execEdge_eq _ _ _
  case recvPeek => rfl
  case recvWait => fsplit <;> first | rfl | exact execWait_eq _ _ _ _ _
  case recvWaitForever => exact execWait_eq _ _ _ _ _
  case nifStart =>
    unfold execNifStart nifCall
    repeat' (first | rfl | exact apply_eq _ _ _ _ _ _ _ _ | fsplit)
  case landing =>
    fsplit
    · fsplit
      · fsplit <;> rfl
      · rfl
    · rfl

def fExec (runtime : Runtime World) (p : Program) (s : State World) : Block → FrameOut World
  | .prim block => fExecPrim runtime s block
  | .control term => fExecTerm runtime p s term
  | .ext block => fExecExt runtime p s block

/-- **What one step does to the active frame.** It reads the frame and the process only: the
callers enter through `FrameOut.resume` (`step_eq_resume`). -/
def frameStep (runtime : Runtime World) (p : Program) (frame : Frame) (process : Process World) :
    FrameOut World :=
  match (p.blocks frame.point.modAtom)[frame.point.pc]? with
  | none => .stuck
  | some block => fExec runtime p (bare frame process) block

theorem exec_eq (runtime : Runtime World) (p : Program) (s : State World) (block : Block) :
    exec runtime p s block = (fExec runtime p s block).resume s.stack := by
  cases block with
  | prim b => exact execPrim_eq _ _ _
  | control t => exact execTerm_eq _ _ _ _
  | ext b => exact execExt_eq _ _ _ _

/-- The frame outcome does not read the callers. -/
theorem fExec_stack (runtime : Runtime World) (p : Program) (frame : Frame)
    (stack : List Continuation) (process : Process World) (block : Block) :
    fExec runtime p ⟨frame, stack, process⟩ block = fExec runtime p (bare frame process) block := by
  cases block <;> rfl

/-- **Every step is a frame step handed to the callers.** -/
theorem step_eq_resume (runtime : Runtime World) (p : Program) (s : State World) :
    step runtime p s = (frameStep runtime p s.frame s.process).resume s.stack := by
  unfold step frameStep
  cases s with
  | mk frame stack process =>
    simp only [State.currentModule]
    fsplit
    · rfl
    · rw [exec_eq, fExec_stack]

end BeamcProofs.Spec.FullSsa.Frame
