import BeamcProofs.Spec.FullPrim

namespace BeamcProofs.Spec.FullMachine

/-- Program points are local to a module. Call frames retain the defining module
when a callee returns or an exception unwinds to a caller. -/
structure Point where
  modAtom : Nat
  pc : Nat
  deriving Repr, DecidableEq, Inhabited

abbrev RegFile := Nat → Option FullVal

def RegFile.write (regs : RegFile) (slot : Nat) (value : FullVal) : RegFile :=
  fun queried => if slot = queried then some value else regs queried

def RegFile.writeMany (regs : RegFile) : List Nat → List FullVal → Option RegFile
  | [], [] => some regs
  | d :: ds, v :: vs => (regs.write d v).writeMany ds vs
  | _, _ => none

inductive HandlerKind where
  | tryHandler
  | catchHandler
  deriving Repr, DecidableEq

structure Handler where
  slot : Nat
  target : Nat
  kind : HandlerKind
  deriving Repr

structure Frame where
  point : Point
  regs : RegFile
  handlers : List Handler := []
  caught : Option (Handler × Exception) := none

structure Continuation where
  frame : Frame
  dst : Nat
  workerDsts : Option (List Nat) := none

structure State (World : Type) where
  frame : Frame
  stack : List Continuation
  process : Process World

def State.currentModule (s : State World) : Nat := s.frame.point.modAtom

def State.atPc (s : State World) (pc : Nat) : State World :=
  { s with frame := { s.frame with point := { s.frame.point with pc } } }

def State.advance (s : State World) : State World := s.atPc (s.frame.point.pc + 1)

def State.withRegs (s : State World) (regs : RegFile) : State World :=
  { s with frame := { s.frame with regs } }

def State.initial (point : Point) (process : Process World) (args : List FullVal := []) :
    State World :=
  ⟨⟨point, fun n => args[n]?, [], none⟩, [], process⟩

def State.charge (s : State World) (runtime : Runtime World) (cost : Nat) :
    Trace × State World :=
  let (tr, reds) := Spec.charge runtime.sliceReds s.process.reds cost
  (tr, { s with process := { s.process with reds } })

def jump (runtime : Runtime World) (s : State World) (target : Nat) :
    TracedStep (State World) :=
  if target ≤ s.frame.point.pc then
    let (tr, next) := s.charge runtime 1
    .next tr (next.atPc target)
  else .next [] (s.atPc target)

def badarg : Exception := ⟨.error, .atom atomBadarg, .nil⟩

def unwind (process : Process World) (exc : Exception) :
    Frame → List Continuation → TracedStep (State World)
  | frame, stack =>
    match frame.handlers with
    | handler :: handlers =>
      .next [] ⟨
        { frame with point := { frame.point with pc := handler.target }, handlers,
                     caught := some (handler, exc) },
        stack, process⟩
    | [] =>
      match stack with
      | [] => .done [.evExit exc] (.exited exc)
      | caller :: rest => unwind process exc caller.frame rest
termination_by _ stack => stack.length

def State.raise (s : State World) (exc : Exception) : TracedStep (State World) :=
  unwind s.process exc s.frame s.stack

def pushHandler (s : State World) (slot target : Nat) (kind : HandlerKind) :
    TracedStep (State World) :=
  .next [] { s.advance with frame :=
    { s.advance.frame with handlers := ⟨slot, target, kind⟩ :: s.frame.handlers } }

private def popHandler (s : State World) (slot : Nat) (kind : HandlerKind) :
    TracedStep (State World) :=
  match s.frame.handlers with
  | handler :: rest =>
    if handler.slot == slot && handler.kind == kind then
      .next [] { s.advance with frame := { s.advance.frame with handlers := rest } }
    else .stuck
  | [] => .stuck

def tryEnd (s : State World) (slot : Nat) : TracedStep (State World) :=
  popHandler s slot .tryHandler

private theorem popHandler_next (s : State World) (slot : Nat) (kind : HandlerKind)
    (takes : popHandler s slot kind = .next trace after) :
    after.frame.point = s.advance.frame.point ∧ after.frame.regs = s.frame.regs := by
  unfold popHandler at takes
  split at takes
  · split at takes
    · obtain ⟨_, rfl⟩ := TracedStep.next_deterministic rfl takes
      exact ⟨rfl, rfl⟩
    · cases takes
  · cases takes

theorem tryEnd_next (s : State World) (slot : Nat)
    (takes : tryEnd s slot = .next trace after) :
    after.frame.point = s.advance.frame.point ∧ after.frame.regs = s.frame.regs :=
  popHandler_next s slot .tryHandler takes

def tryCase (s : State World) (slot : Nat) : TracedStep (State World) :=
  match s.frame.caught with
  | some (handler, exc) =>
    if handler.slot == slot && handler.kind == .tryHandler then
      let regs := ((s.frame.regs.write 0 (.atom (Beam.classAtom exc.cls))).write 1
        exc.reason).write 2 (.rawStacktrace exc.cls exc.stacktrace)
      .next [] { s.advance with frame := { s.advance.frame with regs, caught := none } }
    else .stuck
  | none => .stuck

def catchEnd (runtime : Runtime World) (s : State World) (slot : Nat) :
    TracedStep (State World) :=
  match s.frame.caught with
  | some (handler, exc) =>
    if handler.slot == slot && handler.kind == .catchHandler then
      let value := match exc.cls with
        | .throw => exc.reason
        | .exit => .tuple [.atom runtime.exceptionExitAtom, exc.reason]
        | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, exc.stacktrace]]
      let regs := s.frame.regs.write 0 value
      .next [] { s.advance with frame := { s.advance.frame with regs, caught := none } }
    else .stuck
  | none => popHandler s slot .catchHandler

theorem catchEnd_uncaught_next (runtime : Runtime World) (s : State World) (slot : Nat)
    (uncaught : s.frame.caught = none) (takes : catchEnd runtime s slot = .next trace after) :
    after.frame.point = s.advance.frame.point ∧ after.frame.regs = s.frame.regs :=
  popHandler_next s slot .catchHandler (by simpa only [catchEnd, uncaught] using takes)

def tryCaseEnd (runtime : Runtime World) (s : State World) (value : FullVal) :
    TracedStep (State World) :=
  s.raise ⟨.error, .tuple [.atom runtime.tryClauseAtom, value], .nil⟩

def returnValues (s : State World) (values : List FullVal) : TracedStep (State World) :=
  match s.stack with
  | [] =>
    match values with
    | [value] => .done [.evReturn value] (.returned value)
    | _ => .stuck
  | caller :: stack =>
    match caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) values with
    | some regs => .next [] ⟨{ caller.frame with regs }, stack, s.process⟩
    | none => .stuck

def returnValue (s : State World) (val : FullVal) : TracedStep (State World) :=
  returnValues s [val]

/-- An import or dynamic MFA can resolve to an internal function, a BIF or an
undefined function. The closed-world export table and BIF registry supply it. -/
inductive Export where
  | function (pc : Nat)
  | builtin
  | undefined
  deriving Repr

abbrev Exports := Nat → Nat → Nat → Export

/-- A function's address is private to the running program. Only its
signature and module-local identity are shared across compilation stages. -/
structure LocalFunEntry where
  pc : Nat
  signature : FunSignature
  deriving Repr

abbrev FunEntries := Nat → Nat → Option LocalFunEntry

def funSignatures (entries : FunEntries) : FunSignatures :=
  fun modAtom index => (entries modAtom index).map LocalFunEntry.signature

inductive CallMode where
  | keep (dst : Nat)
  | keepMany (dsts : List Nat)
  | tail
  deriving Repr

def enterCall (s : State World) (point : Point) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  let stack := match mode with
    | .tail => s.stack
    | .keep dst => ⟨s.advance.frame, dst, none⟩ :: s.stack
    | .keepMany dsts => ⟨s.advance.frame, 0, some dsts⟩ :: s.stack
  .next [] ⟨⟨point, fun reg => args[reg]?, [], none⟩, stack, s.process⟩

/-- A direct local call uses a code entry even if the function has no export. -/
def callLocal (runtime : Runtime World) (s : State World) (pc : Nat)
    (args : List FullVal) (mode : CallMode) : TracedStep (State World) :=
  let (tr, next) := s.charge runtime 1
  (enterCall next ⟨next.currentModule, pc⟩ args mode).prepend tr

private def returnCall (s : State World) (mode : CallMode) (val : FullVal) :
    TracedStep (State World) :=
  match mode with
  | .tail => returnValue s val
  | .keep dst => .next [] (s.advance.withRegs (s.frame.regs.write dst val))
  | .keepMany [dst] => .next [] (s.advance.withRegs (s.frame.regs.write dst val))
  | .keepMany _ => .stuck

def invokeExport (runtime : Runtime World) (exports : Exports) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  match exports modAtom funAtom args.length with
  | .function pc => enterCall s ⟨modAtom, pc⟩ args mode
  | .builtin =>
    let (outcome, process, ev) := runtime.callBif s.process s.currentModule modAtom funAtom args
    let next := { s with process }
    TracedStep.prepend [ev] <| match outcome with
    | .returned val => returnCall next mode val
    | .raised exc => next.raise exc
  | .undefined => s.raise ⟨.error, .atom atomUndef, .nil⟩

def callExt (runtime : Runtime World) (exports : Exports) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  let (tr, next) := s.charge runtime 1
  (invokeExport runtime exports next modAtom funAtom args mode).prepend tr

def apply (runtime : Runtime World) (exports : Exports) (s : State World)
    (modVal funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  let (tr, next) := s.charge runtime 1
  TracedStep.prepend tr <| match modVal, funVal with
  | .atom modAtom, .atom funAtom =>
    (invokeExport runtime exports next modAtom funAtom args mode).prepend [.evApply modAtom funAtom args]
  | _, _ => next.raise badarg

def callFun (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  let (tr, next) := s.charge runtime 1
  TracedStep.prepend tr <| match funVal with
  | .fn target captures =>
    let argList := args.foldr FullVal.cons .nil
    let badArity := next.raise ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, argList]], .nil⟩
    TracedStep.prepend [.evFunCall target args] <| match target with
    | .local modAtom index arity =>
      if args.length ≠ arity then badArity
      else match funs modAtom index with
        | some entry =>
          if entry.signature = ⟨arity, captures.length⟩ then
            enterCall next ⟨modAtom, entry.pc⟩ (args ++ captures) mode
          else .stuck
        | none => .stuck
    | .exported modAtom funAtom arity =>
      if args.length = arity then invokeExport runtime exports next modAtom funAtom args mode
      else badArity
    | .legacy _ => .stuck
  | _ => next.raise ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩

def timeoutValue (runtime : Runtime World) : FullVal → Option (Option Nat)
  | .atom a => if a = runtime.infinityAtom then some none else none
  | .int t => if 0 ≤ t ∧ t ≤ 0xFFFF_FFFF then some (some t.toNat) else none
  | _ => none

def waitTimeout (runtime : Runtime World) (s : State World) (resume : Nat) (timeout : FullVal) :
    TracedStep (State World) :=
  match timeoutValue runtime timeout with
  | none => s.raise ⟨.error, .tuple [.atom runtime.timeoutValueAtom, timeout], .nil⟩
  | some duration =>
    if s.process.mailbox.peek.isSome then jump runtime s resume
    else if duration = some 0 then
      .next [] { s.advance with process := { s.process with mailbox := s.process.mailbox.reset } }
    else
      let (outcome, world) := runtime.wait s.process.world s.process.pid duration
      let next := { s with process := { s.process with world } }
      match outcome with
      | .arrived messages =>
        let mailbox := messages.foldl (fun mb (priority, msg) => mb.enqueue priority msg)
          s.process.mailbox
        let next := { next with process := { next.process with mailbox } }
        (jump runtime next resume).prepend [.evYield]
      | .timedOut =>
        if duration.isSome then
          .next [.evYield] { next.advance with process := { next.process with
            mailbox := next.process.mailbox.reset } }
        else .stuck
      | .blocked => .blocked [.evYield] next

theorem enterCall_currentModule (s : State World) (point : Point) (args : List FullVal)
    (mode : CallMode) {tr : Trace} {next : State World}
    (h : enterCall s point args mode = .next tr next) :
    next.currentModule = point.modAtom := by
  cases mode <;> simp [enterCall] at h <;> obtain ⟨_, rfl⟩ := h <;> rfl

theorem returnValue_currentModule (s : State World) (val : FullVal) (caller : Continuation)
    (rest : List Continuation) (h : s.stack = caller :: rest)
    {tr : Trace} {next : State World} (hr : returnValue s val = .next tr next) :
    next.currentModule = caller.frame.point.modAtom := by
  simp only [returnValue, returnValues, h] at hr
  split at hr
  · obtain ⟨_, rfl⟩ := TracedStep.next_deterministic rfl hr
    rfl
  · cases hr

protected theorem catchEnd_uncaught_heap_eq (runtime : Runtime World) (s : State World) (slot : Nat)
    (uncaught : s.frame.caught = none) {tr : Trace} {next : State World}
    (takes : catchEnd runtime s slot = .next tr next) :
    next.process.heap = s.process.heap := by
  simp only [catchEnd, uncaught, popHandler] at takes
  cases hh : s.frame.handlers with
  | nil => simp [hh] at takes
  | cons hd tl =>
    simp only [hh] at takes
    split at takes
    · cases takes; rfl
    · cases takes

protected theorem tryEnd_heap_eq (s : State World) (slot : Nat) {tr : Trace} {next : State World}
    (takes : tryEnd s slot = .next tr next) :
    next.process.heap = s.process.heap := by
  simp only [tryEnd, popHandler] at takes
  cases hh : s.frame.handlers with
  | nil => simp [hh] at takes
  | cons hd tl =>
    simp only [hh] at takes
    split at takes
    · cases takes; rfl
    · cases takes

protected theorem invokeExport_builtin_cases (runtime : Runtime World) (exports : Exports)
    (s : State World) (m n : Nat) (args : List FullVal) (mode : CallMode)
    (hbi : exports m n args.length = .builtin) {tr : Trace} {s' : State World}
    (h : invokeExport runtime exports s m n args mode = .next tr s') :
    let next := { s with process := (runtime.callBif s.process s.currentModule m n args).2.1 }
    (∃ val,
      (mode = .tail ∧ ∃ tr1, returnValue next val = .next tr1 s') ∨
      (∃ dst, mode = .keep dst ∧ s' = next.advance.withRegs (next.frame.regs.write dst val)) ∨
      (∃ dst, mode = .keepMany [dst] ∧ s' = next.advance.withRegs (next.frame.regs.write dst val))) ∨
    (∃ exc tr1, next.raise exc = .next tr1 s') := by
  unfold invokeExport at h
  rw [hbi] at h
  dsimp only at h
  match hres : runtime.callBif s.process s.currentModule m n args with
  | (outcome, proc', ev) =>
    rw [hres] at h
    dsimp only at h
    cases outcome with
    | returned val =>
      dsimp only [returnCall] at h
      cases mode with
      | tail =>
        cases hrv : returnValue { s with process := proc' } val with
        | next tr1 s1 =>
          rw [hrv] at h; cases h
          exact Or.inl ⟨val, Or.inl ⟨rfl, tr1, by simpa [hres] using hrv⟩⟩
        | done _ _ => rw [hrv] at h; cases h
        | blocked _ _ => rw [hrv] at h; cases h
        | stuck => rw [hrv] at h; cases h
      | keep dst =>
        cases h
        exact Or.inl ⟨val, Or.inr (Or.inl ⟨dst, rfl, rfl⟩)⟩
      | keepMany dsts =>
        cases dsts with
        | nil => cases h
        | cons dst rest =>
          cases rest with
          | nil =>
            cases h
            exact Or.inl ⟨val, Or.inr (Or.inr ⟨dst, rfl, rfl⟩)⟩
          | cons _ _ => cases h
    | raised exc =>
      cases hrz : State.raise { s with process := proc' } exc with
      | next tr1 s1 =>
        simp only [hrz, TracedStep.prepend, TracedStep.next.injEq] at h
        cases h.2
        exact Or.inr ⟨exc, tr1, by simpa [hres] using hrz⟩
      | done _ _ => simp [hrz, TracedStep.prepend] at h
      | blocked _ _ => simp [hrz, TracedStep.prepend] at h
      | stuck => simp [hrz, TracedStep.prepend] at h

end BeamcProofs.Spec.FullMachine
