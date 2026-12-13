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
  /-- The exception edge of the protected call this continuation waits for. -/
  callHandler : Option Handler := none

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
      | caller :: rest =>
        match caller.callHandler with
        | some handler =>
          let point : Point := { caller.frame.point with pc := handler.target }
          let landed : Frame := { caller.frame with point, caught := some (handler, exc) }
          .next [] ⟨landed, rest, process⟩
        | none => unwind process exc caller.frame rest
termination_by _ stack => stack.length

def State.raise (s : State World) (exc : Exception) : TracedStep (State World) :=
  unwind s.process exc s.frame s.stack

def pushHandler (s : State World) (slot target : Nat) (kind : HandlerKind) :
    TracedStep (State World) :=
  .next [] { s.advance with frame :=
    { s.advance.frame with handlers := ⟨slot, target, kind⟩ :: s.frame.handlers } }

def popHandler (s : State World) (slot : Nat) (kind : HandlerKind) :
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

/-- The caller registers a returning call writes. -/
def CallMode.writes : CallMode → List Nat
  | .keep dst => [dst]
  | .keepMany dsts => dsts
  | .tail => []

def enterCall (s : State World) (point : Point) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  let stack := match mode with
    | .tail => s.stack
    | .keep dst => ⟨s.advance.frame, dst, none, none⟩ :: s.stack
    | .keepMany dsts => ⟨s.advance.frame, 0, some dsts, none⟩ :: s.stack
  .next [] ⟨⟨point, fun reg => args[reg]?, [], none⟩, stack, s.process⟩

/-- A direct local call uses a code entry even if the function has no export. -/
def callLocal (runtime : Runtime World) (s : State World) (pc : Nat)
    (args : List FullVal) (mode : CallMode) : TracedStep (State World) :=
  let (tr, next) := s.charge runtime 1
  (enterCall next ⟨next.currentModule, pc⟩ args mode).prepend tr

def returnCall (s : State World) (mode : CallMode) (val : FullVal) :
    TracedStep (State World) :=
  match mode with
  | .tail => returnValue s val
  | .keep dst => .next [] (s.advance.withRegs (s.frame.regs.write dst val))
  | .keepMany [dst] => .next [] (s.advance.withRegs (s.frame.regs.write dst val))
  | .keepMany _ => .stuck

/-- A synchronous return to a kept caller continues on the next row of the same frame. -/
theorem returnCall_next (s : State World) (mode : CallMode) (val : FullVal) {trace : Trace}
    {t : State World} (run : returnCall s mode val = .next trace t) :
    mode = .tail ∨ (t.frame.point = s.advance.frame.point ∧ t.stack = s.stack ∧
      t.frame.handlers = s.frame.handlers ∧
      (∀ slot ∉ mode.writes, t.frame.regs slot = s.frame.regs slot) ∧
      ∀ slot ∈ mode.writes, ∃ value, t.frame.regs slot = some value) := by
  have written (dst : Nat) :
      (∀ slot ∉ [dst], (s.advance.withRegs (s.frame.regs.write dst val)).frame.regs slot = s.frame.regs slot) ∧
        ∀ slot ∈ [dst], ∃ value, (s.advance.withRegs (s.frame.regs.write dst val)).frame.regs slot = some value := by
    refine ⟨fun slot outside => ?_, fun slot inside => ?_⟩
    · simp only [List.mem_singleton] at outside
      simp [State.withRegs, State.advance, State.atPc, RegFile.write, Ne.symm outside]
    · simp only [List.mem_singleton] at inside
      subst inside
      exact ⟨val, by simp [State.withRegs, State.advance, State.atPc, RegFile.write]⟩
  cases mode with
  | tail => exact .inl rfl
  | keep dst =>
    simp only [returnCall, TracedStep.next.injEq] at run
    obtain ⟨-, rfl⟩ := run
    exact .inr ⟨rfl, rfl, rfl, written dst⟩
  | keepMany dsts =>
    rcases dsts with _ | ⟨dst, _ | ⟨other, rest⟩⟩
    · simp [returnCall] at run
    · simp only [returnCall, TracedStep.next.injEq] at run
      obtain ⟨-, rfl⟩ := run
      exact .inr ⟨rfl, rfl, rfl, written dst⟩
    · simp [returnCall] at run

def invokeExport (runtime : Runtime World) (exports : Exports) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  match exports modAtom funAtom args.length with
  | .function pc => enterCall s ⟨modAtom, pc⟩ args mode
  | .builtin =>
    let (outcome, process, trace) := runtime.callBif s.process s.currentModule modAtom funAtom args
    let next := { s with process }
    TracedStep.prepend trace <| match outcome with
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

/-- The export table of a call that reaches a loaded NIF: every key is a builtin, so the call
is the `invokeBif` request `M:F(Args)` (`TCB-ORACLE`, R-RT-NIF). -/
def nifExports : Exports := fun _ _ _ => .builtin

/-- **A `-nifs` stub whose NIF is loaded** (`nif_start` of `M:F/A`): OTP's loader replaces the
function's code by the NIF, so entering it runs `M:F(Args)` on the stub's arguments and returns
to the stub's caller. It is the `apply` of `M:F` that reaches a builtin, in tail position: one
reduction, `evApply`, then the `invokeBif` request and its `evBif` (beamc's stub tail-calls
`beamrt_apply_mfa`, which runs a loaded NIF first). -/
def nifCall (runtime : Runtime World) (s : State World) (modAtom funAtom : Nat)
    (args : List FullVal) : TracedStep (State World) :=
  apply runtime nifExports s (.atom modAtom) (.atom funAtom) args .tail

/-- The `M:F` a `nif_start` query names, when both are atoms. -/
def nifTarget : FullVal → FullVal → Option (Nat × Nat)
  | .atom modAtom, .atom funAtom => some (modAtom, funAtom)
  | _, _ => none

/-- The `nif_start` query on values (`prim.rs:1607 nif_loaded`): atoms `M`, `F` and an arity in
`0..=255`, else not loaded. -/
def nifLoadedAt (runtime : Runtime World) (world : World) : FullVal → FullVal → FullVal → Bool
  | .atom modAtom, .atom funAtom, .int arity =>
    decide (0 ≤ arity ∧ arity ≤ 255) && runtime.nifLoaded world modAtom funAtom arity.toNat
  | _, _, _ => false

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

/-! ### Programs without protected calls

Only a protected call records an exception edge on a continuation. Every
machine operation keeps a stack free of such records free of them, so the
source semantics never sees the field and unwinds exactly as before. -/

/-- No saved caller records a protected call's exception edge. -/
def Plain (stack : List Continuation) : Prop := ∀ saved ∈ stack, saved.callHandler = none

/-- A result whose continuing state has a plain stack. -/
def PlainResult : TracedStep (State World) → Prop
  | .next _ t => Plain t.stack
  | .blocked _ t => Plain t.stack
  | _ => True

theorem Plain.tail {saved : Continuation} {rest : List Continuation} (plain : Plain (saved :: rest)) :
    Plain rest := fun k member => plain k (List.mem_cons_of_mem _ member)

theorem PlainResult.prepend (trace : Trace) (result : TracedStep (State World)) :
    PlainResult (result.prepend trace) ↔ PlainResult result := by
  cases result <;> rfl

theorem PlainResult.same {s t : State World} {trace : Trace} (plain : Plain s.stack)
    (stack : t.stack = s.stack) : PlainResult (.next trace t) := by
  show Plain t.stack
  rw [stack]
  exact plain

theorem plain_unwind (process : Process World) (exc : Exception) (stack : List Continuation) :
    ∀ (frame : Frame), Plain stack →
      PlainResult (unwind process exc frame stack : TracedStep (State World)) := by
  induction stack with
  | nil =>
    intro frame plain
    rw [unwind.eq_def]
    dsimp only
    split
    · exact plain
    · trivial
  | cons caller rest ih =>
    intro frame plain
    rw [unwind.eq_def]
    dsimp only
    split
    · exact plain
    · simp only [plain caller (by simp)]
      exact ih caller.frame plain.tail

theorem plain_raise (s : State World) (exc : Exception) (plain : Plain s.stack) :
    PlainResult (s.raise exc) :=
  plain_unwind s.process exc s.stack s.frame plain

theorem plain_jump (runtime : Runtime World) (s : State World) (target : Nat) (plain : Plain s.stack) :
    PlainResult (jump runtime s target) := by
  unfold jump
  split <;> exact plain

theorem plain_pushHandler (s : State World) (slot target : Nat) (kind : HandlerKind)
    (plain : Plain s.stack) : PlainResult (pushHandler s slot target kind) := plain

private theorem plain_popHandler (s : State World) (slot : Nat) (kind : HandlerKind)
    (plain : Plain s.stack) : PlainResult (popHandler s slot kind) := by
  unfold popHandler
  split
  · split
    · exact plain
    · trivial
  · trivial

theorem plain_tryEnd (s : State World) (slot : Nat) (plain : Plain s.stack) :
    PlainResult (tryEnd s slot) := plain_popHandler s slot _ plain

theorem plain_tryCase (s : State World) (slot : Nat) (plain : Plain s.stack) :
    PlainResult (tryCase s slot) := by
  unfold tryCase
  split
  · split
    · exact plain
    · trivial
  · trivial

theorem plain_catchEnd (runtime : Runtime World) (s : State World) (slot : Nat)
    (plain : Plain s.stack) : PlainResult (catchEnd runtime s slot) := by
  unfold catchEnd
  split
  · split
    · exact plain
    · trivial
  · exact plain_popHandler s slot _ plain

theorem plain_returnValues (s : State World) (values : List FullVal) (plain : Plain s.stack) :
    PlainResult (returnValues s values) := by
  unfold returnValues
  split
  · split <;> trivial
  · rename_i caller rest stackEq
    split
    · have whole : Plain (caller :: rest) := stackEq ▸ plain
      exact whole.tail
    · trivial

theorem plain_enterCall (s : State World) (point : Point) (args : List FullVal) (mode : CallMode)
    (plain : Plain s.stack) : PlainResult (enterCall s point args mode) := by
  cases mode with
  | tail => exact plain
  | keep dst =>
    intro k member
    rcases List.mem_cons.mp member with rfl | rest
    · rfl
    · exact plain k rest
  | keepMany dsts =>
    intro k member
    rcases List.mem_cons.mp member with rfl | rest
    · rfl
    · exact plain k rest

theorem plain_charge (runtime : Runtime World) (s : State World) (cost : Nat) :
    (s.charge runtime cost).2.stack = s.stack := by
  unfold State.charge
  split
  rfl

theorem plain_callLocal (runtime : Runtime World) (s : State World) (pc : Nat)
    (args : List FullVal) (mode : CallMode) (plain : Plain s.stack) :
    PlainResult (callLocal runtime s pc args mode) := by
  unfold callLocal
  split
  rename_i tr next charged
  have stack : next.stack = s.stack := by
    have := plain_charge runtime s 1
    rw [charged] at this
    exact this
  rw [PlainResult.prepend]
  exact plain_enterCall next _ args mode (stack ▸ plain)

private theorem plain_returnCall (s : State World) (mode : CallMode) (val : FullVal)
    (plain : Plain s.stack) : PlainResult (returnCall s mode val) := by
  unfold returnCall
  split
  · exact plain_returnValues s [val] plain
  all_goals first | exact plain | trivial

theorem plain_invokeExport (runtime : Runtime World) (exports : Exports) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) (plain : Plain s.stack) :
    PlainResult (invokeExport runtime exports s modAtom funAtom args mode) := by
  unfold invokeExport
  split
  · exact plain_enterCall s _ args mode plain
  · split
    rw [PlainResult.prepend]
    split
    · exact plain_returnCall _ mode _ plain
    · exact plain_raise { s with process := _ } _ plain
  · exact plain_raise s _ plain

theorem plain_callExt (runtime : Runtime World) (exports : Exports) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) (plain : Plain s.stack) :
    PlainResult (callExt runtime exports s modAtom funAtom args mode) := by
  unfold callExt
  split
  rename_i tr next charged
  have stack : next.stack = s.stack := by
    have := plain_charge runtime s 1
    rw [charged] at this
    exact this
  rw [PlainResult.prepend]
  exact plain_invokeExport runtime exports next modAtom funAtom args mode (stack ▸ plain)

theorem plain_apply (runtime : Runtime World) (exports : Exports) (s : State World)
    (modVal funVal : FullVal) (args : List FullVal) (mode : CallMode) (plain : Plain s.stack) :
    PlainResult (apply runtime exports s modVal funVal args mode) := by
  unfold apply
  split
  rename_i tr next charged
  have stack : next.stack = s.stack := by
    have := plain_charge runtime s 1
    rw [charged] at this
    exact this
  rw [PlainResult.prepend]
  split
  · rw [PlainResult.prepend]
    exact plain_invokeExport runtime exports next _ _ args mode (stack ▸ plain)
  · exact plain_raise next _ (stack ▸ plain)

theorem plain_nifCall (runtime : Runtime World) (s : State World) (modAtom funAtom : Nat)
    (args : List FullVal) (plain : Plain s.stack) :
    PlainResult (nifCall runtime s modAtom funAtom args) :=
  plain_apply runtime nifExports s _ _ args .tail plain

theorem plain_callFun (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (funVal : FullVal) (args : List FullVal) (mode : CallMode)
    (plain : Plain s.stack) : PlainResult (callFun runtime exports funs s funVal args mode) := by
  unfold callFun
  split
  rename_i tr next charged
  have stack : next.stack = s.stack := by
    have := plain_charge runtime s 1
    rw [charged] at this
    exact this
  have plain' : Plain next.stack := stack ▸ plain
  rw [PlainResult.prepend]
  split
  · rw [PlainResult.prepend]
    split
    · split
      · exact plain_raise next _ plain'
      · split
        · split
          · exact plain_enterCall next _ _ mode plain'
          · trivial
        · trivial
    · split
      · exact plain_invokeExport runtime exports next _ _ args mode plain'
      · exact plain_raise next _ plain'
    · trivial
  · exact plain_raise next _ plain'

theorem plain_waitTimeout (runtime : Runtime World) (s : State World) (resume : Nat)
    (timeout : FullVal) (plain : Plain s.stack) :
    PlainResult (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  split
  · exact plain_raise s _ plain
  · split
    · exact plain_jump runtime s resume plain
    · split
      · exact plain
      · split
        split
        · rw [PlainResult.prepend]
          exact plain_jump runtime _ resume plain
        · split
          · exact plain
          · trivial
        · exact plain

end BeamcProofs.Spec.FullMachine
