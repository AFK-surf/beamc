import BeamcProofs.Sim.BeamToSsa.LiftRenameValues

namespace BeamcProofs.Sim.BeamToSsa.LiftRename

open Spec FullMachine LiftSourceNames

variable {World : Type}

theorem regs_write (rename : Rename) (r : RegFile) (slot : Nat) (v : FullVal) :
    regs rename (r.write slot v) = (regs rename r).write slot (value rename v) := by
  funext queried
  by_cases found : slot = queried <;> simp [regs, RegFile.write, found]

theorem regs_writeMany (rename : Rename) (r : RegFile) (dsts : List Nat) (vs : List FullVal) :
    (r.writeMany dsts vs).map (regs rename) = (regs rename r).writeMany dsts (values rename vs) := by
  induction dsts generalizing r vs with
  | nil => cases vs <;> rfl
  | cons dst rest ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [RegFile.writeMany, values, ih, regs_write]

@[simp] theorem state_pc (rename : Rename) (s : State World) (pc : Nat) :
    state rename (s.atPc pc) = (state rename s).atPc pc := by cases s; rfl

@[simp] theorem state_advance (rename : Rename) (s : State World) :
    state rename s.advance = (state rename s).advance := by cases s; rfl

@[simp] theorem state_regs (rename : Rename) (s : State World) (r : RegFile) :
    state rename (s.withRegs r) = (state rename s).withRegs (regs rename r) := by cases s; rfl

@[simp] theorem state_process (rename : Rename) (s : State World) (p : Process World) :
    state rename { s with process := p } = { state rename s with process := process rename p } := rfl

@[simp] theorem state_module (rename : Rename) (s : State World) :
    (state rename s).currentModule = s.currentModule := rfl

@[simp] theorem state_point (rename : Rename) (s : State World) :
    (state rename s).frame.point = s.frame.point := rfl

private theorem yield_trace (rename : Rename) (slice budget cost : Nat) :
    trace rename (Spec.charge slice budget cost).1 = (Spec.charge slice budget cost).1 := by
  simp only [Spec.charge]
  split <;> rfl

theorem state_charge (rename : Rename) (s : State World) (runtime : Runtime World) (cost : Nat) :
    (state rename s).charge runtime cost =
      (trace rename (s.charge runtime cost).1, state rename (s.charge runtime cost).2) := by
  simp only [State.charge, yield_trace]
  rfl

theorem jump_renamed (rename : Rename) (runtime : Runtime World) (s : State World) (pc : Nat) :
    jump runtime (state rename s) pc = outcome rename (jump runtime s pc) := by
  have aligned : pc ≤ (state rename s).frame.point.pc ↔ pc ≤ s.frame.point.pc := Iff.rfl
  simp only [jump, aligned, state_charge]
  split <;> rfl

private theorem unwind_renamed (rename : Rename) (p : Process World) (exc : Exception)
    (f : Frame) (stack : List Continuation) :
    unwind (process rename p) (exception rename exc) (frame rename f) (stack.map (continuation rename)) =
      outcome rename (unwind p exc f stack) := by
  induction stack generalizing f with
  | nil =>
    rw [unwind.eq_def, unwind.eq_def]
    cases onFrame : f.handlers <;> simp [frame, onFrame, outcome, state, final, event, trace]
  | cons caller rest ih =>
    rw [unwind.eq_def, unwind.eq_def]
    cases onFrame : f.handlers with
    | nil => simpa only [frame, onFrame, List.map_cons, continuation] using ih caller.frame
    | cons handler handlers =>
      simp only [frame, onFrame, outcome, state]
      rfl

theorem raise_renamed (rename : Rename) (s : State World) (exc : Exception) :
    (state rename s).raise (exception rename exc) = outcome rename (s.raise exc) :=
  unwind_renamed rename s.process exc s.frame s.stack

theorem enter_renamed (rename : Rename) (s : State World) (pt : Point)
    (args : List FullVal) (mode : CallMode) :
    enterCall (state rename s) pt (values rename args) mode =
      outcome rename (enterCall s pt args mode) := by
  have same : (fun slot => (values rename args)[slot]?) =
      regs rename (fun slot => args[slot]?) := by
    funext slot
    simp only [values_map, regs, List.getElem?_map]
  cases mode <;> simp only [enterCall, outcome, trace, List.map_nil, List.map_cons, state,
    frame, continuation, same]
  all_goals rfl

theorem return_renamed (rename : Rename) (s : State World) (vs : List FullVal) :
    returnValues (state rename s) (values rename vs) = outcome rename (returnValues s vs) := by
  cases saved : s.stack with
  | nil =>
    simp only [returnValues, state, saved, List.map_nil]
    cases vs with
    | nil => rfl
    | cons v rest => cases rest <;> rfl
  | cons caller rest =>
    simp only [returnValues, state, saved, List.map_cons, continuation, frame, ← regs_writeMany]
    cases written : caller.frame.regs.writeMany (caller.workerDsts.getD [caller.dst]) vs <;> rfl

local elab "returnCallOperation" : term => do
  Lean.mkConstWithLevelParams
    (Lean.mkPrivateNameCore `BeamcProofs.Spec.FullMachine `BeamcProofs.Spec.FullMachine.returnCall)

private theorem return_call_renamed (rename : Rename) (s : State World) (mode : CallMode) (v : FullVal) :
    returnCallOperation (state rename s) mode (value rename v) =
      outcome rename (returnCallOperation s mode v) := by
  cases mode with
  | tail => exact return_renamed rename s [v]
  | keep dst =>
    change TracedStep.next [] ((state rename s).advance.withRegs ((regs rename s.frame.regs).write dst (value rename v))) = _
    rw [← regs_write, ← state_advance, ← state_regs]
    rfl
  | keepMany dsts =>
    cases dsts with
    | nil => rfl
    | cons dst rest =>
      cases rest with
      | nil =>
        change TracedStep.next [] ((state rename s).advance.withRegs ((regs rename s.frame.regs).write dst (value rename v))) = _
        rw [← regs_write, ← state_advance, ← state_regs]
        rfl
      | cons => rfl

/-- The same runtime consumes values in either namespace. BIF answers and
arriving messages must use the corresponding encoding. The abstract world
is shared by the two runs. -/
structure RuntimeCompatible (rename : Rename) (runtime : Runtime World) : Prop where
  invoke : ∀ world caller m f args,
    let result := runtime.invokeBif world (BifRequest.at runtime.atoms caller m f args)
    runtime.invokeBif world (BifRequest.at runtime.atoms caller m f (values rename args)) =
      (bifOutcome rename result.1, result.2)
  arrived : ∀ world pid duration posted next,
    runtime.wait world pid duration = (.arrived posted, next) →
      ∀ item ∈ posted, value rename item.2 = item.2

theorem RuntimeCompatible.of_constant_waiting (rename : Rename) (runtime : Runtime World)
    (invoke : ∀ world req, runtime.invokeBif world req = (.returned .nil, world))
    (wait : ∀ world pid duration, runtime.wait world pid duration = (.blocked, world)) :
    RuntimeCompatible rename runtime := by
  refine ⟨?_, ?_⟩
  · intro world caller m f args
    simp only [invoke, bifOutcome]
    rfl
  · intro world pid duration posted next arrived
    rw [wait] at arrived
    cases arrived

theorem call_bif_renamed {rename : Rename} {runtime : Runtime World}
    (compat : RuntimeCompatible rename runtime) (p : Process World) (caller m f : Nat) (args : List FullVal) :
    let (result, updated, emitted) := runtime.callBif p caller m f args
    runtime.callBif (process rename p) caller m f (values rename args) =
      (bifOutcome rename result, process rename updated, event rename emitted) := by
  let before := BifRequest.at runtime.atoms caller m f args
  let after := BifRequest.at runtime.atoms caller m f (values rename args)
  change (match runtime.invokeBif p.world after with
    | (answer, world) => (answer, { process rename p with world := world }, after.event answer)) =
    (match runtime.invokeBif p.world before with
    | (answer, world) => (bifOutcome rename answer, process rename { p with world := world },
        event rename (before.event answer)))
  rw [show runtime.invokeBif p.world after = _ from compat.invoke p.world caller m f args]
  cases runtime.invokeBif p.world before
  simp [event, BifRequest.event, BifRequest.at, before, after, process]

theorem invoke_export_renamed {rename : Rename} {runtime : Runtime World}
    (compat : RuntimeCompatible rename runtime) (exports : Exports) (s : State World)
    (m f : Nat) (args : List FullVal) (mode : CallMode) :
    invokeExport runtime exports (state rename s) m f (values rename args) mode =
      outcome rename (invokeExport runtime exports s m f args mode) := by
  simp only [invokeExport, values_length, state_module]
  cases exports m f args.length with
  | function pc => exact enter_renamed rename s ⟨m, pc⟩ args mode
  | undefined => exact raise_renamed rename s ⟨.error, .atom atomUndef, .nil⟩
  | builtin =>
    have invoke := call_bif_renamed compat s.process s.currentModule m f args
    change runtime.callBif (process rename s.process) s.currentModule m f (values rename args) =
      (match runtime.callBif s.process s.currentModule m f args with
      | (result, updated, emitted) => (bifOutcome rename result, process rename updated, event rename emitted)) at invoke
    change (let (answer, next, ev) := runtime.callBif (process rename s.process) s.currentModule m f (values rename args)
      (match answer with
       | .returned v => returnCallOperation { state rename s with process := next } mode v
       | .raised e => ({ state rename s with process := next } : State World).raise e).prepend [ev]) = _
    cases ran : runtime.callBif s.process s.currentModule m f args with
    | mk result rest =>
      obtain ⟨updated, emitted⟩ := rest
      rw [invoke, ran]
      simp only [prepend]
      cases result with
      | returned v =>
        exact congrArg (TracedStep.prepend [event rename emitted])
          (return_call_renamed rename ({ s with process := updated }) mode v)
      | raised exc =>
        exact congrArg (TracedStep.prepend [event rename emitted])
          (raise_renamed rename ({ s with process := updated }) exc)

theorem call_local_renamed (rename : Rename) (runtime : Runtime World) (s : State World)
    (pc : Nat) (args : List FullVal) (mode : CallMode) :
    callLocal runtime (state rename s) pc (values rename args) mode =
      outcome rename (callLocal runtime s pc args mode) := by
  simp only [callLocal, state_charge, prepend, state_module, enter_renamed]

theorem call_ext_renamed {rename : Rename} {runtime : Runtime World}
    (compat : RuntimeCompatible rename runtime) (exports : Exports)
    (s : State World) (m f : Nat) (args : List FullVal) (mode : CallMode) :
    callExt runtime exports (state rename s) m f (values rename args) mode =
      outcome rename (callExt runtime exports s m f args mode) := by
  simp only [callExt, state_charge, prepend, invoke_export_renamed compat]

theorem apply_renamed {rename : Rename} {runtime : Runtime World}
    (compat : RuntimeCompatible rename runtime) (exports : Exports)
    (s : State World) (m f : FullVal) (args : List FullVal) (mode : CallMode) :
    apply runtime exports (state rename s) (value rename m) (value rename f) (values rename args) mode =
      outcome rename (apply runtime exports s m f args mode) := by
  simp only [apply, state_charge, prepend]
  have bad : (state rename (s.charge runtime 1).2).raise badarg =
      outcome rename ((s.charge runtime 1).2.raise badarg) :=
    raise_renamed rename (s.charge runtime 1).2 badarg
  cases m
  all_goals try exact congrArg (TracedStep.prepend (trace rename (s.charge runtime 1).1)) bad
  case atom m =>
    cases f
    all_goals try exact congrArg (TracedStep.prepend (trace rename (s.charge runtime 1).1)) bad
    case atom f =>
      simp only [value, prepend, invoke_export_renamed compat]
      rfl

/-- Local closure values already carry registered names at call time. Only
the callable value needs this lookup. Captures and arguments are translated
recursively and stored in the same ABI slots. -/
def CallableNamed (names : ModuleNames) : FullVal → Prop
  | .fn (.local m i _) _ => ∃ id, (names m).lookup i = some id
  | _ => True

theorem call_fun_renamed {names : ModuleNames} {runtime : Runtime World}
    (compat : RuntimeCompatible (forward names) runtime) (source : LiftGuard.SourceProgram)
    (unique : ∀ m, ((names m).map Prod.snd).Nodup)
    (s : State World) (callee : FullVal) (args : List FullVal) (mode : CallMode)
    (named : CallableNamed names callee) :
    callFun runtime (canonicalModules names source).tables.exports
      (canonicalModules names source).tables.funs (state (forward names) s)
      (value (forward names) callee) (values (forward names) args) mode =
      outcome (forward names) (callFun runtime source.tables.exports source.tables.funs s callee args mode) := by
  let rename := forward names
  have badFun (fn : FullVal) :
      (state rename (s.charge runtime 1).2).raise
        ⟨.error, .tuple [.atom atomBadfun, value rename fn], .nil⟩ =
      outcome rename ((s.charge runtime 1).2.raise ⟨.error, .tuple [.atom atomBadfun, fn], .nil⟩) :=
    raise_renamed rename (s.charge runtime 1).2 ⟨.error, .tuple [.atom atomBadfun, fn], .nil⟩
  simp only [canonical_exports, callFun, state_charge, prepend]
  cases callee
  all_goals try exact congrArg (TracedStep.prepend (trace rename (s.charge runtime 1).1)) (badFun _)
  case fn ref captures =>
    simp only [value, values_length, prepend, trace, List.map_cons, List.map_nil, event]
    have arityFault (r : FunRef) :
        (state rename (s.charge runtime 1).2).raise ⟨.error,
          .tuple [.atom atomBadarity, .tuple [.fn (funRef rename r) (values rename captures),
            (values rename args).foldr FullVal.cons .nil]], .nil⟩ =
        outcome rename ((s.charge runtime 1).2.raise ⟨.error, .tuple [.atom atomBadarity,
          .tuple [.fn r captures, args.foldr FullVal.cons .nil]], .nil⟩) := by
      rw [← argList_value]
      exact raise_renamed rename (s.charge runtime 1).2 ⟨.error, .tuple [.atom atomBadarity,
        .tuple [.fn r captures, args.foldr FullVal.cons .nil]], .nil⟩
    cases ref with
    | legacy => rfl
    | exported m f arity =>
      simp only [funRef]
      split
      · rw [invoke_export_renamed compat]
      · exact congrArg
          (fun step => (step.prepend [.evFunCall (.exported m f arity) (values rename args)]).prepend
            (trace rename (s.charge runtime 1).1)) (arityFault (.exported m f arity))
    | «local» m i arity =>
      obtain ⟨id, lookup⟩ := named
      have mapFun : forward names m i = id := by simp [forward, lookup]
      simp only [funRef, mapFun, canonical_fun_lookup lookup (unique m)]
      by_cases fits : args.length = arity
      · have good : ¬ args.length ≠ arity := fun wrong => wrong fits
        simp only [ite_eq_right good]
        cases found : source.tables.funs m i with
        | none => rfl
        | some row =>
          by_cases signature : row.signature = ⟨arity, captures.length⟩
          · simp only [ite_eq_left signature, ← values_append, enter_renamed]
          · simp only [ite_eq_right signature]
            rfl
      · have failed : args.length ≠ arity := fits
        simp only [ite_eq_left failed]
        have fault := arityFault (.local m i arity)
        simpa only [rename, funRef, mapFun, trace] using congrArg
          (fun step => (step.prepend [.evFunCall (.local m id arity) (values (forward names) args)]).prepend
            (trace (forward names) (s.charge runtime 1).1)) fault

theorem push_renamed (rename : Rename) (s : State World) (slot target : Nat) (kind : HandlerKind) :
    pushHandler (state rename s) slot target kind = outcome rename (pushHandler s slot target kind) := rfl

local elab "popHandlerOperation" : term => do
  Lean.mkConstWithLevelParams
    (Lean.mkPrivateNameCore `BeamcProofs.Spec.FullMachine `BeamcProofs.Spec.FullMachine.popHandler)

private theorem pop_renamed (rename : Rename) (s : State World) (slot : Nat) (kind : HandlerKind) :
    popHandlerOperation (state rename s) slot kind = outcome rename (popHandlerOperation s slot kind) := by
  let run (u : State World) : TracedStep (State World) :=
    match u.frame.handlers with
    | handler :: rest =>
      if handler.slot == slot && handler.kind == kind then
        .next [] { u.advance with frame := { u.advance.frame with handlers := rest } }
      else .stuck
    | [] => .stuck
  change run (state rename s) = outcome rename (run s)
  have handlers : (state rename s).frame.handlers = s.frame.handlers := rfl
  unfold run
  rw [handlers]
  cases s.frame.handlers with
  | nil => rfl
  | cons handler rest =>
    by_cases agrees : (handler.slot == slot && handler.kind == kind) = true
    · simp only [ite_eq_left agrees]
      rfl
    · simp only [ite_eq_right agrees]
      rfl

theorem try_end_renamed (rename : Rename) (s : State World) (slot : Nat) :
    tryEnd (state rename s) slot = outcome rename (tryEnd s slot) :=
  pop_renamed rename s slot .tryHandler

theorem try_case_renamed (rename : Rename) (s : State World) (slot : Nat) :
    tryCase (state rename s) slot = outcome rename (tryCase s slot) := by
  cases caught : s.frame.caught with
  | none => simp [tryCase, state, frame, caught, outcome]
  | some caughtHandler =>
    obtain ⟨handler, exc⟩ := caughtHandler
    simp only [tryCase, state, frame, caught, Option.map_some, exception]
    split
    · simp only [outcome, trace, List.map_nil, state, frame, regs_write]
      rfl
    · rfl

theorem catch_end_renamed (rename : Rename) (runtime : Runtime World) (s : State World) (slot : Nat) :
    catchEnd runtime (state rename s) slot = outcome rename (catchEnd runtime s slot) := by
  cases caught : s.frame.caught with
  | none =>
    have absent : (state rename s).frame.caught = none := by simp [state, frame, caught]
    simpa only [catchEnd, caught, absent] using pop_renamed rename s slot .catchHandler
  | some caughtHandler =>
    obtain ⟨handler, exc⟩ := caughtHandler
    simp only [catchEnd, state, frame, caught, Option.map_some, exception]
    split
    · cases exc.cls <;>
        simp only [outcome, trace, List.map_nil, state, frame, regs_write] <;> rfl
    · rfl

private theorem mailbox_peek (rename : Rename) (mb : Mailbox) :
    (mailbox rename mb).peek = mb.peek.map (message rename) := by
  let high := fun m : Message => m.priority && decide (m.id ≥ mb.priorityCursor)
  let low := fun m : Message => !m.priority && decide (m.id ≥ mb.ordinaryCursor)
  change (((mb.messages.map (message rename)).find? high).orElse fun _ =>
    (mb.messages.map (message rename)).find? low) =
      (((mb.messages.find? high).orElse fun _ => mb.messages.find? low).map (message rename))
  have sameHigh : high ∘ message rename = high := rfl
  have sameLow : low ∘ message rename = low := rfl
  simp only [List.find?_map, sameHigh, sameLow]
  cases mb.messages.find? high <;> rfl

private theorem mailbox_enqueue (rename : Rename) (mb : Mailbox) (priority : Bool) (v : FullVal) :
    (mailbox rename mb).enqueue priority (value rename v) = mailbox rename (mb.enqueue priority v) := by
  cases priority <;> simp [Mailbox.enqueue, mailbox, message]

private theorem mailbox_arrivals (rename : Rename) (mb : Mailbox) (posted : List (Bool × FullVal))
    (fixed : ∀ item ∈ posted, value rename item.2 = item.2) :
    posted.foldl (fun box (priority, term) => box.enqueue priority term) (mailbox rename mb) =
      mailbox rename (posted.foldl (fun box (priority, term) => box.enqueue priority term) mb) := by
  induction posted generalizing mb with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨priority, v⟩ := item
    have same : (mailbox rename mb).enqueue priority v = mailbox rename (mb.enqueue priority v) := by
      have unchanged : value rename v = v := fixed (priority, v) List.mem_cons_self
      simpa only [unchanged] using mailbox_enqueue rename mb priority v
    simp only [List.foldl_cons]
    change List.foldl _ ((mailbox rename mb).enqueue priority v) rest =
      mailbox rename (List.foldl _ (mb.enqueue priority v) rest)
    rw [same]
    exact ih _ (fun item member => fixed item (List.mem_cons_of_mem _ member))

theorem wait_renamed {rename : Rename} {runtime : Runtime World}
    (compat : RuntimeCompatible rename runtime) (s : State World) (resume : Nat) (timeout : FullVal) :
    waitTimeout runtime (state rename s) resume (value rename timeout) =
      outcome rename (waitTimeout runtime s resume timeout) := by
  have parsed : timeoutValue runtime (value rename timeout) = timeoutValue runtime timeout := by
    cases timeout <;> rfl
  have mailReady : (state rename s).process.mailbox.peek.isSome = s.process.mailbox.peek.isSome := by
    simp only [state, process, mailbox_peek, Option.isSome_map]
  simp only [waitTimeout, parsed, mailReady]
  cases timeoutValue runtime timeout with
  | none =>
    exact raise_renamed rename s ⟨.error, .tuple [.atom runtime.timeoutValueAtom, timeout], .nil⟩
  | some duration =>
    by_cases hasMail : s.process.mailbox.peek.isSome = true
    · simp only [hasMail, ite_true, jump_renamed]
    · simp only [ite_eq_right hasMail]
      by_cases noWait : duration = some 0
      · rw [ite_eq_left noWait, ite_eq_left noWait]
        rfl
      · rw [ite_eq_right noWait, ite_eq_right noWait]
        let resolve (u : State World) (reply : WaitOutcome × World) : TracedStep (State World) :=
          let (result, world) := reply
          let next := { u with process := { u.process with world } }
          match result with
          | .arrived messages =>
            let mailbox := messages.foldl (fun mb (priority, msg) => mb.enqueue priority msg) u.process.mailbox
            (jump runtime { next with process := { next.process with mailbox } } resume).prepend [.evYield]
          | .timedOut => if duration.isSome then .next [.evYield] {
              next.advance with process := { next.process with mailbox := next.process.mailbox.reset } } else .stuck
          | .blocked => .blocked [.evYield] next
        change resolve (state rename s) (runtime.wait s.process.world s.process.pid duration) =
          outcome rename (resolve s (runtime.wait s.process.world s.process.pid duration))
        generalize waited : runtime.wait s.process.world s.process.pid duration = observed
        obtain ⟨result, world⟩ := observed
        cases result with
        | arrived messages =>
          have fixed := compat.arrived _ _ _ _ _ waited
          simp only [resolve, prepend]
          have inbox := mailbox_arrivals rename s.process.mailbox messages fixed
          let receive (mb : Mailbox) := messages.foldl (fun box (priority, msg) => box.enqueue priority msg) mb
          let nextSource : State World := { s with process := { s.process with
            world := world, mailbox := receive s.process.mailbox } }
          change (jump runtime { state rename s with process := { process rename s.process with
            world := world, mailbox := receive (mailbox rename s.process.mailbox) } } resume).prepend [.evYield] = _
          have mail : receive (mailbox rename s.process.mailbox) = mailbox rename (receive s.process.mailbox) :=
            inbox
          rw [mail]
          exact congrArg (TracedStep.prepend [.evYield]) (jump_renamed rename runtime nextSource resume)
        | timedOut => simp only [resolve]; split <;> rfl
        | blocked => rfl

end BeamcProofs.Sim.BeamToSsa.LiftRename
