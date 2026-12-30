import BeamcProofs.Spec.FullMachine

namespace BeamcProofs.Spec.FullSsa

open FullMachine

/-- The reference blocks use block parameters for all register slots. Value id zero
is reserved; ids starting at one are parameters. The values produced by the
primitive are separate local definitions, ordered by their result index. -/
inductive Operand where
  | param (id : Nat)
  | constant (value : FullVal)
  deriving Repr

def Operand.read (params : RegFile) : Operand → Option FullVal
  -- Id 0 is reserved and has no value: a row reading it is stuck (`CoreToFullSsa` lowers
  -- the `Unreachable` terminator to `.ret (.param 0)`).
  | .param 0 => none
  | .param (slot + 1) => params slot
  | .constant value => some value

/-- On a success edge the primitive results replace selected slots in the target
block parameter vector. All other parameters are forwarded. -/
structure PrimBlock where
  op : Prim
  args : List Operand
  replacements : List Nat
  failBlock : Option Nat
  deriving Repr

/-- The operands of an edge are read together before its parameter
replacements are installed. -/
structure Edge where
  target : Nat
  arguments : List (Nat × Operand) := []
  deriving Repr

inductive Term where
  | branch (target : Nat)
  | condBr (condition : Operand) (yes no : Edge)
  | installHandler (slot target : Nat) (kind : HandlerKind)
  | removeTry (slot : Nat)
  | landingPad (slot : Nat)
  | raiseTryClause (operand : Operand)
  | finishCatch (slot : Nat)
  | throwException (cls : ExcClass) (reason stacktrace : Operand)
  | callDirect (target : Nat) (args : List Operand) (mode : CallMode)
  | reenterLocal (target : Nat) (args : List Operand)
  | callWorker (target : Nat) (params : List CallRep) (args : List Operand) (mode : CallMode)
  | callImport (modAtom funAtom : Nat) (args : List Operand) (mode : CallMode)
  | callClosure (funOperand : Operand) (args : List Operand) (mode : CallMode)
  | callApply (modOperand funOperand : Operand) (args : List Operand) (mode : CallMode)
  | recvWait (resume : Nat) (timeout : Operand)
  /-- A receive wait without a timeout: the runtime's `infinity`. -/
  | recvWaitForever (resume : Nat)
  | checkReductions (cost : Nat)
  | ret (operand : Operand)
  | retMany (operands : List Operand)
  deriving Repr

/-- The six SSA comparisons. `eqExact` is the exact term equality. -/
inductive ExtCmp where
  | lt | ge | eq | ne | eqExact | neExact
  deriving Repr, DecidableEq

def ExtCmp.result (names : List String) (left right : FullVal) : ExtCmp → Option Bool
  | .eqExact => some (left.exactEq right)
  | .neExact => Comparison.test names left right .neExact
  | .eq => Comparison.test names left right .eq
  | .ne => Comparison.test names left right .ne
  | .lt => Comparison.test names left right .lt
  | .ge => Comparison.test names left right .ge

/-- Primitives that only the extended rows use. -/
inductive ExtPrim where
  | reference (op : Prim)
  | comparison (names : List String) (op : ExtCmp)
  | isAtom
  | isTuple
  | isMap
  | isCons
  | isNil
  | makeCons
  | bsSkipInteger (unit : Nat)
  | bsTestTail (width : Nat)
  | tupleArity (count : Nat)
  | checkTimeout
  | raise (kind : ExcClass)
  /-- A test primitive used as a Boolean. OTP test instructions jump to their
  fail label whenever the test does not hold, so the reference primitive
  failing is exactly the test being false. A failed test leaves the process
  unchanged and records no events. `boxed` selects the result
  representation, as for `Prim.bsEnsureAtLeast`: the atom `true`/`false`
  for a term destination, the raw Boolean otherwise. -/
  | test (op : Prim) (boxed : Bool)
  /-- A Boolean primitive written to a `Term` destination: its raw `.bool` result boxed as
  the atom `true` / `false` (`FullVal.ofBool true`), as production's `finish_bool` does
  (`mach.rs`). Other outcomes pass through unchanged. -/
  | boxBool (inner : ExtPrim)
  deriving Repr

def ExtPrim.eval (runtime : Runtime World) (caller : Nat) (process : Process World) :
    ExtPrim → List FullVal → PrimOutcome World
  | .reference op, args => op.eval runtime caller process args
  | .comparison names kind, [left, right] =>
    match kind.result names left right with
    | some answer => .values [.bool answer] process
    | none => .malformed
  | .isAtom, [value] => .values [.bool (match value with | .atom _ => true | _ => false)] process
  | .isTuple, [value] => .values [.bool (match value with | .tuple _ => true | _ => false)] process
  | .isMap, [value] => .values [.bool (match value with | .map _ => true | _ => false)] process
  | .isCons, [value] => .values [.bool (match value with | .cons _ _ => true | _ => false)] process
  | .isNil, [value] => .values [.bool (match value with | .nil => true | _ => false)] process
  -- `test_arity` on a non-tuple is undefined in OTP: the BEAM-level spec makes it stuck
  -- (`BeamSpec.lean:334-337`) and `beam_validator` requires a tuple operand. (OTP's JIT and
  -- beamc's Mach `sel_tuple_tests` read the boxed header without a tag check.)
  | .tupleArity n, [.tuple fields] => .values [.bool (fields.length == n)] process
  | .makeCons, [head, tail] => .values [.cons head tail] process
  | .bsSkipInteger unit, [context, .int size] =>
    (Prim.bsSkip unit).eval runtime caller process [context, .int size]
  | .bsSkipInteger _, [_, _] => .failed ⟨.error, .atom atomBadarg, .nil⟩ process
  | .bsTestTail width, args => (Prim.bsTestTail width).eval runtime caller process args
  | .checkTimeout, [value] =>
    if (timeoutValue runtime value).isSome then .values [] process
    else .failed ⟨.error, .atom runtime.timeoutValueAtom, .nil⟩
      { process with mailbox := process.mailbox.reset }
  | .raise kind, [reason] => .failed ⟨kind, reason, .nil⟩ process []
  | .test op boxed, args =>
    match op.eval runtime caller process args with
    | .values _ next events =>
      .values [if boxed then .atom atomTrue else .bool true] next events
    | .failed _ _ _ =>
      .values [if boxed then .atom atomFalse else .bool false] process
    | .malformed => .malformed
  | .boxBool inner, args =>
    match inner.eval runtime caller process args with
    | .values [.bool value] next events => .values [FullVal.ofBool true value] next events
    | outcome => outcome
  | _, _ => .malformed

/-- A test is true exactly when its primitive succeeds, with the same process
and events. -/
theorem ExtPrim.test_eval_true_iff (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (boxed : Bool) (args : List FullVal) (next : Process World) (events : Trace) :
    (ExtPrim.test op boxed).eval runtime caller process args =
        .values [if boxed then .atom atomTrue else .bool true] next events ↔
      ∃ defs, op.eval runtime caller process args = .values defs next events := by
  simp only [ExtPrim.eval]
  split <;> cases boxed <;> simp_all [atomTrue, atomFalse]

/-- A test is false exactly when its primitive fails. The process is unchanged. -/
theorem ExtPrim.test_eval_false_iff (runtime : Runtime World) (caller : Nat) (process : Process World)
    (op : Prim) (boxed : Bool) (args : List FullVal) (next : Process World) (events : Trace) :
    (ExtPrim.test op boxed).eval runtime caller process args =
        .values [if boxed then .atom atomFalse else .bool false] next events ↔
      (∃ exc failed trace, op.eval runtime caller process args = .failed exc failed trace) ∧
        next = process ∧ events = [] := by
  simp only [ExtPrim.eval]
  split <;> cases boxed <;> simp_all [eq_comm, atomTrue, atomFalse]

/-! ### Boolean results in `Term` destinations

The Boolean producers write `FullVal.ofBool boxed _`; lowering sets `boxed` exactly for a
`Term` destination (`CoreToFullSsa.boxedFor`). With `boxed` the result has the boxed-term shape,
so the lowering never writes a raw `.bool` to a `Term` register (`ReprOf .Term`). -/

theorem ExtPrim.test_boxed_shape {runtime : Runtime World} {caller : Nat}
    {process : Process World} {op : Prim} {args outputs : List FullVal} {next : Process World}
    {events : Trace}
    (evaluated : (ExtPrim.test op true).eval runtime caller process args =
      .values outputs next events) :
    ∀ value ∈ outputs, FullVal.TermShape value := by
  simp only [ExtPrim.eval] at evaluated
  split at evaluated <;> cases evaluated <;> simp [FullVal.TermShape.atom]

theorem ExtPrim.boxBool_shape {runtime : Runtime World} {caller : Nat}
    {process : Process World} {inner : ExtPrim} {args outputs : List FullVal}
    {next : Process World} {events : Trace}
    (boolean : ∀ outs after trace, inner.eval runtime caller process args = .values outs after trace →
      ∃ value, outs = [.bool value])
    (evaluated : (ExtPrim.boxBool inner).eval runtime caller process args =
      .values outputs next events) :
    ∀ value ∈ outputs, FullVal.TermShape value := by
  simp only [ExtPrim.eval] at evaluated
  cases h : inner.eval runtime caller process args with
  | values outs after trace =>
    obtain ⟨value, rfl⟩ := boolean outs after trace h
    simp only [h] at evaluated
    cases evaluated
    intro x member
    simp only [List.mem_singleton] at member
    subst member
    exact FullVal.ofBool_termShape _
  | failed => simp only [h] at evaluated; cases evaluated
  | malformed => simp only [h] at evaluated; cases evaluated

/-- SELECT_TUPLE_ARITY compares the field count; SELECT_VAL compares the term. -/
inductive SelectKind where
  | exact | tupleArity
  deriving Repr, DecidableEq

def SelectKind.matches (kind : SelectKind) (value key : FullVal) : Bool :=
  match kind with
  | .exact => value.exactEq key
  | .tupleArity =>
    match value with
    | .tuple fields => (FullVal.int (Int.ofNat fields.length)).exactEq key
    | _ => false

def selectDestination (kind : SelectKind) (value : FullVal) (cases : List (FullVal × α))
    (fallback : α) : α :=
  ((cases.find? fun (key, _) => kind.matches value key).map Prod.snd).getD fallback

structure ExceptionTarget where
  pc : Nat
  kind : HandlerKind
  deriving Repr, DecidableEq

/-- The handler recorded with a pending exception at a caught primitive. -/
def ExceptionTarget.handler (edge : ExceptionTarget) : Handler :=
  { slot := 0, target := edge.pc, kind := edge.kind }

inductive ExtBlock where
  | primitive (op : ExtPrim) (args : List Operand) (writes : List Nat) (failure : Option Nat)
  | landing (kind : HandlerKind) (writes : List Nat)
  | caughtPrimitive (op : ExtPrim) (args : List Operand) (writes : List Nat) (handler : ExceptionTarget)
  | caughtCall (call : Term) (handler : ExceptionTarget)
  | select (kind : SelectKind) (value : Operand) (cases : List (FullVal × Edge)) (fallback : Edge)
  | recvPeek (message flag : Nat)
  | recvWait (duration : Operand) (timedOut : Nat) (resume : Edge)
  | recvWaitForever (resume : Edge)
  /-- `Prim [loaded] NifStart [M, F, A]` of a `-nifs` stub (`lift.rs` `lift_nif_start`) with the
  stub's arguments `args`: if a NIF is loaded for the values of `M`, `F`, `A` (`nifLoadedAt`), the
  loaded NIF's call (`nifCall`), as the source's `nif_start`; else `false` (boxed or raw by
  `boxed`) goes to `writes` and the row falls through into the Erlang body. -/
  | nifStart (modOp funOp arityOp : Operand) (args : List Operand) (writes : List Nat) (boxed : Bool)
  deriving Repr

/-- The program points an extended row can continue at within its function:
the next row, an ordinary failure continuation, a handler landing, a
select edge, or a wait's timeout and resume edges. -/
def ExtBlock.targets (pc : Nat) : ExtBlock → List Nat
  | .primitive _ _ _ failure => (pc + 1) :: failure.toList
  | .landing _ _ => [pc + 1]
  | .caughtPrimitive _ _ _ handler => [pc + 1, handler.pc]
  | .caughtCall _ handler => [pc + 1, handler.pc]
  | .select _ _ cases fallback => fallback.target :: cases.map (fun (_, edge) => edge.target)
  | .recvPeek _ _ => [pc + 1]
  | .recvWait _ timedOut resume => [pc + 1, timedOut, resume.target]
  | .recvWaitForever resume => [pc + 1, resume.target]
  | .nifStart .. => [pc + 1]

def Edge.relocate (relocate : Nat → Nat) (read : Operand → Operand) (edge : Edge) : Edge :=
  ⟨relocate edge.target, edge.arguments.map fun (slot, value) => (slot, read value)⟩

def ExceptionTarget.relocate (relocate : Nat → Nat) (edge : ExceptionTarget) : ExceptionTarget :=
  { edge with pc := relocate edge.pc }

/-- Move every program point an extended row names and rewrite the operands
it reads. The protected call moves with `call`, which the caller supplies. -/
def ExtBlock.relocate (relocate : Nat → Nat) (read : Operand → Operand) (call : Term → Term) :
    ExtBlock → ExtBlock
  | .primitive op args writes failure => .primitive op (args.map read) writes (failure.map relocate)
  | .landing kind writes => .landing kind writes
  | .caughtPrimitive op args writes handler =>
    .caughtPrimitive op (args.map read) writes (handler.relocate relocate)
  | .caughtCall term handler => .caughtCall (call term) (handler.relocate relocate)
  | .select kind value cases fallback =>
    .select kind (read value) (cases.map fun (key, edge) => (key, edge.relocate relocate read))
      (fallback.relocate relocate read)
  | .recvPeek message flag => .recvPeek message flag
  | .recvWait duration timedOut resume =>
    .recvWait (read duration) (relocate timedOut) (resume.relocate relocate read)
  | .recvWaitForever resume => .recvWaitForever (resume.relocate relocate read)
  | .nifStart modOp funOp arityOp args writes boxed =>
    .nifStart (read modOp) (read funOp) (read arityOp) (args.map read) writes boxed

/-- A wait row resumes along an edge taken from the row after it. -/
def ExtBlock.waits : ExtBlock → Prop
  | .recvWait .. | .recvWaitForever .. => True
  | _ => False

/-- The operands an extended row reads directly, edge copies included.
A protected call's operands belong to its call term. -/
def ExtBlock.operands : ExtBlock → List Operand
  | .primitive _ args _ _ | .caughtPrimitive _ args _ _ => args
  | .landing _ _ | .recvPeek _ _ | .caughtCall _ _ => []
  | .select _ value cases fallback =>
    value :: (fallback :: cases.map Prod.snd).flatMap fun edge => edge.arguments.map Prod.snd
  | .recvWait duration _ resume => duration :: resume.arguments.map Prod.snd
  | .recvWaitForever resume => resume.arguments.map Prod.snd
  | .nifStart modOp funOp arityOp args _ _ => modOp :: funOp :: arityOp :: args

/-- The resume edge a wait row carries is one of its targets. -/
theorem ExtBlock.resume_mem_targets (pc : Nat) (duration : Operand) (timedOut : Nat) (resume : Edge) :
    resume.target ∈ (ExtBlock.recvWait duration timedOut resume).targets pc ∧
      resume.target ∈ (ExtBlock.recvWaitForever resume).targets pc := by
  simp [ExtBlock.targets]

/-- Relocating a row relocates its targets. -/
theorem ExtBlock.targets_relocate (pc : Nat) (relocate : Nat → Nat) (read : Operand → Operand)
    (call : Term → Term) (block : ExtBlock) (keepsNext : relocate (pc + 1) = (relocate pc) + 1) :
    (block.relocate relocate read call).targets (relocate pc) = (block.targets pc).map relocate := by
  cases block <;> simp [ExtBlock.relocate, ExtBlock.targets, Edge.relocate,
    ExceptionTarget.relocate, keepsNext, List.map_map, Function.comp_def]
  case primitive failure => cases failure <;> rfl

inductive Block where
  | prim (body : PrimBlock)
  | control (term : Term)
  | ext (body : ExtBlock)
  deriving Repr

structure Program where
  blocks : Nat → Array Block
  exports : Exports
  atomTable : List String := []
  funs : FunEntries := fun _ _ => none

/-- The runtime's id `id` for the atom `atom` is consistent with the atom table `table`:
either the table has `atom` at `id`, or the table does not mention `atom` and the runtime
interned it past the end of the table (so `id` names no atom of the table). The runtime looks
caller-sensitive builtins up by name; a program need not contain them. -/
def AtomIdAgrees (table : List String) (id : Nat) (atom : String) : Prop :=
  table[id]? = some atom ∨ (atom ∉ table ∧ table.length ≤ id)

/-- An id inside the table that agrees with the runtime's id for `atom` holds `atom`. -/
theorem AtomIdAgrees.get {table : List String} {id : Nat} {atom : String}
    (agrees : AtomIdAgrees table id atom) (inside : id < table.length) :
    table[id]? = some atom := by
  rcases agrees with here | ⟨_, past⟩
  · exact here
  · exact absurd inside (Nat.not_lt.mpr past)

/-- Caller-sensitive runtime dispatch must use the loader names from the
same linked atom namespace as the compiler. -/
def Program.LoaderAtomsAgree (p : Program) (atoms : CallerSensitiveAtoms) : Prop :=
  AtomIdAgrees p.atomTable atoms.erlang "erlang" ∧
    AtomIdAgrees p.atomTable atoms.loadNif "load_nif"

/-- A linked program and its oracle agree on the caller-sensitive builtin.
A reference fragment without names can still run, with cross-module copying
of BIF operations disabled. -/
def Program.RuntimeLinked (p : Program) (runtime : Runtime World) : Prop :=
  p.atomTable = [] ∨ p.LoaderAtomsAgree runtime.atoms

theorem Program.runtimeLinked_of_atoms {p q : Program} {runtime : Runtime World}
    (atoms : q.atomTable = p.atomTable) (linked : p.RuntimeLinked runtime) :
    q.RuntimeLinked runtime := by
  simpa only [Program.RuntimeLinked, Program.LoaderAtomsAgree, atoms] using linked

/-- Bind fresh local definitions to the next block's parameter slots. RHS values
were all evaluated in the previous block; updating the parameter vector can't
change any operand that this primitive reads. -/
def bindResults (params : RegFile) (replacements : List Nat) (defs : List FullVal) :
    Option RegFile :=
  if replacements.length = defs.length then
    some ((replacements.zip defs).foldl (fun vector (slot, value) => vector.write slot value) params)
  else none

def execPrim (runtime : Runtime World) (s : State World) (block : PrimBlock) :
    TracedStep (State World) :=
  match block.args.mapM (Operand.read s.frame.regs) with
  | none => .stuck
  | some args =>
    match block.op.eval runtime s.currentModule s.process args with
    | .malformed => .stuck
    | .values defs process tr =>
      let next := { s with process }
      match bindResults next.frame.regs block.replacements defs with
      | some params => .next tr (next.advance.withRegs params)
      | none => .stuck
    | .failed exception process tr =>
      let next := { s with process }
      let transition := match block.failBlock with
        | some target => jump runtime next target
        | none => next.raise exception
      transition.prepend tr

def execEdge (runtime : Runtime World) (s : State World) (edge : Edge) :
    TracedStep (State World) :=
  match edge.arguments.mapM (fun (dst, operand) =>
      (operand.read s.frame.regs).map (dst, ·)) with
  | none => .stuck
  | some args =>
    let regs := args.foldl (fun regs (dst, value) => regs.write dst value) s.frame.regs
    jump runtime (s.withRegs regs) edge.target

def execTerm (runtime : Runtime World) (p : Program) (s : State World) :
    Term → TracedStep (State World)
  | .branch target => jump runtime s target
  | .condBr condition yes no =>
    match condition.read s.frame.regs with
    | some (.bool value) => execEdge runtime s (if value then yes else no)
    | _ => .stuck
  | .installHandler slot target kind => pushHandler s slot target kind
  | .removeTry slot => tryEnd s slot
  | .landingPad slot => tryCase s slot
  | .raiseTryClause operand =>
    match operand.read s.frame.regs with
    | some value => tryCaseEnd runtime s value
    | none => .stuck
  | .finishCatch slot => catchEnd runtime s slot
  | .throwException cls reason stacktrace =>
    match reason.read s.frame.regs, stacktrace.read s.frame.regs with
    | some reason, some stacktrace => s.raise ⟨cls, reason, stacktrace⟩
    | _, _ => .stuck
  | .callDirect target args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values => callLocal runtime s target values mode
    | none => .stuck
  | .reenterLocal target args =>
    match args.mapM (Operand.read s.frame.regs) with
    | none => .stuck
    | some values =>
      let (trace, next) := s.charge runtime 1
      let frame : Frame := ⟨⟨s.currentModule, target⟩, fun slot => values[slot]?, [], none⟩
      .next trace { next with frame }
  | .callWorker target params args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values =>
      if CallRep.acceptsAll params values then callLocal runtime s target values mode else .stuck
    | none => .stuck
  | .callImport modAtom funAtom args mode =>
    match args.mapM (Operand.read s.frame.regs) with
    | some values => callExt runtime p.exports p.funs s modAtom funAtom values mode
    | none => .stuck
  | .callClosure funOperand args mode =>
    match funOperand.read s.frame.regs, args.mapM (Operand.read s.frame.regs) with
    | some funVal, some values => callFun runtime p.exports p.funs s funVal values mode
    | _, _ => .stuck
  | .callApply modOperand funOperand args mode =>
    match modOperand.read s.frame.regs, funOperand.read s.frame.regs,
          args.mapM (Operand.read s.frame.regs) with
    | some modVal, some funVal, some values => apply runtime p.exports p.funs s modVal funVal values mode
    | _, _, _ => .stuck
  | .recvWait resume timeout =>
    match timeout.read s.frame.regs with
    | some val => waitTimeout runtime s resume val
    | none => .stuck
  | .recvWaitForever resume => waitTimeout runtime s resume (.atom runtime.infinityAtom)
  | .checkReductions cost =>
    let (tr, next) := s.charge runtime cost
    .next tr next.advance
  | .ret operand =>
    match operand.read s.frame.regs with
    | some val => returnValue s val
    | none => .stuck
  | .retMany operands =>
    match operands.mapM (Operand.read s.frame.regs) with
    | some values => returnValues s values
    | none => .stuck

/-- The calls a caught call may run: a call that returns to its caller. -/
def Term.protectable : Term → Bool
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode
  | .callClosure _ _ mode | .callApply _ _ _ mode =>
    match mode with
    | .tail => false
    | _ => true
  | _ => false

/-- The registers a returning call writes in its caller. -/
def Term.callWrites : Term → List Nat
  | .callDirect _ _ mode | .callWorker _ _ _ mode | .callImport _ _ _ mode
  | .callClosure _ _ mode | .callApply _ _ _ mode => mode.writes
  | _ => []

def landingValues (runtime : Runtime World) (kind : HandlerKind) (exc : Exception) : List FullVal :=
  match kind with
  | .tryHandler => [.atom (Beam.classAtom exc.cls), exc.reason, .rawStacktrace exc.cls exc.stacktrace]
  | .catchHandler =>
    [match exc.cls with
    | .throw => exc.reason
    | .exit => .tuple [.atom runtime.exceptionExitAtom, exc.reason]
    | .error => .tuple [.atom runtime.exceptionExitAtom, .tuple [exc.reason, exc.stacktrace]]]

def exceptionEdge (s : State World) (target : Nat) (handler : Handler) (exc : Exception) :
    TracedStep (State World) :=
  let next := s.atPc target
  .next [] { next with frame := { next.frame with caught := some (handler, exc) } }

def execExtPrimitive (runtime : Runtime World) (s : State World)
    (op : ExtPrim) (args : List Operand) (writes : List Nat)
    (fail : State World → Exception → TracedStep (State World)) : TracedStep (State World) :=
  match args.mapM (Operand.read s.frame.regs) with
  | none => .stuck
  | some values =>
    match op.eval runtime s.currentModule s.process values with
    | .malformed => .stuck
    | .values defs process events =>
      match bindResults s.frame.regs writes defs with
      | none => .stuck
      | some regs => .next events { s.advance.withRegs regs with process }
    | .failed exception process events => (fail { s with process } exception).prepend events

/-- The caller's own stack is restored around the call. A callee entered
under the handler leaves a saved caller whose frame no longer holds it: the
continuation records it instead, so `unwind` lands there and a normal return
restores a clean frame. -/
def finishCaughtCall (s : State World) (handler : Handler) :
    TracedStep (State World) → TracedStep (State World)
  | .next events next =>
    let frame : Frame := { next.frame with handlers := [] }
    let mark (saved : Continuation) : Continuation :=
      { saved with frame := { saved.frame with handlers := [] }, callHandler := some handler }
    .next events ⟨frame, next.stack.map mark ++ s.stack, next.process⟩
  | .done events value => .done events value
  -- Not reachable: `caughtCall` only runs `Term.protectable` call terms, and `execTerm` on a
  -- call either enters the callee, finishes a synchronous builtin, faults or is stuck. Only
  -- wait rows (`execWait` / `waitTimeout`) block. Should a blocking call ever be modeled, this
  -- branch must clear the frame's handler and mark the saved callers as `.next` does.
  | .blocked events suspended => .blocked events { suspended with stack := suspended.stack ++ s.stack }
  | .stuck => .stuck

def waitExpires (runtime : Runtime World) (s : State World) (value : FullVal) : Bool :=
  match timeoutValue runtime value with
  | some (some ticks) =>
    if ticks = 0 then true
    else match runtime.waitIn s.process (some ticks) with
      | .timedOut _ => true
      | _ => false
  | _ => false

/-- The timeout an extended wait (`ExtBlock.recvWait`, the form of the extracted `RecvWait`) waits for. It never raises
(`ssa/mod.rs`): a `CheckTimeout` before it raises `timeout_value` for a term the source does not accept. The reference
form `.control (.recvWait ..)`, which no extracted code has, is the source's `waitTimeout` and raises itself. What a wait does with such a term is what beamrt's `timeout_ms`
does, it waits for ever, so no step of a wait depends on the check having run. -/
def waitValue (runtime : Runtime World) (value : FullVal) : FullVal :=
  if (timeoutValue runtime value).isSome then value else .atom runtime.infinityAtom

theorem waitValue_of_valid {runtime : Runtime World} {value : FullVal} {duration : Option Nat}
    (valid : timeoutValue runtime value = some duration) : waitValue runtime value = value := by
  simp [waitValue, valid]

/-- A wait always has a duration: the one the source accepts, else none. -/
theorem timeoutValue_waitValue (runtime : Runtime World) (value : FullVal) :
    timeoutValue runtime (waitValue runtime value) = some (timeoutValue runtime value).join := by
  cases valid : timeoutValue runtime value with
  | none =>
    have forever : waitValue runtime value = .atom runtime.infinityAtom := by simp [waitValue, valid]
    rw [forever]
    simp [timeoutValue]
  | some duration => rw [waitValue_of_valid valid, valid]; rfl

/-- A successful wait takes the resume edge the lowering copied from the
following row, so the step reads no other row of the program. -/
def execWait (runtime : Runtime World) (s : State World)
    (value : FullVal) (timedOut : Option Nat) (resume : Edge) : TracedStep (State World) :=
  match waitTimeout runtime s s.advance.frame.point.pc value with
  | .next trace next =>
    if (timeoutValue runtime value).isNone then .next trace next
    else if waitExpires runtime s value then
      .next trace (next.atPc (timedOut.getD next.frame.point.pc))
    else (execEdge runtime next resume).prepend trace
  | other => other

/-- The `false` a `nif_start` query writes when no NIF is loaded, in its destination's
representation. -/
def nifFalse (boxed : Bool) : FullVal := if boxed then .atom atomFalse else .bool false

def execNifStart (runtime : Runtime World) (s : State World) (modOp funOp arityOp : Operand)
    (args : List Operand) (writes : List Nat) (boxed : Bool) : TracedStep (State World) :=
  match modOp.read s.frame.regs, funOp.read s.frame.regs, arityOp.read s.frame.regs with
  | some modVal, some funVal, some arityVal =>
    if nifLoadedAt runtime s.process.world modVal funVal arityVal then
      -- Modeling premise (as `caughtCall`): the lifter emits the query only outside handler
      -- regions (`lift.rs` `lift_nif_start`), so the frame has no handler; otherwise stuck.
      if s.frame.handlers.isEmpty then
        match nifTarget modVal funVal, args.mapM (Operand.read s.frame.regs) with
        | some (modAtom, funAtom), some values => nifCall runtime s modAtom funAtom values
        | _, _ => .stuck
      else .stuck
    else
      match bindResults s.frame.regs writes (writes.map fun _ => nifFalse boxed) with
      | some regs => .next [] (s.advance.withRegs regs)
      | none => .stuck
  | _, _, _ => .stuck

def execExt (runtime : Runtime World) (p : Program) (s : State World) : ExtBlock → TracedStep (State World)
  | .primitive op args writes failure =>
    execExtPrimitive runtime s op args writes fun next exc =>
      match failure with
      | some target => jump runtime next target
      | none => next.raise exc
  | .caughtPrimitive op args writes handler =>
    execExtPrimitive runtime s op args writes fun next exc =>
      exceptionEdge next handler.pc handler.handler exc
  | .caughtCall call handler =>
    -- Modeling premise: frame handlers and explicit exception edges are not mixed. A protected
    -- call row runs only in a frame without installed handlers (the lifter's `exc_edge` form
    -- never nests under `installHandler`); otherwise the row is stuck.
    if !s.frame.handlers.isEmpty || !call.protectable then .stuck else
      finishCaughtCall s handler.handler (execTerm runtime p
        { s with frame := { s.frame with handlers := [handler.handler] }, stack := [] } call)
  | .select kind operand cases fallback =>
    match operand.read s.frame.regs with
    | none => .stuck
    | some value => execEdge runtime s (selectDestination kind value cases fallback)
  | .recvPeek message flag =>
    let process := runtime.lookIn s.process
    let peeked := process.mailbox.peek
    -- An empty mailbox writes no value: the runtime returns THE_NON_VALUE.
    let regs : RegFile := fun slot =>
      if message = slot then peeked.map (·.value) else s.frame.regs slot
    .next [] { s.advance.withRegs (regs.write flag (.bool peeked.isSome)) with
      process := { process with mailbox := process.mailbox.setPeeked peeked } }
  | .recvWait duration timedOut resume =>
    match duration.read s.frame.regs with
    | some value => execWait runtime s (waitValue runtime value) (some timedOut) resume
    | none => .stuck
  | .recvWaitForever resume => execWait runtime s (.atom runtime.infinityAtom) none resume
  | .nifStart modOp funOp arityOp args writes boxed =>
    execNifStart runtime s modOp funOp arityOp args writes boxed
  | .landing kind writes =>
    match s.frame.caught with
    | some (handler, exc) =>
      if handler.kind = kind then
        match bindResults s.frame.regs writes (landingValues runtime kind exc) with
        | some regs => .next [] { s.advance with frame := { s.advance.frame with regs, caught := none } }
        | none => .stuck
      else .stuck
    | none => .stuck

/-- Control transfers read only the export and closure tables of the program. -/
theorem execTerm_congr (runtime : Runtime World) {p q : Program} (s : State World) (term : Term)
    (exports : p.exports = q.exports) (funs : p.funs = q.funs) :
    execTerm runtime p s term = execTerm runtime q s term := by
  cases term <;> simp only [execTerm, exports, funs]

/-- Extended rows read no other row of the program. -/
theorem execExt_congr (runtime : Runtime World) {p q : Program} (s : State World) (block : ExtBlock)
    (exports : p.exports = q.exports) (funs : p.funs = q.funs) :
    execExt runtime p s block = execExt runtime q s block := by
  cases block <;> simp only [execExt, execTerm_congr runtime _ _ exports funs]

/-- A loaded NIF's call is the `callApply` of `M:F` on constants in tail position, in a program
whose export table resolves every key to a builtin: facts proved for `execTerm`'s `callApply`
carry over to `nif_start` rows. -/
theorem nifCall_eq_execTerm (runtime : Runtime World) (p : Program) (s : State World)
    (modAtom funAtom : Nat) (values : List FullVal) :
    nifCall runtime s modAtom funAtom values =
      execTerm runtime { p with exports := nifExports, funs := nifFuns } s
        (.callApply (.constant (.atom modAtom)) (.constant (.atom funAtom))
          (values.map .constant) .tail) := by
  have reads : (values.map Operand.constant).mapM (Operand.read s.frame.regs) = some values := by
    induction values with
    | nil => rfl
    | cons v vs ih => simp [List.mapM_cons, Operand.read, ih]
  simp only [execTerm, Operand.read, reads, nifCall]

/-- A `nif_start` row that continues: no NIF was loaded and it wrote `false` and moved to the next
row, or the loaded NIF's call continued (`nifCall_shrinks`). -/
theorem execNifStart_next {runtime : Runtime World} {s t : State World}
    {modOp funOp arityOp : Operand} {args : List Operand} {writes : List Nat} {boxed : Bool}
    {trace : Trace} (run : execNifStart runtime s modOp funOp arityOp args writes boxed = .next trace t) :
    (trace = [] ∧ ∃ regs, bindResults s.frame.regs writes (writes.map fun _ => nifFalse boxed) =
        some regs ∧ t = s.advance.withRegs regs) ∨
      s.frame.handlers = [] ∧
        ∃ modAtom funAtom values, nifCall runtime s modAtom funAtom values = .next trace t := by
  unfold execNifStart at run
  split at run
  · split at run
    · split at run
      · rename_i empty
        split at run
        · exact .inr ⟨List.isEmpty_iff.mp empty, _, _, _, run⟩
        · cases run
      · cases run
    · split at run
      · rename_i regs bound
        simp only [TracedStep.next.injEq] at run
        obtain ⟨rfl, rfl⟩ := run
        exact .inl ⟨rfl, regs, bound, rfl⟩
      · cases run
  · cases run

def exec (runtime : Runtime World) (p : Program) (s : State World) :
    Block → TracedStep (State World)
  | .prim block => execPrim runtime s block
  | .control term => execTerm runtime p s term
  | .ext block => execExt runtime p s block

def step (runtime : Runtime World) (p : Program) (s : State World) : TracedStep (State World) :=
  match (p.blocks s.currentModule)[s.frame.point.pc]? with
  | none => .stuck
  | some block => exec runtime p s block

end BeamcProofs.Spec.FullSsa
