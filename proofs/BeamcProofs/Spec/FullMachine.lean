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

/-! ### `erlang:apply/2,3` (R2c-b, APPLY-ERLANG-STUB)

beamrt `resolve_call` (`exports.rs`) unwraps `erlang:apply/2,3` before the export table is read,
one level at a time (no reduction of its own: the call into `apply` was charged), and resolves the
new target again. The source does the same in `invokeExport`, before `invokeResolved` (the
export-table lookup, unchanged). Model clause (R-RT-ApplyMfaPacked, `TCB.jsonl`): no NIF is
installed for `erlang:apply/2,3`, so beamrt's NIF lookup (before `is_apply`) never takes them. -/

/-- A proper Erlang list as a Lean list; an improper list or a non-list is `none`. -/
def _root_.BeamcProofs.Spec.FullVal.properList? : FullVal → Option (List FullVal)
  | .nil => some []
  | .cons hd tl => tl.properList?.map (hd :: ·)
  | _ => none

/-- The number of leading cons cells of a value (the cells `apply` walks before it meets the
tail; `Eterm::proper_list_len` stops counting at `APPLY_MAX_REGS`, so only `≥ 1024` matters). -/
def _root_.BeamcProofs.Spec.FullVal.consCells : FullVal → Nat
  | .cons _ tl => tl.consCells + 1
  | _ => 0

theorem _root_.BeamcProofs.Spec.FullVal.properList?_sizeOf :
    ∀ (v : FullVal) (xs : List FullVal), v.properList? = some xs → sizeOf xs = sizeOf v
  | .nil, xs, h => by
    simp only [FullVal.properList?, Option.some.injEq] at h
    subst h; rfl
  | .cons hd tl, xs, h => by
    simp only [FullVal.properList?, Option.map_eq_some_iff] at h
    obtain ⟨xs', h', rfl⟩ := h
    have := FullVal.properList?_sizeOf tl xs' h'
    simp only [List.cons.sizeOf_spec, FullVal.cons.sizeOf_spec]
    omega
  | .int _, _, h | .floatBits _, _, h | .atom _, _, h | .tuple _, _, h | .bitstring _, _, h
  | .map _, _, h | .fn _ _, _, h | .record _ _ _ _, _, h | .pid _, _, h | .port _, _, h
  | .ref _, _, h | .matchCtx _, _, h | .rawStacktrace _ _, _, h | .i64 _, _, h | .f64 _, _, h
  | .bool _, _, h => by simp [FullVal.properList?] at h

/-- `erlang:apply/2,3` by name over the linked atom table (`Runtime.atomNames`, as `pureBif`
reads it). -/
def _root_.BeamcProofs.Spec.Runtime.isApply (runtime : Runtime World) (modAtom funAtom arity : Nat) : Bool :=
  runtime.atomNames[modAtom]? == some "erlang" && runtime.atomNames[funAtom]? == some "apply" &&
    (arity == 2 || arity == 3)

/-- `isApply` is `false` off the names `erlang`, `apply` and arities 2 and 3 of a table the
runtime's atom names agree with. -/
theorem _root_.BeamcProofs.Spec.Runtime.isApply_false_of_names {runtime : Runtime World}
    {names : List String} (agree : runtime.atomNames = names) {m f n : Nat}
    (off : ¬ (names[m]? = some "erlang" ∧ names[f]? = some "apply" ∧ (n = 2 ∨ n = 3))) :
    runtime.isApply m f n = false := by
  unfold Runtime.isApply
  rw [agree]
  cases h : (names[m]? == some "erlang" && names[f]? == some "apply" && (n == 2 || n == 3))
  · rfl
  · exfalso
    apply off
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- **A local fun the image has no code for** (SAFEFROM-ORACLE-STUCK C4): no entry at
`(modAtom, index)` in the closure table, or one of another signature. Such a fun reaches a process
only from an oracle answer (an ETF-decoded term, a message). As beamrt's `resolve_local_fun`
(`crates/beamrt/src/exports.rs:1866-1898`, after its arity check, which the callers make first):
more than `CTX_X_MAX_ARGS` (256) arguments and captures raise `system_limit`; otherwise, as OTP 29
`error_handler:undefined_lambda/3`, `{badfun, F}` if the fun's module is loaded
(`Runtime.moduleLoaded`, R-RT-MODLOADED) and `error:undef` if it is not. beamrt pushes the frame
`{F, Args, []}` with `undef`; the model keeps no stack trace, as every other `undef` here
(`invokeResolved`'s `.undefined` arm), so the third component is `.nil`. beamrt checks the 256 bound
before the code lookup, so a resolved fun would raise `system_limit` too past it; the resolved branch
omits the check because no fun of a certified image reaches it: a FunT entry's arity is at most 255
(`DecodeProj.funs_arity_small_of_decoded`), and a resolved fun's arguments and captures are its
signature, `(arity - num_free, num_free)`. -/
def unresolvedLocalExc (runtime : Runtime World) (funVal : FullVal) (modAtom : Nat)
    (args captures : List FullVal) : Exception :=
  if 256 < args.length + captures.length then ⟨.error, .atom atomSystemLimit, .nil⟩
  else if runtime.moduleLoaded modAtom then ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩
  else ⟨.error, .atom atomUndef, .nil⟩

/-- **A legacy fun called** (`callFun`, `apply/2`): beamrt has no legacy-fun code and raises
`{badfun, F}`, as OTP 29 (legacy funs are no longer created, SAFEFROM-ORACLE-STUCK C4). -/
def legacyFunExc (funVal : FullVal) : Exception :=
  ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩

/-- What a call of `M:F(Args)` resolves to after the apply unwrapping, with the events and
reductions of the unwrapped levels. -/
inductive Unwrapped where
  /-- An `M:F(Args)` that is not `erlang:apply/2,3`: look it up. -/
  | call (modAtom funAtom : Nat) (args : List FullVal) (evs : Trace) (cost : Nat)
  /-- `apply(Fun, As)` with a local fun: enter it as a fun call does. -/
  | localFun (funVal : FullVal) (modAtom index arity : Nat) (captures args : List FullVal)
      (evs : Trace) (cost : Nat)
  | raise (exc : Exception) (evs : Trace) (cost : Nat)

/-- Prefix the events and reductions of an outer level. -/
def Unwrapped.after (evs : Trace) (cost : Nat) : Unwrapped → Unwrapped
  | .call m f a e c => .call m f a (evs ++ e) (cost + c)
  | .localFun fv m i n caps a e c => .localFun fv m i n caps a (evs ++ e) (cost + c)
  | .raise x e c => .raise x (evs ++ e) (cost + c)

/-- beamrt's unwrapping of `erlang:apply/2,3`, as OTP 29.1.2 (`beam_common.c` `apply`,
`apply_fun`; APPLY-OTP-DIVERGENCE D1 / D2, #1884). An improper argument list is `badarg`. A list of
256 to 1023 arguments fits no function (`MAX_ARG` 255): `apply/3` is `undef` (after `badarg` for a
non-atom `M` or `F`), `apply/2` is `badarity` for a fun and `badfun` otherwise; 1024 or more is
`system_limit` (`MAX_REG`). No level costs a reduction (the call into `apply` was charged).
`isApply` says which names are `erlang:apply/2,3`: the runtime's (`unwrapApply`), or a machine
program's (`MachEv.Prog.isApply`, `RowSem.applyMfa`). -/
def unwrapApplyBy (isApply : Nat → Nat → Nat → Bool) (modAtom funAtom : Nat) (args : List FullVal) :
    Unwrapped :=
  if isApply modAtom funAtom args.length then
    match args with
    | [modVal, funVal, argsVal] =>
      match h : argsVal.properList? with
      | some xs =>
        match modVal, funVal with
        | .atom m, .atom f =>
          if xs.length < 256 then (unwrapApplyBy isApply m f xs).after [.evApply m f xs] 0
          else if xs.length < 1024 then .raise ⟨.error, .atom atomUndef, .nil⟩ [] 0
          else .raise ⟨.error, .atom atomSystemLimit, .nil⟩ [] 0
        | _, _ => .raise badarg [] 0
      | none =>
        -- An improper list: `badarg`, unless `apply` walked `MAX_REG` cells first (`system_limit`,
        -- after `badarg` for a non-atom `M` / `F`, as `resolve_call`'s `bad_mfa`).
        match modVal, funVal with
        | .atom _, .atom _ =>
          if 1024 ≤ argsVal.consCells then .raise ⟨.error, .atom atomSystemLimit, .nil⟩ [] 0
          else .raise badarg [] 0
        | _, _ => .raise badarg [] 0
    | [funVal, argsVal] =>
      match h : argsVal.properList? with
      | some xs =>
        if xs.length < 256 then
          match funVal with
          | .fn (.exported m f arity) _ =>
            if xs.length = arity then (unwrapApplyBy isApply m f xs).after [.evApply m f xs] 0
            else .raise ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, argsVal]], .nil⟩ [] 0
          | .fn (.local m index arity) captures =>
            .localFun funVal m index arity captures xs [.evFunCall (.local m index arity) xs] 0
          | .fn (.legacy _) _ => .raise (legacyFunExc funVal) [] 0
          | _ => .raise ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩ [] 0
        else if xs.length < 1024 then
          match funVal with
          | .fn _ _ => .raise ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, argsVal]], .nil⟩ [] 0
          | _ => .raise ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩ [] 0
        else .raise ⟨.error, .atom atomSystemLimit, .nil⟩ [] 0
      | none =>
        if 1024 ≤ argsVal.consCells then .raise ⟨.error, .atom atomSystemLimit, .nil⟩ [] 0
        else .raise badarg [] 0
    | _ => .call modAtom funAtom args [] 0
  else .call modAtom funAtom args [] 0
termination_by sizeOf args
decreasing_by
  all_goals
    have := FullVal.properList?_sizeOf _ _ h
    simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec]
    omega

/-- The unwrapping of the source machine: by the runtime's atom names (`Runtime.isApply`). -/
def unwrapApply (runtime : Runtime World) (modAtom funAtom : Nat) (args : List FullVal) :
    Unwrapped :=
  unwrapApplyBy runtime.isApply modAtom funAtom args

/-- One level of `unwrapApply`. -/
theorem unwrapApply_eq (runtime : Runtime World) (modAtom funAtom : Nat) (args : List FullVal) :
    unwrapApply runtime modAtom funAtom args =
    if runtime.isApply modAtom funAtom args.length then
      match args with
      | [modVal, funVal, argsVal] =>
        match _h : argsVal.properList? with
        | some xs =>
          match modVal, funVal with
          | .atom m, .atom f =>
            if xs.length < 256 then (unwrapApply runtime m f xs).after [.evApply m f xs] 0
            else if xs.length < 1024 then .raise ⟨.error, .atom atomUndef, .nil⟩ [] 0
            else .raise ⟨.error, .atom atomSystemLimit, .nil⟩ [] 0
          | _, _ => .raise badarg [] 0
        | none =>
          -- An improper list: `badarg`, unless `apply` walked `MAX_REG` cells first (`system_limit`,
          -- after `badarg` for a non-atom `M` / `F`, as `resolve_call`'s `bad_mfa`).
          match modVal, funVal with
          | .atom _, .atom _ =>
            if 1024 ≤ argsVal.consCells then .raise ⟨.error, .atom atomSystemLimit, .nil⟩ [] 0
            else .raise badarg [] 0
          | _, _ => .raise badarg [] 0
      | [funVal, argsVal] =>
        match _h : argsVal.properList? with
        | some xs =>
          if xs.length < 256 then
            match funVal with
            | .fn (.exported m f arity) _ =>
              if xs.length = arity then (unwrapApply runtime m f xs).after [.evApply m f xs] 0
              else .raise ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, argsVal]], .nil⟩ [] 0
            | .fn (.local m index arity) captures =>
              .localFun funVal m index arity captures xs [.evFunCall (.local m index arity) xs] 0
            | .fn (.legacy _) _ => .raise (legacyFunExc funVal) [] 0
            | _ => .raise ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩ [] 0
          else if xs.length < 1024 then
            match funVal with
            | .fn _ _ => .raise ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, argsVal]], .nil⟩ [] 0
            | _ => .raise ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩ [] 0
          else .raise ⟨.error, .atom atomSystemLimit, .nil⟩ [] 0
        | none =>
          if 1024 ≤ argsVal.consCells then .raise ⟨.error, .atom atomSystemLimit, .nil⟩ [] 0
          else .raise badarg [] 0
      | _ => .call modAtom funAtom args [] 0
    else .call modAtom funAtom args [] 0
  := by
  unfold unwrapApply
  rw [unwrapApplyBy.eq_def]

/-- An event of an unwrapped level: `evApply` (`apply/3`, an exported fun of `apply/2`) or
`evFunCall` (a local fun of `apply/2`). -/
def _root_.BeamcProofs.Spec.Event.IsUnwrap : Event → Prop
  | .evApply .. | .evFunCall .. => True
  | _ => False

/-- The events an unwrapping emits. -/
def Unwrapped.events : Unwrapped → Trace
  | .call _ _ _ evs _ | .localFun _ _ _ _ _ _ evs _ | .raise _ evs _ => evs

theorem Unwrapped.events_after (evs : Trace) (cost : Nat) (u : Unwrapped)
    (h : ∀ e ∈ evs, e.IsUnwrap) (hu : ∀ e ∈ u.events, e.IsUnwrap) :
    ∀ e ∈ (u.after evs cost).events, e.IsUnwrap := by
  cases u <;> simp only [Unwrapped.after, Unwrapped.events, List.mem_append] at hu ⊢ <;>
    first | (intro e he; cases he with | inl h' => exact h e h' | inr h' => exact hu e h') |
      (intro e he; cases he)

/-- **Only `evApply` / `evFunCall` events** come out of `erlang:apply/2,3` unwrapping (no
return, exit or BIF event). -/
theorem unwrapApplyBy_events (isApply : Nat → Nat → Nat → Bool) (modAtom funAtom : Nat)
    (args : List FullVal) :
    ∀ e ∈ (unwrapApplyBy isApply modAtom funAtom args).events, e.IsUnwrap := by
  fun_induction unwrapApplyBy isApply modAtom funAtom args
  all_goals first
    | exact Unwrapped.events_after _ _ _ (by simp [Event.IsUnwrap]) ‹_›
    | simp [Unwrapped.events, Event.IsUnwrap]

theorem unwrapApply_events (runtime : Runtime World) (modAtom funAtom : Nat) (args : List FullVal) :
    ∀ e ∈ (unwrapApply runtime modAtom funAtom args).events, e.IsUnwrap :=
  unwrapApplyBy_events runtime.isApply modAtom funAtom args

/-- A call of `M:F(Args)` that is not `erlang:apply/2,3`: the export table at `(M, F, N)`. -/
def invokeResolved (runtime : Runtime World) (exports : Exports) (s : State World)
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

/-- Entering a local fun with its arguments (`callFun`'s local arm; `apply(Fun, As)`). A fun with
no entry of its signature in the image raises `unresolvedLocalExc`. -/
def enterLocalFun (runtime : Runtime World) (funs : FunEntries) (s : State World) (funVal : FullVal)
    (modAtom index arity : Nat) (captures args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  if args.length ≠ arity then
    s.raise ⟨.error, .tuple [.atom atomBadarity, .tuple [funVal, args.foldr FullVal.cons .nil]], .nil⟩
  else match funs modAtom index with
    | some entry =>
      if entry.signature = ⟨arity, captures.length⟩ then
        enterCall s ⟨modAtom, entry.pc⟩ (args ++ captures) mode
      else s.raise (unresolvedLocalExc runtime funVal modAtom args captures)
    | none => s.raise (unresolvedLocalExc runtime funVal modAtom args captures)

/-- A call of `M:F(Args)`: `erlang:apply/2,3` unwrapped first (`unwrapApply`), then the
export table (`invokeResolved`). -/
def invokeExport (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  if runtime.isApply modAtom funAtom args.length then
    match unwrapApply runtime modAtom funAtom args with
    | .call m f xs evs cost =>
      let (tr, next) := s.charge runtime cost
      TracedStep.prepend tr <| TracedStep.prepend evs <| invokeResolved runtime exports next m f xs mode
    | .localFun funVal m index arity captures xs evs cost =>
      let (tr, next) := s.charge runtime cost
      TracedStep.prepend tr <| TracedStep.prepend evs <|
        enterLocalFun runtime funs next funVal m index arity captures xs mode
    | .raise exc evs cost =>
      let (tr, next) := s.charge runtime cost
      TracedStep.prepend tr <| TracedStep.prepend evs <| next.raise exc
  else invokeResolved runtime exports s modAtom funAtom args mode

/-- **`invokeExport` of `erlang:apply/2,3`, unfolded**: the unwrapped levels' charge and events,
then the unwrapped call resolved (`invokeResolved`), a local fun entered (`enterLocalFun`) or a
raise, from the state the unwrapped levels charged. The shared shape every pass simulation
proves its apply branch from (`APPLY-VIA-CALLFUN`, Bsm/Unbox ruling B). -/
theorem invokeExport_of_apply (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) {modAtom funAtom : Nat} {args : List FullVal} (mode : CallMode)
    (h : runtime.isApply modAtom funAtom args.length = true) :
    invokeExport runtime exports funs s modAtom funAtom args mode =
      match unwrapApply runtime modAtom funAtom args with
      | .call m f xs evs cost =>
        TracedStep.prepend (s.charge runtime cost).1 <| TracedStep.prepend evs <|
          invokeResolved runtime exports (s.charge runtime cost).2 m f xs mode
      | .localFun funVal m index arity captures xs evs cost =>
        TracedStep.prepend (s.charge runtime cost).1 <| TracedStep.prepend evs <|
          enterLocalFun runtime funs (s.charge runtime cost).2 funVal m index arity captures xs mode
      | .raise exc evs cost =>
        TracedStep.prepend (s.charge runtime cost).1 <| TracedStep.prepend evs <|
          (s.charge runtime cost).2.raise exc := by
  simp only [invokeExport, h, ↓reduceIte]

theorem invokeExport_of_not_apply (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) {modAtom funAtom : Nat} {args : List FullVal} (mode : CallMode)
    (h : runtime.isApply modAtom funAtom args.length = false) :
    invokeExport runtime exports funs s modAtom funAtom args mode =
      invokeResolved runtime exports s modAtom funAtom args mode := by
  simp only [invokeExport, h, Bool.false_eq_true, ↓reduceIte]

def callExt (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  let (tr, next) := s.charge runtime 1
  (invokeExport runtime exports funs next modAtom funAtom args mode).prepend tr

def apply (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (modVal funVal : FullVal) (args : List FullVal) (mode : CallMode) :
    TracedStep (State World) :=
  let (tr, next) := s.charge runtime 1
  TracedStep.prepend tr <| match modVal, funVal with
  | .atom modAtom, .atom funAtom =>
    (invokeExport runtime exports funs next modAtom funAtom args mode).prepend [.evApply modAtom funAtom args]
  | _, _ => next.raise badarg

/-- The export table of a call that reaches a loaded NIF: every key is a builtin, so the call
is the `invokeBif` request `M:F(Args)` (`TCB-ORACLE`, R-RT-NIF). -/
def nifExports : Exports := fun _ _ _ => .builtin

/-- The closure table of a loaded NIF's call: none. A NIF is never `erlang:apply/2,3` (model
clause, R-RT-ApplyMfaPacked), so the call never unwraps an `apply` of a local fun; were it to,
the source is stuck there. -/
def nifFuns : FunEntries := fun _ _ => none

/-- **A `-nifs` stub whose NIF is loaded** (`nif_start` of `M:F/A`): OTP's loader replaces the
function's code by the NIF, so entering it runs `M:F(Args)` on the stub's arguments and returns
to the stub's caller. It is the `apply` of `M:F` that reaches a builtin, in tail position: one
reduction, `evApply`, then the `invokeBif` request and its `evBif` (beamc's stub tail-calls
`beamrt_apply_mfa`, which runs a loaded NIF first). -/
def nifCall (runtime : Runtime World) (s : State World) (modAtom funAtom : Nat)
    (args : List FullVal) : TracedStep (State World) :=
  apply runtime nifExports nifFuns s (.atom modAtom) (.atom funAtom) args .tail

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
          else next.raise (unresolvedLocalExc runtime funVal modAtom args captures)
        | none => next.raise (unresolvedLocalExc runtime funVal modAtom args captures)
    | .exported modAtom funAtom arity =>
      if args.length = arity then invokeExport runtime exports funs next modAtom funAtom args mode
      else badArity
    | .legacy _ => next.raise (legacyFunExc funVal)
  | _ => next.raise ⟨.error, .tuple [.atom atomBadfun, funVal], .nil⟩

def timeoutValue (runtime : Runtime World) : FullVal → Option (Option Nat)
  | .atom a => if a = runtime.infinityAtom then some none else none
  | .int t => if 0 ≤ t ∧ t ≤ 0xFFFF_FFFF then some (some t.toNat) else none
  | _ => none

/-- `wait_timeout` / `wait` (OTP 29.1.2 `beam_emu` `i_wait_timeout` + `wait`): arm the timer and
suspend until a new message or the timeout. A message is new when it came after the scan found no more
or, where no such scan came before (a clauseless `receive after T`: `{label,L}. {wait_timeout,{f,L},T}`,
`timer:sleep/1`), after the wait began; one that was there before, examined or not, does not end the
wait (`Runtime.waitIn`; OTP 29.1.2 by `e2e_recv_wake`). -/
def waitTimeout (runtime : Runtime World) (s : State World) (resume : Nat) (timeout : FullVal) :
    TracedStep (State World) :=
  match timeoutValue runtime timeout with
  -- The scan ends here too: the next `receive` starts from the first message, as after a timeout.
  | none => { s with process := { s.process with mailbox := s.process.mailbox.reset } }.raise
      ⟨.error, .atom runtime.timeoutValueAtom, .nil⟩
  | some duration =>
    if duration = some 0 then
      .next [] { s.advance with process := { s.process with mailbox := s.process.mailbox.reset } }
    else
      match runtime.waitIn s.process duration with
      | .arrived process => (jump runtime { s with process } resume).prepend [.evYield]
      | .timedOut process => .next [.evYield] { s.advance with process }
      | .blocked process => .blocked [.evYield] { s with process }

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
    (h : invokeResolved runtime exports s m n args mode = .next tr s') :
    let next := { s with process := (runtime.callBif s.process s.currentModule m n args).2.1 }
    (∃ val,
      (mode = .tail ∧ ∃ tr1, returnValue next val = .next tr1 s') ∨
      (∃ dst, mode = .keep dst ∧ s' = next.advance.withRegs (next.frame.regs.write dst val)) ∨
      (∃ dst, mode = .keepMany [dst] ∧ s' = next.advance.withRegs (next.frame.regs.write dst val))) ∨
    (∃ exc tr1, next.raise exc = .next tr1 s') := by
  unfold invokeResolved at h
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

theorem plain_invokeResolved (runtime : Runtime World) (exports : Exports) (s : State World)
    (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode) (plain : Plain s.stack) :
    PlainResult (invokeResolved runtime exports s modAtom funAtom args mode) := by
  unfold invokeResolved
  split
  · exact plain_enterCall s _ args mode plain
  · split
    rw [PlainResult.prepend]
    split
    · exact plain_returnCall _ mode _ plain
    · exact plain_raise { s with process := _ } _ plain
  · exact plain_raise s _ plain

theorem plain_enterLocalFun (runtime : Runtime World) (funs : FunEntries) (s : State World)
    (funVal : FullVal) (modAtom index arity : Nat) (captures args : List FullVal) (mode : CallMode)
    (plain : Plain s.stack) :
    PlainResult (enterLocalFun runtime funs s funVal modAtom index arity captures args mode) := by
  unfold enterLocalFun
  split
  · exact plain_raise s _ plain
  · split
    · split
      · exact plain_enterCall s _ _ mode plain
      · exact plain_raise s _ plain
    · exact plain_raise s _ plain

theorem plain_invokeExport (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode)
    (plain : Plain s.stack) :
    PlainResult (invokeExport runtime exports funs s modAtom funAtom args mode) := by
  unfold invokeExport
  split
  · split
    all_goals first
      | trivial
      | (split
         rename_i tr next charged
         have stack : next.stack = s.stack := by
           have := congrArg (fun p => p.2.stack) charged
           simp only [plain_charge] at this
           exact this.symm
         rw [PlainResult.prepend, PlainResult.prepend]
         first
           | exact plain_invokeResolved runtime exports next _ _ _ mode (stack ▸ plain)
           | exact plain_enterLocalFun runtime funs next _ _ _ _ _ _ mode (stack ▸ plain)
           | exact plain_raise next _ (stack ▸ plain))
  · exact plain_invokeResolved runtime exports s _ _ args mode plain

theorem plain_callExt (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (modAtom funAtom : Nat) (args : List FullVal) (mode : CallMode)
    (plain : Plain s.stack) :
    PlainResult (callExt runtime exports funs s modAtom funAtom args mode) := by
  unfold callExt
  split
  rename_i tr next charged
  have stack : next.stack = s.stack := by
    have := plain_charge runtime s 1
    rw [charged] at this
    exact this
  rw [PlainResult.prepend]
  exact plain_invokeExport runtime exports funs next modAtom funAtom args mode (stack ▸ plain)

theorem plain_apply (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (modVal funVal : FullVal) (args : List FullVal) (mode : CallMode)
    (plain : Plain s.stack) :
    PlainResult (apply runtime exports funs s modVal funVal args mode) := by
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
    exact plain_invokeExport runtime exports funs next _ _ args mode (stack ▸ plain)
  · exact plain_raise next _ (stack ▸ plain)

theorem plain_nifCall (runtime : Runtime World) (s : State World) (modAtom funAtom : Nat)
    (args : List FullVal) (plain : Plain s.stack) :
    PlainResult (nifCall runtime s modAtom funAtom args) :=
  plain_apply runtime nifExports nifFuns s _ _ args .tail plain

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
          · exact plain_raise next _ plain'
        · exact plain_raise next _ plain'
    · split
      · exact plain_invokeExport runtime exports funs next _ _ args mode plain'
      · exact plain_raise next _ plain'
    · exact plain_raise next _ plain'
  · exact plain_raise next _ plain'

theorem plain_waitTimeout (runtime : Runtime World) (s : State World) (resume : Nat)
    (timeout : FullVal) (plain : Plain s.stack) :
    PlainResult (waitTimeout runtime s resume timeout) := by
  unfold waitTimeout
  split
  · exact plain_raise _ _ plain
  · split
    · exact plain
    · split
      · rw [PlainResult.prepend]
        exact plain_jump runtime _ resume plain
      · exact plain
      · exact plain

end BeamcProofs.Spec.FullMachine
