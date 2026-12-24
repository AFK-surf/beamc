import BeamcProofs.Spec.PureBif

namespace BeamcProofs.Spec

structure Message where
  id : Nat
  priority : Bool
  value : FullVal
  deriving Repr

structure ReceiveMarker where
  id : Nat
  after : Nat
  reference : Option EntityId := none
  deriving Repr

/-- The two thresholds delimit the scan in the priority and ordinary queues independently,
even after previously seen messages are deleted. -/
structure Mailbox where
  messages : List Message := []
  nextMessage : Nat := 0
  nextMarker : Nat := 0
  priorityCursor : Nat := 0
  ordinaryCursor : Nat := 0
  peeked : Option Message := none
  markers : List ReceiveMarker := []
  deriving Repr

namespace Mailbox

/-- An arrival is appended and moves nothing else, whichever its lane (beamrt `MsgQueue::push`): its
id is past both cursors, so the scan reaches it, and the peeked message stays the peeked one. -/
def enqueue (mb : Mailbox) (priority : Bool) (value : FullVal) : Mailbox :=
  { mb with
    messages := mb.messages ++ [⟨mb.nextMessage, priority, value⟩]
    nextMessage := mb.nextMessage + 1 }

def peek (mb : Mailbox) : Option Message :=
  (mb.messages.find? fun m => m.priority && m.id ≥ mb.priorityCursor).orElse fun _ =>
    mb.messages.find? fun m => !m.priority && m.id ≥ mb.ordinaryCursor

def advance (mb : Mailbox) : Mailbox :=
  match mb.peeked with
  | none => mb
  | some msg =>
    if msg.priority then { mb with priorityCursor := msg.id + 1, peeked := none }
    else { mb with ordinaryCursor := msg.id + 1, peeked := none }

def reset (mb : Mailbox) : Mailbox :=
  { mb with priorityCursor := 0, ordinaryCursor := 0, peeked := none }

def remove (mb : Mailbox) : Option (FullVal × Mailbox) := do
  let msg ← mb.peeked
  return (msg.value, { mb.reset with messages := mb.messages.filter (·.id != msg.id) })

def reserve (mb : Mailbox) (slots : Nat) : Nat × Mailbox :=
  let markers := mb.markers ++ [⟨mb.nextMarker, mb.nextMessage, none⟩]
  (mb.nextMarker, { mb with nextMarker := mb.nextMarker + 1,
                            markers := markers.drop (markers.length - slots) })

def bind (mb : Mailbox) (id : Nat) (ref : EntityId) : Mailbox :=
  { mb with markers := mb.markers.map fun m =>
      if m.id = id then { m with reference := some ref } else m }

def useMarker (mb : Mailbox) (ref : EntityId) : Mailbox :=
  match mb.markers.find? (·.reference == some ref) with
  | none => mb
  | some marker =>
    { mb with priorityCursor := marker.after, ordinaryCursor := marker.after, peeked := none }

def clearMarker (mb : Mailbox) (ref : EntityId) : Mailbox :=
  { mb with markers := mb.markers.eraseP (·.reference == some ref) }

theorem peek_priority {mb : Mailbox} {msg : Message}
    (h : mb.messages.find? (fun m => m.priority && m.id ≥ mb.priorityCursor) = some msg) :
    mb.peek = some msg := by
  simp [peek, h]

end Mailbox

structure Process (World : Type) where
  pid : EntityId
  reds : Nat
  heap : FullHeap
  mailbox : Mailbox
  world : World

inductive WaitOutcome where
  | arrived (messages : List (Bool × FullVal))
  | timedOut
  | blocked
  deriving Repr

/-- F2 step 6 (spawn row; design `f2-step6`, P1 shape review 12-16): the target of an admitted
spawn request (`R-RT-SPAWN`, the spawn family K2 admits in `RT_ENTRIES`). Only an `{M, F, A}`
target: a fun target (including `M:F/0` given as a fun) starts at a fun entry and is
`BOOT-CLOSURE`. The request itself is an ordinary `invokeBif` (`Runtime.bifStep`, one `evBif`);
beamrt runs it as `spawn_common` → `scheduler::spawn_compiled` (`exports.rs:2370`,
`scheduler.rs:3181`). -/
structure SpawnTarget where
  /-- The module atom. -/
  mod : Nat
  /-- The function atom. -/
  fn : Nat
  /-- The argument list, deep-copied into the child (`copy_args`). -/
  args : List FullVal

/-- The outcomes of a spawn request, and no other: a pid (wrapped per entry: `spawn_monitor`
returns `{Pid, Ref}`, `spawn_request` a reference, P1 (c)), `badarg` (`spawn_target`), or
`system_limit` at the process limit, after which the instance runs on (ruling 12-15 04:16). -/
inductive SpawnOutcome where
  | returned (child : EntityId)
  | badarg
  | systemLimit

/-- What one drain of a process's inbound signal queue delivers (`scheduler::fetch_signals`,
`scheduler.rs:3866`, through `handle_signal`): the messages it enqueues, with their lane
(`true` = priority: `PrioMsg`, a priority `MonitorDown`), in arrival order, and the exit an exit
or link signal sets. Which messages are enqueued is the oracle's to say: `handle_signal` drops a
plain `Msg` / `InlineMsg` / `MsgBatch` while an exit is pending but still enqueues `AliasMsg`,
`PrioMsg`, a `MonitorDown`'s DOWN, a `SpawnReply`'s tag and a trapped `{'EXIT', From, Reason}`. -/
structure Fetched where
  messages : List (Bool × FullVal) := []
  exit : Option FullVal := none

structure Runtime (World : Type) where
  atoms : CallerSensitiveAtoms
  tryClauseAtom : Nat
  exceptionExitAtom : Nat
  infinityAtom : Nat
  timeoutValueAtom : Nat
  allAtom : Nat
  sliceReds : Nat := 4000
  markerSlots : Nat := 8
  /-- Atom ids of the native record error tags `badfield` and `novalue`, which
  the runtime interns although the compiler ABI does not preassign them. The
  defaults serve only programs without native records. -/
  badfieldAtom : Nat := 0
  novalueAtom : Nat := 0
  /-- The linked atom table, by which `callBif` reads the pure-BIF table (`Spec/PureBif.lean`).
  Agreement with the loader's table is the premise `InternedAtomsAgree`. The default serves only
  programs that call no pure MFA (`pureOutcome`). -/
  atomNames : List String := []
  invokeBif : BifOracle World
  /-- The environment resolves pids, ports, registered names and remote destinations. -/
  send : World → EntityId → FullVal → FullVal → BifOutcome × World
  wait : World → EntityId → Option Nat → WaitOutcome × World
  /-- R-RT-NIF (`TCB-ORACLE`). Whether a NIF is installed for `M:F/A` in world `w`: beamrt's
  `nif_loaded` (`prim.rs:1607`), a lookup in the NIF table (`nif::lookup_export`) with no effect.
  As in OTP 29.1.2 the NIF is visible to every process the moment `erlang:load_nif/2` (an
  `invokeBif` request, the only thing that changes the table) installs it, even while `M`'s
  `on_load` still runs. The default (no NIF anywhere) is the runtime of a program without
  `-nifs` stubs, for which `nif_start` is inert. -/
  nifLoaded : World → Nat → Nat → Nat → Bool := fun _ _ _ _ => false
  /-- R-RT-MODLOADED (`TCB-ORACLE`). Whether module `M` is loaded: `code:module_loaded/1`'s answer,
  beamrt's `code_reg::is_available` of `fe.module` (`crates/beamrt/src/code_reg.rs`): the image's
  modules past their `on_load` hook, and the runtime's native modules. Read only where a local fun has
  no code in the image (`unresolvedLocalExc`), to choose `{badfun, F}` (loaded) or `error:undef` (not
  loaded), as OTP 29 `error_handler:undefined_lambda/3`. It does not depend on the world: a certified
  build refuses a module with an `on_load` hook (`beamc_core::certified_no_on_load`), so every image
  module is loaded from the start, and the native modules are fixed (no code loading). beamrt answers
  `undef` for a module still behind its hook, where OTP waits for the hook: a simplification no
  certified image reaches. The default (every module loaded) serves programs that build no fun of a
  module outside the image. -/
  moduleLoaded : Nat → Bool := fun _ => true
  /-- R-RT-BifCmp (`TCB-ORACLE`). The word `beamrt_bif_cmp(ctx, a, b, exact)` returns, as a
  function of `exact`, the raw memory (byte map) and the two operand words: `cmp_impl`
  (`exports.rs:1181-1186`) only reads the terms reachable from the two words and the names of the
  atoms in them, and allocates or writes nothing. The atom table is not an argument, on two
  trusted facts (neither follows from the row's premises): (1) the table only grows, an existing
  atom's name never changes; (2) every atom word in a term a process can pass to the comparison
  names an atom already in the table (`cmp_atoms`, `term.rs:1019-1030`, compares an unknown id
  by the empty name, so a dangling id would change result once it is created; `FullRepr` admits
  any id below 2^32, so the row cannot exclude it). A third trusted fact makes the order clause
  true of bignums: (3) every bignum a process can pass is normalised, its top limb non-zero
  (beamrt compares limb counts first, `bignum.rs:466-469` `cmp_mag`, and `=:=` compares header and
  payload, while `FullRepr`'s bignum rule, `Spec/Value.lean:288-292`, does not ask for a non-zero
  top limb). Map operands rest on `MapWF` (`U-RT-MAP`, V5's HeapWF clause). Its values where the term order is defined
  are `MachEv.termCmpCanon`'s (`RowSem.termCmp`). The default (constant 0) is not beamrt's: with
  the canonical-value clause it leaves every unequal comparison without behaviour, so it serves
  only programs that never reach the thunk or whose comparisons are all equal; a `Runtime` built
  for a real image must set it. -/
  termCmpWord : BitVec 64 → (BitVec 64 → BitVec 8) → BitVec 64 → BitVec 64 → BitVec 64 :=
    fun _ _ _ _ => 0
  /-- R-RT-FETCH (`TCB-ORACLE`). One drain of process `pid`'s inbound signal queue
  (`scheduler::fetch_signals`): every message and exit that reaches a process reaches it through
  this request, with the world (other processes, links, monitors, timers) moving on. The default
  (nothing ever arrives) is the runtime of a run with one process (`Runtime.OneProcess`). -/
  fetch : World → EntityId → Fetched × World := fun w _ => ({}, w)
  /-- R-RT-FETCH (`TCB-ORACLE`), ENV-END v4 with `ENV-END-FETCH-LAW` (lead 12-20 02:13, (B)): an exit
  signal OTP kills on that has reached the process whose world `w` is and that this process has
  **not fetched yet**: queued on its inbound signal queue at `w`, or arriving while the process is
  suspended in a call from `w`. What the process has fetched is `MachEv`'s ghost
  `proc.pendingExit` (beamrt's `Process.pending_exit`); the two are complementary, and together
  they are "an exit has reached the process". Fable 12-18 P1-A on #1947: a certified call ends the
  process on an exit fetched *during* the call, so at the call's entry `pending_exit` is still
  unset, and the runtime's reason to end the process there is that fetch. The link to
  `Runtime.fetch` is the law `ArrivalsOk.exitFetched`: the next fetch from `w` delivers it. "Kills on": the process does not trap exits and the reason is not `normal`, or
  the signal is a direct (non-link) exit signal with reason `kill`, or the process does not trap
  exits and sent itself a `normal` one (`exit(self(), normal)`); beamrt decides it in `handle_exit`
  (`scheduler.rs`). A `kill` over a link to a trapping process is trapped like any other reason; any
  other normal-reason signal to a non-trapping process is dropped; a trapped one becomes an
  `{'EXIT', From, Reason}` message on the message channel. Besides a signal, beamrt
  sets `pending_exit` itself on stack exhaustion (`exports.rs:976-984`, the `stackExhausted` end,
  not this) and when a collection hits `max_heap_size` (`max_heap.rs:124-126`); the latter is out
  of the certified scope: no process of a certified image has a heap limit (default size 0,
  `max_heap.rs:11-14`; `gc.rs:1729-1730` asks only when it is not 0; the setters, `process_flag/2`
  `bif.rs:2699`, `system_flag/2` `bif_apps.rs:1858`, the spawn options `exports.rs:2485` /
  `:2508` / `:2551` / `scheduler.rs:3065` and a remote spawn `dist/control.rs:1330`, are reached
  through no admitted builtin; Fable 12-18). The world is the runtime as that process
  sees it (`Spec/WorldParts.lean`), so no pid is needed to say whose it is (this replaces
  `EventABI.self`, E 12-16 P2-1). It differs from `MachEv`'s ghost `proc.pendingExit` by design:
  the ghost is what has been fetched, this is what has arrived and is not fetched yet.
  `EnvEndScope` reads it for the `killed` end. Default: none. -/
  pendingExit : World → Option FullVal := fun _ => none

/-- A BIF call on the world. A pure MFA (`pureOutcome`: the table `pureBif`, and `erlang:'+'/2`, `'-'/2`,
`'*'/2`) is a value: the world is unchanged and no event is emitted. Every other call asks the
oracle and emits one `evBif`. The one door to `invokeBif`: FullSsa / source (`callBif`), MachEv's
BIF rows and the native event edge all call it. -/
def Runtime.bifStep (runtime : Runtime World) (world : World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) : BifOutcome × World × Trace :=
  match pureOutcome runtime.atomNames modAtom funAtom args with
  | some outcome => (outcome, world, [])
  | none =>
    let request := BifRequest.at runtime.atoms callerMod modAtom funAtom args
    let (outcome, next) := runtime.invokeBif world request
    (outcome, next, [request.event outcome])

/-- Zero or more fetches of process `pid`'s signals, each one a `Runtime.fetch` request with the
world threaded through: the messages of every fetch in order (each fetch says what it enqueues),
and the first exit. Which runtime calls fetch, and how often, is the runtime's choice; no arrival
enters but through the oracle. -/
inductive Runtime.Fetches (runtime : Runtime World) (pid : EntityId) :
    World → List (Bool × FullVal) → Option FullVal → World → Prop
  | done (w : World) : Runtime.Fetches runtime pid w [] none w
  | fetch {w w₁ w' : World} {f : Fetched} {msgs : List (Bool × FullVal)} {exit : Option FullVal} :
      runtime.fetch w pid = (f, w₁) → Runtime.Fetches runtime pid w₁ msgs exit w' →
      Runtime.Fetches runtime pid w (f.messages ++ msgs) (f.exit.orElse fun _ => exit) w'

/-- The one-process runtime: every `fetch` is empty, in every world, for every pid, and no exit is
ever pending. No statement takes it as a premise since F2 step 5 (`ArrivalsOk` replaced it,
`OneProcess.arrivalsOk`); the witnesses whose runs have no arrival (F0, objF0) build their premise
from it. -/
def Runtime.OneProcess (runtime : Runtime World) : Prop :=
  (∀ w pid, runtime.fetch w pid = ({}, w)) ∧ ∀ w, runtime.pendingExit w = none

theorem Runtime.Fetches.of_oneProcess {runtime : Runtime World} (one : runtime.OneProcess)
    {pid : EntityId} {w w' : World} {msgs : List (Bool × FullVal)} {exit : Option FullVal}
    (h : runtime.Fetches pid w msgs exit w') : msgs = [] ∧ exit = none ∧ w' = w := by
  induction h with
  | done => exact ⟨rfl, rfl, rfl⟩
  | fetch hf _ ih =>
    rw [one.1] at hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf
    obtain ⟨rfl, rfl, rfl⟩ := ih
    exact ⟨rfl, rfl, rfl⟩

/-- **`NO-EXIT-SIGNAL`**, now only the A64 half's premise (paused; lead 12-18 12:30): no fetch
ever delivers an exit and no world holds a pending exit. The x86-64 headline no longer takes it:
there the certified runtime calls end the process themselves on a fetched exit (`RowSat`'s and
`THUNK-RETURN`'s per-row exit clause), so no exit ever reaches compiled code. -/
def Runtime.NoExitSignal (runtime : Runtime World) : Prop :=
  (∀ w pid, (runtime.fetch w pid).1.exit = none) ∧ ∀ w, runtime.pendingExit w = none

theorem Runtime.OneProcess.noExitSignal {runtime : Runtime World} (one : runtime.OneProcess) :
    runtime.NoExitSignal := ⟨fun w pid => by rw [one.1], one.2⟩

theorem Runtime.Fetches.exit_none {runtime : Runtime World} (no : runtime.NoExitSignal)
    {pid : EntityId} {w w' : World} {msgs : List (Bool × FullVal)} {exit : Option FullVal}
    (h : runtime.Fetches pid w msgs exit w') : exit = none := by
  induction h with
  | done => rfl
  | @fetch w w₁ w' f msgs exit hf _ ih =>
    have e := no.1 w pid
    rw [hf] at e
    simp only at e
    rw [e, ih]; rfl

theorem Runtime.Fetches.trans {runtime : Runtime World} {pid : EntityId} {w₀ w₁ w₂ : World}
    {m₁ m₂ : List (Bool × FullVal)}
    (h₁ : runtime.Fetches pid w₀ m₁ none w₁) (h₂ : runtime.Fetches pid w₁ m₂ none w₂) :
    runtime.Fetches pid w₀ (m₁ ++ m₂) none w₂ := by
  generalize hx : (none : Option FullVal) = x at h₁
  induction h₁ with
  | done => simpa using h₂
  | @fetch w w₁' w' f msgs exit hf rest ih =>
    have hfe : f.exit = none := by
      cases he : f.exit with
      | none => rfl
      | some e => rw [he] at hx; cases hx
    have hex : exit = none := by
      rw [hfe] at hx; simpa using hx.symm
    subst hex
    have := Runtime.Fetches.fetch (runtime := runtime) (pid := pid) hf (ih h₂ rfl)
    simpa [hfe, List.append_assoc] using this

/-- **`FETCH-LOCAL`** (SIGNAL-FETCH-COMMUTE, message half; per admitted row: R2b-a's column
`beamc_core::mach_verify::linear::table::Admitted::fetch_local`, gate column pending K2's #1713): a
BIF request of an admitted MFA answers the same whether or not the inbound queue of a process
(any `pid`: `bifStep` has no caller pid) was drained before it. The machine fetches at rows the
source does not (Yield), so the two sides call the BIF on worlds a drain apart; the trace then
agrees too (`bifStep_trace_of_outcome`). Nothing is said of the worlds after the call: its only
consumer, `tail_mfa_top` (`Sim/F0/TailMfa.lean`), needs only the answer (the F0 BIF rows fetch
nowhere in beamrt, `ABI_ROWSAT.md` S1, so the order of fetch and effect is moot). Not sufficient
for a BIF call that returns into compiled code: re-establishing `MachRel.ahead` across it needs
the after-worlds to commute with the pending drains as well (see `ahead`'s limits). False for BIFs that read
their own queue (`process_info(self(), messages)`, `process_request.rs:371`), which are outside
the admission set. A runtime clause meant to hold of beamrt for good, like R-RT-FETCH. -/
def Runtime.FetchLocal (runtime : Runtime World) (admitted : Nat → Nat → Nat → Prop) : Prop :=
  ∀ pid w w' msgs callerMod modAtom funAtom args,
    admitted modAtom funAtom args.length →
    runtime.Fetches pid w msgs none w' →
    (runtime.bifStep w' callerMod modAtom funAtom args).1 =
      (runtime.bifStep w callerMod modAtom funAtom args).1

/-- A BIF step's trace is a function of its outcome and request: two calls of the same request
that answer the same emit the same trace (the world is not in the event). -/
theorem Runtime.bifStep_trace_of_outcome (runtime : Runtime World) {w w' : World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal}
    (h : (runtime.bifStep w' callerMod modAtom funAtom args).1 =
      (runtime.bifStep w callerMod modAtom funAtom args).1) :
    (runtime.bifStep w' callerMod modAtom funAtom args).2.2 =
      (runtime.bifStep w callerMod modAtom funAtom args).2.2 := by
  unfold Runtime.bifStep at h ⊢
  cases hp : pureOutcome runtime.atomNames modAtom funAtom args with
  | some i => rfl
  | none =>
    rcases e1 : runtime.invokeBif w' (BifRequest.at runtime.atoms callerMod modAtom funAtom args)
      with ⟨o1, n1⟩
    rcases e2 : runtime.invokeBif w (BifRequest.at runtime.atoms callerMod modAtom funAtom args)
      with ⟨o2, n2⟩
    simp only [hp, e1, e2] at h ⊢
    simp [h]

/-- **SIGNAL-FETCH-COMMUTE** for the admitted requests `admitted`: the admitted BIFs commute with
early fetches (`FETCH-LOCAL`). Exit signals may arrive: it no longer holds `NO-EXIT-SIGNAL` (the
certified runtime calls end the process on a fetched exit, `RowSat`'s per-row exit clause). -/
structure Runtime.ArrivalsOk (runtime : Runtime World) (admitted : Nat → Nat → Nat → Prop) : Prop where
  fetchLocal : runtime.FetchLocal admitted
  /-- **`ENV-END-FETCH-LAW`** (R-RT-FETCH, `TCB-ORACLE`; lead 12-20 02:13): an exit that has reached
  the process and is not fetched yet (`pendingExit w`) is what the next fetch from `w` delivers
  (beamrt `scheduler::fetch_signals` → `handle_signal` sets `pending_exit` from the queued exit
  signal). With the per-row exit clause (a certified call returns with nothing fetched pending),
  the ghost is `none` at every certified call, so the oracle at a call is exactly "an exit has
  reached the process", and the call's fetch brings it (`EnvEndScope.killed_fetched`). -/
  exitFetched : ∀ w pid e, runtime.pendingExit w = some e → (runtime.fetch w pid).1.exit = some e

/-- The one-process runtime (nothing ever arrives) gives both, for any admission set. -/
theorem Runtime.OneProcess.arrivalsOk {runtime : Runtime World} (one : runtime.OneProcess)
    {admitted : Nat → Nat → Nat → Prop} : runtime.ArrivalsOk admitted where
  exitFetched w _ _ h := by rw [one.2 w] at h; cases h
  fetchLocal := by
    intro pid w w' msgs callerMod modAtom funAtom args _ h
    obtain ⟨-, -, rfl⟩ := Runtime.Fetches.of_oneProcess one h
    rfl

/-- A runtime where messages do arrive: process worlds `true` hold one undelivered message, which
the next fetch delivers; BIFs answer `[]` without reading the world. -/
def Runtime.arrivalWitness : Runtime Bool where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif w _ := (.returned .nil, w)
  send w _ _ _ := (.returned .nil, w)
  wait w _ _ := (.blocked, w)
  fetch w _ := if w then ({ messages := [(false, .nil)] }, false) else ({}, false)

/-- `ArrivalsOk` holds of a runtime that delivers messages, for every admission set. -/
theorem Runtime.arrivalWitness_arrivalsOk {admitted : Nat → Nat → Nat → Prop} :
    Runtime.arrivalWitness.ArrivalsOk admitted where
  exitFetched _ _ _ h := by cases h
  fetchLocal := by
    intro pid w w' msgs callerMod modAtom funAtom args _ _
    unfold Runtime.bifStep
    cases hp : pureOutcome Runtime.arrivalWitness.atomNames modAtom funAtom args <;> rfl

/-- ... and that runtime is not `OneProcess`: `ArrivalsOk` is strictly weaker than the premise
it replaced. -/
theorem Runtime.arrivalWitness_not_oneProcess (pid : EntityId) :
    ¬ Runtime.arrivalWitness.OneProcess := fun one => by
  have h := congrArg (fun r => r.1.messages) (one.1 true pid)
  simp [Runtime.arrivalWitness] at h

/-- A runtime where an exit signal does arrive: world `0` holds an undelivered `kill`, the first
fetch delivers it and leaves world `1`, where it is pending for good. -/
def Runtime.exitWitness : Runtime Nat where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif w _ := (.returned .nil, w)
  send w _ _ _ := (.returned .nil, w)
  wait w _ _ := (.blocked, w)
  fetch w _ := if w = 0 then ({ exit := some .nil }, 1) else ({}, w)
  -- the kill is queued in world 0; once fetched (world 1) it is the process's own (the ghost), not
  -- the oracle's
  pendingExit w := if w = 0 then some .nil else none

/-- `ArrivalsOk` holds of a runtime whose fetch delivers an exit, which `NO-EXIT-SIGNAL` (no longer
one of its conjuncts) excludes. Only the premise: no joint witness (a model instance whose run
has a certified call end the process) exists in Lean yet; the in-call kills are SF's runtime
samples (#1944). -/
theorem Runtime.exitWitness_arrivalsOk {admitted : Nat → Nat → Nat → Prop} :
    Runtime.exitWitness.ArrivalsOk admitted where
  exitFetched w _ _ h := by
    simp only [Runtime.exitWitness] at h ⊢
    split at h
    · subst_vars; simp_all
    · cases h
  fetchLocal := by
    intro pid w w' msgs callerMod modAtom funAtom args _ _
    unfold Runtime.bifStep
    cases hp : pureOutcome Runtime.exitWitness.atomNames modAtom funAtom args <;> rfl

theorem Runtime.exitWitness_delivers (pid : EntityId) :
    (Runtime.exitWitness.fetch 0 pid).1.exit = some .nil := rfl

theorem Runtime.exitWitness_not_noExitSignal : ¬ Runtime.exitWitness.NoExitSignal :=
  fun no => by have := no.1 0 ⟨0, 0, 0, 0⟩; simp [Runtime.exitWitness] at this

/-- OTP's size BIF instructions can consume a match context in place of a
materialized tail. Read the remaining bits without moving the cursor. -/
def bitstringSizeArgs (process : Process World) (args : List FullVal) : List FullVal :=
  match args with
  | [arg@(.matchCtx address)] =>
    [match process.heap[address]? with
    | some ctx => .bitstring ⟨ctx.slice.bits.drop ctx.position⟩
    | none => arg]
  | _ => args

@[simp] theorem bitstringSizeArgs_length (process : Process World) (args : List FullVal) :
    (bitstringSizeArgs process args).length = args.length := by
  cases args with
  | nil => rfl
  | cons arg rest =>
    cases rest with
    | nil => cases arg <;> rfl
    | cons _ _ => cases arg <;> rfl

theorem bitstringSizeArgs_matchCtx {address : Nat} {ctx : MatchCtx} (process : Process World)
    (lookup : process.heap[address]? = some ctx) :
    bitstringSizeArgs process [.matchCtx address] =
      [.bitstring ⟨ctx.slice.bits.drop ctx.position⟩] := by
  simp [bitstringSizeArgs, lookup]

/-- The one argument of a `callSizeBif`, when no term is that value: a tuple or a bitstring of more than `fixMax`
elements or bits, which takes at least 2^56 bytes, and the user address space of every supported target is at most
2^56 bytes, which also hold the code and the heap (a fact about the hardware, not derived from the machine model);
an integer past the bignum limit (`intFits`), where an operation raises `system_limit` instead of building it; a
double that is not finite, which nothing makes a float term (`enif_make_double`, the external term format, binary
matching and float arithmetic all refuse it). -/
def oversized (process : Process World) (args : List FullVal) : Bool :=
  match bitstringSizeArgs process args with
  | [.tuple elems] => decide (fixMax < (elems.length : Int))
  | [.bitstring slice] => decide (fixMax < (slice.bits.length : Int))
  | [.int n] => !intFits n
  | [.floatBits bits] => decide (2047 ≤ Sim.F64.exponent (BitVec.ofNat 64 bits.toNat))
  | _ => false

/-- The arguments a BIF call reads. `erlang:byte_size/1` and `bit_size/1` accept a match context, which
`erlc` passes them for the rest of a match (`byte_size(Rest)`), and measure its remaining bits; every
other call gets its arguments as they are. -/
def Runtime.bifArgs (runtime : Runtime World) (process : Process World) (modAtom funAtom : Nat)
    (args : List FullVal) : List FullVal :=
  match pureBif runtime.atomNames modAtom funAtom args.length with
  | some .ByteSize | some .BitSize => bitstringSizeArgs process args
  | _ => args

@[simp] theorem Runtime.bifArgs_length (runtime : Runtime World) (process : Process World)
    (modAtom funAtom : Nat) (args : List FullVal) :
    (runtime.bifArgs process modAtom funAtom args).length = args.length := by
  unfold Runtime.bifArgs
  split <;> simp

/-- The arguments read depend on the process through its heap alone. -/
theorem Runtime.bifArgs_heap {runtime : Runtime World} {process other : Process World}
    (same : process.heap = other.heap) (modAtom funAtom : Nat) (args : List FullVal) :
    runtime.bifArgs process modAtom funAtom args = runtime.bifArgs other modAtom funAtom args := by
  unfold Runtime.bifArgs bitstringSizeArgs
  rw [same]

/-- Arguments without a match context are read as they are. -/
theorem Runtime.bifArgs_of_no_ctx {runtime : Runtime World} {process : Process World}
    {args : List FullVal} (plain : ∀ address, FullVal.matchCtx address ∉ args) (modAtom funAtom : Nat) :
    runtime.bifArgs process modAtom funAtom args = args := by
  have same : bitstringSizeArgs process args = args := by
    unfold bitstringSizeArgs
    split
    · rename_i address
      exact absurd (List.mem_singleton.mpr rfl) (plain address)
    · rfl
  unfold Runtime.bifArgs
  split <;> first | exact same | rfl

/-- A call of any MFA but the two size BIFs reads its arguments as they are. -/
theorem Runtime.bifArgs_of_ne {runtime : Runtime World} {process : Process World}
    {modAtom funAtom : Nat} {args : List FullVal}
    (byte : pureBif runtime.atomNames modAtom funAtom args.length ≠ some .ByteSize)
    (bit : pureBif runtime.atomNames modAtom funAtom args.length ≠ some .BitSize) :
    runtime.bifArgs process modAtom funAtom args = args := by
  unfold Runtime.bifArgs
  split
  · rename_i h; exact absurd h byte
  · rename_i h; exact absurd h bit
  · rfl

theorem Runtime.bifArgs_of_none {runtime : Runtime World} {process : Process World}
    {modAtom funAtom : Nat} {args : List FullVal}
    (h : pureBif runtime.atomNames modAtom funAtom args.length = none) :
    runtime.bifArgs process modAtom funAtom args = args :=
  Runtime.bifArgs_of_ne (by simp [h]) (by simp [h])

/-- A BIF call of a process: `bifStep` on its world, with the arguments `bifArgs` reads. -/
def Runtime.bifCall (runtime : Runtime World) (process : Process World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) : BifOutcome × World × Trace :=
  runtime.bifStep process.world callerMod modAtom funAtom (runtime.bifArgs process modAtom funAtom args)

/-- A BIF call reads the process's world and heap. -/
theorem Runtime.bifCall_congr {runtime : Runtime World} {process other : Process World}
    (worlds : process.world = other.world) (heaps : process.heap = other.heap)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    runtime.bifCall process callerMod modAtom funAtom args =
      runtime.bifCall other callerMod modAtom funAtom args := by
  unfold Runtime.bifCall
  rw [worlds, Runtime.bifArgs_heap heaps]

/-- Processes that differ in the reduction counter alone make the same BIF calls. -/
theorem Runtime.bifCall_reds {runtime : Runtime World} {process other : Process World}
    (same : { process with reds := 0 } = { other with reds := 0 })
    (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    runtime.bifCall process callerMod modAtom funAtom args =
      runtime.bifCall other callerMod modAtom funAtom args :=
  Runtime.bifCall_congr (by simpa using congrArg Process.world same)
    (by simpa using congrArg Process.heap same) callerMod modAtom funAtom args

/-- `bifCall_reds` as a rewrite: the reduction counter written into the process of a call. -/
theorem Runtime.bifCall_with_reds (runtime : Runtime World) (process : Process World)
    (reds callerMod modAtom funAtom : Nat) (args : List FullVal) :
    runtime.bifCall { process with reds } callerMod modAtom funAtom args =
      runtime.bifCall process callerMod modAtom funAtom args :=
  Runtime.bifCall_congr rfl rfl callerMod modAtom funAtom args

/-- Without a match context among the arguments a BIF call is `bifStep` on the process's world. -/
theorem Runtime.bifCall_of_no_ctx {runtime : Runtime World} {process : Process World}
    {args : List FullVal} (plain : ∀ address, FullVal.matchCtx address ∉ args)
    (callerMod modAtom funAtom : Nat) :
    runtime.bifCall process callerMod modAtom funAtom args =
      runtime.bifStep process.world callerMod modAtom funAtom args := by
  unfold Runtime.bifCall
  rw [Runtime.bifArgs_of_no_ctx plain]

/-- A BIF call of a process, the process with the new world. -/
def Runtime.callBif (runtime : Runtime World) (process : Process World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    BifOutcome × Process World × Trace :=
  let (outcome, world, trace) := runtime.bifCall process callerMod modAtom funAtom args
  (outcome, { process with world }, trace)

theorem Runtime.callBif_bifStep (runtime : Runtime World) (process : Process World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    runtime.callBif process callerMod modAtom funAtom args =
      let (outcome, world, trace) := runtime.bifCall process callerMod modAtom funAtom args
      (outcome, { process with world }, trace) := rfl

theorem Runtime.callBif_of_bifStep {runtime : Runtime World} {process : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal} {outcome : BifOutcome} {world : World}
    {trace : Trace}
    (h : runtime.bifCall process callerMod modAtom funAtom args = (outcome, world, trace)) :
    runtime.callBif process callerMod modAtom funAtom args = (outcome, { process with world }, trace) := by
  rw [Runtime.callBif_bifStep, h]

/-- A BIF call emits nothing (a pure MFA) or its `evBif`. -/
theorem Runtime.bifStep_trace_of {runtime : Runtime World} {world next : World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal} {outcome : BifOutcome} {trace : Trace}
    (h : runtime.bifStep world callerMod modAtom funAtom args = (outcome, next, trace)) :
    trace = [] ∨ trace = [(BifRequest.at runtime.atoms callerMod modAtom funAtom args).event outcome] := by
  unfold Runtime.bifStep at h
  split at h
  · cases h; exact .inl rfl
  · dsimp only at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact .inr rfl

theorem Runtime.callBif_pure {runtime : Runtime World} {process : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal} {intrinsic : BeamcCore.Opt.ssa.InlineBif}
    (h : pureBif runtime.atomNames modAtom funAtom args.length = some intrinsic) :
    runtime.callBif process callerMod modAtom funAtom args =
      (inlineBifOutcome intrinsic (runtime.bifArgs process modAtom funAtom args), process, []) := by
  unfold Runtime.callBif Runtime.bifCall Runtime.bifStep
  rw [pureOutcome_of_pureBif (by rw [Runtime.bifArgs_length]; exact h)]

/-- `erlang:'+'/2`, `'-'/2` and `'*'/2` are values: no event, the process unchanged. -/
theorem Runtime.callBif_arith {runtime : Runtime World} {process : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal} {op : I64Op}
    (h : pureArith runtime.atomNames modAtom funAtom args.length = some op) :
    runtime.callBif process callerMod modAtom funAtom args = (arithBifOutcome op args, process, []) := by
  unfold Runtime.callBif Runtime.bifCall Runtime.bifStep
  rw [Runtime.bifArgs_of_none (pureBif_of_pureArith h), pureOutcome_of_pureArith h]

/-- `map_size/1`, `is_map_key/2`, `round/1`, `ceil/1`, `floor/1` are values: no event, the process unchanged. -/
theorem Runtime.callBif_typed {runtime : Runtime World} {process : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal} {typed : TypedBif}
    (h : pureTyped runtime.atomNames modAtom funAtom args.length = some typed) :
    runtime.callBif process callerMod modAtom funAtom args = (typedBifOutcome typed args, process, []) := by
  unfold Runtime.callBif Runtime.bifCall Runtime.bifStep
  rw [Runtime.bifArgs_of_none (not_pure_of_pureTyped h).1, pureOutcome_of_pureTyped h]

theorem Runtime.callBif_oracle {runtime : Runtime World} {process : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal}
    (h : pureOutcome runtime.atomNames modAtom funAtom args = none) :
    runtime.callBif process callerMod modAtom funAtom args =
      let request := BifRequest.at runtime.atoms callerMod modAtom funAtom args
      let (outcome, world) := runtime.invokeBif process.world request
      (outcome, { process with world }, [request.event outcome]) := by
  unfold Runtime.callBif Runtime.bifCall Runtime.bifStep
  rw [Runtime.bifArgs_of_none (pureBif_of_pureOutcome_none h), h]
  try rfl

/-- A process's BIF call emits nothing or its `evBif`, with the arguments as passed: a call that reads
others (`bifArgs`) is a pure MFA. -/
theorem Runtime.bifCall_trace_of {runtime : Runtime World} {process : Process World} {next : World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal} {outcome : BifOutcome} {trace : Trace}
    (h : runtime.bifCall process callerMod modAtom funAtom args = (outcome, next, trace)) :
    trace = [] ∨
      trace = [(BifRequest.at runtime.atoms callerMod modAtom funAtom args).event outcome] := by
  cases table : pureBif runtime.atomNames modAtom funAtom args.length with
  | none =>
    unfold Runtime.bifCall at h
    rw [Runtime.bifArgs_of_none table] at h
    exact Runtime.bifStep_trace_of h
  | some intrinsic =>
    unfold Runtime.bifCall Runtime.bifStep at h
    rw [pureOutcome_of_pureBif (by rw [Runtime.bifArgs_length]; exact table)] at h
    exact .inl (congrArg (·.2.2) h).symm

/-- A BIF call leaves the process heap as it was. -/
theorem Runtime.callBif_heap (runtime : Runtime World) (process : Process World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    (runtime.callBif process callerMod modAtom funAtom args).2.1.heap = process.heap := by
  unfold Runtime.callBif
  rcases runtime.bifCall process callerMod modAtom funAtom args with ⟨outcome, world, trace⟩
  rfl

/-- A BIF call leaves the reduction counter as it was. -/
theorem Runtime.callBif_reds (runtime : Runtime World) (process : Process World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    (runtime.callBif process callerMod modAtom funAtom args).2.1.reds = process.reds := by
  unfold Runtime.callBif
  rcases runtime.bifCall process callerMod modAtom funAtom args with ⟨outcome, world, trace⟩
  rfl

/-- Every event a BIF call emits is an `evBif`. -/
theorem Runtime.callBif_trace_evBif_of {runtime : Runtime World} {process : Process World}
    {callerMod modAtom funAtom : Nat} {args : List FullVal} {r : BifOutcome × Process World × Trace}
    (hr : runtime.callBif process callerMod modAtom funAtom args = r) :
    ∀ e ∈ r.2.2, ∃ c m f a o, e = Event.evBif c m f a o := by
  subst hr
  rcases stepped : runtime.bifCall process callerMod modAtom funAtom args with
    ⟨outcome, world, trace⟩
  rw [Runtime.callBif_of_bifStep stepped]
  rcases Runtime.bifCall_trace_of stepped with rfl | rfl
  · simp
  · simp [BifRequest.event]

theorem Runtime.callBif_refines (runtime : Runtime World) (process : Process World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal)
    {contract : World → BifRequest → BifOutcome → World → Prop}
    (h : OracleRefines runtime.invokeBif contract)
    (notPure : pureOutcome runtime.atomNames modAtom funAtom args = none) :
    let request := BifRequest.at runtime.atoms callerMod modAtom funAtom args
    let result := runtime.callBif process callerMod modAtom funAtom args
    contract process.world request result.1 result.2.1.world ∧
      result.2.2 = [request.event result.1] := by
  intro request result
  have valid := h process.world request
  have called : result = ((runtime.invokeBif process.world request).1,
      { process with world := (runtime.invokeBif process.world request).2 },
      [request.event (runtime.invokeBif process.world request).1]) := by
    show runtime.callBif process callerMod modAtom funAtom args = _
    rw [Runtime.callBif_oracle notPure]
  rw [called]
  exact ⟨valid, rfl⟩

structure RecordLayout where
  modAtom : Nat
  nameAtom : Nat
  visibility : RecordVisibility
  /-- Each field with its default value; `none` marks a field without a
  default, which a creation must set (OTP `novalue` otherwise). -/
  defaults : List (Nat × Option FullVal)
  deriving Repr

def RecordLayout.accessible (layout : RecordLayout) (caller : Nat) : Bool :=
  caller == layout.modAtom || layout.visibility == .exportedFields

end BeamcProofs.Spec
