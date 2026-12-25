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

/-! ### An arrival commutes with every operation that is not a look -/

theorem enqueue_advance (mb : Mailbox) (priority : Bool) (value : FullVal) :
    (mb.enqueue priority value).advance = mb.advance.enqueue priority value := by
  obtain ⟨_, _, _, _, _, peeked, _⟩ := mb
  cases peeked with
  | none => rfl
  | some msg => cases h : msg.priority <;> simp [advance, enqueue, h]

theorem enqueue_reset (mb : Mailbox) (priority : Bool) (value : FullVal) :
    (mb.enqueue priority value).reset = mb.reset.enqueue priority value := rfl

theorem enqueue_bind (mb : Mailbox) (priority : Bool) (value : FullVal) (id : Nat)
    (ref : EntityId) :
    (mb.enqueue priority value).bind id ref = (mb.bind id ref).enqueue priority value := rfl

theorem enqueue_clearMarker (mb : Mailbox) (priority : Bool) (value : FullVal) (ref : EntityId) :
    (mb.enqueue priority value).clearMarker ref = (mb.clearMarker ref).enqueue priority value := rfl

theorem enqueue_useMarker (mb : Mailbox) (priority : Bool) (value : FullVal) (ref : EntityId) :
    (mb.enqueue priority value).useMarker ref = (mb.useMarker ref).enqueue priority value := by
  obtain ⟨_, _, _, _, _, _, _⟩ := mb
  simp only [useMarker, enqueue]
  split <;> rfl

/-- The peeked message is an earlier arrival (`Mailbox.WF`), so taking it out leaves the new one. -/
theorem enqueue_remove (mb : Mailbox) (priority : Bool) (value : FullVal)
    (earlier : ∀ msg, mb.peeked = some msg → msg.id ≠ mb.nextMessage) :
    (mb.enqueue priority value).remove =
      mb.remove.map fun (taken, rest) => (taken, rest.enqueue priority value) := by
  unfold remove
  cases h : mb.peeked with
  | none => simp [enqueue, h]
  | some msg =>
    have ne : (mb.nextMessage != msg.id) = true := by simpa using (earlier msg h).symm
    simp [enqueue, reset, h, List.filter_append, ne]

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
  /-- The wait is over. `messages` came with its last fetch and stay in the mailbox. -/
  | timedOut (messages : List (Bool × FullVal))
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
or link signal sets. Which messages are enqueued is the oracle's to say: once an exit is
pending `handle_signal` enqueues no message, whatever its kind (`TCB-ORACLE`). -/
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
  top limb). A map operand is laid out as beamrt builds it, or `FullRepr` does not
  represent it (`FullRepr.flatMap` / `hamtMap`; probed by C32). Its values where the term order is defined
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
  /-- R-RT-FETCH (`TCB-ORACLE`). The answer of a timed wait: `expired w pid ms` is true when `w` is
  the world left by the fetch at the start of a `recv_wait_body` run of `pid` (a `receive ... after
  ms`, `ms` the instruction's own timeout), and that run then answered "timed out" because its
  non-zero timeout had run out. The timer is the one armed for this very `receive`: taking a
  message (`recv_remove`) or timing out disarms it, so the next wait runs its own time. It reads the world and moves nothing: the world
  moves only by requests. A fetch made anywhere else (Yield, `recv_peek`, the start of a scheduler
  slice) leaves a world where no wait has answered: that half is the premise of `Fetches.fetch`.
  Every fetch the runtime makes, an empty one too, leaves a world of its own: a suspended poll and the later poll that
  times out never share one.
  The default (no wait ever ends by its timer) serves programs without `after`. -/
  expired : World → EntityId → Nat → Bool := fun _ _ _ => false
  /-- R-RT-FETCH (`TCB-ORACLE`). The next look of `pid` at its mailbox from world `w`: every message
  fetched up to that look, in order, and the world after it. The machine fetches at rows the source
  does not have (Yield, and inside `recv_peek`), and what a receive finds depends on how far it has
  fetched; the source, which fetches nowhere else but at a wait, catches up here. A look leaves a
  world of its own, so two looks with fetches between them start from different worlds. `none`: the
  process never looks again (a process may fetch for ever without looking); a look the process does
  not survive (`recv_peek` leaving through `exit_helper` on a pending exit) does not count as one.
  The default `none` serves only programs without `receive`: the machine's look needs an answer
  (`RowSem.recvPeek`).
  The looks are `loop_rec` and `recv_marker_reserve`; every other mailbox operation commutes with
  an arrival (`Mailbox.enqueue_advance` and the lemmas after it). Its law (`Drains`) speaks only of fetches the runtime makes: stated for every world it
  would also claim that a fetch from a world just looked at brings nothing. Limit: with a BIF or
  a send between a fetch and the look, the law relates only the worlds before that call. For an
  admitted BIF, whether it returns or raises, `Runtime.FetchCommute` relates the worlds after it,
  `look` and `expired` included; for a send, nothing does. -/
  look : World → EntityId → Option (List (Bool × FullVal) × World) := fun _ _ => none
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
  the ghost is what has been fetched, this is what has arrived and is not fetched yet (`none` once an
  exit is fetched: beamrt drops any later exit signal, `scheduler.rs` `handle_signal`).
  `EnvEndScope` reads it for the `killed` end. Default: none. -/
  pendingExit : World → Option FullVal := fun _ => none
  /-- R-RT-FETCH (`TCB-ORACLE`), `SCOPE-LANDING-PENDING`: the exit signal the process has fetched and
  not acted on yet, in world `w` (beamrt's `Process.pending_exit`). `pendingExit` is what has arrived
  and is not fetched, this is what is fetched; `MachEv`'s ghost `proc.pendingExit` is its machine-side
  copy. A `pending_exit` that no signal set (`max_heap_size`, stack exhaustion, see `pendingExit`) is
  not in it. The boot landing reads it: `exit_reason_at_exit` (`scheduler.rs`) ends a returned process with
  a fetched exit and does not fetch, so an exit that is only queued does not count there. How a fetch
  moves it is the law `ArrivalsOk.exitKept`. Default: none. -/
  fetchedExit : World → Option FullVal := fun _ => none

/-- `loop_rec`'s arrivals: the messages fetched up to this look enter the mailbox. -/
def Runtime.lookIn (runtime : Runtime World) (process : Process World) : Process World :=
  match runtime.look process.world process.pid with
  | none => process
  | some (messages, world) => { process with
      world
      mailbox := messages.foldl (fun mb (priority, msg) => mb.enqueue priority msg)
        process.mailbox }

@[simp] theorem Runtime.lookIn_heap (runtime : Runtime World) (process : Process World) :
    (runtime.lookIn process).heap = process.heap := by
  unfold Runtime.lookIn; split <;> rfl

@[simp] theorem Runtime.lookIn_pid (runtime : Runtime World) (process : Process World) :
    (runtime.lookIn process).pid = process.pid := by
  unfold Runtime.lookIn; split <;> rfl

@[simp] theorem Runtime.lookIn_reds (runtime : Runtime World) (process : Process World) :
    (runtime.lookIn process).reds = process.reds := by
  unfold Runtime.lookIn; split <;> rfl

/-- A look does not read the reductions left. -/
theorem Runtime.lookIn_setReds (runtime : Runtime World) (process : Process World) (reds : Nat) :
    runtime.lookIn { process with reds } = { runtime.lookIn process with reds } := by
  simp only [Runtime.lookIn]
  rcases runtime.look process.world process.pid with _ | ⟨_, _⟩ <;> rfl

/-- A fetch the runtime makes: `f` from `w`, leaving `w₁`. The next look from `w` finds `f`'s messages
and then what the next look from `w₁` finds. -/
def Runtime.Drains (runtime : Runtime World) (pid : EntityId) (w : World) (f : Fetched)
    (w₁ : World) : Prop :=
  runtime.fetch w pid = (f, w₁) ∧
    runtime.look w pid = (runtime.look w₁ pid).map fun (ms, w') => (f.messages ++ ms, w')

/-- One poll of a receive that found nothing to examine: `recv_wait_body` (`scheduler.rs`). It
fetches once, then
* an exit came: the process ends here (`EnvEndScope`'s `killed`); the poll stays where it was;
* the wait is over (`expired`, only with a finite `duration`): the messages of this fetch are kept.
  A receive with clauses may so time out although this fetch brought a message it would take. This
  is wider than beamrt on purpose: OTP 29.1.2 lets `after` win over a message that arrives after the
  timer has run out and before the process runs; beamrt takes the message (`RowSem.recvWait` tests
  for an unexamined message first);
* messages came: scan again;
* nothing came: suspended in the new world. The scheduler resumes it with another poll. -/
def Runtime.wait (runtime : Runtime World) (world : World) (pid : EntityId)
    (duration : Option Nat) : WaitOutcome × World :=
  let (f, next) := runtime.fetch world pid
  if f.exit.isSome then (.blocked, world)
  else if duration.any (runtime.expired next pid) then (.timedOut f.messages, next)
  else if f.messages.isEmpty then (.blocked, next)
  else (.arrived f.messages, next)

/-- The messages a poll hands over are its fetch's. -/
theorem Runtime.wait_arrived {runtime : Runtime World} {w w' : World} {pid : EntityId}
    {duration : Option Nat} {msgs : List (Bool × FullVal)}
    (h : runtime.wait w pid duration = (.arrived msgs, w')) :
    msgs = (runtime.fetch w pid).1.messages := by
  simp only [Runtime.wait] at h
  split at h <;> [cases h; skip]
  split at h <;> [cases h; skip]
  split at h <;> cases h
  rfl

theorem Runtime.wait_timedOut {runtime : Runtime World} {w w' : World} {pid : EntityId}
    {duration : Option Nat} {msgs : List (Bool × FullVal)}
    (h : runtime.wait w pid duration = (.timedOut msgs, w')) :
    msgs = (runtime.fetch w pid).1.messages := by
  simp only [Runtime.wait] at h
  split at h <;> [cases h; skip]
  split at h
  · cases h; rfl
  · split at h <;> cases h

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

/-- Zero or more fetches of process `pid`'s signals made outside a wait's poll, each one a `Runtime.fetch` request with the
world threaded through: the messages of every fetch in order (each fetch says what it enqueues),
and the first exit. None of them leaves a world where a wait has answered "timed out"
(`Runtime.expired`): only the poll's own fetch does. Which runtime calls fetch, and how often, is the runtime's choice; no arrival
enters but through the oracle. -/
inductive Runtime.Fetches (runtime : Runtime World) (pid : EntityId) :
    World → List (Bool × FullVal) → Option FullVal → World → Prop
  | done (w : World) : Runtime.Fetches runtime pid w [] none w
  | fetch {w w₁ w' : World} {f : Fetched} {msgs : List (Bool × FullVal)} {exit : Option FullVal} :
      runtime.Drains pid w f w₁ → (∀ ms, runtime.expired w₁ pid ms = false) →
      Runtime.Fetches runtime pid w₁ msgs exit w' →
      Runtime.Fetches runtime pid w (f.messages ++ msgs) (f.exit.orElse fun _ => exit) w'

/-- The one-process runtime: every `fetch` is empty, in every world, for every pid, and no exit is
ever pending or held. No statement takes it as a premise since F2 step 5 (`ArrivalsOk` replaced it,
`OneProcess.arrivalsOk`); the witnesses whose runs have no arrival (F0, objF0) build their premise
from it. -/
def Runtime.OneProcess (runtime : Runtime World) : Prop :=
  (∀ w pid, runtime.fetch w pid = ({}, w)) ∧ (∀ w, runtime.pendingExit w = none) ∧
    ∀ w, runtime.fetchedExit w = none

theorem Runtime.Fetches.of_oneProcess {runtime : Runtime World} (one : runtime.OneProcess)
    {pid : EntityId} {w w' : World} {msgs : List (Bool × FullVal)} {exit : Option FullVal}
    (h : runtime.Fetches pid w msgs exit w') : msgs = [] ∧ exit = none ∧ w' = w := by
  induction h with
  | done => exact ⟨rfl, rfl, rfl⟩
  | fetch hf _ _ ih =>
    replace hf := hf.1
    rw [one.1] at hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf
    obtain ⟨rfl, rfl, rfl⟩ := ih
    exact ⟨rfl, rfl, rfl⟩

/-- **`NO-EXIT-SIGNAL`**, now only the A64 half's premise (paused; lead 12-18 12:30): no fetch
ever delivers an exit, and in no world is one on its way (`pendingExit`) or held
(`fetchedExit`). The x86-64 headline no longer takes it:
there the certified runtime calls end the process themselves on a fetched exit (`RowSat`'s and
`THUNK-RETURN`'s per-row exit clause), so no exit ever reaches compiled code. -/
def Runtime.NoExitSignal (runtime : Runtime World) : Prop :=
  (∀ w pid, (runtime.fetch w pid).1.exit = none) ∧ (∀ w, runtime.pendingExit w = none) ∧
    ∀ w, runtime.fetchedExit w = none

theorem Runtime.OneProcess.noExitSignal {runtime : Runtime World} (one : runtime.OneProcess) :
    runtime.NoExitSignal := ⟨fun w pid => by rw [one.1], one.2⟩

theorem Runtime.Fetches.exit_none {runtime : Runtime World} (no : runtime.NoExitSignal)
    {pid : EntityId} {w w' : World} {msgs : List (Bool × FullVal)} {exit : Option FullVal}
    (h : runtime.Fetches pid w msgs exit w') : exit = none := by
  induction h with
  | done => rfl
  | @fetch w w₁ w' f msgs exit hf _ _ ih =>
    have e := no.1 w pid
    rw [hf.1] at e
    simp only at e
    rw [e, ih]; rfl

theorem Runtime.Fetches.trans {runtime : Runtime World} {pid : EntityId} {w₀ w₁ w₂ : World}
    {m₁ m₂ : List (Bool × FullVal)}
    (h₁ : runtime.Fetches pid w₀ m₁ none w₁) (h₂ : runtime.Fetches pid w₁ m₂ none w₂) :
    runtime.Fetches pid w₀ (m₁ ++ m₂) none w₂ := by
  generalize hx : (none : Option FullVal) = x at h₁
  induction h₁ with
  | done => simpa using h₂
  | @fetch w w₁' w' f msgs exit hf passed rest ih =>
    have hfe : f.exit = none := by
      cases he : f.exit with
      | none => rfl
      | some e => rw [he] at hx; cases hx
    have hex : exit = none := by
      rw [hfe] at hx; simpa using hx.symm
    subst hex
    have := Runtime.Fetches.fetch (runtime := runtime) (pid := pid) hf passed (ih h₂ rfl)
    simpa [hfe, List.append_assoc] using this

/-- **The source catches up at a wait.** Where the machine is some fetches ahead, all empty, the
source polls the same wait once per fetch: every poll is `.blocked` and moves to the next world of
the chain (`Polls`), and none can end the wait early. -/
inductive Runtime.Polls (runtime : Runtime World) (pid : EntityId) (duration : Option Nat) :
    World → World → Prop
  | done (w : World) : Runtime.Polls runtime pid duration w w
  | poll {w w₁ w' : World} : runtime.wait w pid duration = (.blocked, w₁) →
      Runtime.Polls runtime pid duration w₁ w' → Runtime.Polls runtime pid duration w w'

theorem Runtime.Fetches.polls {runtime : Runtime World} {pid : EntityId} {w w' : World}
    {msgs : List (Bool × FullVal)} {exit : Option FullVal} (h : runtime.Fetches pid w msgs exit w')
    (empty : msgs = []) (alive : exit = none) (duration : Option Nat) :
    runtime.Polls pid duration w w' := by
  induction h with
  | done => exact .done _
  | @fetch w w₁ w' f msgs exit hf passed _ ih =>
    obtain ⟨fm, rfl⟩ := List.append_eq_nil_iff.mp empty
    have fe : f.exit = none := by
      cases he : f.exit with
      | none => rfl
      | some e => rw [he] at alive; cases alive
    have rest : exit = none := by rw [fe] at alive; simpa using alive
    refine .poll ?_ (ih rfl rest)
    have quiet : duration.any (runtime.expired w₁ pid) = false := by
      cases duration <;> simp [passed]
    simp [Runtime.wait, hf.1, fe, fm, quiet]

/-- With messages among the fetches ahead, the source reaches the first fetch that brings some
and scans again with exactly those. -/
theorem Runtime.Fetches.polls_arrive {runtime : Runtime World} {pid : EntityId} {w w' : World}
    {msgs : List (Bool × FullVal)} {exit : Option FullVal} (h : runtime.Fetches pid w msgs exit w')
    (some_ : msgs ≠ []) (alive : exit = none) (duration : Option Nat) :
    ∃ w₀ w₁ first rest, runtime.Polls pid duration w w₀ ∧
      runtime.wait w₀ pid duration = (.arrived first, w₁) ∧ first ≠ [] ∧
      runtime.Fetches pid w₁ rest none w' ∧ msgs = first ++ rest := by
  induction h with
  | done => exact absurd rfl some_
  | @fetch w w₁ w' f msgs exit hf passed tail ih =>
    have fe : f.exit = none := by
      cases he : f.exit with
      | none => rfl
      | some e => rw [he] at alive; cases alive
    have rest : exit = none := by rw [fe] at alive; simpa using alive
    subst rest
    have quiet : duration.any (runtime.expired w₁ pid) = false := by
      cases duration <;> simp [passed]
    by_cases fm : f.messages = []
    · obtain ⟨w₀, w₂, first, rest, polls, arrives, ne, after, eq⟩ := ih (by simpa [fm] using some_) rfl
      exact ⟨w₀, w₂, first, rest, .poll (by simp [Runtime.wait, hf.1, fe, fm, quiet]) polls, arrives,
        ne, after, by simpa [fm] using eq⟩
    · exact ⟨w, w₁, f.messages, msgs, .done _, by simp [Runtime.wait, hf.1, fe, fm, quiet], fm, tail,
        rfl⟩

/-- **The source catches up at a look.** From a world some fetches behind, the next look finds all of
their messages first and ends in the same world. -/
theorem Runtime.Fetches.look {runtime : Runtime World} {pid : EntityId} {w w' : World}
    {msgs : List (Bool × FullVal)} {exit : Option FullVal} (h : runtime.Fetches pid w msgs exit w') :
    runtime.look w pid = (runtime.look w' pid).map fun (ms, w₂) => (msgs ++ ms, w₂) := by
  induction h with
  | done w => cases runtime.look w pid <;> simp
  | fetch hf _ _ ih =>
    rw [hf.2, ih]
    cases runtime.look _ pid <;> simp

/-! A runtime whose world counts its requests: Yield fetches nothing (0 → 1), the receive looks and
finds nothing (1 → 2), the wait's first poll is suspended (2 → 3), its second is over (3 → 4); then a
second receive looks (4 → 5), Yield fetches a message (5 → 6) and the process looks again (6 → 7). -/
def Runtime.expiryWitness : Runtime Nat where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif w _ := (.returned .nil, w)
  send w _ _ _ := (.returned .nil, w)
  fetch w _ := (if w = 5 then { messages := [(false, .nil)] } else {}, w + 1)
  expired w _ _ := w == 4
  look w _ :=
    if w ≤ 1 then some ([], 2) else if w ≤ 4 then some ([], 5)
    else if w = 5 then some ([(false, .nil)], 7) else if w = 6 then some ([], 7) else none

/-- The laws of `look` and `expired` hold together in a run whose timed wait ends: a fetch outside
the wait, a look the source makes from one fetch behind, a suspended poll, the timeout. -/
theorem Runtime.expiryWitness_run (pid : EntityId) :
    Runtime.expiryWitness.Fetches pid 0 [] none 1 ∧
    Runtime.expiryWitness.look 0 pid = some ([], 2) ∧ Runtime.expiryWitness.look 1 pid = some ([], 2) ∧
    Runtime.expiryWitness.Drains pid 2 {} 3 ∧ Runtime.expiryWitness.Drains pid 3 {} 4 ∧
    Runtime.expiryWitness.wait 2 pid (some 5) = (.blocked, 3) ∧
    Runtime.expiryWitness.wait 3 pid (some 5) = (.timedOut [], 4) ∧
    Runtime.expiryWitness.look 4 pid = some ([], 5) ∧
    Runtime.expiryWitness.Fetches pid 5 [(false, .nil)] none 6 ∧
    Runtime.expiryWitness.look 5 pid = some ([(false, .nil)], 7) ∧
    Runtime.expiryWitness.look 6 pid = some ([], 7) := by
  refine ⟨?_, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, ?_, rfl, rfl⟩
  on_goal 2 =>
    exact Runtime.Fetches.fetch (f := { messages := [(false, .nil)] }) (msgs := []) (exit := none)
      (w₁ := 6) ⟨rfl, rfl⟩ (fun _ => rfl) (.done 6)
  exact Runtime.Fetches.fetch (f := {}) (msgs := []) (exit := none) (w₁ := 1) ⟨rfl, rfl⟩
    (fun _ => rfl) (.done 1)

/-- ... and with the law of a fetched exit: the three trusted laws of one runtime. -/
theorem Runtime.expiryWitness_exitFetched : ∀ w pid e, Runtime.expiryWitness.pendingExit w = some e →
    (Runtime.expiryWitness.fetch w pid).1.exit = some e := fun _ _ _ h => by cases h

/-- **`FETCH-LOCAL`** (SIGNAL-FETCH-COMMUTE, message half; per admitted row: R2b-a's column
`beamc_core::mach_verify::linear::table::Admitted::fetch_local`, gate column pending K2's #1713): a
BIF request of an admitted MFA answers the same whether or not the inbound queue of a process
(any `pid`: `bifStep` has no caller pid) was drained before it. The machine fetches at rows the
source does not (Yield), so the two sides call the BIF on worlds a drain apart; the trace then
agrees too (`bifStep_trace_of_outcome`). Nothing is said of the worlds after the call: its only
consumer, `tail_mfa_top` (`Sim/F0/TailMfa.lean`), needs only the answer (no admitted builtin
fetches; the scheduler does while one that yields part-way is out, and such a one has no effect on the world,
`footprint = 0`: either way the order of fetch and effect is moot, `ABI_ROWSAT.md` S1). Not sufficient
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
  /-- **A fetched exit stays with the process** (`SCOPE-LANDING-PENDING`, R-RT-FETCH, `TCB-ORACLE`):
  after a fetch the process holds the exit it held before, else the one the fetch brought (the same
  update as `RowSat`'s of the ghost `proc.pendingExit`). -/
  exitKept : ∀ w pid, runtime.fetchedExit (runtime.fetch w pid).2 =
    (runtime.fetchedExit w).orElse fun _ => (runtime.fetch w pid).1.exit
  /-- **An admitted BIF moves no fetched exit** (`SCOPE-LANDING-PENDING`, `TCB-ORACLE`), whether it
  returns or raises: no row of `ADMITTED` (`mach_verify/linear/table.rs`) writes `pending_exit`, sets
  a heap limit, or fetches signals and then returns. False for `process_flag/2` and the other
  setters of `max_heap_size`, and for a BIF that itself fetches signals before it returns: they are
  outside the admission set. A row with `suspends = true` fetches nothing itself; what the scheduler
  fetches while it is out is the row's own `Runtime.Fetches`. -/
  bifKeepsExit : ∀ w callerMod modAtom funAtom args, admitted modAtom funAtom args.length →
    runtime.fetchedExit (runtime.bifStep w callerMod modAtom funAtom args).2.1 =
      runtime.fetchedExit w
  /-- **A send moves no fetched exit of the sender** (`SCOPE-LANDING-PENDING`, `TCB-ORACLE`): beamrt's
  `send_impl` neither fetches nor writes `pending_exit`. A message to itself is only queued. -/
  sendKeepsExit : ∀ w pid destination message,
    runtime.fetchedExit (runtime.send w pid destination message).2 = runtime.fetchedExit w

/-- **The exit held after a chain of fetches** (`ArrivalsOk.exitKept`): the one held before, else the
first one the chain brought. -/
theorem Runtime.Fetches.fetchedExit {runtime : Runtime World} {admitted : Nat → Nat → Nat → Prop}
    (arr : runtime.ArrivalsOk admitted) {pid : EntityId} {w w' : World}
    {msgs : List (Bool × FullVal)} {exit : Option FullVal}
    (h : runtime.Fetches pid w msgs exit w') :
    runtime.fetchedExit w' = (runtime.fetchedExit w).orElse fun _ => exit := by
  induction h with
  | done w => cases runtime.fetchedExit w <;> rfl
  | @fetch w w₁ w' f msgs exit drains _ _ ih =>
    have kept := arr.exitKept w pid
    rw [drains.1] at kept
    simp only at kept
    rw [ih, kept]
    cases runtime.fetchedExit w <;> rfl

/-- The one-process runtime (nothing ever arrives, no exit is held) gives all of them, for any
admission set. -/
theorem Runtime.OneProcess.arrivalsOk {runtime : Runtime World} (one : runtime.OneProcess)
    {admitted : Nat → Nat → Nat → Prop} : runtime.ArrivalsOk admitted where
  exitFetched w _ _ h := by rw [one.2.1 w] at h; cases h
  exitKept w pid := by rw [one.1 w pid, one.2.2 w]; rfl
  bifKeepsExit _ _ _ _ _ _ := by rw [one.2.2, one.2.2]
  sendKeepsExit _ _ _ _ := by rw [one.2.2, one.2.2]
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
  fetch w _ := if w then ({ messages := [(false, .nil)] }, false) else ({}, false)

/-- `ArrivalsOk` holds of a runtime that delivers messages, for every admission set. -/
theorem Runtime.arrivalWitness_arrivalsOk {admitted : Nat → Nat → Nat → Prop} :
    Runtime.arrivalWitness.ArrivalsOk admitted where
  exitFetched _ _ _ h := by cases h
  exitKept w _ := by cases w <;> rfl
  bifKeepsExit w callerMod modAtom funAtom args _ := by
    unfold Runtime.bifStep
    cases pureOutcome Runtime.arrivalWitness.atomNames modAtom funAtom args <;> rfl
  sendKeepsExit _ _ _ _ := rfl
  fetchLocal := by
    intro pid w w' msgs callerMod modAtom funAtom args _ _
    unfold Runtime.bifStep
    cases hp : pureOutcome Runtime.arrivalWitness.atomNames modAtom funAtom args <;> rfl

theorem Runtime.expiryWitness_arrivalsOk {admitted : Nat → Nat → Nat → Prop} :
    Runtime.expiryWitness.ArrivalsOk admitted where
  exitFetched := Runtime.expiryWitness_exitFetched
  exitKept w _ := by
    simp only [Runtime.expiryWitness]
    split <;> rfl
  bifKeepsExit w callerMod modAtom funAtom args _ := by
    unfold Runtime.bifStep
    cases pureOutcome Runtime.expiryWitness.atomNames modAtom funAtom args <;> rfl
  sendKeepsExit _ _ _ _ := rfl
  fetchLocal := by
    intro pid w w' msgs callerMod modAtom funAtom args _ _
    unfold Runtime.bifStep
    cases hp : pureOutcome Runtime.expiryWitness.atomNames modAtom funAtom args <;> rfl

/-- ... and that runtime is not `OneProcess`: `ArrivalsOk` is strictly weaker than the premise
it replaced. -/
theorem Runtime.arrivalWitness_not_oneProcess (pid : EntityId) :
    ¬ Runtime.arrivalWitness.OneProcess := fun one => by
  have h := congrArg (fun r => r.1.messages) (one.1 true pid)
  simp [Runtime.arrivalWitness] at h

/-- A runtime where an exit signal does arrive: world `0` holds an undelivered `kill`, the first
fetch delivers it, and in every later world it is held for good. -/
def Runtime.exitWitness : Runtime Nat where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif w _ := (.returned .nil, w)
  send w _ _ _ := (.returned .nil, w)
  fetch w _ := if w = 0 then ({ exit := some .nil }, 1) else ({}, w)
  -- the kill is queued in world 0; once fetched (any other world) it is the process's own
  -- (`fetchedExit`, and the ghost), no longer on its way
  pendingExit w := if w = 0 then some .nil else none
  fetchedExit w := if w = 0 then none else some .nil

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
  exitKept w _ := by
    simp only [Runtime.exitWitness]
    by_cases h0 : w = 0
    · subst h0; rfl
    · simp [h0]
  bifKeepsExit w callerMod modAtom funAtom args _ := by
    unfold Runtime.bifStep
    cases pureOutcome Runtime.exitWitness.atomNames modAtom funAtom args <;> rfl
  sendKeepsExit _ _ _ _ := rfl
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
double that is not finite, which beamrt is trusted not to make a float term (`U-RT-FLOAT-FINITE`, TCB_UNTESTED:
`enif_make_double`, the external term format, binary matching and float arithmetic refuse it). -/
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
