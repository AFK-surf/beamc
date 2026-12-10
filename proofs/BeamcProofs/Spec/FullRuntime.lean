import BeamcProofs.Spec.EventTrace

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

def enqueue (mb : Mailbox) (priority : Bool) (value : FullVal) : Mailbox :=
  { mb with
    messages := mb.messages ++ [⟨mb.nextMessage, priority, value⟩]
    nextMessage := mb.nextMessage + 1
    priorityCursor := if priority then 0 else mb.priorityCursor
    peeked := if priority then none else mb.peeked }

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
  invokeBif : BifOracle World
  /-- The environment resolves pids, ports, registered names and remote destinations. -/
  send : World → EntityId → FullVal → FullVal → BifOutcome × World
  wait : World → EntityId → Option Nat → WaitOutcome × World
  /-- Move the messages that have arrived for a process into its local queue, in arrival
  order (`erts_proc_sig_fetch`). OTP fetches at each receive peek (`loop_rec`, beamrt
  `recv_peek_impl`) and on entry to a receive wait (`recv_wait_body`), so a message that has
  arrived is visible there even under `after 0`. The default delivers nothing; its
  meaning is pinned by `Runtime.MailboxCoherent`. beamrt also fetches at the start of each
  slice (`prepare_slice`), before `exit(self(), _)` ends the process and before a marker
  reserve; none of these can be told apart from fetching at the next peek or wait, the only
  places the local queue is read (a marker reserve: see `recvMarkerReserve`). A BIF that reads
  the caller's own mailbox (`process_info(self(), message_queue_len)`) is answered by the
  oracle from the world alone (`SELF-MAILBOX-BIF`). -/
  fetch : World → EntityId → List (Bool × FullVal) × World := fun world _ => ([], world)

def Runtime.callBif (runtime : Runtime World) (process : Process World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    BifOutcome × Process World × Event :=
  let request := BifRequest.at runtime.atoms callerMod modAtom funAtom args
  let (outcome, world) := runtime.invokeBif process.world request
  (outcome, { process with world }, request.event outcome)

theorem Runtime.callBif_refines (runtime : Runtime World) (process : Process World)
    (callerMod modAtom funAtom : Nat) (args : List FullVal)
    {contract : World → BifRequest → BifOutcome → World → Prop}
    (h : OracleRefines runtime.invokeBif contract) :
    let request := BifRequest.at runtime.atoms callerMod modAtom funAtom args
    let (outcome, next, event) := runtime.callBif process callerMod modAtom funAtom args
    contract process.world request outcome next.world ∧ event = request.event outcome := by
  dsimp [Runtime.callBif]
  exact ⟨h _ _, rfl⟩

/-- Fetch the arrived messages of the process into its local queue. -/
def Process.fetchSignals (runtime : Runtime World) (process : Process World) : Process World :=
  let fetched := runtime.fetch process.world process.pid
  let mailbox := fetched.1.foldl (fun box (priority, term) => box.enqueue priority term) process.mailbox
  { process with world := fetched.2, mailbox := mailbox }

/-- A fetch changes only the mailbox and the world. -/
@[simp] theorem Process.fetchSignals_heap (runtime : Runtime World) (process : Process World) :
    (process.fetchSignals runtime).heap = process.heap := rfl

@[simp] theorem Process.fetchSignals_pid (runtime : Runtime World) (process : Process World) :
    (process.fetchSignals runtime).pid = process.pid := rfl

@[simp] theorem Process.fetchSignals_reds (runtime : Runtime World) (process : Process World) :
    (process.fetchSignals runtime).reds = process.reds := rfl

/-- The well-formedness of the message oracle (`META-RT`; the runtime's signal queue):
1. *one batch*: a fetch takes everything that has arrived, so an immediate second fetch
   finds nothing, and a fetch that finds nothing leaves the world alone;
2. *one stream*: a wait does not deliver a message a fetch would have delivered first — when
   messages have arrived, a wait returns exactly them;
3. *self delivery*: a message a process sends itself is in the next fetch of that process. -/
structure Runtime.MailboxCoherent (runtime : Runtime World) : Prop where
  fetch_idle : ∀ world pid, (runtime.fetch world pid).1 = [] → (runtime.fetch world pid).2 = world
  fetch_drains : ∀ world pid, (runtime.fetch (runtime.fetch world pid).2 pid).1 = []
  wait_after_fetch : ∀ world pid duration, (runtime.fetch world pid).1 ≠ [] →
    runtime.wait world pid duration =
      (.arrived (runtime.fetch world pid).1, (runtime.fetch world pid).2)
  self_delivery : ∀ world pid msg outcome next, runtime.send world pid (.pid pid) msg = (outcome, next) →
    ∃ priority, (priority, msg) ∈ (runtime.fetch next pid).1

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
