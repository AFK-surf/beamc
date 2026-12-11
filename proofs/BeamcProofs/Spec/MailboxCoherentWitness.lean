import BeamcProofs.Spec.FullRuntime

/-!
# A runtime that satisfies `Runtime.MailboxCoherent`

The witness R10 asks for: a concrete message oracle meets every clause of
`Runtime.MailboxCoherent`, so the premise is not vacuous. The world is the
signal queue of each process, as in beamrt (`fetch_signals` moves a process's
arrived messages into its local queue). A send to a local pid appends to the
target's queue; a fetch takes the whole queue; a wait returns the queue if it
is not empty and blocks otherwise.
-/

namespace BeamcProofs.Spec.MailboxCoherentWitness

open Spec

/-- The arrived, not yet fetched messages of each process. -/
abbrev Queues := EntityId → List (Bool × FullVal)

def setQueue (world : Queues) (pid : EntityId) (queue : List (Bool × FullVal)) : Queues :=
  fun q => if q = pid then queue else world q

@[simp] theorem setQueue_self (world : Queues) (pid : EntityId) (queue : List (Bool × FullVal)) :
    setQueue world pid queue pid = queue := by simp [setQueue]

theorem setQueue_ne (world : Queues) {pid q : EntityId} (ne : q ≠ pid) (queue : List (Bool × FullVal)) :
    setQueue world pid queue q = world q := by simp [setQueue, ne]

def send (world : Queues) (_ : EntityId) (destination msg : FullVal) : BifOutcome × Queues :=
  match destination with
  | .pid target => (.returned msg, setQueue world target (world target ++ [(false, msg)]))
  | _ => (.returned msg, world)

def fetch (world : Queues) (pid : EntityId) : List (Bool × FullVal) × Queues :=
  (world pid, setQueue world pid [])

def wait (world : Queues) (pid : EntityId) (_ : Option Nat) : WaitOutcome × Queues :=
  if world pid = [] then (.blocked, world) else (.arrived (world pid), setQueue world pid [])

def runtime : Runtime Queues where
  atoms := ⟨0, 0⟩
  tryClauseAtom := 0
  exceptionExitAtom := 0
  infinityAtom := 0
  timeoutValueAtom := 0
  allAtom := 0
  invokeBif := fun world _ => (.returned .nil, world)
  send := send
  wait := wait
  fetch := fetch

theorem runtime_mailboxCoherent : runtime.MailboxCoherent where
  fetch_idle world pid empty := by
    change world pid = [] at empty
    change setQueue world pid [] = world
    funext q
    by_cases same : q = pid
    · subst same; simp [empty]
    · simp [setQueue_ne world same]
  fetch_drains world pid := by
    change setQueue world pid [] pid = []
    simp
  wait_after_fetch world pid duration arrived := by
    change world pid ≠ [] at arrived
    change wait world pid duration = (.arrived (world pid), setQueue world pid [])
    simp [wait, arrived]
  self_delivery world pid msg outcome next sent := by
    change (send world pid (.pid pid) msg) = (outcome, next) at sent
    simp only [send, Prod.mk.injEq] at sent
    refine ⟨false, ?_⟩
    change (false, msg) ∈ next pid
    rw [← sent.2]
    simp

end BeamcProofs.Spec.MailboxCoherentWitness
