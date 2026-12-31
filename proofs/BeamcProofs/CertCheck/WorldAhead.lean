import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.MailboxW
import BeamcProofs.Spec.FetchApart

/-!
# The machine is some messages ahead of the source (CUT-WORLD-AHEAD; LV, with V5, Front C, Fable)

F0's `MachRel.ahead` for the cut route: the two processes have one pid, the machine's world has fetched
messages the source's has not (`pending`: the machine fetches at rows the source has no counterpart for, `Yield`;
`Runtime.Apart`, over the builtins admitted by name), and its mailbox is the source's with `pending` enqueued. It reads the two current processes and no frame, so it
holds at every index of a run, the callee's included, and a pop of the stack needs nothing for it.

It is a conjunct of the whole-program `Stack` (`StackRun.StackR`), not of `CutContract`. The `unwind` indices carry
it too (`CutWhole.UnwStacked`, at the callers still on the stack): a raise's row keeps it (`RaiseHere.unwStacked_raise`
at a lowered `Raise`, `RtOutRun.unwStacked_here` at a builtin's), and the propagation code changes neither process.
So a caller that catches has it where the exception lands. A BIF call whose own code checks for the exception (U1)
goes on in its frame and keeps the `Stack` (`RtOutRun.runs_raised`).

* `MboxRepr`: `MailboxW.Repr` without `wf`, which speaks of the source's own mailbox (its arrival ids increase) and
  which the boot does not give; only the receive rows read it.
* `Ahead.keep`: a step that leaves both processes' world, mailbox and pid keeps it, the heap view growing. A step that
  collects or fetches does not go by it: the words move or the world does (`Ahead.row`, the runtime calls' lemma,
  Front C).
* `Ahead.start`: with the two worlds equal and the mailboxes related, `pending = []`.
-/

namespace BeamcProofs.CertCheck.WorldAhead

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MailboxW (MsgRepr)

variable {World : Type}

/-- **The machine mailbox decodes to the source's** (`MailboxW.Repr` without `wf`). -/
structure MboxRepr (h : HeapView) (mbw : MailboxW) (mb : Mailbox) : Prop where
  messages : List.Forall₂ (MsgRepr h) mbw.messages mb.messages
  nextMessage : mbw.nextMessage = mb.nextMessage
  nextMarker : mbw.nextMarker = mb.nextMarker
  priorityCursor : mbw.priorityCursor = mb.priorityCursor
  ordinaryCursor : mbw.ordinaryCursor = mb.ordinaryCursor
  peeked : mbw.peeked = mb.peeked.map fun m => (m.id, m.priority)
  markers : mbw.markers = mb.markers
  since : mbw.since = mb.since

/-- `MboxRepr` is `MailboxW.Repr`'s other eight fields: a change of one definition breaks this proof. To become
`Repr extends MboxRepr` in `Sim/MailboxW.lean` with CUT-WORLD-AHEAD's own PR (a rebuild of all that is above it). -/
theorem repr_iff {h : HeapView} {mbw : MailboxW} {mb : Mailbox} :
    MailboxW.Repr h mbw mb ↔ MboxRepr h mbw mb ∧ mb.WF :=
  ⟨fun r => ⟨⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, r.ordinaryCursor, r.peeked, r.markers,
        r.since⟩,
      r.wf⟩,
    fun ⟨r, wf⟩ =>
      ⟨r.messages, r.nextMessage, r.nextMarker, r.priorityCursor, r.ordinaryCursor, r.peeked, r.markers,
        r.since, wf⟩⟩

/-- The messages of some fetches enqueued, in order. -/
def enqueueAll (mb : Mailbox) (msgs : List (Bool × FullVal)) : Mailbox :=
  msgs.foldl (fun mb m => mb.enqueue m.1 m.2) mb

theorem enqueueAll_append (mb : Mailbox) (m₁ m₂ : List (Bool × FullVal)) :
    enqueueAll mb (m₁ ++ m₂) = enqueueAll (enqueueAll mb m₁) m₂ := by
  simp [enqueueAll, List.foldl_append]

/-- **The machine is some messages ahead of the source.** -/
structure Ahead (runtime : Runtime World) (arch : MachEv.Arch) (prog : MachEv.Prog)
    (σs : State World) (σt : MachEv.State World) : Prop where
  pid : σs.process.pid = σt.proc.pid
  world : ∃ pending, runtime.Apart σt.proc.pid prog.f0Adm σs.process.world pending σt.proc.world ∧
    MboxRepr (MachEv.heapView arch prog σt) σt.proc.mbox (enqueueAll σs.process.mailbox pending)

/-- The mailbox's words keep their values where the heap view grows. -/
theorem MboxRepr.mono {h h' : HeapView} {mbw : MailboxW} {mb : Mailbox} (le : h.Le h')
    (r : MboxRepr h mbw mb) : MboxRepr h' mbw mb :=
  { r with messages := r.messages.imp fun _ _ m => ⟨m.1, m.2.1, FullRepr.mono le m.2.2⟩ }

/-- **A step that touches neither process's world, mailbox or pid** keeps `Ahead`, the heap view growing. -/
theorem Ahead.keep {runtime : Runtime World} {arch : MachEv.Arch} {prog : MachEv.Prog}
    {σs σs' : State World} {σt σt' : MachEv.State World} (h : Ahead runtime arch prog σs σt)
    (sw : σs'.process.world = σs.process.world) (sm : σs'.process.mailbox = σs.process.mailbox)
    (sp : σs'.process.pid = σs.process.pid)
    (tw : σt'.proc.world = σt.proc.world) (tm : σt'.proc.mbox = σt.proc.mbox) (tp : σt'.proc.pid = σt.proc.pid)
    (view : (MachEv.heapView arch prog σt).Le (MachEv.heapView arch prog σt')) :
    Ahead runtime arch prog σs' σt' := by
  obtain ⟨pid, pending, f, m⟩ := h
  refine ⟨by rw [sp, tp]; exact pid, pending, ?_, ?_⟩
  · rw [tp, sw, tw]; exact f
  · rw [tm, sm]; exact m.mono view

/-- **Where a run starts**: one world, one pid, and the mailboxes related. -/
theorem Ahead.start {runtime : Runtime World} {arch : MachEv.Arch} {prog : MachEv.Prog}
    {σs : State World} {σt : MachEv.State World} (pid : σs.process.pid = σt.proc.pid)
    (world : σs.process.world = σt.proc.world)
    (mbox : MboxRepr (MachEv.heapView arch prog σt) σt.proc.mbox σs.process.mailbox) :
    Ahead runtime arch prog σs σt :=
  ⟨pid, [], by rw [world]; exact .same _, mbox⟩

end BeamcProofs.CertCheck.WorldAhead
