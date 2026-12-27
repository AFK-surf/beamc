import BeamcProofs.Sim.FullReprFacts
import BeamcProofs.Sim.MachEv
import BeamcProofs.CertCheck.WorldAheadRow
import BeamcProofs.Spec.FullSsaSpec

/-!
# One native poll of a wait is one poll of the source (V2)

`beamrt_recv_wait` is a runtime call; what it does is the row `RowSem.recvWait` of `MachEv.abiTable`. The source waits
through `Runtime.waitIn` (`Spec.waitTimeout`). The machine may be some fetches ahead of the source (`WorldAhead.Ahead`):
it fetches at a Yield, at the start of the slice that resumes the process and in the call. Every poll of both is a look
(`Runtime.look`), which takes in all of them, so the two go on together:

* `Ahead.recvWait`: a native poll of a timeout other than `0` suspends, times out (returns `1`) or scans again
  (returns `0`) exactly where `Runtime.waitIn` is `blocked`, `timedOut` or `arrived` from the source's own process, and
  leaves the two in one world with related mailboxes;
* `Ahead.recvWait_zero`: with a duration of `0` the call returns `1`, the source polls nothing, and the machine stays
  ahead by what it fetched;
* an infinite wait never returns `1` (`recvWait_infinite`).

Premise (`WaitsFor`): the timeout word represents the wait's operand, as at every call. Nothing is asked of the term:
of one the source does not accept both sides wait for ever (`FullSsa.waitValue`, beamrt `timeout_ms`), so a wait does not
owe that `PrimOp::CheckTimeout` ran before it. That BEAM's `wait_timeout` raises there instead is the lifter's,
which puts the check in front (`Top/LiftReceiveWaitSites.lean`). `WaitsFor.of_operand` gives the premise for an
operand's word, `execWait_duration` says the SSA wait polls for the same duration.

What the row says of beamrt is trusted (`R-RT-TABLE`); machev-probe B1 and C34 measure it on x86-64,
but for a term `CheckTimeout` refuses: compiled code raises before it calls with one, so neither has a case, and that
such a wait is for ever rests on reading `timeout_ms` and its unit test (`a_wait_has_the_sources_duration_or_none`).
-/

namespace BeamcProofs.Sim.MachEv

open BeamcProofs.Spec FullMachine

variable {W : Type}

/-- The timeout word of a wait stands for `duration`: `THE_NON_VALUE` where the `receive` has no `after`, else a term and
the duration a wait on it has. -/
def WaitsFor (arch : Arch) (prog : Prog) (runtime : Runtime W) (s : State W) (duration : Option Nat) : Prop :=
  arch.arg s.m 1 = theNonValue ∧ duration = none ∨
    ∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv ∧ duration = (timeoutValue runtime tv).join

/-- The word that represents a wait's operand stands for the duration the SSA wait has (`execWait_duration`). -/
theorem WaitsFor.of_operand {arch : Arch} {prog : Prog} (runtime : Runtime W) {s : State W} {value : FullVal}
    (repr : FullRepr (heapView arch prog s) (arch.arg s.m 1) value) :
    WaitsFor arch prog runtime s (timeoutValue runtime value).join :=
  .inr ⟨value, repr, rfl⟩

/-- **The SSA wait polls for that duration**, whatever its operand's value: a time limit of `0` ends the wait at once,
and any other wait goes as `Runtime.waitIn` goes for it. -/
theorem execWait_duration (runtime : Runtime W) (s : FullMachine.State W) (resume : Nat) (value : FullVal) :
    waitTimeout runtime s resume (FullSsa.waitValue runtime value) =
      if (timeoutValue runtime value).join = some 0 then
        .next [] { s.advance with process := { s.process with mailbox := s.process.mailbox.reset } }
      else
        match runtime.waitIn s.process (timeoutValue runtime value).join with
        | .arrived process => (jump runtime { s with process } resume).prepend [.evYield]
        | .timedOut process => .next [.evYield] { s.advance with process }
        | .blocked process => .blocked [.evYield] { s with process } := by
  have duration := FullSsa.timeoutValue_waitValue runtime value
  unfold waitTimeout
  simp only [duration]
  try rfl

/-- The duration the row reads off the timeout word is the one it stands for. -/
theorem WaitsFor.functional {arch : Arch} {prog : Prog} {runtime : Runtime W} {s : State W} {duration duration' : Option Nat}
    (accepted : WaitsFor arch prog runtime s duration)
    (timeout : arch.arg s.m 1 = theNonValue ∧ duration' = none ∨
      (∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv ∧ duration' = (timeoutValue runtime tv).join) ∨
      (¬ ∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv) ∧ duration' = none) :
    duration' = duration := by
  rcases accepted with ⟨word, rfl⟩ | ⟨tv, repr, value⟩
  · rcases timeout with ⟨-, e⟩ | ⟨tv', repr', -⟩ | ⟨-, e⟩
    · exact e
    · exact (FullRepr.not_theNonValue (word ▸ repr')).elim
    · exact e
  · rcases timeout with ⟨word, -⟩ | ⟨tv', repr', value'⟩ | ⟨no, -⟩
    · exact (FullRepr.not_theNonValue (word ▸ repr)).elim
    · obtain rfl := repr.functional repr'
      exact value'.trans value.symm
    · exact (no ⟨tv, repr⟩).elim

/-- **A wait without a time limit never times out**: with `THE_NON_VALUE` (`mach.rs` `sel_recv_wait`, a `receive`
without `after`) or `infinity` as the timeout, the call either suspends at its call site or returns `0`. -/
theorem recvWait_infinite {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W} {s s' : State W} {tr : Trace}
    {w₁ : W} (h : RowSem.holds arch abi prog runtime .recvWait s tr w₁ s')
    (forever : WaitsFor arch prog runtime s none) :
    s'.m.pc = s.m.pc ∨ s'.m.regs arch.retReg = 0 := by
  obtain ⟨duration, timeout, msgs, wE, ws, -, -, -, -, rest⟩ := h
  obtain rfl := forever.functional timeout
  dsimp only at rest
  rw [if_neg (by simp)] at rest
  split at rest
  · exact .inl rest.1
  · replace rest := rest.2.2
    split at rest
    · exact .inl rest.1
    · rw [if_neg (by simp)] at rest
      split at rest
      · exact .inr rest.2.2.2
      · exact .inl rest.1

end BeamcProofs.Sim.MachEv

namespace BeamcProofs.CertCheck.WorldAhead

open BeamcProofs.Spec FullMachine BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch Abi Prog RowSem WaitsFor heapView)

variable {World : Type}

theorem MboxRepr.enqueue {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : MboxRepr h mbw mb) (priority : Bool)
    {w : BitVec 64} {v : FullVal} (hv : FullRepr h w v) :
    MboxRepr h (mbw.enqueue priority w) (mb.enqueue priority v) :=
  ⟨List.rel_append r.messages (.cons ⟨r.nextMessage, rfl, hv⟩ .nil), congrArg (· + 1) r.nextMessage, r.nextMarker,
    r.priorityCursor, r.ordinaryCursor, r.peeked, r.markers, r.since⟩

theorem MboxRepr.enqueueAll {h : HeapView} : ∀ {msgs : List (Bool × FullVal)} {ws : List (BitVec 64)} {mbw : MailboxW}
    {mb : Mailbox}, MboxRepr h mbw mb → List.Forall₂ (fun w (m : Bool × FullVal) => FullRepr h w m.2) ws msgs →
      MboxRepr h (mbw.arrive ws (msgs.map (·.1))) (WorldAhead.enqueueAll mb msgs)
  | [], _, _, _, r, came => by cases came; exact r
  | (p, _) :: _, _, _, _, r, came => by
    cases came with
    | cons hv rest =>
      have next := MboxRepr.enqueueAll (r.enqueue p hv) rest
      exact next

theorem MboxRepr.reset {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : MboxRepr h mbw mb) :
    MboxRepr h mbw.reset mb.reset :=
  ⟨r.messages, r.nextMessage, r.nextMarker, rfl, rfl, rfl, r.markers, rfl⟩

theorem MboxRepr.listen {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : MboxRepr h mbw mb) :
    MboxRepr h mbw.listen mb.listen :=
  { r with since := congrArg some r.nextMessage }

theorem MboxRepr.heard {h : HeapView} {mbw : MailboxW} {mb : Mailbox} (r : MboxRepr h mbw mb) :
    MboxRepr h mbw.heard mb.heard :=
  { r with since := rfl }

theorem enqueueAll_since : ∀ (msgs : List (Bool × FullVal)) (mb : Mailbox), (enqueueAll mb msgs).since = mb.since
  | [], _ => rfl
  | (p, v) :: msgs, mb => enqueueAll_since msgs (mb.enqueue p v)

theorem enqueueAll_reset : ∀ (msgs : List (Bool × FullVal)) (mb : Mailbox),
    (enqueueAll mb msgs).reset = enqueueAll mb.reset msgs
  | [], _ => rfl
  | (p, v) :: msgs, mb => enqueueAll_reset msgs (mb.enqueue p v)

/-- **One native poll is one poll of the source**, however far ahead the machine is: a message that it
fetched, before the wait or in it, is there for both when they answer, so a time that is over ends the wait on both
sides whichever fetch brought one. Where nothing wakes the process again (`look` is `none`) both stay suspended. `pid`, `world` and `view` are `RowSat`'s. -/
theorem Ahead.recvWait {runtime : Runtime World} {arch : Arch} {abi : Abi} {prog : Prog} {σs : State World}
    {σt σt' : MachEv.State World} {tr : Trace} {w₁ : World} {duration : Option Nat}
    (fa : runtime.FetchApart σt.proc.pid prog.f0Adm)
    (ahead : Ahead runtime arch prog σs σt) (h : RowSem.holds arch abi prog runtime .recvWait σt tr w₁ σt')
    (accepted : WaitsFor arch prog runtime σt duration) (positive : duration ≠ some 0)
    (pid : σt'.proc.pid = σt.proc.pid) (world : σt'.proc.world = w₁)
    (view : (heapView arch prog σt).Le (heapView arch prog σt')) :
    ∃ process, Ahead runtime arch prog { σs with process } σt' ∧
      (runtime.waitIn σs.process duration = .blocked process ∧ tr = [.evYield] ∧ σt'.m.pc = σt.m.pc ∨
        runtime.waitIn σs.process duration = .timedOut process ∧ tr = [.evYield] ∧ σt'.m.pc = σt.m.pc + 1 ∧
          σt'.m.regs arch.retReg = 1 ∨
        runtime.waitIn σs.process duration = .arrived process ∧ tr = [] ∧ σt'.m.pc = σt.m.pc + 1 ∧
          σt'.m.regs arch.retReg = 0) := by
  obtain ⟨samePid, pending, behind, box⟩ := ahead
  obtain ⟨duration', timeout, msgs, wE, ws, fetched, came, -, -, rest⟩ := h
  obtain rfl := accepted.functional timeout
  dsimp only at rest
  rw [if_neg positive] at rest
  cases answer : runtime.look wE σt.proc.pid with
  | none =>
    -- Nothing wakes the process again: both stay where they are, the machine as far ahead as it is.
    rw [answer] at rest
    dsimp only at rest
    obtain ⟨pc, still, trace, mbox, -⟩ := rest
    have sourceLook : runtime.look σs.process.world σs.process.pid = none := by
      rw [samePid, fa.look (fetched.apart behind), answer]
      rfl
    refine ⟨σs.process, ⟨samePid.trans pid.symm, pending ++ msgs, ?_, ?_⟩, .inl ⟨?_, trace, pc⟩⟩
    · rw [pid, world, still]
      exact fetched.apart behind
    · rw [mbox]
      show MboxRepr _ _ (WorldAhead.enqueueAll σs.process.mailbox _)
      rw [enqueueAll_append]
      exact (box.mono view).enqueueAll came
    · unfold Runtime.waitIn
      simp only [sourceLook]
  | some found =>
  obtain ⟨later, w⟩ := found
  rw [answer] at rest
  dsimp only at rest
  obtain ⟨nothing, moved, rest⟩ := rest
  have looked : runtime.look wE σt.proc.pid = some ([], w₁) := by rw [answer, nothing, moved]
  -- The source's look finds what the machine was ahead by and what this poll fetched.
  have sourceLook : runtime.look σs.process.world σs.process.pid = some (pending ++ msgs, w₁) := by
    rw [samePid, fa.look (fetched.apart behind), looked]
    simp
  let mailbox := WorldAhead.enqueueAll σs.process.mailbox (pending ++ msgs)
  have both : MboxRepr (heapView arch prog σt') (σt.proc.mbox.arrive ws (msgs.map (·.1))) mailbox := by
    show MboxRepr _ _ (WorldAhead.enqueueAll _ _)
    rw [enqueueAll_append]
    exact (box.mono view).enqueueAll came
  have since : σt.proc.mbox.since = σs.process.mailbox.since := box.since.trans (enqueueAll_since ..)
  have related {mb : Mailbox} (r : MboxRepr (heapView arch prog σt') σt'.proc.mbox mb) :
      Ahead runtime arch prog { σs with process := { σs.process with world := w₁, mailbox := mb } } σt' :=
    .start (samePid.trans pid.symm) world.symm r
  have polled : runtime.waitIn σs.process duration' =
      match σs.process.mailbox.since with
      | none => .blocked { σs.process with world := w₁, mailbox := mailbox.listen }
      | some start =>
        if duration'.any (runtime.expired w₁ σs.process.pid) then
          .timedOut { σs.process with world := w₁, mailbox := mailbox.reset }
        else if start < mailbox.nextMessage then .arrived { σs.process with world := w₁, mailbox := mailbox.heard }
        else .blocked { σs.process with world := w₁, mailbox } := by
    unfold Runtime.waitIn
    rw [sourceLook]
    rfl
  rw [polled, samePid]
  rw [since] at rest
  cases begun : σs.process.mailbox.since with
  | none =>
    rw [begun, if_pos rfl] at rest
    obtain ⟨pc, trace, mbox, -⟩ := rest
    exact ⟨_, related (mbox ▸ both.listen), .inl ⟨rfl, trace, pc⟩⟩
  | some start =>
    rw [begun, if_neg (by simp)] at rest
    dsimp only
    by_cases over : duration'.any (runtime.expired w₁ σt.proc.pid) = true
    · rw [if_pos over] at rest ⊢
      obtain ⟨pc, trace, mbox, ret⟩ := rest
      exact ⟨_, related (mbox ▸ both.reset), .inr (.inl ⟨rfl, trace, pc, ret⟩)⟩
    · rw [if_neg over] at rest ⊢
      rw [both.nextMessage] at rest
      by_cases new : start < mailbox.nextMessage
      · rw [if_pos (by simpa using new)] at rest
        rw [if_pos new]
        obtain ⟨pc, trace, mbox, ret⟩ := rest
        exact ⟨_, related (mbox ▸ both.heard), .inr (.inr ⟨rfl, trace, pc, ret⟩)⟩
      · rw [if_neg (by simpa using new)] at rest
        rw [if_neg new]
        obtain ⟨pc, trace, mbox, -⟩ := rest
        exact ⟨_, related (mbox ▸ both), .inl ⟨rfl, trace, pc⟩⟩

/-- **A duration of `0`**: the call returns `1`, the source forgets its scan (`Spec.waitTimeout`) and polls nothing, and
the machine stays ahead, by what the call fetched too. -/
theorem Ahead.recvWait_zero {runtime : Runtime World} {arch : Arch} {abi : Abi} {prog : Prog} {σs : State World}
    {σt σt' : MachEv.State World} {tr : Trace} {w₁ : World}
    (ahead : Ahead runtime arch prog σs σt) (h : RowSem.holds arch abi prog runtime .recvWait σt tr w₁ σt')
    (accepted : WaitsFor arch prog runtime σt (some 0))
    (pid : σt'.proc.pid = σt.proc.pid) (world : σt'.proc.world = w₁)
    (view : (heapView arch prog σt).Le (heapView arch prog σt')) :
    Ahead runtime arch prog
        { σs with process := { σs.process with mailbox := σs.process.mailbox.reset } } σt' ∧
      tr = [] ∧ σt'.m.pc = σt.m.pc + 1 ∧ σt'.m.regs arch.retReg = 1 := by
  obtain ⟨samePid, pending, behind, box⟩ := ahead
  obtain ⟨duration', timeout, msgs, wE, ws, fetched, came, -, -, rest⟩ := h
  obtain rfl := accepted.functional timeout
  dsimp only at rest
  rw [if_pos rfl] at rest
  obtain ⟨pc, rfl, trace, mbox, ret⟩ := rest
  refine ⟨⟨samePid.trans pid.symm, pending ++ msgs, ?_, ?_⟩, trace, pc, ret⟩
  · rw [pid, world]; exact fetched.apart behind
  · rw [mbox]
    show MboxRepr _ _ (WorldAhead.enqueueAll σs.process.mailbox.reset _)
    rw [← enqueueAll_reset, enqueueAll_append]
    exact ((box.mono view).enqueueAll came).reset

end BeamcProofs.CertCheck.WorldAhead
