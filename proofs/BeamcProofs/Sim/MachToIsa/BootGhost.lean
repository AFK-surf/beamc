import BeamcProofs.Sim.MachToIsa.BootEntered

/-!
# The boot ghost is the source process's: its pid and its mailbox's bookkeeping

`BootEnteredX86` / `BootEnteredA64` give the entry state for *some* ghost process `proc`. No clause of
`BootEnteredCore` reads `proc.pid`, and of `proc.mbox` they read the words only. So the ghost can be
taken with the source process's pid and with its mailbox's ids, lanes, cursors, peeked message and
markers (`CUT-WORLD-AHEAD`), with no new clause in `META-LOAD`.

What this does not give is `Mailbox.WF` of the source's mailbox (`MailboxW.Repr.wf`): it is a fact about
the process the caller chose, which `ExportBoot.entered` does not state. The rows that own the mailbox
need it: whoever admits one owes it (a clause of `META-LOAD`, as `ExportBoot.entered_fresh` is), and
until then the relation of the two mailboxes is `MailboxW.Repr` without `wf`.
-/

namespace BeamcProofs.Sim

open BeamcProofs.Spec

/-- The mailbox `mb` over the words `ws` of its messages. -/
def MailboxW.ofWords (mb : Mailbox) (ws : List (BitVec 64)) : MailboxW where
  messages := List.zipWith (fun m w => ⟨m.id, m.priority, w⟩) mb.messages ws
  nextMessage := mb.nextMessage
  nextMarker := mb.nextMarker
  priorityCursor := mb.priorityCursor
  ordinaryCursor := mb.ordinaryCursor
  peeked := mb.peeked.map fun m => (m.id, m.priority)
  markers := mb.markers
  since := mb.since

theorem MailboxW.ofWords_words {h : HeapView} {mb : Mailbox} {ws : List (BitVec 64)}
    (repr : List.Forall₂ (FullRepr h) ws (mb.messages.map (·.value))) :
    (MailboxW.ofWords mb ws).words = ws := by
  unfold MailboxW.ofWords MailboxW.words
  generalize mb.messages = ms at repr
  induction ms generalizing ws with
  | nil => cases repr; rfl
  | cons m ms ih =>
    cases repr with
    | cons _ rest => simpa using ih rest

/-- Its messages decode to `mb`'s: same ids and lanes, each word its message's value. The other fields
are `mb`'s by definition, so this is all of `MailboxW.Repr` but `wf`. -/
theorem MailboxW.ofWords_messages {h : HeapView} {mb : Mailbox} {ws : List (BitVec 64)}
    (repr : List.Forall₂ (FullRepr h) ws (mb.messages.map (·.value))) :
    List.Forall₂ (MailboxW.MsgRepr h) (MailboxW.ofWords mb ws).messages mb.messages := by
  show List.Forall₂ (MailboxW.MsgRepr h)
    (List.zipWith (fun (m : Message) w => (⟨m.id, m.priority, w⟩ : MsgW)) mb.messages ws) mb.messages
  generalize mb.messages = ms at repr
  induction ms generalizing ws with
  | nil => cases repr; exact .nil
  | cons m ms ih =>
    cases repr with
    | cons head rest => exact .cons ⟨rfl, rfl, head⟩ (ih rest)

/-- It decodes to `mb` when `mb` is well formed. -/
theorem MailboxW.ofWords_repr {h : HeapView} {mb : Mailbox} {ws : List (BitVec 64)}
    (repr : List.Forall₂ (FullRepr h) ws (mb.messages.map (·.value))) (wf : mb.WF) :
    MailboxW.Repr h (MailboxW.ofWords mb ws) mb :=
  ⟨MailboxW.ofWords_messages repr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, wf⟩

namespace BootEntered

open BeamcProofs.Sim.MachEv

variable {W : Type}

/-- `BootEnteredCore` reads neither the ghost's pid nor more of its mailbox than the words. -/
theorem BootEnteredCore.withGhost {arch : Arch} {abi : Abi} {literals : ConstArea} {ctxV heapV spV : BitVec 64}
    {mem : Memory} {args : List FullVal} {process : Process W} {proc : Proc W}
    {stackLo stackTop : BitVec 64}
    (core : BootEnteredCore arch abi literals ctxV heapV spV mem args process proc stackLo stackTop)
    (pid : EntityId) (mbox : MailboxW) (words : mbox.words = proc.mbox.words) :
    BootEnteredCore arch abi literals ctxV heapV spV mem args process
      { proc with pid := pid, mbox := mbox } stackLo stackTop where
  ctx := core.ctx
  noExit := core.noExit
  lo := core.lo
  spLo := core.spLo
  spHi := core.spHi
  align := core.align
  limitLo := core.limitLo
  limitHi := core.limitHi
  sep := core.sep
  xsep := core.xsep
  args := core.args
  world := core.world
  mailbox := by
    show ArgsRepr (bootHeap arch literals (bootView heapV mem proc stackLo stackTop)) mbox.words _
    rw [words]
    exact core.mailbox
  youngHp := core.youngHp
  hpAlign := core.hpAlign
  fresh := core.fresh
  noWrap := core.noWrap
  offMem := core.offMem
  literalsMem := core.literalsMem
  offSep := core.offSep
  binsMem := core.binsMem
  binsSep := core.binsSep

/-- The ghost with the source process's pid and mailbox bookkeeping. -/
theorem BootEnteredCore.asProcess {arch : Arch} {abi : Abi} {literals : ConstArea}
    {ctxV heapV spV : BitVec 64} {mem : Memory} {args : List FullVal} {process : Process W}
    {proc : Proc W} {stackLo stackTop : BitVec 64}
    (core : BootEnteredCore arch abi literals ctxV heapV spV mem args process proc stackLo stackTop) :
    ∃ proc' : Proc W, proc'.pid = process.pid ∧
      proc'.mbox = MailboxW.ofWords process.mailbox proc'.mbox.words ∧
      BootEnteredCore arch abi literals ctxV heapV spV mem args process proc' stackLo stackTop := by
  have words := MailboxW.ofWords_words core.mailbox
  refine ⟨{ proc with pid := process.pid, mbox := MailboxW.ofWords process.mailbox proc.mbox.words },
    rfl, ?_, core.withGhost _ _ words⟩
  show MailboxW.ofWords process.mailbox proc.mbox.words =
    MailboxW.ofWords process.mailbox (MailboxW.ofWords process.mailbox proc.mbox.words).words
  rw [words]

/-- The x86-64 entry state with such a ghost. -/
theorem BootEnteredX86.asProcess {abi : Abi} {literals : ConstArea} {args : List FullVal}
    {process : Process W} {x : X86St} (h : BootEnteredX86 abi literals args process x) :
    ∃ (proc : Proc W) (stackLo stackTop : BitVec 64), proc.pid = process.pid ∧
      proc.mbox = MailboxW.ofWords process.mailbox proc.mbox.words ∧
      BootEnteredCore Arch.x86 abi literals (x.r Arch.x86.ctxReg) (x.r Arch.x86.heapReg)
        (x.r Arch.x86.spReg) x.mem args process proc stackLo stackTop := by
  obtain ⟨_, lo, top, core⟩ := h
  obtain ⟨proc, pid, mbox, core⟩ := core.asProcess
  exact ⟨proc, lo, top, pid, mbox, core⟩

/-- The AArch64 entry state with such a ghost. -/
theorem BootEnteredA64.asProcess {abi : Abi} {literals : ConstArea} {args : List FullVal}
    {process : Process W} {x : A64St} (h : BootEnteredA64 abi literals args process x) :
    ∃ (proc : Proc W) (stackLo stackTop : BitVec 64), proc.pid = process.pid ∧
      proc.mbox = MailboxW.ofWords process.mailbox proc.mbox.words ∧
      BootEnteredCore Arch.a64 abi literals (a64Regs x Arch.a64.ctxReg)
        (a64Regs x Arch.a64.heapReg) (a64Regs x Arch.a64.spReg) x.mem args process proc stackLo stackTop := by
  obtain ⟨_, lo, top, core⟩ := h
  obtain ⟨proc, pid, mbox, core⟩ := core.asProcess
  exact ⟨proc, lo, top, pid, mbox, core⟩

end BootEntered

end BeamcProofs.Sim
