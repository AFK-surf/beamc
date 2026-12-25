import BeamcProofs.Sim.FullReprFacts
import BeamcProofs.Sim.MachEv

/-!
# The native wait agrees with `Runtime.wait` (RT-RECVWAIT; V2)

`beamrt_recv_wait` is a runtime call; what it does is the row `RowSem.recvWait` of `MachEv.abiTable`. The source waits
through `Runtime.wait` (`Spec.waitTimeout`). `recvWait_poll` reads the row as polls of the source: behind the fetches
the runtime made outside the wait (`Runtime.Fetches`, which the source catches up with by `Fetches.polls` and
`Fetches.polls_arrive`), one native poll is one `Runtime.wait`, in the same world and for the same duration:

* the call returns `1` with a duration other than `0` only where `Runtime.wait` says `timedOut`;
* the call returns `0`, or suspends at its call site, only where `Runtime.wait` says `arrived` or `blocked`, by whether
  the poll's fetch brought a message;
* a duration of `0` asks no `Runtime.wait`: `Spec.waitTimeout` leaves the wait without one too;
* an infinite wait never returns `1` (`recvWait_infinite`).

What the row says of beamrt is trusted (`R-RT-TABLE`); machev-probe B1 and C34 measure it on x86-64.
-/

namespace BeamcProofs.Sim.MachEv

open BeamcProofs.Spec FullMachine

variable {W : Type}

/-- What a poll that has not timed out answers: scan again if its fetch brought a message, else wait on. -/
def pollOutcome (f : Fetched) : WaitOutcome :=
  if f.messages.isEmpty then .blocked else .arrived f.messages

/-- **One native poll is one `Runtime.wait`.** -/
theorem recvWait_poll {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W} {s s' : State W} {tr : Trace}
    {w₁ : W} (h : RowSem.holds arch abi prog runtime .recvWait s tr w₁ s') :
    ∃ (duration : Option Nat) (msgs : List (Bool × FullVal)) (w₀ : W) (f : Fetched),
      (arch.arg s.m 1 = theNonValue ∧ duration = none ∨
        (∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv ∧
          (timeoutValue runtime tv = some duration ∨ timeoutValue runtime tv = none)) ∨
        (¬ ∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv) ∧ duration = none) ∧
      runtime.Fetches s.proc.pid s.proc.world msgs none w₀ ∧
      (duration = some 0 ∧ runtime.fetch w₀ s.proc.pid = (f, w₁) ∧ tr = [] ∧ s'.m.pc = s.m.pc + 1 ∧
          s'.m.regs arch.retReg = 1 ∨
        duration ≠ some 0 ∧ runtime.wait w₀ s.proc.pid duration = (.timedOut f.messages, w₁) ∧ tr = [.evYield] ∧
          s'.m.pc = s.m.pc + 1 ∧ s'.m.regs arch.retReg = 1 ∨
        duration ≠ some 0 ∧ runtime.wait w₀ s.proc.pid duration = (pollOutcome f, w₁) ∧
          (tr = [] ∧ s'.m.pc = s.m.pc + 1 ∧ s'.m.regs arch.retReg = 0 ∨ tr = [.evYield] ∧ s'.m.pc = s.m.pc)) := by
  obtain ⟨duration, timeout, msgs, w₀, f, ws, ahead, drains, -, noExit, -, rest⟩ := h
  have alive : f.exit = none := by
    cases hp : s.proc.pendingExit with
    | none => rw [hp] at noExit; exact noExit
    | some e => rw [hp] at noExit; cases noExit
  have fetched : runtime.fetch w₀ s.proc.pid = (f, w₁) := drains.1
  have again : (∀ ms, runtime.expired w₁ s.proc.pid ms = false) →
      runtime.wait w₀ s.proc.pid duration = (pollOutcome f, w₁) := fun quiet => by
    have q : duration.any (runtime.expired w₁ s.proc.pid) = false := by cases duration <;> simp [quiet]
    unfold Runtime.wait pollOutcome
    rw [fetched]
    simp only [alive, Option.isSome_none, Bool.false_eq_true, if_false, q]
    by_cases e : f.messages.isEmpty = true <;> simp [e]
  refine ⟨duration, msgs, w₀, f, timeout, ahead, ?_⟩
  dsimp only at rest
  by_cases zero : duration = some 0
  · rw [if_pos zero] at rest
    obtain ⟨pc, -, trace, -, ret⟩ := rest
    exact .inl ⟨zero, fetched, trace, pc, ret⟩
  · rw [if_neg zero] at rest
    refine .inr ?_
    split at rest
    · obtain ⟨pc, quiet, trace, -, ret⟩ := rest
      exact .inr ⟨zero, again quiet, .inl ⟨trace, pc, ret⟩⟩
    · obtain ⟨trace, ⟨ms, hd, over, pc, -, ret⟩ | ⟨quiet, pc, -⟩⟩ := rest
      · refine .inl ⟨zero, ?_, trace, pc, ret⟩
        have q : duration.any (runtime.expired w₁ s.proc.pid) = true := by rw [hd]; exact over
        unfold Runtime.wait
        rw [fetched]
        simp only [alive, Option.isSome_none, Bool.false_eq_true, if_false, q, if_true]
      · exact .inr ⟨zero, again quiet, .inr ⟨trace, pc⟩⟩

/-- **A wait without a timeout never times out**: with `THE_NON_VALUE` as the timeout (`mach.rs` `sel_recv_wait`), the
call either suspends at its call site or returns `0`. -/
theorem recvWait_infinite {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W} {s s' : State W} {tr : Trace}
    {w₁ : W} (h : RowSem.holds arch abi prog runtime .recvWait s tr w₁ s')
    (none_ : arch.arg s.m 1 = theNonValue) :
    s'.m.pc = s.m.pc ∨ s'.m.regs arch.retReg = 0 := by
  obtain ⟨duration, msgs, w₀, f, timeout, -, rest⟩ := recvWait_poll h
  have forever : duration = none := by
    rcases timeout with ⟨-, e⟩ | ⟨tv, repr, -⟩ | ⟨-, e⟩
    · exact e
    · exact (FullRepr.not_theNonValue (none_ ▸ repr)).elim
    · exact e
  subst forever
  rcases rest with ⟨e, -⟩ | ⟨-, waits, -⟩ | ⟨-, -, ⟨-, -, ret⟩ | ⟨-, pc⟩⟩
  · cases e
  · rcases hf : runtime.fetch w₀ s.proc.pid with ⟨f', w'⟩
    unfold Runtime.wait at waits
    rw [hf] at waits
    simp only [Option.any_none, Bool.false_eq_true, if_false] at waits
    split at waits
    · cases waits
    · split at waits <;> cases waits
  · exact .inr ret
  · exact .inl pc

end BeamcProofs.Sim.MachEv
