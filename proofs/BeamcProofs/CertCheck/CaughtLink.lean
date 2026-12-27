import BeamcProofs.Sim.MachEv
import BeamcProofs.Spec.FullSsaSpec

/-!
# The pending exception of a handler, on both sides (P2, with LV, E, Fable)

A builtin that raises on a row with a handler lands in the handler's block: the source keeps the exception in
`frame.caught`, the machine in `ctx`, until `GetException` takes it there. `CaughtLink`, of the two current states: what
the source's frame holds is what `ctx` has pending, its trace erased (STACKTRACE-NIL) on both sides, and no suspended frame
holds anything. Where a frame may hold one is `CaughtPos`'s; the two together are `CaughtPos.Held`, a component of
`StackRun.StackR`, beside `WorldAhead.Ahead`.
-/

namespace BeamcProofs.CertCheck.CaughtLink

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- No suspended frame holds an exception. -/
def StackClear (σs : State World) : Prop :=
  ∀ c ∈ σs.stack, c.frame.caught = none

theorem StackClear.of_eq {σs σs' : State World} (h : StackClear σs) (e : σs'.stack = σs.stack) : StackClear σs' := by
  unfold StackClear
  rw [e]
  exact h

/-- What the source's frame holds is what the machine has pending; no suspended frame holds anything. -/
def CaughtLink (arch : MachEv.Arch) (mabi : MachEv.Abi) (prog : MachEv.Prog) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  (∀ h e, σs.frame.caught = some (h, e) → MachEv.ExcOf arch mabi prog σt e ∧ e.stacktrace = .nil) ∧
    StackClear σs

/-- With no exception held, in this frame or another, there is nothing to say. -/
theorem CaughtLink.of_none {arch : MachEv.Arch} {mabi : MachEv.Abi} {prog : MachEv.Prog} {σs : State World}
    {σt : MachEv.State World} (h : σs.frame.caught = none) (hs : StackClear σs) :
    CaughtLink arch mabi prog σs σt :=
  ⟨fun _ _ e => (by rw [h] at e; cases e), hs⟩

/-- The source gains no exception and keeps its callers, the machine keeps its pending one. -/
theorem CaughtLink.keep {arch : MachEv.Arch} {mabi : MachEv.Abi} {prog : MachEv.Prog} {σs σs' : State World}
    {σt σt' : MachEv.State World} (h : CaughtLink arch mabi prog σs σt)
    (hc : ∀ x, σs'.frame.caught = some x → σs.frame.caught = some x) (hs : σs'.stack = σs.stack)
    (hx : ∀ e, MachEv.ExcOf arch mabi prog σt e → MachEv.ExcOf arch mabi prog σt' e) :
    CaughtLink arch mabi prog σs' σt' :=
  ⟨fun a e he => (h.1 a e (hc _ he)).imp_left (hx e), by unfold StackClear; rw [hs]; exact h.2⟩

end BeamcProofs.CertCheck.CaughtLink
