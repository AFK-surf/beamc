import BeamcProofs.Sim.MachEv
import BeamcProofs.Spec.FullSsaSpec
import BeamcCore.CertCheck.Funs

/-!
# The pending exception of a handler, on both sides (EXC-PENDING; P2, with LV, E, Fable)

A builtin that raises on a row with a handler lands in the handler's block: the source keeps the exception in
`frame.caught`, the machine in `ctx`, until `GetException` takes it there. Two facts, each where it is read:

* `CaughtIn` / `CaughtOn`, of the source alone: a frame that holds an exception is in a handler's block and has
  not taken it. The checker's walk starts a path with `pending = handler_at f start`, so the cut contract says it
  of the cut's block (`CaughtIn`) and the path invariant of the walk's `pending` (`CaughtOn`). One direction is
  enough: with nothing held, `GetException` has no step in the source, which `SafeFrom` excludes. It is what tells at
  an ordinary call that the caller's frame holds nothing.
* `CaughtLink`, of the two current states: what the source's frame holds is what `ctx` has pending, its trace
  erased (STACKTRACE-NIL) on both sides, and no suspended frame holds anything. It names no path, so it is a
  conjunct of `StackRun.StackR`, beside `WorldAhead.Ahead`.
-/

namespace BeamcProofs.CertCheck.CaughtLink

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type}

/-- The frame holds an exception only in a handler's block. `b`: the block the source starts. -/
def CaughtIn (f : BeamcCore.Opt.ssa.SsaFunction) (b : Nat) (σs : State World) : Prop :=
  σs.frame.caught.isSome → ∃ u : Std.Usize, u.val = b ∧ certcheck_mach.path_check.handler_at f u = ok true

/-- The frame holds an exception only while the walk has one pending. A path without source blocks leaves the walk's
`pending` as it was made (`src_walk` returns before it sets it), and its source stays at the start of the cut's
block: there it is `CaughtIn`. -/
def CaughtOn (f : BeamcCore.Opt.ssa.SsaFunction) (b0 : Nat) (stutter : Prop) (pending : Bool) (σs : State World) :
    Prop :=
  σs.frame.caught.isSome → pending = true ∨ (stutter ∧ CaughtIn f b0 σs)

/-- What the frame holds after row `ins`, of what it held before: the two landings take it (the checker accepts
`GetException` only). -/
def caughtAfter (ins : BeamcCore.Opt.ssa.SsaInstr) (held : Option (Handler × Exception)) : Option (Handler × Exception) :=
  match ins with
  | .Prim _ .GetException _ _ | .Prim _ .CatchValue _ _ => none
  | _ => held

/-- No suspended frame holds an exception. -/
def StackClear (σs : State World) : Prop :=
  ∀ c ∈ σs.stack, c.frame.caught = none

/-- What the source's frame holds is what the machine has pending; no suspended frame holds anything. -/
def CaughtLink (arch : MachEv.Arch) (mabi : MachEv.Abi) (prog : MachEv.Prog) (σs : State World)
    (σt : MachEv.State World) : Prop :=
  (∀ h e, σs.frame.caught = some (h, e) → MachEv.ExcOf arch mabi prog σt e ∧ e.stacktrace = .nil) ∧
    StackClear σs

/-- With no exception held, in this frame or another, there is nothing to say. -/
theorem CaughtLink.of_none {arch : MachEv.Arch} {mabi : MachEv.Abi} {prog : MachEv.Prog} {σs : State World}
    {σt : MachEv.State World} (h : σs.frame.caught = none) (hs : StackClear σs) :
    CaughtLink arch mabi prog σs σt :=
  ⟨fun _ _ e => by rw [h] at e; cases e, hs⟩

theorem CaughtIn.of_none {f : BeamcCore.Opt.ssa.SsaFunction} {b : Nat} {σs : State World}
    (h : σs.frame.caught = none) : CaughtIn f b σs :=
  fun e => by rw [h] at e; cases e

theorem CaughtOn.of_none {f : BeamcCore.Opt.ssa.SsaFunction} {b0 : Nat} {st : Prop} {p : Bool} {σs : State World}
    (h : σs.frame.caught = none) : CaughtOn f b0 st p σs :=
  fun e => by rw [h] at e; cases e

/-- **At a row the walk takes with nothing pending the frame holds nothing** (`pending_row`: every row but the runtime
checks and the landing itself). -/
theorem CaughtOn.none {f : BeamcCore.Opt.ssa.SsaFunction} {b0 : Nat} {st : Prop} {σs : State World}
    (h : CaughtOn f b0 st false σs) (hst : ¬ st) : σs.frame.caught = none := by
  cases e : σs.frame.caught with
  | none => rfl
  | some x =>
    rcases h (by rw [e]; rfl) with h | h
    · cases h
    · exact absurd h.1 hst

/-- The source moves without touching its frames' exceptions, the machine without touching its pending one. -/
theorem CaughtLink.keep {arch : MachEv.Arch} {mabi : MachEv.Abi} {prog : MachEv.Prog} {σs σs' : State World}
    {σt σt' : MachEv.State World} (h : CaughtLink arch mabi prog σs σt) (hc : σs'.frame.caught = σs.frame.caught)
    (hs : σs'.stack = σs.stack)
    (hx : ∀ e, e.stacktrace = .nil → MachEv.ExcOf arch mabi prog σt e → MachEv.ExcOf arch mabi prog σt' e) :
    CaughtLink arch mabi prog σs' σt' :=
  ⟨fun a e he => (h.1 a e (hc ▸ he)).imp_left (hx e (h.1 a e (hc ▸ he)).2), by unfold StackClear; rw [hs]; exact h.2⟩

end BeamcProofs.CertCheck.CaughtLink
