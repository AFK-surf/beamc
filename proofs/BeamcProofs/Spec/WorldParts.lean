import BeamcProofs.Spec.FullRuntime

/-! # The caller in the oracle's world: `self = Process.pid` (BIF model r3 §2; BA2 W0a)

The BIF oracle `Runtime.invokeBif : World → BifRequest → BifOutcome × World` keeps `World`
abstract: everything a BIF reads or changes outside the calling process's heap, registers and
mailbox is an oracle answer (`TCB-ORACLE`). A run is **one process over its whole life**
(`proofs/README.md`), so the `World` a process carries (`Process.world`, `MachEv.Proc.world`) is
the runtime **as seen by that process**.

This file fixes the one model clause the world class needs beyond the oracle's answers: **the
world knows who the caller is**, and it is the process's own pid (`WorldParts.Owns`).
`ets:lookup_element/4` on a `private` or `protected` table, for instance, answers by the caller's
identity (`bif_ext.rs` `ets_lookup_element`, owner check), and the oracle sees only the world. No
runtime answer changes the caller (`WorldParts.Stable`), so a process keeps owning its world across
the three places a process's world is replaced (`Owns.callBif`, `Owns.send`, `Owns.waitIn`).

The parts of the world the admitted BIFs read or write, for `TCB-ORACLE`'s clause list (named in
the text, not in Lean): globally, ETS tables (with owner and access), the `persistent_term` store,
the code table (`module_loaded`, `function_exported`, `pre_loaded`), the OS environment and signal
dispositions, clocks and time zone, the file-name encoding, the node set and the port table; per
process, the dictionary, the process flags and the group leader (beamrt's process struct,
`process.rs:687-775`). How the process-local part is modelled, and what becomes of `MachEv`'s
`proc.dict`, is decided by W0b, with its first consumer.

`WorldParts` is a view: it adds no behaviour. Both clauses are `TCB-ORACLE` clauses (beamrt's
world for process `p` is `p`'s).
A runtime entry added later that replaces a process's world (for instance `signals` or
`Runtime.fetch` with F2) must add its own keep field to `Stable` at the same time.
-/

namespace BeamcProofs.Spec

/-- What a world says of the process that carries it. -/
structure WorldParts (World : Type) where
  /-- The calling process. -/
  self : World → EntityId

namespace WorldParts

variable {World : Type}

/-- **The process owns its world**: the world a process carries is the runtime as seen by that
process (`self()` is `Process.pid`). -/
def Owns (parts : WorldParts World) (process : Process World) : Prop :=
  parts.self process.world = process.pid

/-- **No runtime answer changes who the caller is** (`TCB-ORACLE`): a BIF, a send, a fetch and a
look return the world of the same process. -/
structure Stable (parts : WorldParts World) (runtime : Runtime World) : Prop where
  bifKeeps : ∀ world request, parts.self (runtime.invokeBif world request).2 = parts.self world
  sendKeeps : ∀ world sender destination message,
    parts.self (runtime.send world sender destination message).2 = parts.self world
  fetchKeeps : ∀ world recipient,
    parts.self (runtime.fetch world recipient).2 = parts.self world
  lookKeeps : ∀ world recipient messages next,
    runtime.look world recipient = some (messages, next) → parts.self next = parts.self world

/-- A BIF call keeps the caller: the pure table leaves the world, the oracle keeps `self`. -/
theorem Stable.bifStep {parts : WorldParts World} {runtime : Runtime World}
    (stable : parts.Stable runtime) {world next : World} {callerMod modAtom funAtom : Nat}
    {args : List FullVal} {outcome : BifOutcome} {trace : Trace}
    (h : runtime.bifStep world callerMod modAtom funAtom args = (outcome, next, trace)) :
    parts.self next = parts.self world := by
  unfold Runtime.bifStep at h
  split at h
  · cases h
    rfl
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact stable.bifKeeps world _

/-- After a BIF call the process still owns its world. -/
theorem Owns.callBif {parts : WorldParts World} {runtime : Runtime World}
    (stable : parts.Stable runtime) {process : Process World} (owns : parts.Owns process)
    (callerMod modAtom funAtom : Nat) (args : List FullVal) :
    parts.Owns (runtime.callBif process callerMod modAtom funAtom args).2.1 := by
  rcases step : runtime.bifCall process callerMod modAtom funAtom args with ⟨outcome, next, trace⟩
  rw [Runtime.callBif_of_bifStep step]
  show parts.self next = process.pid
  rw [stable.bifStep step]
  exact owns

/-- A process given a world of the same caller still owns it. -/
theorem Owns.withWorld {parts : WorldParts World} {process : Process World} (owns : parts.Owns process)
    {world : World} (same : parts.self world = parts.self process.world) :
    parts.Owns { process with world } :=
  same.trans owns

/-- After a send (`FullPrim` `.send`) the process still owns its world. -/
theorem Owns.send {parts : WorldParts World} {runtime : Runtime World}
    (stable : parts.Stable runtime) {process : Process World} (owns : parts.Owns process)
    (destination message : FullVal) :
    parts.Owns { process with
      world := (runtime.send process.world process.pid destination message).2 } :=
  owns.withWorld (stable.sendKeeps _ _ _ _)

/-- After a look at the mailbox (`loop_rec`, `recv_marker_reserve`) the process still owns its
world. -/
theorem Owns.lookIn {parts : WorldParts World} {runtime : Runtime World}
    (stable : parts.Stable runtime) {process : Process World} (owns : parts.Owns process) :
    parts.Owns (runtime.lookIn process) := by
  unfold Runtime.lookIn
  split
  · exact owns
  · rename_i messages next looked
    exact (stable.lookKeeps _ _ _ _ looked).trans owns

/-- After a poll of a wait (`FullMachine`'s receive timeout) the process still owns its world. -/
theorem Owns.waitIn {parts : WorldParts World} {runtime : Runtime World}
    (stable : parts.Stable runtime) {process : Process World} (owns : parts.Owns process)
    (timeout : Option Nat) :
    parts.Owns (runtime.waitIn process timeout).process := by
  unfold Runtime.waitIn
  split
  · exact owns
  · rename_i messages next looked
    have kept := (stable.lookKeeps _ _ _ _ looked).trans owns
    dsimp only
    split
    · exact kept
    · split
      · exact kept
      · split <;> exact kept

end WorldParts

end BeamcProofs.Spec
