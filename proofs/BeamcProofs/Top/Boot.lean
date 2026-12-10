/-
# How the runtime starts a process at an exported function

`NativeModel.boot` is a free relation of the trusted model: left free, it can start processes
where beamrt never does (`Top.lean`, "Degenerate trusted models"). `ExportBoot` is the shape every
model must have, stated against the image and against the target's program counter `pc` (a
parameter fixed per target, the ISA's pc, not a field the model chooses):

* a process is started only at the entry address the image's export table (`Image.entries`)
  gives for the called function, and the machine's `pc` is that entry;
* the native state is one the runtime builds for that entry, those arguments and that process
  (`entered`), and the world is the process's;
* such a state exists for every entry, every process and every argument list the runtime accepts
  (at most `CTX_X_MAX_ARGS` arguments, `nonempty`).

This does not make the conclusion non-vacuous by itself: an image whose export table is empty
boots nothing. That every export of the source program has an entry in the table is the open
obligation `BOOT-ENTRY` (`OpenObligations.exportsEntered`).

What stays trusted is `entered` itself: that it is the state of the compiled code's entry after
the spawn trampoline (`scheduler.rs` `start_compiled`, `make_process`, `copy_args`, the boxed entry
of `spawn_compiled`). That is `META-LOAD`, which also records the spawn path where a collection
while copying the arguments leaves a pending exit and the process never reaches the entry. Each
target supplies its `ExportBoot` (V2 with the register representation `FullRepr`).
-/
import BeamcProofs.Top.Pipeline

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (ExportedCall)

/-- The most arguments the runtime passes to a compiled entry (`beamc_core::abi::CTX_X_MAX_ARGS`;
`copy_args` truncates beyond it). -/
def maxEntryArgs : Nat := 256

/-- The native start of a process at an exported function, per target; `pc` is the target's
program counter. -/
structure ExportBoot (St World : Type) (pc : St → Nat) where
  /-- The machine state the runtime builds to run the code at address `entry` with `args` for
  `process` (registers, process stack, context). Trusted: `META-LOAD`. -/
  entered : (entry : Nat) → List FullVal → Process World → St → Prop
  /-- The state is at the entry. -/
  entered_pc : ∀ {entry args process s}, entered entry args process s → pc s = entry
  /-- The runtime can start a process at an entry with any argument list it accepts. -/
  nonempty : ∀ entry args process, args.length ≤ maxEntryArgs → ∃ s, entered entry args process s

/-- The boot relation of an `ExportBoot`: start at the image's entry for the called function. -/
def ExportBoot.boot {St World : Type} {pc : St → Nat} (b : ExportBoot St World pc) :
    Image → ExportedCall → Process World → EventState St World → Prop :=
  fun img call process native =>
    ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry ∧
      b.entered entry call.args process native.cpu ∧ native.world = process.world

/-- A booted process starts at an entry of the image's export table, with the machine's pc there. -/
theorem ExportBoot.boot_entry {St World : Type} {pc : St → Nat} {b : ExportBoot St World pc}
    {img : Image} {call : ExportedCall} {process : Process World} {native : EventState St World}
    (booted : b.boot img call process native) :
    ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry ∧
      pc native.cpu = entry := by
  obtain ⟨entry, found, entered, _⟩ := booted
  exact ⟨entry, found, b.entered_pc entered⟩

/-- Every exported entry of the image can be started with an argument list the runtime accepts. -/
theorem ExportBoot.boot_nonempty {St World : Type} {pc : St → Nat} (b : ExportBoot St World pc)
    {img : Image} {call : ExportedCall} {entry : Nat} (process : Process World)
    (accepted : call.args.length ≤ maxEntryArgs)
    (found : img.entries call.modAtom call.funAtom call.args.length = some entry) :
    ∃ native, b.boot img call process native := by
  obtain ⟨s, entered⟩ := b.nonempty entry call.args process accepted
  exact ⟨⟨s, process.world⟩, entry, found, entered, rfl⟩

/-- **The model starts processes as the runtime does** (explicit premise of the top theorems):
its `boot` is the boot relation of some `ExportBoot` for the target's program counter `pc`. It
rules out starts away from the image's export table; that the table is complete is `BOOT-ENTRY`,
and what remains trusted is `ExportBoot.entered` (`META-LOAD`). -/
def NativeModel.BootsAtExports {St World : Type} (model : NativeModel St World) (pc : St → Nat) :
    Prop :=
  ∃ b : ExportBoot St World pc, model.boot = b.boot

end BeamcProofs.Top
