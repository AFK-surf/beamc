/-
# How the runtime starts a process at an exported function

`NativeModel.boot` is a free relation of the trusted model: left free, it can be empty (the top
theorems then say nothing) or start processes where beamrt never does (`Top.lean`, "Degenerate
trusted models"). `ExportBoot` is the shape every model must have, stated against the image:

* a process is started only at the entry address the image's export table (`Image.entries`)
  gives for the called function;
* the native state is one the runtime builds for that entry, those arguments and that process
  (`entered`), and the world is the process's;
* such a state exists for every entry, every argument list and every process (`nonempty`), so
  booting is never vacuous.

What stays trusted is `entered` itself: that it is the register, stack and context state beamc's
spawn path (`scheduler.rs` `start_compiled`, `make_process`, `copy_args`) sets up before jumping to
the entry. That is `META-LOAD`. Each target supplies its `ExportBoot` (V2 with the register
representation `FullRepr`); the top theorems only require that the model's `boot` is one.
-/
import BeamcProofs.Top.Pipeline

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (ExportedCall)

/-- The native start of a process at an exported function, per target. -/
structure ExportBoot (St World : Type) where
  /-- The code address the machine is about to execute. -/
  pc : St → Nat
  /-- The machine state the runtime builds to run the code at address `entry` with `args` for
  `process` (registers, process stack, context). Trusted: `META-LOAD`. -/
  entered : (entry : Nat) → List FullVal → Process World → St → Prop
  /-- The state is at the entry. -/
  entered_pc : ∀ {entry args process s}, entered entry args process s → pc s = entry
  /-- The runtime can always start a process at an entry. -/
  nonempty : ∀ entry args process, ∃ s, entered entry args process s

/-- The boot relation of an `ExportBoot`: start at the image's entry for the called function. -/
def ExportBoot.boot {St World : Type} (b : ExportBoot St World) :
    Image → ExportedCall → Process World → EventState St World → Prop :=
  fun img call process native =>
    ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry ∧
      b.entered entry call.args process native.cpu ∧ native.world = process.world

/-- A booted process starts at an entry of the image's export table. -/
theorem ExportBoot.boot_entry {St World : Type} {b : ExportBoot St World} {img : Image}
    {call : ExportedCall} {process : Process World} {native : EventState St World}
    (booted : b.boot img call process native) :
    ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry ∧
      b.pc native.cpu = entry := by
  obtain ⟨entry, found, entered, _⟩ := booted
  exact ⟨entry, found, b.entered_pc entered⟩

/-- Booting is never vacuous: every exported entry of the image can be started. -/
theorem ExportBoot.boot_nonempty {St World : Type} (b : ExportBoot St World) {img : Image}
    {call : ExportedCall} {entry : Nat} (process : Process World)
    (found : img.entries call.modAtom call.funAtom call.args.length = some entry) :
    ∃ native, b.boot img call process native := by
  obtain ⟨s, entered⟩ := b.nonempty entry call.args process
  exact ⟨⟨s, process.world⟩, entry, found, entered, rfl⟩

/-- **The model starts processes as the runtime does** (explicit premise of the top theorems):
its `boot` is the boot relation of some `ExportBoot`. It rules out an empty `boot` and starts away
from the image's export table; what remains trusted is `ExportBoot.entered` (`META-LOAD`). -/
def NativeModel.BootsAtExports {St World : Type} (model : NativeModel St World) : Prop :=
  ∃ b : ExportBoot St World, model.boot = b.boot

end BeamcProofs.Top
