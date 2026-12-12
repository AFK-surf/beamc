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
* the boot frame's return word (`ret`, the target's reading of it: x86-64 the word at `rsp`, AArch64
  `x30`) is one fixed address `bootRet` in beamrt's boot trampoline (`R-RT-BOOT-RET`), and that
  address lies outside the object's text (`BootsAtExports`: `text.length ≤ bootRet`). Addresses
  here, as the ISA's `pc`, are offsets from the start of the text, read modulo 2^64 (`BitVec 64`):
  an address of beamrt before the text is a large offset, so `text.length ≤ bootRet` needs no
  lower bound;
* every argument is a value of the program (`ValidEntryValue funs`, `funs` the signature table of
  the program, tied to the compiler's by the premise `FunsAgree`): `copy_args` copies terms, and in
  a closed world a fun a process holds names a function of this program;
* the rest of the entry state is G1 for the target (`isa`, `entered_isa`: `BootEnteredX86` /
  `BootEnteredA64`, `Sim/MachToIsa/BootEntered.lean`, each clause tied to beamrt's entry code);
* such a state exists for every entry, every process and every argument list of such values the
  runtime accepts (at most `maxEntryArgs` = 255 arguments, `nonempty`).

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

/-- The most arguments the runtime passes to a compiled entry: `CTX_X_MAX_ARGS - 1`
(`beamc_core::abi`), to which `prepare_apply_entry` truncates the argument list
(`crates/beamrt/src/exports.rs:2015`), and OTP's `MAX_ARG`, the largest arity of a BEAM function. -/
def maxEntryArgs : Nat := 255

/-- The return word of the boot frame on x86-64: the call into the entry pushed it at `rsp`
(`MachEv.raOf` with `raReg = none`). -/
def x86BootRet (s : X86St) : BitVec 64 := Memory.read64 s.mem (s.r 4)

/-- The return word of the boot frame on AArch64: the link register `x30` (`MachEv.raOf` with
`raReg = some 30`). -/
def a64BootRet (s : A64St) : BitVec 64 := s.x 30

/-- The native start of a process at an exported function, per target; `pc` is the target's
program counter, `ret` its reading of the boot frame's return word, `funs` the program's function
signatures, `bootRet` the return address of beamrt's boot trampoline and `isa` the target's
reading of the rest of the entry state (G1: `BootEnteredX86` / `BootEnteredA64`,
`Sim/MachToIsa/BootEntered.lean`). -/
structure ExportBoot (St World : Type) (pc : St → Nat) (ret : St → BitVec 64) (funs : FunSignatures)
    (bootRet : BitVec 64) (isa : Nat → List FullVal → Process World → St → Prop) where
  /-- The machine state the runtime builds to run the code at address `entry` with `args` for
  `process` (registers, process stack, context). Trusted: `META-LOAD`. -/
  entered : (entry : Nat) → List FullVal → Process World → St → Prop
  /-- The state is at the entry. -/
  entered_pc : ∀ {entry args process s}, entered entry args process s → pc s = entry
  /-- The entry returns to the boot trampoline (`R-RT-BOOT-RET`). Trusted: `META-LOAD`. -/
  entered_ret : ∀ {entry args process s}, entered entry args process s → ret s = bootRet
  /-- The arguments are values of the program. Trusted: `META-LOAD`. -/
  entered_valid : ∀ {entry args process s}, entered entry args process s →
    ∀ value ∈ args, ValidEntryValue funs value
  /-- The entry state is G1 for the target: context and heap registers, stack bounds and
  alignment, `stack_limit`, separation, the arguments in `ctx.x_regs`, the world and the mailbox
  (`BootEntered.lean`, each clause tied to `beamrt_call_xentry`). Trusted: `META-LOAD`. -/
  entered_isa : ∀ {entry args process s}, entered entry args process s → isa entry args process s
  /-- The runtime can start a process at an entry with any argument list of values it accepts. -/
  nonempty : ∀ entry args process, args.length ≤ maxEntryArgs →
    (∀ value ∈ args, ValidEntryValue funs value) → ∃ s, entered entry args process s

/-- The boot relation of an `ExportBoot`: start at the image's entry for the called function. -/
def ExportBoot.boot {St World : Type} {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures}
    {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    (b : ExportBoot St World pc ret funs bootRet isa) :
    Image → ExportedCall → Process World → EventState St World → Prop :=
  fun img call process native =>
    ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry ∧
      b.entered entry call.args process native.cpu ∧ native.world = process.world

/-- A booted process starts at an entry of the image's export table, with the machine's pc there. -/
theorem ExportBoot.boot_entry {St World : Type} {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures}
    {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    {b : ExportBoot St World pc ret funs bootRet isa}
    {img : Image} {call : ExportedCall} {process : Process World} {native : EventState St World}
    (booted : b.boot img call process native) :
    ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry ∧
      pc native.cpu = entry := by
  obtain ⟨entry, found, entered, _⟩ := booted
  exact ⟨entry, found, b.entered_pc entered⟩

/-- Every exported entry of the image can be started with an argument list the runtime accepts. -/
theorem ExportBoot.boot_nonempty {St World : Type} {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures}
    {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    (b : ExportBoot St World pc ret funs bootRet isa)
    {img : Image} {call : ExportedCall} {entry : Nat} (process : Process World)
    (accepted : call.args.length ≤ maxEntryArgs) (valid : ∀ value ∈ call.args, ValidEntryValue funs value)
    (found : img.entries call.modAtom call.funAtom call.args.length = some entry) :
    ∃ native, b.boot img call process native := by
  obtain ⟨s, entered⟩ := b.nonempty entry call.args process accepted valid
  exact ⟨⟨s, process.world⟩, entry, found, entered, rfl⟩

/-- **The model starts processes as the runtime does** (explicit premise of the top theorems):
its `boot` is the boot relation of some `ExportBoot` for the target's program counter `pc`,
return word `ret` and entry-state reading `isa` (G1), with arguments valid for `funs` and the boot
frame returning to `bootRet`, an
address past the object's text (`textLength`: the image's code is the text, beamrt lies outside
it, `R-RT-BOOT-RET`). It rules out starts away from the image's export table; that the table is
complete is `BOOT-ENTRY`, and what remains trusted is `ExportBoot.entered` (`META-LOAD`). -/
def NativeModel.BootsAtExports {St World : Type} (model : NativeModel St World) (pc : St → Nat)
    (ret : St → BitVec 64) (funs : FunSignatures) (bootRet : BitVec 64)
    (isa : Nat → List FullVal → Process World → St → Prop) (textLength : Nat) : Prop :=
  (∃ b : ExportBoot St World pc ret funs bootRet isa, model.boot = b.boot) ∧ textLength ≤ bootRet.toNat

/-- A booted process starts with the boot frame returning to `bootRet`. -/
theorem NativeModel.BootsAtExports.boot_ret {St World : Type} {model : NativeModel St World}
    {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures} {bootRet : BitVec 64}
    {isa : Nat → List FullVal → Process World → St → Prop} {textLength : Nat}
    (booting : model.BootsAtExports pc ret funs bootRet isa textLength) {img : Image} {call : ExportedCall}
    {process : Process World} {native : EventState St World} (booted : model.boot img call process native) :
    ret native.cpu = bootRet := by
  obtain ⟨⟨b, eq⟩, _⟩ := booting
  rw [eq] at booted
  obtain ⟨_, _, entered, _⟩ := booted
  exact b.entered_ret entered

/-- A booted process starts with arguments valid for `funs`. -/
theorem NativeModel.BootsAtExports.boot_valid {St World : Type} {model : NativeModel St World}
    {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures} {bootRet : BitVec 64}
    {isa : Nat → List FullVal → Process World → St → Prop} {textLength : Nat}
    (booting : model.BootsAtExports pc ret funs bootRet isa textLength) {img : Image} {call : ExportedCall}
    {process : Process World} {native : EventState St World} (booted : model.boot img call process native) :
    ∀ value ∈ call.args, ValidEntryValue funs value := by
  obtain ⟨⟨b, eq⟩, _⟩ := booting
  rw [eq] at booted
  obtain ⟨_, _, entered, _⟩ := booted
  exact b.entered_valid entered

/-- A booted process starts in a G1 state for the target (`isa`). -/
theorem NativeModel.BootsAtExports.boot_isa {St World : Type} {model : NativeModel St World}
    {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures} {bootRet : BitVec 64}
    {isa : Nat → List FullVal → Process World → St → Prop} {textLength : Nat}
    (booting : model.BootsAtExports pc ret funs bootRet isa textLength) {img : Image} {call : ExportedCall}
    {process : Process World} {native : EventState St World} (booted : model.boot img call process native) :
    ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry ∧
      isa entry call.args process native.cpu := by
  obtain ⟨⟨b, eq⟩, _⟩ := booting
  rw [eq] at booted
  obtain ⟨entry, found, entered, _⟩ := booted
  exact ⟨entry, found, b.entered_isa entered⟩

end BeamcProofs.Top
