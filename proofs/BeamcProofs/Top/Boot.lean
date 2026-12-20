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
  address lies past the object's text (`BootsAtExports`: `text.length < bootRet`, strict: a return
  address equal to `text.length` would be the address right after the last instruction, which a
  stack map key may name, `STACKMAP-KEYS-IN-TEXT`). Addresses
  here, as the ISA's `pc`, are offsets from the start of the text, read modulo 2^64 (`BitVec 64`):
  an address of beamrt before the text is a large offset, so `text.length < bootRet` needs no
  lower bound;
* every argument is a value of the program (`ValidEntryValue funs`, `funs` the signature table of
  the program, tied to the compiler's by the premise `FunsAgree`): `copy_args` copies terms, and in
  a closed world a fun a process holds names a function of this program;
* the rest of the entry state is G1 for the target (`isa`, `entered_isa`: `BootEnteredX86` /
  `BootEnteredA64`, `Sim/MachToIsa/BootEntered.lean`, each clause tied to beamrt's entry code);
* such a state exists for every entry and every call the boot promise covers (`nonempty`,
  `BootArgs`): at most `maxEntryArgs` = 255 arguments, each a value a heap lays out
  (`BootArgsHeap.ArgFits`: the terms `RefinesVal` represents, nested: integers, floats, atoms
  below `2^32`, `[]`, local pids, cons, tuples; or, at the top level, a bitstring), together at most
  `maxBootArgWords` heap words, and a process whose mailbox is empty. A promise for every value is
  false on a finite machine (a value larger than memory, a map / fun / record / port / ref), so
  those calls are outside it: `SCOPE` row `BOOT-ARGS`. A bitstring inside a cons or tuple (the OTP
  boot's argv, a list of binaries) is outside it too, for now: `FullRepr` represents it since #1583,
  but `ArgFits` and the boot encoder do not lay it out yet (the next widening).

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
import BeamcProofs.Sim.FullRepr
import BeamcProofs.Top.BootArgsHeap
import BeamcProofs.Spec.ApplyFreeVal

namespace BeamcProofs.Top

open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Opt.FullPassSound (ExportedCall)

/-- The most arguments the runtime passes to a compiled entry: `CTX_X_MAX_ARGS - 1`
(`beamc_core::abi`), to which `prepare_apply_entry` truncates the argument list
(`crates/beamrt/src/exports.rs:2015`), and OTP's `MAX_ARG`, the largest arity of a BEAM function. -/
def maxEntryArgs : Nat := 255

/-- A value one machine word represents whatever the heap holds (small integers, atoms below
`2^32`, `[]`, local pids): it needs no heap encoder and no memory. -/
def ImmediateValue (v : FullVal) : Prop := ∃ w : BitVec 64, ∀ h : HeapView, FullRepr h w v

/-- The most heap words the arguments of a covered boot take together: `2^44` words, `2^47`
bytes, the x86-64 user address space `BootEnteredCore.noWrap` already cites (AArch64's is `2^48`:
the same `2^44` words is a conservative choice there).
The bound only makes the arguments fit a finite memory: it is the model's existence promise
(`ExportBoot.nonempty`), not a limit of beamrt, and a covered call may still not reach the entry
on a real runtime (out of memory, a fail-stop; beamrt's own limits such as 65,535 bignum limbs). -/
def maxBootArgWords : Nat := 2 ^ 44

/-- The calls the boot promise covers (`ExportBoot.nonempty`, the first conjunct of the headline):
at most `maxEntryArgs` arguments, each a value of the program that a heap lays out
(`BootArgsHeap.ArgFits`: a legacy term or a top-level bitstring), together at most
`maxBootArgWords` heap words, and a process with an empty mailbox (no message, none peeked).
Wider calls are `SCOPE` `BOOT-ARGS`. -/
def BootArgs {World : Type} (funs : FunSignatures) (args : List FullVal) (process : Process World) :
    Prop :=
  args.length ≤ maxEntryArgs ∧ (∀ value ∈ args, ValidEntryValue funs value) ∧
    (∃ sizes, List.Forall₂ BootArgsHeap.ArgFits args sizes ∧ sizes.sum ≤ maxBootArgWords) ∧
    process.mailbox.messages = [] ∧ process.mailbox.peeked = none

/-- A legacy boot argument holds no fun (`LegacyArg`: integers, floats, atoms, `[]`, pids, conses
and tuples of them). -/
theorem legacyArg_noForeignFun : ∀ {v : Val}, BootArgsHeap.LegacyArg v → (FullVal.ofVal v).NoForeignFun
  | _, .int n => .int n
  | _, .floatBits b => .floatBits b
  | _, .atom _ => .atom _
  | _, .nil => .nil
  | _, .pid _ => .pid _
  | _, .cons hh ht => .cons (legacyArg_noForeignFun hh) (legacyArg_noForeignFun ht)
  | .tuple es, .tuple hes => by
    simp only [FullVal.ofVal]
    exact .tuple (ofVals es (fun e he => legacyArg_noForeignFun (hes e he)))
where
  ofVals : ∀ (es : List Val), (∀ e ∈ es, (FullVal.ofVal e).NoForeignFun) →
      ∀ x ∈ FullVal.ofVals es, x.NoForeignFun
    | [], _, x, hx => by simp [FullVal.ofVals] at hx
    | e :: rest, h, x, hx => by
      simp only [FullVal.ofVals, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h e (List.mem_cons_self ..)
      · exact ofVals rest (fun e' he' => h e' (List.mem_cons_of_mem _ he')) x hx

/-- **No fun in `BootArgs`'s arguments** (SCOPE BOOT-ARGS): a laid-out argument is a legacy term
or a top-level bitstring. -/
theorem BootArgs.noForeignFun {World : Type} {funs : FunSignatures} {args : List FullVal}
    {process : Process World} (h : BootArgs funs args process) :
    (∀ value ∈ args, value.NoForeignFun) ∧ ∀ m ∈ process.mailbox.messages, m.value.NoForeignFun := by
  obtain ⟨-, -, ⟨sizes, fits, -⟩, empty, -⟩ := h
  refine ⟨fun a ha => ?_, fun m hm => by rw [empty] at hm; cases hm⟩
  induction fits with
  | nil => cases ha
  | cons f _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · cases f with
      | legacy hl => exact legacyArg_noForeignFun hl
      | bitstring s => exact .bitstring s
    · exact ih ha

/-- An immediate value is a legacy term of no heap words: the empty heap view reads no word, so
only an immediate `RefinesVal` represents it there. -/
theorem argFits_of_immediate {v : FullVal} (h : ImmediateValue v) (np : ∀ e, v ≠ .port e) :
    BootArgsHeap.ArgFits v 0 := by
  obtain ⟨w, hw⟩ := h
  cases hw ⟨fun _ => none, fun _ => none⟩ with
  | binary _ _ b => cases b <;> simp_all
  | subBinary _ _ _ _ _ _ hd => simp at hd
  | cons _ _ hh _ _ _ => simp at hh
  | tuple _ _ _ hd _ => simp at hd
  | closure _ _ _ hd => simp at hd
  | flatMap _ _ _ _ _ hd => simp at hd
  | hamtMap _ _ _ _ _ hd => simp at hd
  | exportFun _ _ hd => simp at hd
  | ref _ _ hd => simp at hd
  | port _ => exact absurd rfl (np _)
  | legacy r _ =>
    obtain ⟨old, r, rfl⟩ := r
    generalize wordU w = u at r
    cases r with
    | @small n fx =>
      have := BootArgsHeap.ArgFits.legacy (BootArgsHeap.LegacyArg.int n)
      rw [BootArgsHeap.words, if_pos fx] at this
      exact this
    | atom hid =>
      simpa [BootArgsHeap.words] using BootArgsHeap.ArgFits.legacy (BootArgsHeap.LegacyArg.atom hid)
    | nil => simpa [BootArgsHeap.words] using BootArgsHeap.ArgFits.legacy BootArgsHeap.LegacyArg.nil
    | pid hn =>
      simpa [BootArgsHeap.words] using BootArgsHeap.ArgFits.legacy (BootArgsHeap.LegacyArg.pid hn)
    | cons _ _ hh => simp at hh
    | tuple _ _ _ hd => simp at hd
    | float _ _ hd => simp at hd
    | bignum _ _ _ _ hd => simp at hd

/-- **The calls the immediate-argument promise covered are still covered** (each immediate
argument takes no heap word). -/
theorem BootArgs.of_immediate {World : Type} {funs : FunSignatures} {args : List FullVal}
    {process : Process World} (len : args.length ≤ maxEntryArgs)
    (each : ∀ value ∈ args, ValidEntryValue funs value ∧ ImmediateValue value ∧ ∀ e, value ≠ .port e)
    (empty : process.mailbox.messages = []) (unpeeked : process.mailbox.peeked = none) :
    BootArgs funs args process := by
  refine ⟨len, fun v m => (each v m).1, ⟨args.map fun _ => 0, ?_, by simp⟩, empty, unpeeked⟩
  clear len empty unpeeked
  induction args with
  | nil => exact .nil
  | cons a rest ih =>
    exact .cons (argFits_of_immediate (each a (List.mem_cons_self ..)).2.1 (each a (List.mem_cons_self ..)).2.2)
      (ih fun v m => each v (List.mem_cons_of_mem _ m))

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
  /-- At most `maxEntryArgs` arguments: the entry state holds every argument in `ctx.x_regs`
  (`CTX_X_MAX_ARGS`), so no entry state exists for a longer argument list (`prepare_apply_entry`
  truncates to `CTX_X_MAX_ARGS - 1`, the spawn path refuses more). Trusted: `META-LOAD`. -/
  entered_args : ∀ {entry args process s}, entered entry args process s → args.length ≤ maxEntryArgs
  /-- The booted process has a new mailbox: no message peeked (`beamrt_call_xentry` runs the
  entry before any `loop_rec`). Trusted: `META-LOAD`. -/
  entered_fresh : ∀ {entry args process s}, entered entry args process s →
    process.mailbox.peeked = none
  /-- No foreign fun (no export fun, no legacy fun) in the boot arguments or the mailbox: the root
  process of a certified image boots with argv (binaries, atoms, lists of them) and a new
  mailbox (APPLY-VIA-CALLFUN-MACH basis (3), the start of the `ApplyFree` invariant). Trusted:
  `META-LOAD`. -/
  entered_noForeignFun : ∀ {entry args process s}, entered entry args process s →
    (∀ value ∈ args, value.NoForeignFun) ∧ ∀ m ∈ process.mailbox.messages, m.value.NoForeignFun
  /-- The runtime can start a process at an entry for every call the boot promise covers
  (`BootArgs`: arguments a heap lays out, empty mailbox). -/
  nonempty : ∀ entry args process, BootArgs funs args process → ∃ s, entered entry args process s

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

/-- Every exported entry of the image can be started for every call the boot promise covers. -/
theorem ExportBoot.boot_nonempty {St World : Type} {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures}
    {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    (b : ExportBoot St World pc ret funs bootRet isa)
    {img : Image} {call : ExportedCall} {entry : Nat} {process : Process World}
    (covered : BootArgs funs call.args process)
    (found : img.entries call.modAtom call.funAtom call.args.length = some entry) :
    ∃ native, b.boot img call process native := by
  obtain ⟨s, entered⟩ := b.nonempty entry call.args process covered
  exact ⟨⟨s, process.world⟩, entry, found, entered, rfl⟩

/-- A booted process starts at an entry of the image's export table, with at most `maxEntryArgs`
arguments (`bootAtEntries`, the premise of `bootExported_narrow`). -/
theorem ExportBoot.boot_at_entry {St World : Type} {pc : St → Nat} {ret : St → BitVec 64}
    {funs : FunSignatures} {bootRet : BitVec 64} {isa : Nat → List FullVal → Process World → St → Prop}
    {b : ExportBoot St World pc ret funs bootRet isa}
    {img : Image} {call : ExportedCall} {process : Process World} {native : EventState St World}
    (booted : b.boot img call process native) :
    call.args.length ≤ maxEntryArgs ∧
      ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry := by
  obtain ⟨entry, found, entered, _⟩ := booted
  exact ⟨b.entered_args entered, entry, found⟩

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
  (∃ b : ExportBoot St World pc ret funs bootRet isa, model.boot = b.boot) ∧ textLength < bootRet.toNat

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

/-- **`bootAtEntries`** (the premise of `bootExported_narrow`, #1386): a booted process starts at
an entry of the image's export table with at most `maxEntryArgs` arguments. -/
theorem NativeModel.BootsAtExports.boot_at_entries {St World : Type} {model : NativeModel St World}
    {pc : St → Nat} {ret : St → BitVec 64} {funs : FunSignatures} {bootRet : BitVec 64}
    {isa : Nat → List FullVal → Process World → St → Prop} {textLength : Nat}
    (booting : model.BootsAtExports pc ret funs bootRet isa textLength) {img : Image} :
    ∀ call process native, model.boot img call process native →
      call.args.length ≤ maxEntryArgs ∧
        ∃ entry, img.entries call.modAtom call.funAtom call.args.length = some entry := by
  intro call process native booted
  obtain ⟨⟨b, eq⟩, _⟩ := booting
  rw [eq] at booted
  exact b.boot_at_entry booted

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
