import BeamcProofs.Top.Pipeline
import BeamcProofs.Sim.MachEv
import BeamcProofs.Sim.BeamToSsa.BifFirst
import BeamcProofs.Sim.MachToIsa.BootGhost
import BeamcProofs.Sim.F0.AbiWitness
import BeamcProofs.Top.DirectBifKey

/-!
# The `MachEv` instance of a certified run (workflow A, SHAPE-2 interface; owner K2)

The one definition `Stmt.nativeMachEv` (native ⇒ `MachEv`, K2), `Stmt.machSim` (`MachEv` ⇒
lowered FullSsa, V2) and the composition lemma (V5) share:

* `MachEvInst`: the parameters of `MachEvStep` (architecture, ABI constants, program, runtime
  table inputs);
* `InstanceOf target st img i`: `i` is the instance of the run. `nativeMachEv` gives
  `∃ i, InstanceOf … i ∧ …`, `machSim` is stated `∀ i, InstanceOf … i → …`. Every program field
  `machSim` reads is pinned to the extracted output `st.mach`; the layout fields (`retAddr`,
  `funcAt`, `entryRet`, `xret`, the symbol and descriptor ids in `consts`) are given by the
  properties `machSim` uses, their values being `nativeMachEv`'s business (the encoder's layout,
  `EncodedFacts`);
* `MachBoot`: the boot split point, a `MachEv` initial state of the exported function with the
  arguments, mailbox and world represented as `Term` lanes (exported functions use the Boxed ABI,
  `check_program_globals`). No `Cert`: `machSim` derives F0's `BootOk` from it and its `FuncCert`.
* `archOf`, `IsaOf`: the architecture and the native ISA of a target, as definitions.
-/

namespace BeamcProofs.Top

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv

/-- The parameters of the `MachEv` semantics of one run. -/
structure MachEvInst where
  arch : Arch
  abi : Abi
  prog : Prog
  thunkOf : Nat → Option ThunkKind
  unpack : BitVec 64 → Option (Nat × Nat × Nat)
  exportOf : Nat → Nat → Nat → Option (BitVec 64)

/-- The runtime table of an instance. -/
abbrev MachEvInst.tbl (W : Type) (i : MachEvInst) : AbiTable W :=
  abiTable (W := W) i.arch i.thunkOf i.unpack i.exportOf

/-- The architecture of a target. -/
def archOf : Target → Arch
  | .LinuxX86_64 => Arch.x86
  | .LinuxAArch64 => Arch.a64
  | .MacOSAArch64 => Arch.a64

/-- The native ISA of a target on the loaded object: the object's text under its own
relocations, with the reduction-check backend of that text. -/
def IsaOf (target : Target) (obj : Image) (dataAddr : String → Option (BitVec 64)) (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St) : Prop :=
  match target with
  | .LinuxX86_64 => isa = x86LTSR obj.text obj.relocs dataAddr ∧ HEq reds (x86RedsBackend obj.text)
  | .LinuxAArch64 | .MacOSAArch64 =>
    isa = a64LTSR obj.text obj.relocs ∧ HEq reds (a64RedsBackend obj.text)

/-- The native thunks reached by `CallFunc` to a reserved id: `NativeThunk::FIRST_FUNC_ID +
index` (`abi_names/native_thunk.rs`, 25 thunks, so `FIRST_FUNC_ID = 2^32 - 25`); the `@native`
group is `CallBifDirect` (20), `ApplyMfaPacked` (21), `RecvNext` (22), `FlatMapPut1` (23),
`FlatMapGet1` (24). The other reserved ids are `CallRt` symbols, not `CallFunc` targets. -/
def reservedThunk (n : Nat) : Option ThunkKind :=
  if n = 2 ^ 32 - 5 then some .bifDirect
  else if n = 2 ^ 32 - 4 then some .applyMfaPacked
  else if n = 2 ^ 32 - 3 then some .recvNext
  else if n = 2 ^ 32 - 2 then some .flatMapPut1
  else if n = 2 ^ 32 - 1 then some .flatMapGet1
  else none

/-- The decoding of `mach_verify::linear`'s packed MFA (`matcher.rs:214`:
`m | f << 16 | arity << 32`). -/
def unpackMfa (w : BitVec 64) : Option (Nat × Nat × Nat) :=
  some (w.toNat % 65536, w.toNat / 65536 % 65536, w.toNat / 4294967296 % 65536)

/-- A `StackMap` root as the frame location the collector reads, on a target with CSRs `csrs`:
a `PhysReg` root holds the CSR's **index** in `csrs` (`mach.rs` `csr_index`; beamrt reads
`csr_locs[idx]`, #1366), so it stands for register `csrs[idx]`; a stack slot is its offset; a
negative value or the saved-CSR mask is no location. The same reading as L1's
`CertBridge.rootAbs` (#1377); once that lands this becomes it (one source). -/
def flocOf (csrs : List Nat) (r : beamc_core.abi.StackMapRoot) : Option FLoc :=
  if 0 ≤ r.reg_or_slot.val then
    match r.loc_kind with
    | .PhysReg => csrs[r.reg_or_slot.val.toNat]?.map FLoc.reg
    | .StackSlot => some (.slot r.reg_or_slot.val.toNat)
    | .SavedCsrMask => none
  else none

/-- The safepoint of the call returning to op `k` of `f`. -/
def callSafepoint (f : mach.PhysMachFunction) : Nat → Option Std.U32
  | 0 => none
  | k + 1 => match f.ops.val[k]? with
    | some (.CallFunc _ sp) => some sp
    | some (.CallInd _ sp) => some sp
    | some (.CallRt _ sp) => some sp
    | _ => none

/-- The tagged-root locations of the `StackMap` row of the call returning to op `k` of function
`g` of the selected program. A call with `NO_SAFEPOINT` (`u32::MAX`, an inlined BIF's thunk call)
has no row, whatever the safepoint table holds (`mach.rs` `op_safepoint`, the encoder's rows). -/
def machStackRoots (csrs : List Nat) (mach : mach.PhysMachProgram) (g k : Nat) : Option (List FLoc) := do
  let f ← mach.functions.val[g]?
  let sp ← callSafepoint f k
  if sp.val = 2 ^ 32 - 1 then none else
  let row ← f.safepoints.val[sp.val]?
  some (row.roots.val.filterMap (flocOf csrs))

/-- The selected function an exported `m:f/a` enters: the export table of the selected program
(the table `check_program_globals` checks Boxed and the encoder exports), resolved to the
function with that id. -/
def machFuncOfExport (mach : mach.PhysMachProgram) (m f a : Nat) : Option Nat := do
  let (_, _, _, fid) ← mach.exports.val.find? fun e =>
    e.1.val == m && e.2.1.val == f && e.2.2.1.val == a
  mach.functions.val.findIdx? fun g => g.id.val == fid.val

/-- The target-fixed part of a function's constants (`DivRem` / `FloatNeg` expansion, which
ALU ops set the flags); `prims` and `syms` are layout (`InstanceOf.consts`). -/
def targetConsts : Target → MachConsts → Prop
  | .LinuxX86_64, c => c.div = some ⟨10, 11, true⟩ ∧ c.fneg = some ⟨some 47⟩ ∧
      c.logicFlags = true ∧ c.shiftFlags = true
  | .LinuxAArch64, c | .MacOSAArch64, c => c.div = some ⟨17, 15, false⟩ ∧ c.fneg = some ⟨none⟩ ∧
      c.logicFlags = false ∧ c.shiftFlags = false

/-- **The selected program's dense jump tables** (MACHEV-JUMP-TABLE): function `g`'s `Dense`
`JumpTable` with dispatch label `d` (`mach.rs` `SwitchTableKind::Dense`), its target labels. -/
def machDenseTables (fns : List mach.PhysMachFunction) (g : Nat) (d : Std.U32) :
    Option (List Std.U32) :=
  (fns[g]?).bind fun mf =>
    (mf.jump_tables.val.find? fun jt =>
      jt.dispatch == d && match jt.kind with | .Dense => true | _ => false).map (·.targets.val)

/-- A program whose functions have no jump tables has no dense table. -/
theorem machDenseTables_none {fns : List mach.PhysMachFunction}
    (h : ∀ g (hg : g < fns.length), fns[g].jump_tables.val = []) (g : Nat) (d : Std.U32) :
    machDenseTables fns g d = none := by
  unfold machDenseTables
  cases e : fns[g]? with
  | none => rfl
  | some mf =>
    obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.mp e
    simp [h g hg]

/-- **What a literal's `LeaSym` loads represents the literal** (LIT-VALUE-FROM-VERIFY (1), the
premise `ProgChecked.litWords` reads): for every `LeaSym _ (Literal lit)` of the selected program,
in every heap view that reads the constant area (`prog.literals`) as it is, the word the function's
constants give the literal (`syms (.Literal lit)`, the linked address of its symbol) represents its
linked value. The headline gives it from B3's `litWordRepr_of_view`; the hop gives the heap view
(B3's `heapView_sees_literals`, `Top/LitValue.lean`). -/
def LitSees (st : Stages) (prog : Prog) : Prop :=
  ∀ (g : Nat) (mf : BeamcCore.Mach.mach.PhysMachFunction), st.mach.functions.val[g]? = some mf →
    ∀ (k : Nat) (d : Std.U8) (lit : Std.U32), mf.ops.val[k]? = some (.LeaSym d (.Literal lit)) →
    ∀ h : HeapView, h.Sees prog.literals →
    ∀ v, (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) (loweredProgram st.optimized st.low)).literal
        lit.val = some v →
      FullRepr h ((prog.consts g).syms (.Literal lit)) v

/-- **The instance of a certified run.** -/
structure InstanceOf (target : Target) (st : Stages) (img : Image) (i : MachEvInst) : Prop where
  arch : i.arch = archOf target
  abi : i.abi = Sim.F0.AbiWitness.abiReal
  thunkOf : i.thunkOf = reservedThunk
  unpack : i.unpack = unpackMfa
  /-- The export table: the loaded entry address of `m:f/a`. -/
  exportOf : ∀ m f a, i.exportOf m f a = (img.entries m f a).map (BitVec.ofNat 64)
  funcs : i.prog.funcs = st.mach.functions.val.map (·.ops.val)
  frameSize : ∀ g, i.prog.frameSize g = ((st.mach.functions.val[g]?).map (·.frame_size.val)).getD 0
  savedCsrMask : ∀ g,
    i.prog.savedCsrMask g = ((st.mach.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  modAtom : ∀ g, i.prog.modAtom g = ((st.mach.functions.val[g]?).map (·.mod_atom.val)).getD 0
  atomName : ∀ n, i.prog.atomName n = st.mach.atom_table.val.getD n ""
  atomCount : i.prog.atomCount = st.mach.atom_table.val.length
  /-- The BIF-first names are the compiler's, over the selected program's atom table. -/
  bifFirst : i.prog.bifFirst = BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.BifFirstN st.mach.atom_table.val
  /-- The direct-BIF keys as beamrt reads them, against the selected program's atom table
  (INST-BIFKEY). -/
  bifOfKey : i.prog.bifOfKey = directBifKeyOf st.mach.atom_table.val
  stackRoots : ∀ g k, i.prog.stackRoots g k = machStackRoots (archOf target).csrs st.mach g k
  /-- The dense jump tables are the selected program's (MACHEV-JUMP-TABLE). -/
  denseTables : ∀ g d, i.prog.denseTables g d = machDenseTables st.mach.functions.val g d
  /-- The target's expansion constants (layout ids in `prims` / `syms` are by the encoder). -/
  consts : ∀ g, targetConsts target (i.prog.consts g)
  -- No layout property of the return points: `MachEv` returns through its `frames` (function,
  -- pc and SP of each activation) and ends at `frames = []`, never by looking an address up
  -- (not distinct, not the boot landing, not an x-entry); the collector's row at a return point
  -- is a function of the address (`ProgOfImage.stackRoots`).
  /-- Layout (V2, for `machSim`'s `TailJmpInd` to `beamc_xret`): the runtime's `beamc_xret` stub
  is not an x-entry and not address 0 (F0's `xretNe`). -/
  xretNotEntry : i.prog.funcAt i.prog.xret = none
  xretNe : i.prog.xret ≠ 0
  /-- `funcAt` resolves exactly one x-entry per selected function. -/
  entryAddr : ∃ entry : Nat → BitVec 64,
    (∀ g, g < st.mach.functions.val.length → i.prog.funcAt (entry g) = some g) ∧
    ∀ w g, i.prog.funcAt w = some g → g < st.mach.functions.val.length ∧ w = entry g
  /-- Every export address is an x-entry. -/
  exportEntry : ∀ m f a w, i.exportOf m f a = some w → ∃ g, i.prog.funcAt w = some g
  /-- `mach_verify`'s frame check. -/
  frameFits : i.prog.FrameFits i.arch

/-- **The boot split point**: a `MachEv` initial state of the function the export enters, the
arguments, mailbox and world of the process represented as `Term` lanes. The heap invariants of
the initial state (`Separated`, and B3's `YoungInv` once it is a field of `Init`) come with
`Init`. The ghost process is the source's: its pid, and its mailbox's ids, lanes, cursors and markers
(`BootEnteredX86.asProcess`: `META-LOAD` leaves both free, so they add nothing to it). -/
structure MachBoot {W : Type} (i : MachEvInst) (st : Stages) (call : Opt.FullPassSound.ExportedCall)
    (process : Process W) (s0 : MachEv.State W) : Prop where
  init : ∃ g, machFuncOfExport st.mach call.modAtom call.funAtom call.args.length = some g ∧
    Init i.arch i.abi i.prog g s0
  /-- Argument `j` where the function's entry takes it (`argWord`: `cArgs[j]`, then the `ctx`
  x registers past them). -/
  argsRepr : ∀ (j : Nat) (v : FullVal), call.args[j]? = some v →
    LaneRepr (heapView i.arch i.prog s0) .Term (argWord i.arch i.abi s0 j) v
  world : s0.proc.world = process.world
  mailbox : ArgsRepr (heapView i.arch i.prog s0) s0.proc.mailbox
    (process.mailbox.messages.map (·.value))
  pid : s0.proc.pid = process.pid
  mbox : s0.proc.mbox = MailboxW.ofWords process.mailbox s0.proc.mailbox
  /-- The heap register is 8-aligned (`BootEnteredCore.hpAlign`). -/
  heapAlign : (s0.m.regs i.arch.heapReg).toNat % 8 = 0

/-- **A process start at function `g`** with the arguments `args`: `MachBoot` without an export. A process may also
start at a local fun (`BOOT-CLOSURE`), which no export names; the machine state is the same. -/
structure MachBootAt {W : Type} (i : MachEvInst) (g : Nat) (args : List FullVal) (process : Process W)
    (s0 : MachEv.State W) : Prop where
  init : Init i.arch i.abi i.prog g s0
  argsRepr : ∀ (j : Nat) (v : FullVal), args[j]? = some v →
    LaneRepr (heapView i.arch i.prog s0) .Term (argWord i.arch i.abi s0 j) v
  world : s0.proc.world = process.world
  mailbox : ArgsRepr (heapView i.arch i.prog s0) s0.proc.mailbox
    (process.mailbox.messages.map (·.value))
  pid : s0.proc.pid = process.pid
  mbox : s0.proc.mbox = MailboxW.ofWords process.mailbox s0.proc.mailbox
  heapAlign : (s0.m.regs i.arch.heapReg).toNat % 8 = 0

/-- A booted call starts at the function its export names. -/
theorem MachBoot.startsAt {W : Type} {i : MachEvInst} {st : Stages} {call : Opt.FullPassSound.ExportedCall}
    {process : Process W} {s0 : MachEv.State W} (b : MachBoot i st call process s0) :
    ∃ g, machFuncOfExport st.mach call.modAtom call.funAtom call.args.length = some g ∧
      MachBootAt i g call.args process s0 := by
  obtain ⟨g, named, init⟩ := b.init
  exact ⟨g, named, init, b.argsRepr, b.world, b.mailbox, b.pid, b.mbox, b.heapAlign⟩

/-- A start at the function an export names is a booted call. -/
theorem MachBootAt.machBoot {W : Type} {i : MachEvInst} {st : Stages} {call : Opt.FullPassSound.ExportedCall}
    {process : Process W} {s0 : MachEv.State W} {g : Nat} (b : MachBootAt i g call.args process s0)
    (named : machFuncOfExport st.mach call.modAtom call.funAtom call.args.length = some g) :
    MachBoot i st call process s0 :=
  ⟨⟨g, named, b.init⟩, b.argsRepr, b.world, b.mailbox, b.pid, b.mbox, b.heapAlign⟩

/-- `MachBoot.argsRepr` for an argument in a register. -/
theorem MachBoot.argsRepr_reg {W : Type} {i : MachEvInst} {st : Stages}
    {call : Opt.FullPassSound.ExportedCall} {process : Process W} {s0 : MachEv.State W}
    (b : MachBoot i st call process s0) (j r : Nat) (v : FullVal) (hr : i.arch.cArgs[j]? = some r)
    (hv : call.args[j]? = some v) : LaneRepr (heapView i.arch i.prog s0) .Term (s0.m.regs r) v := by
  have := b.argsRepr j v hv
  rwa [argWord_reg hr] at this

end BeamcProofs.Top
