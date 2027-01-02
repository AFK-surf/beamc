/-
`MachEv` r4: the machine-level event LTS over whole `mach::MachOp` programs (design
`machev-design-r4.md` r4.1, approved 12-10 14:06 UTC; F0 ledger rows 21–23).

`MachStep` (`Sim/MachToIsa.lean`) covers the local, straight-line and intra-function branch ops of
one function. `MachEv` adds the control, call, runtime-call, frame and trap ops on top of it.

**State.** The machine part (`MState`, the current function, a ghost call stack of `MachFrame`s,
the ghost stack top, a ghost "frame established" bit) plus the **process part** `proc : Proc W`:
what the runtime keeps outside machine memory (the heap outside the young generation, off-heap
binaries, the raw stack trace, the mailbox, the dictionary, link / monitor peers, the pending
exit, `live_x`) and the opaque `world`. The `ProcessCtx` fields (`exc_*`, `stack_limit`,
`x_regs` …) stay in machine memory and are read at their offsets (`Abi.ctxOff`): compiled code
reads and writes them directly.

**Values.** `heapView` is what a term representation may read: the constant area, `proc.off`, the
young generation `[youngLo, heap reg)` and the live stack, plus `proc.bins`. `FullRepr` (G2,
`Sim/FullRepr.lean`) is relative to it.

**The runtime contract is a table** (`AbiTable`): one `AbiRow` per callee (`Callee`: an `RtSym`, a
native thunk, or `grow`), each row one `R-RT-*` row of `proofs/README.md`. There is a single
runtime-call edge, `rtCall`, whose premise is "this step satisfies its row" (`RowSat`) at a call
site satisfying `CallSiteOk`; `Killed` and `Halts` need `CallSiteOk` and the row's `mayExit` /
`mayExhaust`. `AbiTable.WellFormed` is a decidable per-row condition. The semantic effect of a row
is named by a `RowSem` and interpreted once (`RowSem.holds`) against the same `Runtime W` FullSsa
uses. The concrete table is `abiTable`; rows outside F0 are `unmodeled` (no behaviour) until their
row is written, so a program calling them has no `MachEv` run and is not certified.

Definitions only: no theorems, no `sorry`.
-/
import BeamcProofs.Sim.MachToIsa
import BeamcProofs.Sim.MachToIsa.EventTrace
import BeamcProofs.Sim.FullRepr
import BeamcProofs.Sim.MailboxW
import BeamcProofs.Spec.F0Builtins
import BeamcProofs.Spec.FullCompare
import BeamcProofs.Spec.FullMachine

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec

namespace MachEv

/-- How a `MachEv` run ends. `Trap` (`ud2` / `brk #0`) is `fault`; `Ret` with an empty frame
stack is `returned` with the return register's word. -/
inductive Outcome where
  | running
  | returned (v : BitVec 64)
  | fault

/-- Native thunks reached by `CallFunc` to a reserved id (not a compiled function). -/
inductive ThunkKind where
  /-- `beamrt_call_bif_direct` (`NativeThunk::CallBifDirect`): BEAM-ABI BIF call. -/
  | bifDirect
  /-- `ApplyMfaPacked` (a register shuffle into the `ApplyMfa` resolver). -/
  | applyMfaPacked
  /-- `RecvNext` (process-stack fast path). -/
  | recvNext
  /-- `FlatMapGet1` / `FlatMapPut1` (process-stack fast paths). -/
  | flatMapGet1
  | flatMapPut1
  deriving DecidableEq

/-- What a runtime call op calls: a `CallRt` symbol, a native thunk (`CallFunc` to a reserved
id), or the stack-growth thunk (`GrowStack`). -/
inductive Callee where
  | rt (sym : mach.RtSym)
  | thunk (k : ThunkKind)
  | grow

/-- The target facts `MachEv` needs.

* `spReg` / `retReg`: the stack pointer and the BEAM-ABI return register.
* `havoc`: registers arbitrary after a call, tail or return edge (AArch64 veneers: `x16`/`x17`).
* `csrs`: the callee-saved GPRs in ascending CSR slot order (`mach::csr_regs`).
* `csrSaveSlotOffset frame n k`: byte offset from the post-`FrameEnter` SP of ascending saved
  slot `k` out of `n` (`beamrt::gc::csr_save_slot_offset`).
* `cArgs`: the runtime-call argument registers in order (`mach::X86_ARGS` / `A64_ARGS`); argument
  0 is `ctx`.
* `xScratch`: the x-entry stub's scratch register for the arguments past `cArgs` (x86-64 `r10`,
  AArch64 `x17`, `encode_xentry`). -/
structure Arch where
  spReg : Nat
  retReg : Nat
  havoc : List Nat
  csrs : List Nat
  csrSaveSlotOffset : Nat → Nat → Nat → Nat
  /-- The link register and its save slot (offset from the post-`FrameEnter` SP), when the
  target keeps the return address in a register (AArch64 `x30` at `frame - 8`). -/
  lr : Option (Nat × (Nat → Nat)) := none
  /-- Bytes a call pushes for its return address (x86-64 `call`: 8; AArch64 `bl`: 0). -/
  raPush : Nat
  /-- The return-address register of a call (`x30` on AArch64; none on x86-64: on the stack). -/
  raReg : Option Nat
  /-- The pinned `ctx` register (`r15` / `x28`). -/
  ctxReg : Nat
  /-- The pinned heap-top register (`r13` / `x26`). -/
  heapReg : Nat
  /-- The pinned reductions register (`r14` / `x27`, `abi.rs` `REDS_REG`). -/
  redsReg : Nat
  /-- The runtime-call argument registers. -/
  cArgs : List Nat
  /-- The x-entry stub's scratch register (`R10` / `S0`). -/
  xScratch : Nat
  /-- The x-entry stub's second scratch register (`R11` / `S1` = `x15`): it holds `ctx.x_extra`
  on the overflow paths only (`encode_xentry`, `x86_64.rs:1495-1508`, `aarch64.rs:1806-1817`). -/
  xScratch2 : Nat
  /-- The SP alignment a runtime call site needs (`CallSiteOk`), by callee. AArch64: 16 (every
  SP-based access checks it; frames are multiples of 16 and every call needs a frame). x86-64:
  16 (body SP, frame ≡ 8 mod 16, `mach.rs:8839`), except the `CallRt` symbols allowed in a
  frameless function (`x64_rt_allows_zero_frame`, `mach.rs:10095-10117`), whose fast paths call
  nothing on the process stack and whose slow paths realign, and `GrowStack` (entry SP): 8. -/
  callAlign : Callee → Nat
  /-- R-GROW: registers the grow thunk preserves besides SP / `ctx` / the CSRs: the argument
  registers, the pinned heap-top / reds registers and, on AArch64, `x30` (saved in the OS-stack
  save area, `str x30, [sp, #64]`, and reloaded). -/
  growKeeps : List Nat

/-- x86-64: RSP = 4, RAX = 0, CSRs rbx/rbp/r12 (`mach::X86_CSR`); `push` order puts slot `k` at
`frame - 8 * (n - k)` (`encode/x86_64.rs` `FrameEnter`). No veneer. -/
def Arch.x86 : Arch where
  spReg := 4
  retReg := 0
  havoc := []
  csrs := [3, 5, 12]
  csrSaveSlotOffset frame n k := frame - 8 * (n - k)
  raPush := 8
  raReg := none
  ctxReg := 15
  heapReg := 13
  redsReg := 14
  cArgs := [7, 6, 2, 1, 8, 9]
  xScratch := 10
  xScratch2 := 11
  callAlign
    | .rt .Yield | .rt .GcAlloc | .rt .Raise | .rt .Send | .rt .RecvPeek | .rt .RecvWait
    | .rt .RecvRemove | .rt .BifAdd | .rt .BifSub | .rt .BifMul | .rt .BifDiv | .rt .BifRem
    | .rt .BifCmp | .rt .Prim | .rt .BsStartMatch | .rt .BsMatch => 8
    -- `GrowStack` runs before `FrameEnter`, at the entry SP (≡ 8 mod 16); the thunk switches to
    -- the OS stack itself (`asm_ctx.rs:3710-3713`).
    | .grow => 8
    | _ => 16
  growKeeps := [7, 6, 2, 1, 8, 9, 13, 14]

/-- AArch64: SP = 31, x0, CSRs x19..x25 (`mach::A64_CSR`); slot `k` at `frame - 8 * (n + 1 - k)`
with LR at `frame - 8` (`encode/aarch64.rs` `FrameEnter`). Veneers clobber `x16`, `x17`. -/
def Arch.a64 : Arch where
  spReg := 31
  retReg := 0
  havoc := [16, 17]
  csrs := [19, 20, 21, 22, 23, 24, 25]
  csrSaveSlotOffset frame n k := frame - 8 * (n + 1 - k)
  lr := some (30, fun frame => frame - 8)
  raPush := 0
  raReg := some 30
  ctxReg := 28
  heapReg := 26
  redsReg := 27
  cArgs := [0, 1, 2, 3, 4, 5, 6, 7]
  xScratch := 17
  xScratch2 := 15
  callAlign _ := 16
  growKeeps := [0, 1, 2, 3, 4, 5, 6, 7, 26, 27, 30]

/-- The runtime-call argument word `i` (`0` is `ctx`). -/
def Arch.arg (arch : Arch) (m : MState) (i : Nat) : BitVec 64 :=
  match arch.cArgs[i]? with
  | some r => m.regs r
  | none => 0

/-- The CSRs selected by a function's `saved_csr_mask` (bit `i` = `csrs[i]`), in ascending
slot order. -/
def savedCsrs : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, mask => (if mask % 2 = 1 then [r] else []) ++ savedCsrs rs (mask / 2)

/-- A location in a function's frame (StackMap rows, regalloc witnesses): a register, or a byte
offset from the function's SP. -/
inductive FLoc where
  | reg (r : Nat)
  | slot (off : Nat)
  deriving DecidableEq

/-- The whole program.

* per-function op lists and constants, the saved-CSR mask and the frame size;
* `funcAt`: the resolution of indirect targets (x-entry address → function, entered at op 0;
  `R-RT-XENTRY`); `xret`: the address of the runtime's `beamc_xret` stub, which returns
  `x_regs[0]` (`R-RT-XENTRY`);
* `retAddr f k`: the code address of op `k` of function `f`, and `entryRet` the return address
  the boot trampoline passes (instantiated by the ISA hop from the layout witness);
* `literals`: the read-only constant area as words;
* `stackRoots f k`: the tagged-root locations of the StackMap row of the call returning to op `k`
  of `f` (`none`: no row);
* `modAtom f`: the defining module of `f`; `bifOfKey`: the direct-BIF key table
  (`direct_bif::call_key` → module atom, function atom, arity); `atomName`: the linked atom
  table. -/
structure Prog where
  funcs : List (List mach.MachOp)
  consts : Nat → MachConsts
  savedCsrMask : Nat → Nat
  frameSize : Nat → Nat
  funcAt : BitVec 64 → Option Nat
  xret : BitVec 64
  retAddr : Nat → Nat → BitVec 64
  entryRet : BitVec 64
  literals : ConstArea
  stackRoots : Nat → Nat → Option (List FLoc)
  modAtom : Nat → Nat
  bifOfKey : Nat → Option (Nat × Nat × Nat)
  /-- The linked atom table: the name of each atom id. Its agreement with the runtime's atom
  table is the existing link premise `LinkAgrees`, not a new trusted item. -/
  atomName : Nat → String
  /-- The length of the linked atom table (`atomName` is total and answers `""` past it). Ids from
  `atomCount` on are the runtime's own atoms (`atom.rs` `dynamic.first_id = program.names.len()`),
  whose names the linked table does not know (`RowSem.termCmp`). The default `0` claims no atom. -/
  atomCount : Nat := 0
  /-- The runtime's BIF-first names (`ssa::bifs::bif_first`: beamrt's `lookup_target_miss` takes
  them from its builtin registry before any export), by atom ids: what `resolveMfa`'s `undef` arm
  excludes. `ProgOfImage` pins it to the compiler's predicate over the object's atom table
  (`BifFirstN`). No default: every program says which names they are. -/
  bifFirst : Nat → Nat → Nat → Prop
  /-- The number of BEAM parameters of each function (`PhysMachFunction.nparams`): how many
  `ctx` x registers its x-entry stub loads (`XEntryPost`, MACHEV-XENTRY-ARGS). -/
  nparams : Nat → Nat
  /-- The FunT index of a lambda function (`beamrt::program::local_fun`'s `new_index` for its
  x-entry; the lift's `funIndexOf`): the identity `beamrt_make_fun` gives its closures. `none`
  (the default, no closure) leaves `RowSem.makeFun` / `applyFun` with no behaviour. -/
  funIndexAt : Nat → Option Nat := fun _ => none
  /-- The primitive code of a descriptor word (`CallRt Prim`'s argument 1), as beamrt reads it
  (`prim.rs` `descriptor`: the row's opcode in `beamc_prim_table`, no row past its count). The object's
  own table (`ProgOfImage.primOf`). The default (no descriptor) leaves `RowSem.prim` with no behaviour. -/
  primOf : Nat → Option Nat := fun _ => none
  /-- The `(size, indices)` payload of an `UpdateRecord` descriptor (`CallRt Prim`'s argument 1),
  as beamrt reads it (`prim.rs` `update_record`: `[10, size, inplace, count, idx...]`). -/
  primUpdateRecordOf : Nat → Option (Nat × List Nat) := fun _ => none
  /-- The decoded `BinSegment` list of a `BsCreateBin` descriptor (`CallRt Prim`'s argument 1),
  as beamrt reads it (`prim.rs` `bs_create`). -/
  primBsCreateBinOf : Nat → Option (List Spec.BinSegment) := fun _ => none
  /-- The exception class word of a `Raise` primitive descriptor (`prim.rs` `OP_RAISE`: `rd.u64()`).
  The default (`none`) leaves `primRaise` with no behaviour. -/
  primRaiseClass : Nat → Option (BitVec 64) := fun _ => none
  /-- The dense jump tables of each function (MACHEV-JUMP-TABLE): `denseTables f d = some ts` when
  function `f` has a `Dense` `JumpTable` (`mach.rs` `SwitchTableKind::Dense`) whose dispatch label
  is `d`, with target labels `ts` (index `i` in `s0` jumps to `ts[i]`). `BSearch` / `Value` tables
  have no entry (no edge). The default (no table) is the certified build's (#1348: it selects no
  jump tables). -/
  denseTables : Nat → Std.U32 → Option (List Std.U32) := fun _ _ => none

def Prog.opAt (p : Prog) (f pc : Nat) : Option mach.MachOp :=
  p.funcs[f]? >>= fun ops => ops[pc]?

/-- The targets of the dense table dispatched at op `pc` of `f`: `pc` follows the table's
dispatch label (`switch_opt::jump_table` emits `Label(dispatch); TailJmpInd r`). -/
def Prog.denseAt (p : Prog) (f : Nat) : Nat → Option (List Std.U32)
  | 0 => none
  | pc + 1 =>
    match p.opAt f pc with
    | some (.Label d) => p.denseTables f d
    | _ => none

/-- A program with no dense table dispatches none. -/
theorem Prog.denseAt_none_of {p : Prog} (h : ∀ f d, p.denseTables f d = none) (f pc : Nat) :
    p.denseAt f pc = none := by
  cases pc with
  | zero => rfl
  | succ pc =>
    simp only [Prog.denseAt]
    split
    · exact h _ _
    · rfl

/-- The CSRs saved by function `f`'s frame. -/
def Prog.saved (p : Prog) (arch : Arch) (f : Nat) : List Nat :=
  savedCsrs arch.csrs (p.savedCsrMask f)

/-- The `ProcessCtx` fields `MachEv` reads or frames (offsets: `Abi.ctxOff`). -/
inductive CtxField where
  | savedPc
  | savedSp
  | heapTop
  | heapLimit
  | stackLimit
  | redsLeft
  | excClass
  | excReason
  | excTrace
  | xReg (i : Nat)
  /-- `ProcessCtx.x_extra` (`CTX_OFF_X_EXTRA`): the address of the overflow x registers
  `x[xRegs..xMax)` (`xExtraWord`). On native it is the bottom of the stack reservation, set when
  the process is made and never written again (`process.rs:938-945`; `XExtraSep`). -/
  | xExtra
  deriving DecidableEq

/-- The trusted ABI constants (`beamc_core::abi`, locked by `offset_of!` assertions):
`ProcessCtx` field offsets, the size of the in-ctx x register file, the exception-class codes,
and how the runtime's raw trace and the `exc_trace` word denote a stack trace. -/
structure Abi where
  ctxOff : CtxField → Nat
  xRegs : Nat
  /-- The size of the whole x register file, `CTX_X_MAX_ARGS` (256): the in-`ctx` registers
  `x[0..xRegs)` and the overflow buffer `x[xRegs..xMax)` at `ctx.x_extra`. The bound of a
  function's parameters (`XEntryPost`) and of the buffer (`xExtraCap`). -/
  xMax : Nat
  xRegs_le : xRegs ≤ xMax
  excClassOf : BitVec 64 → Option ExcClass
  traceRepr : HeapView → BitVec 64 → List (BitVec 64) → FullVal → Prop
  /-- The exception a process exits with when its stack reservation is exhausted at a
  `GrowStack` (`system_limit`, `exports.rs:893-900`). -/
  growExit : Exception
  /-- `STACK_GUARD - CTX_X_EXTRA_COUNT * 8 - 16` (18544 bytes, `R-RT-STACK-LIMIT`: the entry and one
  runtime-call return address also sit below the limit): `stack_limit` stays at least this far
  above `stackLo`, the lowest address frames may use, so that `stackLo + stackGuard + 16 =
  stack_lo + STACK_GUARD ≤ stack_limit` (`exports.rs:888`; the 16 bytes are the entry's and one
  runtime call's return addresses, which a leaf frame leaves above `stackLo`); at least the leaf
  elision bound 512 plus the stack-check slack (`exports.rs:875-882`, `:1710`; R-STACK, R-GROW). -/
  stackGuard : Nat

/-- The `ctx` fields of `ProcessCtx`: every field but the x registers past `abi.xRegs`
(`CtxField.xReg` takes any number; x registers from `xRegs` on live in the overflow buffer at
`ctx.x_extra`, `xExtraWord`, not in `ctx`). Statements about every `ctx` word range over these. -/
def CtxReal (abi : Abi) : CtxField → Prop
  | .xReg i => i < abi.xRegs
  | _ => True

theorem ctxReal_of_notX {abi : Abi} {f : CtxField} (notX : ∀ i, f ≠ .xReg i) :
    CtxReal abi f := by
  cases f <;> first | trivial | exact absurd rfl (notX _)

end MachEv

/-- A ghost call-stack entry: the caller, the op to return to, and the SP right after the call
pushed its return address (the callee's entry SP). Every `Ret` checks it against the physical
return address (`MachEv.raOf`). -/
structure MachFrame where
  func : Nat
  retOp : Nat
  sp : BitVec 64

namespace MachEv

/-- The process part of the state: what the runtime keeps outside machine memory. Only the
`AbiTable` rows change it. Word lists hold tagged terms (GC roots). -/
structure Proc (W : Type) where
  /-- The `ProcessCtx` address (the `ctx` register must hold it). -/
  ctxAddr : BitVec 64
  /-- The start of the young generation; the young heap is `[youngLo, heap reg)`. -/
  youngLo : BitVec 64
  /-- Heap words outside the young generation: the old generation, `ProcHeap.overflow`
  (`HeapFrag`, where runtime allocation goes when the young generation is full), the GC survivor
  fragments `ProcHeap.survivors` (survivors that did not fit the new young block), the message
  fragments (attached, `ProcHeap.frags`, and still queued in the mailbox) and the `persistent_term`
  slabs the process has borrowed a value from (`ets/pterm.rs`, `persistent_term:get`): shared with
  other processes, never written after they are published. Only grows, except under a collection of
  this process: replacing or erasing the value, by this process or another, does not free a slab
  still borrowed. -/
  off : Mem
  /-- Off-heap binary payloads up to their published length. Only grows. -/
  bins : Nat → Option (List UInt8)
  /-- The raw stack trace of the pending exception (`raw_trace`). -/
  excTrace : List (BitVec 64)
  /-- The mailbox (`MsgQueue`): `Spec.Mailbox` over message words (F2, `Sim/MailboxW.lean`): the
  messages in arrival order with their lanes, the lane cursors, the peeked message, the markers. -/
  mbox : MailboxW
  /-- The process dictionary (key and value words). -/
  dict : List (BitVec 64 × BitVec 64)
  /-- Link and monitor peer terms and `p.roots`. (The overflow x registers `x_extra` are machine
  memory, `xExtraWord`.) -/
  peers : List (BitVec 64)
  /-- `pending_exit` / `exit_reason` (owned terms, not GC roots). -/
  pendingExit : Option FullVal
  /-- `live_x`: how many x registers are roots. -/
  liveX : Nat
  world : W
  /-- Ghost: the process's id, the recipient of its `evRecv` events (F2). -/
  pid : EntityId
  /-- Ghost: byte addresses belonging to live mutable `MatchCtx` cursor objects (`RG_CURSOR`,
  Option 3 `heapView.stable ⊥ ctxView`), established in `RG_ALLOC` and retained across GC only for
  live roots. `heapView.stable` returns `none` at every address where `ctxAddrs a = true`, so no
  `FullRepr` constructor can read a mutable cursor word. -/
  ctxAddrs : Nat → Bool := fun _ => false

/-- The message words the process holds (GC roots), in arrival order. -/
abbrev Proc.mailbox {W : Type} (p : Proc W) : List (BitVec 64) := p.mbox.words

structure State (W : Type) where
  m : MState
  func : Nat
  frames : List MachFrame
  outcome : Outcome
  /-- Ghost: the top of the process stack (fixed; the stack never moves, R-GROW). The live stack
  is `[SP, stackTop)`. -/
  stackTop : BitVec 64
  /-- Ghost: the lowest address frames may use, `stack_lo + CTX_X_EXTRA_COUNT * 8`: the bottom of
  the stack reservation holds the overflow x registers `ctx.x_extra` (`exports.rs:1708-1710`),
  `[stackLo - 8 · xExtraCap, stackLo)`, outside `[stackLo, stackTop)` (`XExtraSep` ties the ghost
  to `ctx.x_extra`). Leaf functions that elide
  their stack check may run below `ctx.stack_limit` (R-STACK), never below this. -/
  stackLo : BitVec 64
  /-- Ghost: the current function has run its `FrameEnter` (callers always have). -/
  entered : Bool
  proc : Proc W

/-- The return address `Ret` will use: in `raReg` (AArch64 `x30`) or at `[SP]` (x86-64). -/
def raOf (arch : Arch) (m : MState) : BitVec 64 :=
  match arch.raReg with
  | some r => m.regs r
  | none => m.mem.read64 (m.regs arch.spReg)

/-- A call into function entry op 0 with constants `env`: push the return address `ra`, keep every
register outside `havoc` (and outside SP / the RA register), forget the flags. -/
def CallPost (arch : Arch) (ra : BitVec 64) (m : MState) (env : MachConsts) (m' : MState) :
    Prop :=
  let sp' := m.regs arch.spReg - BitVec.ofNat 64 arch.raPush
  m'.regs arch.spReg = sp' ∧
  (match arch.raReg with
    | some r => m'.regs r = ra ∧ m'.mem = m.mem
    | none => m'.mem = m.mem.write64 sp' ra) ∧
  (∀ r, r ∉ arch.havoc → r ≠ arch.spReg → arch.raReg ≠ some r → m'.regs r = m.regs r) ∧
  m'.pc = 0 ∧ m'.env = env ∧
  m'.flags = none ∧ m'.mulOverflow = none ∧ m'.xflags = none

/-- A return to op `pc` with constants `env`: pop the return address (x86-64: SP + 8). -/
def RetPost (arch : Arch) (m : MState) (env : MachConsts) (pc : Nat) (m' : MState) : Prop :=
  m'.regs arch.spReg = m.regs arch.spReg + BitVec.ofNat 64 arch.raPush ∧
  (∀ r, r ∉ arch.havoc → r ≠ arch.spReg → m'.regs r = m.regs r) ∧
  m'.mem = m.mem ∧ m'.pc = pc ∧ m'.env = env ∧
  m'.flags = none ∧ m'.mulOverflow = none ∧ m'.xflags = none

/-- A tail jump to op 0 with constants `env`: SP and the return address unchanged. -/
def TailPost (arch : Arch) (m : MState) (env : MachConsts) (m' : MState) : Prop :=
  (∀ r, r ∉ arch.havoc → m'.regs r = m.regs r) ∧
  m'.mem = m.mem ∧ m'.pc = 0 ∧ m'.env = env ∧
  m'.flags = none ∧ m'.mulOverflow = none ∧ m'.xflags = none

/-- The address of x register `i` (`xWord`): `ctx.x_regs[i]` at `ctxA` below `xRegs`, else the
overflow buffer at `xeA` (`ctx.x_extra`). -/
def xAddr (abi : Abi) (ctxA xeA : BitVec 64) (i : Nat) : BitVec 64 :=
  if i < abi.xRegs then ctxA + BitVec.ofNat 64 (abi.ctxOff (.xReg i))
  else xeA + BitVec.ofNat 64 (8 * (i - abi.xRegs))

/-- The memory after the x-entry stub's shift: BEAM argument `|cArgs| + j` (`xWords`, read before
the edge) stored into x register `j` (`xAddr`: `ctx.x_regs[j]` at `ctxA`, or the overflow buffer
at `xeA`), for `j < n - |cArgs|`. The stub stores in ascending order and reads
`x[|cArgs| + j]` before storing `x[j]`, so every word it reads is one from before the edge. -/
def xentryMem (arch : Arch) (abi : Abi) (ctxA xeA : BitVec 64) (xWords : Nat → BitVec 64)
    (n : Nat) (mem : Memory) : Memory :=
  (List.range (n - arch.cArgs.length)).foldl
    (fun mem j => mem.write64 (xAddr abi ctxA xeA j) (xWords (arch.cArgs.length + j))) mem

/-- **The x-entry stub** (MACHEV-XENTRY-ARGS; `encode_xentry`, `encode/x86_64.rs:1484-1517`,
`encode/aarch64.rs:1794-1827`): an indirect call or tail jump to a compiled function enters through
its x-entry, which loads the first `n = nparams` BEAM arguments from the x registers (`xWords i`,
read before the edge: `ctx.x_regs` at `ctxA`, the overflow buffer at `xeA` from `xRegs` on) into
the argument registers `cArgs` (`mach::X86_ARGS` / `A64_ARGS`), shifts arguments
`|cArgs| ≤ i < n` down to x register `i - |cArgs|` through the scratch register `xScratch`
(`mach::arg_loc`, `argWord`), and jumps to op 0. The overflow paths (`i ≥ xRegs` read, or
`i - |cArgs| ≥ xRegs` written) load `ctx.x_extra` into `xScratch2` first. Nothing else changes: no
other register, flag or memory word. `n ≤ xMax` (`CTX_X_MAX_ARGS`, the buffer's capacity). -/
def XEntryPost (arch : Arch) (abi : Abi) (ctxA xeA : BitVec 64) (xWords : Nat → BitVec 64)
    (n : Nat) (m m' : MState) : Prop :=
  n ≤ abi.xMax ∧
  (∀ i r, i < n → arch.cArgs[i]? = some r → m'.regs r = xWords i) ∧
  (∀ r, r ∉ arch.cArgs.take n → (arch.cArgs.length < n → r ≠ arch.xScratch) →
    (abi.xRegs < n → r ≠ arch.xScratch2) → m'.regs r = m.regs r) ∧
  m'.pc = m.pc ∧ m'.mem = xentryMem arch abi ctxA xeA xWords n m.mem ∧ m'.env = m.env ∧
  m'.flags = m.flags ∧ m'.mulOverflow = m.mulOverflow ∧ m'.xflags = m.xflags

/-- A tail post-state exists (keep every register and the memory). -/
theorem tailPost_exists (arch : Arch) (m : MState) (env : MachConsts) :
    ∃ m', TailPost arch m env m' :=
  ⟨{ m with pc := 0, env := env, flags := none, mulOverflow := none, xflags := none },
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `FrameEnter frame` (nonzero): SP drops by `frame`, each saved CSR is stored in its slot (and
the link register in its slot on AArch64), memory outside `[sp', sp)` is unchanged, other registers
are unchanged. Other frame bytes (spill area) are unconstrained. -/
def FrameEnterPost (arch : Arch) (saved : List Nat) (frame : Nat) (m m' : MState) : Prop :=
  let sp' := m.regs arch.spReg - BitVec.ofNat 64 frame
  m'.regs arch.spReg = sp' ∧
  (∀ r, r ≠ arch.spReg → m'.regs r = m.regs r) ∧
  (∀ k (h : k < saved.length), m'.mem.read64
      (sp' + BitVec.ofNat 64 (arch.csrSaveSlotOffset frame saved.length k)) =
      m.regs saved[k]) ∧
  (∀ lr slot, arch.lr = some (lr, slot) →
      m'.mem.read64 (sp' + BitVec.ofNat 64 (slot frame)) = m.regs lr) ∧
  (∀ a, ¬ (a - sp').toNat < frame → m'.mem a = m.mem a) ∧
  m'.pc = m.pc + 1 ∧ m'.env = m.env ∧
  m'.flags = none ∧ m'.mulOverflow = none ∧ m'.xflags = none

/-- `FrameExit frame` (nonzero): each saved CSR (and the AArch64 link register) is reloaded from its
slot and SP rises by `frame`; memory is unchanged. -/
def FrameExitPost (arch : Arch) (saved : List Nat) (frame : Nat) (m m' : MState) : Prop :=
  let sp := m.regs arch.spReg
  m'.regs arch.spReg = sp + BitVec.ofNat 64 frame ∧
  (∀ k (h : k < saved.length), m'.regs saved[k] =
      m.mem.read64 (sp + BitVec.ofNat 64 (arch.csrSaveSlotOffset frame saved.length k))) ∧
  (∀ lr slot, arch.lr = some (lr, slot) →
      m'.regs lr = m.mem.read64 (sp + BitVec.ofNat 64 (slot frame))) ∧
  (∀ r, r ≠ arch.spReg → r ∉ saved → (∀ lr slot, arch.lr = some (lr, slot) → r ≠ lr) →
      m'.regs r = m.regs r) ∧
  m'.mem = m.mem ∧ m'.pc = m.pc + 1 ∧ m'.env = m.env ∧
  m'.flags = none ∧ m'.mulOverflow = none ∧ m'.xflags = none

/-- A machine location the collector may scan: a stack word or a register. -/
inductive Loc where
  | slot (addr : BitVec 64)
  | reg (r : Nat)
  deriving DecidableEq

def State.read {W : Type} (s : State W) : Loc → BitVec 64
  | .slot a => s.m.mem.read64 a
  | .reg r => s.m.regs r


/-- `THE_NON_VALUE` (`abi::THE_NON_VALUE`). -/
def theNonValue : BitVec 64 := 0x13

/-- The atom `normal` (`abi::ATOM_NORMAL = 18`, `abi.rs:64`): the reason of the runtime's fallback
exit (`scheduler.rs`, `exit_reason_at_exit`). -/
def normalReason : FullVal := .atom 18

variable {W : Type}

/-! ## The process view of memory -/

/-- The word of `ctx` field `f`. -/
def ctxWord (abi : Abi) (s : State W) (f : CtxField) : BitVec 64 :=
  s.m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f))

/-- The number of overflow x registers, `CTX_X_EXTRA_COUNT` (240). -/
def xExtraCap (abi : Abi) : Nat := abi.xMax - abi.xRegs

/-- **Overflow x register `x[xRegs + k]`** (`k < xExtraCap`): the word at `ctx.x_extra + 8 k`
(`process.rs:45-49`, `mach::arg_loc`, the certificate's `Src::Xw`). -/
def xExtraWord (abi : Abi) (s : State W) (k : Nat) : BitVec 64 :=
  s.m.mem.read64 (ctxWord abi s .xExtra + BitVec.ofNat 64 (8 * k))

/-- **X register `i`** of the whole file (`i < xMax`): `ctx.x_regs[i]`, else the overflow buffer. -/
def xWord (abi : Abi) (s : State W) (i : Nat) : BitVec 64 :=
  if i < abi.xRegs then ctxWord abi s (.xReg i) else xExtraWord abi s (i - abi.xRegs)

theorem xWord_lt {abi : Abi} {s : State W} {i : Nat} (h : i < abi.xRegs) :
    xWord abi s i = ctxWord abi s (.xReg i) := if_pos h

/-- **Where argument `j` of a function entry is** (`mach::arg_loc`; the certificate's `arg_src`,
cert reasons 37 / 64, #1648): the argument register `cArgs[j]`, then x register
`x[j - |cArgs|]` (`xWord`: the `ctx` x registers below `xRegs`, the overflow buffer from there;
the x-entry stub's shift, `XEntryPost`). -/
def argWord (arch : Arch) (abi : Abi) (s : State W) (j : Nat) : BitVec 64 :=
  match arch.cArgs[j]? with
  | some r => s.m.regs r
  | none => xWord abi s (j - arch.cArgs.length)

theorem argWord_reg {arch : Arch} {abi : Abi} {s : State W} {j r : Nat}
    (h : arch.cArgs[j]? = some r) : argWord arch abi s j = s.m.regs r := by
  simp [argWord, h]

/-- Arguments that all fit the argument registers: a statement about each register's word is one
about each `argWord`. -/
theorem argWord_of_regs {arch : Arch} {abi : Abi} {s : State W} {α : Type} {args : List α}
    {P : BitVec 64 → α → Prop} (fits : args.length ≤ arch.cArgs.length)
    (h : ∀ (j r : Nat) (v : α), arch.cArgs[j]? = some r → args[j]? = some v → P (s.m.regs r) v) :
    ∀ (j : Nat) (v : α), args[j]? = some v → P (argWord arch abi s j) v := by
  intro j v hv
  have hj : j < arch.cArgs.length := by
    have := (List.getElem?_eq_some_iff.mp hv).1; omega
  obtain ⟨r, hr⟩ : ∃ r, arch.cArgs[j]? = some r := ⟨_, List.getElem?_eq_getElem hj⟩
  rw [argWord_reg hr]; exact h j r v hr hv

/-- An address of the live process stack `[SP, stackTop)`. -/
def InStack (arch : Arch) (s : State W) (a : Nat) : Prop :=
  (s.m.regs arch.spReg).toNat ≤ a ∧ a + 8 ≤ s.stackTop.toNat

/-- **Separation** (design §1): the young generation, which `heapView` reads from machine memory,
lies below `ctx.heap_limit` and is disjoint from the process stack `[stackLo, stackTop)` and from
every `ctx` word; the `ctx` words do not wrap and lie outside the process stack. This is the
disjointness of beamrt's simultaneously live allocations (README `R-RT-SEPARATED`), not an address
order, so the bounds have no gap (`heap_limit ≤ stackLo`): `heapView` reads only words that end at
or below the heap top. Compiled code
stores only into its frame and the `ctx` x registers, so a store keeps `heapView`; the runtime
rows keep it (`RowSat`), and the boot trampoline establishes it (`Init`). The young generation
starts at or below the heap top (`youngLo ≤ heap reg`, beamrt's `[heap_start, htop)`): the runtime
allocates at the heap top, so the words it lays out there lie in `[youngLo, heap_limit)` and keep
their separation (FULLREPR-NESTED-WITNESS, V5's ruling 12-14). The heap limit lies at least 2^31
below 2^64 (a user-space address), so an inline heap check's `heap + n` (`n : i32`) does not wrap
(`Separated.limitRoom`). -/
def Separated (arch : Arch) (abi : Abi) (s : State W) : Prop :=
  (s.m.regs arch.heapReg).toNat ≤ (ctxWord abi s .heapLimit).toNat ∧
  (s.stackTop.toNat ≤ s.proc.youngLo.toNat ∨
    (ctxWord abi s .heapLimit).toNat ≤ s.stackLo.toNat) ∧
  (∀ f, CtxReal abi f → (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
    ((s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ s.proc.youngLo.toNat ∨
      (ctxWord abi s .heapLimit).toNat ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat) ∧
    ((s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ s.stackLo.toNat ∨
      s.stackTop.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)) ∧
  s.proc.youngLo.toNat ≤ (s.m.regs arch.heapReg).toNat ∧
  (ctxWord abi s .heapLimit).toNat + 2 ^ 31 ≤ 2 ^ 64 ∧
  (∀ a, s.proc.youngLo.toNat ≤ a → a < (ctxWord abi s .heapLimit).toNat →
    s.proc.ctxAddrs a = false)

/-- **The heap limit's room below 2^64** (README `R-RT-SEPARATED`): `heap + n` for a heap register at
or below the limit and `n < 2^31` does not wrap. -/
theorem Separated.limitRoom {arch : Arch} {abi : Abi} {s : State W} (h : Separated arch abi s) :
    (ctxWord abi s .heapLimit).toNat + 2 ^ 31 ≤ 2 ^ 64 :=
  h.2.2.2.2.1

/-- **The overflow x registers** (`ctx.x_extra`, `x[xRegs..xMax)`; nparams item 3, Fable's review
12-14 22:12): on native the buffer is the bottom `8 · xExtraCap` bytes of the stack reservation,
the same `lo` `Process::new` stores as `x_extra` and as `stack_lo` (`process.rs:938`, `:945`), so
`ctx.x_extra + 8 · xExtraCap = stackLo` (no wrap); nothing on native writes the pointer again. The
buffer `[stackLo - 8 · xExtraCap, stackLo)` is apart from the young generation, every `ctx` word,
the heap outside the young generation (`proc.off`, else the constant area) and the binaries
(R-RT-SEPARATED, its bottom 1920 bytes, which `Separated` starts above). Not an
antecedent of THUNK-RETURN: `RowSat`'s buffer clauses carry it (or its placement half
`XExtraPlaced`) as their own guard, and so do its heap clauses for a row that writes or roots the
buffer (`AbiRow.TouchesBuf`; `ApplyFun`, `ApplyMfaPacked` and `CallRt ApplyMfa`, `abiTable_noBuffer_except`); taken at boot (`Init`) and kept by every row (`RowSat`)
and every non-runtime edge (the pointer word is not writable, `StepWritesKeep`). -/
def XExtraSep (abi : Abi) (prog : Prog) (s : State W) : Prop :=
  let lo := (ctxWord abi s .xExtra).toNat
  lo + 8 * xExtraCap abi = s.stackLo.toNat ∧
  (s.stackTop.toNat ≤ s.proc.youngLo.toNat ∨ (ctxWord abi s .heapLimit).toNat ≤ lo) ∧
  (∀ f, CtxReal abi f → (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ lo ∨
    s.stackLo.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat) ∧
  (∀ a x, ((s.proc.off a).orElse fun _ => prog.literals a) = some x →
    a + 8 ≤ lo ∨ s.stackLo.toNat ≤ a) ∧
  (∀ rc bs, s.proc.bins rc = some bs → (rc + 40 ≤ lo ∨ s.stackLo.toNat ≤ rc) ∧
    ∀ d, Memory.words s.m.mem (rc + 32) = some d →
      d.toNat + bs.length ≤ lo ∨ s.stackLo.toNat ≤ d.toNat)

/-- **The placement half of `XExtraSep`** (L1, #1648): the pin and the buffer apart from the young
generation and every `ctx` word. It reads only `proc`, the stack bounds and the `ctx` words
`.xExtra` / `.heapLimit`, so moves keep it through their untouched `ctx` words; the hop relation
(`MachRel`) carries this half, the heap-side half (`proc.off`, binaries) stays with the global
invariants proved along runs. -/
def XExtraPlaced (abi : Abi) (s : State W) : Prop :=
  let lo := (ctxWord abi s .xExtra).toNat
  lo + 8 * xExtraCap abi = s.stackLo.toNat ∧
  (s.stackTop.toNat ≤ s.proc.youngLo.toNat ∨ (ctxWord abi s .heapLimit).toNat ≤ lo) ∧
  (∀ f, CtxReal abi f → (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ lo ∨
    s.stackLo.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)

theorem XExtraSep.placed {abi : Abi} {prog : Prog} {s : State W} (h : XExtraSep abi prog s) :
    XExtraPlaced abi s :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **The heap outside the young generation is in memory** (README `R-RT-OSBODY`,
`R-RT-CallBifDirect`, `R-GROW`, `R-RT-SEPARATED`): every word of `proc.off` (else the constant
area) is the machine word at its address. The old generation, `HeapFrag` and the message fragments
live in the process's memory; `MachEv` keeps them as ghost state, and this ties them to it. Taken
at boot by `Init` and kept by every runtime row through `RowSat`. -/
def OffInMem (prog : Prog) (s : State W) : Prop :=
  ∀ a x, ((s.proc.off a).orElse fun _ => prog.literals a) = some x →
    Memory.words s.m.mem a = some x

/-- **The heap outside the young generation is separated** from the young generation
`[youngLo, heap_limit)`, the process stack `[stackLo, stackTop)` and every `ctx` word, and does
not wrap: each word `[a, a + 8)` of `proc.off` (else the constant area). A word of `proc.off`
also lies apart from every word of the constant area (`prog.literals`): the loader's literal
areas and the runtime's heap blocks are different allocations, so a word the runtime moves or
grows `off` into never shadows a literal word (`OffSeparated.offLitsApart`; B3's
`LIT-AREA-VISIBLE` reads it). Taken at boot by `Init` and kept by every runtime row through
`RowSat` (README `R-RT-SEPARATED`): a collection moves and grows `off`, so only the runtime
contract gives it. -/
def OffSeparated (abi : Abi) (prog : Prog) (s : State W) : Prop :=
  ∀ a, ((s.proc.off a).orElse fun _ => prog.literals a).isSome →
    a + 8 ≤ 2 ^ 64 ∧
    (a + 8 ≤ s.proc.youngLo.toNat ∨ (ctxWord abi s .heapLimit).toNat ≤ a) ∧
    (a + 8 ≤ s.stackLo.toNat ∨ s.stackTop.toNat ≤ a) ∧
    (∀ f, CtxReal abi f →
      a + 8 ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat ∨
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ a) ∧
    ((s.proc.off a).isSome → ∀ b, (prog.literals b).isSome → a + 8 ≤ b ∨ b + 8 ≤ a) ∧
    (∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false)

/-- **`proc.off` lies apart from the constant area** (README `R-RT-SEPARATED`): every word of
`proc.off` and every word of `prog.literals` are disjoint. -/
theorem OffSeparated.offLitsApart {abi : Abi} {prog : Prog} {s : State W}
    (h : OffSeparated abi prog s) :
    ∀ a, (s.proc.off a).isSome → ∀ b, (prog.literals b).isSome → a + 8 ≤ b ∨ b + 8 ≤ a := by
  intro a ha
  have hs : ((s.proc.off a).orElse fun _ => prog.literals a).isSome := by
    cases e : s.proc.off a with
    | none => rw [e] at ha; exact absurd ha (by simp)
    | some x => simp
  exact (h a hs).2.2.2.2.1 ha

/-- A byte range `[a, a + len)` does not wrap and lies apart from the young generation
`[youngLo, heap_limit)`, the process stack `[stackLo, stackTop)` and every `ctx` word. -/
def RangeApart (abi : Abi) (s : State W) (a len : Nat) : Prop :=
  a + len ≤ 2 ^ 64 ∧
  (a + len ≤ s.proc.youngLo.toNat ∨ (ctxWord abi s .heapLimit).toNat ≤ a) ∧
  (a + len ≤ s.stackLo.toNat ∨ s.stackTop.toNat ≤ a) ∧
  ∀ f, CtxReal abi f →
    a + len ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat ∨
      (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ a

/-- **The off-heap binaries are in memory** (MACHEV-BINS-IN-MEM, README `R-RT-SEPARATED`): for
every binary of `proc.bins` (keyed by its `RcBinary` address `rc`), the `data` pointer word at
`rc + 32` (`RC_BINARY_DATA_OFFSET`) is in memory and the payload bytes it points to are the ghost
bytes, up to the published length. Taken at boot by `Init` and kept by every runtime row through
`RowSat`; compiled code never writes them (`BinsSeparated`). -/
def BinsInMem (s : State W) : Prop :=
  ∀ rc bs, s.proc.bins rc = some bs → ∃ d, Memory.words s.m.mem (rc + 32) = some d ∧
    ∀ i (h : i < bs.length), s.m.mem (BitVec.ofNat 64 (d.toNat + i)) = bs[i].toBitVec

/-- **The off-heap binaries are separated**: the 40-byte `RcBinary` header of each binary of
`proc.bins` and its payload `[data, data + len)` lie apart from the young generation, the process
stack and every `ctx` word, and do not wrap. Taken at boot by `Init` and kept by every runtime row
through `RowSat` (README `R-RT-SEPARATED`): the runtime allocates them (Rust heap). -/
def BinsSeparated (abi : Abi) (s : State W) : Prop :=
  ∀ rc bs, s.proc.bins rc = some bs → RangeApart abi s rc 40 ∧
    ∀ d, Memory.words s.m.mem (rc + 32) = some d → RangeApart abi s d.toNat bs.length

/-- The word `beamrt_bif_cmp` returns for an order (`cmp_impl`, `exports.rs:1181-1186`:
`Ordering as i64 as u64`): −1, 0 or 1. -/
def termCmpCanon : Ordering → BitVec 64
  | .lt => BitVec.allOnes 64
  | .eq => 0#64
  | .gt => 1#64

/-- What a term representation may read (design §1): the words of the young generation
`[youngLo, heap reg)` (each wholly below the heap top) from machine memory, otherwise `proc.off`, otherwise the constant area; the off-heap binaries
from `proc.bins`. The live stack is not in the view: frame-allocated tuples (`stack_alloc`) are
off in the certified build, and when they are enabled they come with their own `FullRepr`
constructor carrying their frame's lifetime, so that a representation survives `FrameExit`. -/
def heapView (arch : Arch) (prog : Prog) (s : State W) : HeapView where
  stable a :=
    if (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) then none
    else if s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs arch.heapReg).toNat then
      Memory.words s.m.mem a
    else (s.proc.off a).orElse fun _ => prog.literals a
  bins := s.proc.bins
  consts := prog.literals

/-- Option 3 orthogonal partition: a `MatchCtx` cursor word excluded by `proc.ctxAddrs` is never
visible through `heapView.stable`, so no `FullRepr` constructor can read it. -/
theorem heapView_stable_ctx_none {arch : Arch} {prog : Prog} {s : State W} {a : Nat}
    (hc : s.proc.ctxAddrs a = true) : (heapView arch prog s).stable a = none := by
  have hany : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = true := by
    rw [List.any_eq_true]
    exact ⟨0, by decide, by simpa using hc⟩
  simp only [heapView, hany, ↓reduceIte]

/-- Writing into `MatchCtx` cursor words excluded by `proc.ctxAddrs` (so every word outside
`ctxAddrs` in the young heap keeps its value) leaves `heapView` strictly unchanged (Option 3
`RG_CURSOR` in-place cursor update). -/
theorem heapView_write_ctx_eq {arch : Arch} {prog : Prog} {s : State W} {m' : Memory}
    (hmem : ∀ a, (∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false) →
      s.proc.youngLo.toNat ≤ a → a + 8 ≤ (s.m.regs arch.heapReg).toNat →
      Memory.words m' a = Memory.words s.m.mem a) :
    heapView arch prog { s with m := { s.m with mem := m' } } =
      heapView arch prog s := by
  simp only [heapView]
  congr 1
  funext a
  by_cases hc : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = true
  · simp [hc]
  · have hf : (List.range 8).any (fun i => s.proc.ctxAddrs (a + i)) = false :=
      Bool.eq_false_iff.mpr hc
    have hnone : ∀ y, a ≤ y → y < a + 8 → s.proc.ctxAddrs y = false := by
      intro y h1 h2
      have := List.any_eq_false.mp hf (y - a) (by rw [List.mem_range]; omega)
      simpa [show a + (y - a) = y by omega] using this
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hy
      exact hmem a hnone hy.1 hy.2
    · rfl

/-- The pending exception recorded in `ctx`: its class code, its reason word and its trace. -/
def ExcOf (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (e : Exception) : Prop :=
  abi.excClassOf (ctxWord abi s .excClass) = some e.cls ∧
  FullRepr (heapView arch prog s) (ctxWord abi s .excReason) e.reason ∧
  abi.traceRepr (heapView arch prog s) (ctxWord abi s .excTrace) s.proc.excTrace e.stacktrace

/-- **beamrt's raw stack trace** of an exception of class `cls` in a register: the tuple
`{$beamrt_raw_stacktrace, Class, Addresses}` or, with a failing BIF's frame on top, a fourth element
(`prim.rs` `raw_stacktrace`; a trace given to `raise/3` takes the place of the addresses). The source's value
is `.rawStacktrace cls .nil` (STACKTRACE-NIL); compiled code only hands it to `ReRaise` (EXC-RAW), so no
`FullRepr` names it. -/
def RawTrace (h : HeapView) (w : BitVec 64) (cls : ExcClass) : Prop :=
  ∃ rest : List FullVal, (rest.length = 1 ∨ rest.length = 2) ∧
    FullRepr h w (.tuple (.atom h.consts.rawMark :: .atom (Beam.classAtom cls) :: rest))

/-- `beamc_core::encode::PRIM_*` values: the primitive codes `RowSem.prim` knows
(`prim_codes_match_the_lean_row` compares them with the Rust encoder's). -/
def primIsFunctionArity : Nat := 2
def primHasMapFields : Nat := 8
def primUpdateRecord : Nat := 10
def primMapGetElements : Nat := 11
def primMapPutAssoc : Nat := 12
def primMapPutExact : Nat := 13
def primGetException : Nat := 18
def primReRaise : Nat := 22
def primNifStart : Nat := 49

def primBsCreateBin : Nat := 48

/-- Operand count a `BsCreateBin` segment list consumes from `x_regs` (`0` for `.string`, `2` otherwise). -/
def bsCreateBinArity : List Spec.BinSegment → Nat
  | [] => 0
  | .string _ :: segs => bsCreateBinArity segs
  | _ :: segs => 2 + bsCreateBinArity segs

/-- `x_regs[off..]` represent the `args` passed to `BinSegment.build`: string segments consume
0 slots, UTF-8/16/32 segments consume 2 slots and ignore the trailing dummy size slot, and
integer/bits/float segments consume 2 represented slots. -/
def bsCreateBinXArgs (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) :
    List Spec.BinSegment → Nat → List FullVal → Prop
  | [], _, [] => True
  | .string _ :: segs, off, args => bsCreateBinXArgs arch abi prog s segs off args
  | .utf8 :: segs, off, v :: args
  | .utf16 _ :: segs, off, v :: args
  | .utf32 _ :: segs, off, v :: args =>
    FullRepr (heapView arch prog s) (ctxWord abi s (.xReg off)) v ∧
    bsCreateBinXArgs arch abi prog s segs (off + 2) args
  | .integer _ _ :: segs, off, v :: sz :: args
  | .bits _ :: segs, off, v :: sz :: args
  | .float _ _ :: segs, off, v :: sz :: args =>
    FullRepr (heapView arch prog s) (ctxWord abi s (.xReg off)) v ∧
    FullRepr (heapView arch prog s) (ctxWord abi s (.xReg (off + 1))) sz ∧
    bsCreateBinXArgs arch abi prog s segs (off + 2) args
  | _, _, _ => False

theorem bsCreateBinXArgs_eq {arch : Arch} {abi : Abi} {prog : Prog} {s : State W}
    (functional : ∀ {w v1 v2}, FullRepr (heapView arch prog s) w v1 →
      FullRepr (heapView arch prog s) w v2 → v1 = v2) :
    ∀ {segs : List Spec.BinSegment} {off : Nat} {a1 a2 : List FullVal},
      bsCreateBinXArgs arch abi prog s segs off a1 →
      bsCreateBinXArgs arch abi prog s segs off a2 → a1 = a2 := by
  intro segs
  induction segs with
  | nil =>
    intro off a1 a2 h1 h2
    cases a1 <;> cases a2 <;> simp [bsCreateBinXArgs] at h1 h2 ⊢
  | cons seg tl ih =>
    intro off a1 a2 h1 h2
    cases seg with
    | string _ => exact ih h1 h2
    | utf8 | utf16 _ | utf32 _ =>
      cases a1 with
      | nil => simp [bsCreateBinXArgs] at h1
      | cons v1 t1 =>
        cases a2 with
        | nil => simp [bsCreateBinXArgs] at h2
        | cons v2 t2 =>
          simp only [bsCreateBinXArgs] at h1 h2
          rw [functional h1.1 h2.1, ih h1.2 h2.2]
    | integer _ _ | bits _ | float _ _ =>
      cases a1 with
      | nil => simp [bsCreateBinXArgs] at h1
      | cons v1 r1 =>
        cases r1 with
        | nil => simp [bsCreateBinXArgs] at h1
        | cons s1 t1 =>
          cases a2 with
          | nil => simp [bsCreateBinXArgs] at h2
          | cons v2 r2 =>
            cases r2 with
            | nil => simp [bsCreateBinXArgs] at h2
            | cons s2 t2 =>
              simp only [bsCreateBinXArgs] at h1 h2
              rw [functional h1.1 h2.1, functional h1.2.1 h2.2.1, ih h1.2.2 h2.2.2]

theorem bsCreateBinXArgs_setPc {arch : Arch} {abi : Abi} {prog : Prog} {s : State W} {pc : Nat} :
    ∀ {segs : List Spec.BinSegment} {off : Nat} {args : List FullVal},
      bsCreateBinXArgs arch abi prog { s with m := { s.m with pc := pc } } segs off args ↔
      bsCreateBinXArgs arch abi prog s segs off args := by
  intro segs
  induction segs with
  | nil => intro off args; cases args <;> exact Iff.rfl
  | cons seg tl ih =>
    intro off args
    cases seg with
    | string _ => exact ih
    | utf8 | utf16 _ | utf32 _ =>
      cases args with
      | nil => exact Iff.rfl
      | cons _ rest => exact and_congr Iff.rfl ih
    | integer _ _ | bits _ | float _ _ =>
      cases args with
      | nil => exact Iff.rfl
      | cons _ r =>
        cases r with
        | nil => exact Iff.rfl
        | cons _ rest => exact and_congr Iff.rfl (and_congr Iff.rfl ih)

theorem bsCreateBinXArgs_adv {arch : Arch} {abi : Abi} {prog : Prog} {s : State W}
    {segs : List Spec.BinSegment} {off : Nat} {args : List FullVal} :
    bsCreateBinXArgs arch abi prog { s with m := s.m.adv } segs off args ↔
    bsCreateBinXArgs arch abi prog s segs off args :=
  bsCreateBinXArgs_setPc
def primRaise : Nat := 23

/-- `beamc_core::abi_names::PRIM_BRANCH_ONLY`: bit 32 of `CallRt Prim`'s count argument marks a
branch-only `MapGetElements` (returns 0 without raising on a missing map or key). -/
def primBranchOnlyFlag : Nat := 2 ^ 32

/-- `erlang:is_function/2` (`beamrt::bif::has_arity`): `true` iff `f` is a local or export fun
whose arity matches the small integer `n` (`0 ≤ n < 2^32`). -/
def isFunArityBool : FullVal → FullVal → Bool
  | .fn (.local _ _ a) _, .int n => decide (0 ≤ n ∧ n < 2 ^ 32 ∧ n.toNat = a)
  | .fn (.exported _ _ a) _, .int n => decide (0 ≤ n ∧ n < 2 ^ 32 ∧ n.toNat = a)
  | _, _ => false

/-- The exit a pending exit signal causes. -/
def exitOf (reason : FullVal) : Exception := ⟨.exit, reason, .nil⟩

/-! ## Roots and collections -/

/-- A frame location of the activation whose body SP is `sp`. -/
def FLoc.at (sp : BitVec 64) : FLoc → Loc
  | .reg r => .reg r
  | .slot off => .slot (sp + BitVec.ofNat 64 off)

/-- The save slot of CSR `r` in the frame of function `g` whose body SP (after `FrameEnter`) is
`bodySp`: where `FrameEnterPost` stores it (`csrSaveSlotOffset` over `Prog.saved`); none when `g`
does not save `r`. -/
def saveSlot (arch : Arch) (prog : Prog) (g : Nat) (bodySp : BitVec 64) (r : Nat) :
    Option (BitVec 64) :=
  ((prog.saved arch g).idxOf? r).map fun k =>
    bodySp + BitVec.ofNat 64 (arch.csrSaveSlotOffset (prog.frameSize g) (prog.saved arch g).length k)

/-- The frames younger than caller frame `j` (`s.frames` is innermost first), from the one just
inside it to the current activation: each function with its body SP (a suspended frame's body SP
is its recorded SP plus the pushed return address; the current one's is the SP register). The
current activation counts only once its frame is up (`entered`: its save area exists; the
certificate keeps every safepoint of a function that saves CSRs inside its frame, D's P1 on
#1560); every suspended frame called out from inside its frame. -/
def youngerFrames (arch : Arch) (s : State W) (j : Nat) : List (Nat × BitVec 64) :=
  ((s.frames.take j).reverse.map fun fr => (fr.func, fr.sp + BitVec.ofNat 64 arch.raPush)) ++
    (if s.entered then [(s.func, s.m.regs arch.spReg)] else [])

/-- **Where a root of caller frame `j` lives** (body SP `base`): a slot at `base` plus its offset;
a CSR `r` in the save slot of the first younger frame, from the one just inside `j` inward to the
current activation, that saved `r` (that frame's `FrameEnter` stored the caller's value there and
its `FrameExit` restores it), else in the register (no younger frame saved it). -/
def frameLoc (arch : Arch) (prog : Prog) (s : State W) (j : Nat) (base : BitVec 64) : FLoc → Loc
  | .slot off => .slot (base + BitVec.ofNat 64 off)
  | .reg r =>
    match (youngerFrames arch s j).findSome? (fun gb => saveSlot arch prog gb.1 gb.2 r) with
    | some a => .slot a
    | none => .reg r

/-- The machine-located roots at a call returning to op `k` of the current function: its StackMap
row (on the current SP; its `PhysReg` entries are the CSR roots, in the registers), each caller's
row (on the caller's body SP, the frame's SP plus the pushed return address; a caller's `PhysReg`
CSR root in the save slot of the first younger frame that saved it, `frameLoc`), the root `ctx`
fields and the live x registers. -/
def machRoots (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (k liveX : Nat)
    (written : CtxField → Bool := fun _ => false) : List Loc :=
  ((prog.stackRoots s.func k).getD []).map (FLoc.at (s.m.regs arch.spReg)) ++
  s.frames.zipIdx.flatMap (fun ⟨fr, j⟩ =>
    ((prog.stackRoots fr.func fr.retOp).getD []).map
      (frameLoc arch prog s j (fr.sp + BitVec.ofNat 64 arch.raPush))) ++
  ([CtxField.excReason, CtxField.excTrace].filter (fun f => !written f)).map
    (fun f => Loc.slot (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f))) ++
  ((List.range (min liveX abi.xRegs)).filter (fun i => !written (.xReg i))).map
    (fun i => Loc.slot (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff (.xReg i))))

/-- With no caller frames (the narrow build, F0), the roots are the current row's, the root `ctx`
fields and the live x registers: `frameLoc` plays no part. -/
theorem machRoots_frames_nil {arch : Arch} {abi : Abi} {prog : Prog} {s : State W} {k liveX : Nat}
    {written : CtxField → Bool} (h : s.frames = []) :
    machRoots arch abi prog s k liveX written =
      ((prog.stackRoots s.func k).getD []).map (FLoc.at (s.m.regs arch.spReg)) ++
      ([CtxField.excReason, CtxField.excTrace].filter (fun f => !written f)).map
        (fun f => Loc.slot (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f))) ++
      ((List.range (min liveX abi.xRegs)).filter (fun i => !written (.xReg i))).map
        (fun i => Loc.slot (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff (.xReg i)))) := by
  simp [machRoots, h]

/-- The roots of a row that writes some `ctx` fields are among the roots of one that writes none. -/
theorem machRoots_sub {arch : Arch} {abi : Abi} {prog : Prog} {s : State W} {k liveX : Nat}
    {written : CtxField → Bool} {l : Loc} (h : l ∈ machRoots arch abi prog s k liveX written) :
    l ∈ machRoots arch abi prog s k liveX := by
  simp only [machRoots, List.mem_append, List.mem_map, List.mem_filter] at h ⊢
  rcases h with ((h | h) | ⟨f, ⟨hf, -⟩, e⟩) | ⟨i, ⟨hi, -⟩, e⟩
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr ⟨f, by simpa using hf, e⟩)
  · exact .inr ⟨i, by simpa using hi, e⟩

/-- Every word of `ws` that represented a value represents the same value in `ws'`. -/
def WordsKeep (h h' : HeapView) (ws ws' : List (BitVec 64)) : Prop :=
  ws.length ≤ ws'.length ∧ ∀ (i : Nat) w v, ws[i]? = some w → FullRepr h w v →
    ∃ w', ws'[i]? = some w' ∧ FullRepr h' w' v

/-- **The collection moves words by one function** (META-RT, P3 12-15, `RELOC-FN`): a word-level
relocation `g` gives every machine root's new word from its old one, and fixes every word with an
immediate primary tag (`w &&& 3 = 3`). beamrt's copying collector evacuates a root slot by the
object its word points to (`gc.rs:1104-1165` `evacuate` / `evacuate_non_immed_impl`): an
immediate is left as it is (`:1105`, `:1127`), an object is copied once and its old header
replaced by the forwarding word (`:1145-1148` cons, `:1160-1163` boxed), which every later root
pointing at it reads (`:1139-1141`, `:1155-1158`); every root kind (registers,
`ctx` x registers, tagged StackMap slots, saved CSR slots) goes through the same `evacuate`. So two
such roots holding the same word hold the same word after.
The claim is made only for a root whose word is an immediate or represents a value in the old
view. A `RawHeapPtr` StackMap root holds an untagged pointer (primary tag `00`, which no `FullRepr`
word has), re-tagged, evacuated and untagged (`gc.rs:2203-2210`); `evacuate` would leave the same
bits alone (`:1127-1129`), and `machRoots` does not carry the root kind (`G-GC-ROOTKIND`). -/
def RelocFn (arch : Arch) (abi : Abi) (prog : Prog) (k liveX : Nat) (s s' : State W)
    (written : CtxField → Bool := fun _ => false) : Prop :=
  ∃ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) ∧
    ∀ l ∈ machRoots arch abi prog s k liveX written,
      (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView arch prog s) (s.read l) v) →
        s'.read l = g (s.read l)

/-- **The one notion of a collection** (`Relocated`): every root that represented a value before
represents the same value after, at the same machine location or the same process-part position.
Immediates represent the same value in every view, so an unchanged word is a special case. -/
def Relocated (arch : Arch) (abi : Abi) (prog : Prog) (k liveX : Nat) (s s' : State W)
    (written : CtxField → Bool := fun _ => false) : Prop :=
  let h := heapView arch prog s
  let h' := heapView arch prog s'
  (∀ l ∈ machRoots arch abi prog s k liveX written, ∀ v,
    FullRepr h (s.read l) v → FullRepr h' (s'.read l) v) ∧
  WordsKeep h h' s.proc.mailbox s'.proc.mailbox ∧
  WordsKeep h h' (s.proc.dict.map Prod.fst) (s'.proc.dict.map Prod.fst) ∧
  WordsKeep h h' (s.proc.dict.map Prod.snd) (s'.proc.dict.map Prod.snd) ∧
  WordsKeep h h' s.proc.peers s'.proc.peers ∧
  (∀ k, k < liveX - abi.xRegs → ∀ v,
    FullRepr h (xExtraWord abi s k) v → FullRepr h' (xExtraWord abi s' k) v)

/-- A non-collecting runtime step keeps every representation (design §1 monotonicity, stated on
the representations themselves; `FullRepr.mono` proves it from view growth) and only adds binaries. -/
def ReprKept (arch : Arch) (prog : Prog) (s s' : State W) : Prop :=
  (∀ w v, FullRepr (heapView arch prog s) w v → FullRepr (heapView arch prog s') w v) ∧
  (∀ a bs, s.proc.bins a = some bs → s'.proc.bins a = some bs)

/-! ## The ABI table -/

/-- Where a row resumes: at the next op, (hibernate) from a fresh stack at a function entry, or
(a blocking receive) either at the next op or, while the process stays blocked, back at its own
call site to poll again (`poll`): the row's `holds` says which. A native process waiting for a
message is a sequence of such edges, each matched by one re-poll of the resumed source
(`Top/Resumable.lean`, the native hop). -/
inductive Resume where
  | next
  | restart
  | poll

/-- **Where `ApplyMfa`'s `M:F/Arity` comes from**: the packed word in argument 1
(`CallFunc ApplyMfaPacked`, a static `M:F/A` whose thunk unpacks it into atom terms and tail-jumps
into `beamrt_apply_mfa_thunk`, `asm_ctx.rs:3462-3498`), or the three C arguments of
`beamrt_apply_mfa_thunk(ctx, M, F, Arity)` itself (`CallRt ApplyMfa`, the dynamic `M:F(Args)` of
`CallApply` / `TailCallApply`, `mach.rs` `apply_args`, `sel_dyn_call` / `sel_dyn_tail`). One
resolver behind both (`resolve_mfa_impl` / `resolve_call`, `exports.rs:1558-1584`). -/
inductive MfaSrc where
  | packed (unpack : BitVec 64 → Option (Nat × Nat × Nat))
  | terms

/-- The semantic effect of a row, interpreted once by `RowSem.holds`. Rows not written yet are
`unmodeled`: they have no behaviour. -/
inductive RowSem where
  /-- `CallRt Yield`: the scheduler event. -/
  | yield
  /-- `CallRt Raise`: records `(class, reason)` from arguments 1 and 2 as the pending exception,
  `exc_trace = NIL` and a fresh raw trace (`exports.rs:923-927`), and returns `THE_NON_VALUE`;
  class `0` keeps the pending exception. -/
  | raise
  /-- `CallFunc CallBifDirect`: the BIF of the key in argument 1, on arguments 2.. (R-RT-CallBifDirect). -/
  | bifDirect
  /-- `CallFunc ApplyMfaPacked` / `CallRt ApplyMfa` (R-RT-XENTRY, R-RT-ApplyMfa): resolve
  `M:F/Arity` (`MfaSrc`) with the arguments in the x registers (`resolveMfa`; no NIF installed for
  it, ROW-APPLY-NIF): run a builtin and return `beamc_xret` with the result in `x_regs[0]`, or an
  x-entry, or raise `undef`; from terms, a non-atom `M` or `F` raises `badarg` and an arity past
  the argument bank `undef`; `0` with a pending exception on a raise. -/
  | applyMfa (src : MfaSrc) (exportOf : Nat → Nat → Nat → Option (BitVec 64))
  /-- `GrowStack frame` (R-GROW): lower `stack_limit` by at least `frame` rounded up to 16
  (`exports.rs:889-913`), never below the guard above `stackLo`. -/
  | grow
  /-- `CallRt MakeFun` (R-RT-MakeFun, `beamrt_make_fun(ctx, xentry, user_arity, nfree)`,
  `exports.rs` `make_fun_impl`): a fresh closure over `x_regs[0..nfree)` of the lambda whose
  x-entry is argument 1, returned in the return register. It never raises (`mach.rs`
  `sel_make_fun`); its identity is the FunT index (`Prog.funIndexAt`), as `fun_entry` interns it
  from `program::local_fun`. No event. -/
  | makeFun
  /-- `CallRt ApplyFun` (R-RT-ApplyFun, `beamrt_apply_fun(ctx, Fun, Arity)`, `exports.rs`
  `resolve_fun_impl` / `resolve_local_fun`): a local closure of that arity returns its x-entry
  with its captures loaded into `x_regs[Arity..]` and the arguments kept; a wrong arity is
  `badarity`, a non-closure `badfun` (return `0`, exception pending). An export fun
  (`HDR_EXPORT`, `FullRepr.exportFun`) of another arity is `badarity`; of that arity it is its
  `M:F/A` resolved as `ApplyMfa` resolves it (`resolveMfa`). On x86-64 and AArch64 the thunk itself
  reads the cell's three words and tail-jumps to `beamrt_apply_mfa_thunk` (`asm_ctx.rs:3516-3576`,
  `:3635-3651`): the fast MFA cache (an x-entry, or `bif_fast::apply_cached_bif`), else
  `resolve_mfa_impl` (`collect_at_call`, `exports.rs:1558-1584`) and `resolve_call`'s MFA loop;
  `resolve_call`'s own `CallTarget::Fun` export branch (`:1607-1619`) is reached only by a cell of
  another arity or a malformed one. `exportOf` is `applyMfa`'s. No event (`evFunCall` erased). -/
  | applyFun (exportOf : Nat → Nat → Nat → Option (BitVec 64))
  /-- `CallRt GcAlloc` (R-RT-GcAlloc, `beamrt_gc_alloc(ctx, words)`): returns with room for `words`
  (argument 1) words above the heap top, `heap_top + 8 · words ≤ heap_limit`; the heap top is the
  pinned register (OSBODY writes `heap_top` back and reloads it). No event: the source side's
  `evGcSafepoint` is erased (`eraseRuntimeEvents`). Its fail-stop ends have no edge. -/
  | gcAlloc
  /-- `CallRt BifCmp` (R-RT-BifCmp, `beamrt_bif_cmp(ctx, a, b, exact)`, the `SpecSign` kind):
  arguments 1 and 2 represent two terms in the current heap; with `exact = 0` (argument 3) the
  returned word's sign is their term order (`FullVal.compareTerm` over the linked atom names, when
  that order is defined), with `exact ≠ 0` it is zero iff the terms are `=:=`. No source event, the
  world unchanged; the row neither collects nor raises nor suspends (its `RtEntry`). -/
  | termCmp
  /-- `CallRt BifAdd` / `CallRt BifSub` (R-RT-BifAdd/Sub, `beamrt_bif_add(ctx, a, b)`, the `SpecValue`
  kind): arguments 1 and 2 represent two terms in the current heap; the return register holds the
  specification's result of `op` on them (`mixedArithmetic`, `arithClass`: OTP mixed arithmetic, an
  integer past the bignum limit is `system_limit`), or `THE_NON_VALUE` with that exception pending.
  No source event, the world unchanged. A bignum or float result is built on free words (the young
  heap's top or an overflow fragment, `process.rs` `alloc_words`: no collection). -/
  | arith (op : I64Op)
  /-- `CallRt RecvPeek` (`recv_peek_impl`, `exports.rs`): fetch the signal queue (arrivals, the
  row's `signals`), then peek: the scan's next message is remembered (`loop_rec`) and returned,
  or `THE_NON_VALUE` with the peeked message forgotten. A pending exit goes to `exit_helper`
  (the `Killed` end, `mayExit`). -/
  | recvPeek
  /-- `CallFunc RecvNext` (`recv_next_impl`): advance past the peeked message; returns `0`. -/
  | recvNext
  /-- `CallRt RecvRemove` (`scheduler::recv_remove`): remove the peeked message and return its
  word; the event `evRecv pid msg`. -/
  | recvRemove
  /-- `CallRt RecvWait` (`scheduler::recv_wait_body`), as `Spec.waitTimeout`: timeout
  `0` resets the scan and returns `1`. A wait that follows no scan (`MailboxW.since = none`) begins:
  its first poll suspends, whatever is there. Else a timeout that has run out resets and returns `1`,
  whatever came; then a message that came since the scan's end or the wait's start
  (`MsgQueue::wait_is_over`) returns `0` (scan again), and with neither the poll suspends. Blocking
  (`BLOCK`, a suspended process) returns to the call site (`Resume.poll`) with the scheduler event:
  the process polls again when the scheduler resumes it, as the resumed source re-steps its
  suspended state. -/
  | recvWait
  /-- `CallRt Send` (`send_impl`, `exports.rs:1916`): `scheduler::send` of argument 2 to argument
  1 through the runtime's `send` (the source's door, `FullPrim` `.send`); returns the message word,
  or `THE_NON_VALUE` with `badarg` pending. A message to the process itself arrives later, by a
  fetch (`deliver_to_pid` pushes it on the inbound queue). -/
  | send
  /-- `CallRt Prim` (`beamrt_prim(ctx, desc, nargs)`, `prim.rs` `prim_impl`), for the two primitives of a handler,
  told apart by the descriptor (`Prog.primOf` of argument 1); any other one has no behaviour.
  * `GetException` (R-RT-GetException, `nargs = 0`): the pending exception as terms, its class atom, its
    reason and its raw trace (`RawTrace`) in `x_regs[0..3)`; returns `1`. It collects first
    (`may_create_offheap_binary`: the addresses may be an off-heap binary) and a pending exit leaves
    there (`mayExit`).
  * `ReRaise` (R-RT-ReRaise, `nargs = 2`): the raw trace in `x_regs[0]` and a reason in `x_regs[1]` become the
    pending exception again, of the class the trace carries; returns `0`. It neither collects nor reads a pending
    exit; the row allows both. -/
  | prim
  /-- `CallRt BsStartMatch` (`beamrt_bs_start_match_thunk`, `exports.rs:2267`): initializes the
  32-byte `BsMatchState` stack slot at `arg 1` from the bitstring in `arg 2` (unwrapping any
  `HDR_SUB_BIN` to its root binary, so `offset` and `end` are absolute bit offsets into `base`).
  Returns `true` on success or `false` on a non-bitstring; never collects, exits, or allocates. -/
  | bsStartMatch
  /-- `CallRt BsMatch` (`beamrt_bs_match_thunk`, `exports.rs:2281`): runs a `BSM_*` step on the
  32-byte `BsMatchState` stack slot at `arg 1`; may collect and allocate on the heap. After a
  collection, `ms.base` is re-derived from the relocated root binary `ms.bin`. -/
  | bsMatch
  | unmodeled

/-- The rows that move the mailbox themselves (`RowSem.holds` states their whole mailbox
effect); `RowSat`'s mailbox clauses are for the others. -/
def RowSem.ownsMailbox : RowSem → Bool
  | .recvPeek | .recvNext | .recvRemove | .recvWait => true
  | _ => false

/-- One row of the table: one `R-RT-*` row of `proofs/README.md`. -/
structure AbiRow where
  /-- Registers the call preserves (besides SP, `ctx` and the CSRs, which `RowSat` treats
  itself); every other register is clobbered. -/
  regsKept : List Nat
  /-- Whether the call may collect (then roots are only `Relocated`). -/
  collects : Bool
  /-- The `ctx` fields the call may change; the other `ctx` words are unchanged. -/
  ctxWrites : CtxField → Bool
  /-- The stack bytes of the caller's frame the call may write (address, length). -/
  writtenSlots : MState → List (BitVec 64 × Nat)
  /-- The x registers that are roots at a collection. -/
  liveX : MState → Nat
  /-- The overflow x registers `x[xRegs + k]` (`xExtraWord k`) the call may write besides the
  roots a collection relocates; every other word of the buffer is unchanged (Fable P2-1 on the
  nparams item 3 statement: a per-row set, as `ctxWrites` is for `ctx`). None but for `ApplyFun`
  (captures) and `CallRt ApplyMfa` (the argument list of an `erlang:apply/2,3` it unwraps), every word
  (`Process::set_x`): `gc_alloc_impl` clears only the 16 in-`ctx` registers, Yield / Raise / the BIF
  dispatch do not touch the buffer. Unlike the in-`ctx` x registers (which OSBODY counts as all written,
  `osBodyWrites`), the buffer follows this per-row set. -/
  bufWrites : Nat → Bool := fun _ => false
  mayExit : Bool
  mayExhaust : Bool
  resumes : Resume
  sem : RowSem

/-- **A row that writes or roots the overflow buffer** (`XEXTRA-GUARD-SCOPE`): it may write a buffer
word (`bufWrites`), or its collection relocates buffer words as roots (`liveX` past `xRegs`). For
such a row `RowSat`'s heap clauses hold under `XExtraSep` (the buffer apart from the heap and the
binaries); for every other row they hold outright (the guard is discharged by `bufWrites = false`
and `liveX ≤ xRegs`). Today `ApplyFun`, `ApplyMfaPacked` and `CallRt ApplyMfa` (`abiTable_noBuffer_except`; the latter two root at most
`xMax` arguments, the part past `xRegs` in the buffer, APPLY-ARITY-XREGS). The guard is discharged by `XExtraSep`, a general invariant: taken
at boot (`Init`) and kept by every edge (`machEvStep_xsep`). -/
def AbiRow.TouchesBuf (row : AbiRow) (abi : Abi) (m : MState) : Prop :=
  (∃ j, j < xExtraCap abi ∧ row.bufWrites j = true) ∨ abi.xRegs < row.liveX m

theorem AbiRow.not_touchesBuf {row : AbiRow} {abi : Abi} {m : MState}
    (hb : ∀ j, row.bufWrites j = false) (hl : row.liveX m ≤ abi.xRegs) : ¬ row.TouchesBuf abi m := by
  rintro (⟨j, -, hj⟩ | h)
  · rw [hb j] at hj; exact Bool.false_ne_true hj
  · omega

/-- The table, the native-thunk ids, and signal arrival: `signals runtime w pid msgs exit w'` says that,
during a row that runs Rust, the messages `msgs` (decoded terms, each with its lane: `true` for an
EEP-76 priority message, beamrt `MsgQueue`, `mailbox.rs:7-13`, `:126`) arrive at process `pid` and
the exit `exit` may be set while the world moves from `w` to `w'`. The concrete table's arrivals
are the runtime's fetches (`Runtime.Fetches`, R-RT-FETCH): every arrival is a `Runtime.fetch`
request on the world. -/
structure AbiTable (W : Type) where
  row : Callee → AbiRow
  thunkOf : Nat → Option ThunkKind
  signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop

/-- What op `pc` of `f` calls, if it is a runtime call. -/
def AbiTable.calleeAt (tbl : AbiTable W) (prog : Prog) (f pc : Nat) : Option Callee :=
  match prog.opAt f pc with
  | some (.CallRt sym _) => some (.rt sym)
  | some (.GrowStack _) => some .grow
  | some (.CallFunc g _) => (tbl.thunkOf g.val).map .thunk
  | _ => none

/-- The arguments of a BIF call decoded from words. -/
def ArgsRepr (h : HeapView) (ws : List (BitVec 64)) (vs : List FullVal) : Prop :=
  List.Forall₂ (FullRepr h) ws vs

/-- `x_regs[0..n]` in `s` represent `args`. -/
def xArgsRepr (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (n : Nat) (args : List FullVal) : Prop :=
  ArgsRepr (heapView arch prog s) ((List.range n).map (fun i => ctxWord abi s (.xReg i))) args

/-- Evaluate a map primitive (`hasMapFields`, `getMapElements`, `putMapAssoc`, `putMapExact`) with
the process identity and world; map primitives never read or change `reds`, `heap`, or `mailbox`. -/
def evalMapPrim (runtime : Runtime W) (s : State W) (op : Prim) (args : List FullVal) : PrimOutcome W :=
  Prim.eval runtime 0 ⟨s.proc.pid, 0, #[], {}, s.proc.world⟩ op args

/-- **A builtin call the certified runtime runs** (R-RT-BIF-GATE): the builtin is admitted by name
(`F0Builtin`, `certified.rs` `ADMITTED`), or an argument row of `ARG_ADMITTED` admits these
arguments for this caller (`F0ArgCall`, #1772 / #1790). beamrt's `admitted_call` (`certified.rs`)
decides exactly this at both of its BIF exits, the direct slot (`bif_fast.rs` `gate_direct`) and
the index entry (`bif.rs` `gated_call`), and ends the instance on any other call (exit 78, META-RT
`failStopAt`). Compiled code's dynamic `M:F(Args)` runs fewer: `argRowsByName`.
The rows reached through either exit (`RowSem.bifDirect`, the MFA loop
`resolveMfa`) read this one predicate (ARG-ROW-NOT-IN-ROWSEM).

Not for a call site of the CUT route: a BIF call that is no tail call needs `fetch_commutes` there
(CUT-WORLD-AHEAD, `Runtime.F0FetchApart`, stated of `F0Builtin` only), which
`process_flag(trap_exit, true)`, an argument row, breaks. The checkers accept `F0Builtin` names only
at a call site (CUT: `segprod.rs` `admitted_builtin`, at a direct call and at the packed resolver);
admitting an argument row at one has to settle this first. -/
def F0BifCall (prog : Prog) (self : EntityId) (modAtom funAtom : Nat) (vals : List FullVal) :
    Prop :=
  F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) vals.length ∨
    F0ArgCall prog.atomName self (prog.atomName modAtom) (prog.atomName funAtom) vals

/-- **What compiled code's dynamic `M:F(Args)` asks of its target besides `resolveMfa`** (`.applyMfa .terms`): a
builtin with argument rows runs there only if it is admitted by its name too. `beamrt_apply_mfa_thunk` does not read
the argument rows: at any other such builtin it ends the instance whatever the arguments (`exports.rs`
`resolve_mfa_by_name`, `bif.rs` `gate_by_name`, exit 78; `RowSem.gate`). The packed MFA and an export fun do read them
(`resolveMfa`). So a dynamic tail call of the CUT route runs only builtins `Runtime.F0FetchApart` speaks of. -/
def argRowsByName (prog : Prog) (modAtom funAtom arity : Nat) : Prop :=
  F0ArgBuiltin (prog.atomName modAtom) (prog.atomName funAtom) arity →
    F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity

/-- **The resolution of `M:F/A`** with the `A` arguments in the `ctx` x registers, after the
resolver has its target (`exports.rs` `resolve_call`'s MFA loop, `:1622-1750`, reached from
`beamrt_apply_mfa_thunk` and its twin `apply_mfa_or_arg_row` through the fast MFA cache or
`resolve_mfa_impl`, `:1558-1584`, which may
collect first: `collects` / `mayExit`, so the arguments are kept as `FullRepr`, not as words): the
export arm of `RowSem.applyFun`. One definition for every row that reaches the loop (`applyMfa`
takes it over with R2c-a, #1773). Its clauses in the resolver's order:
* the arguments are x registers `0..arity`, read through `xWord` (`Process::x`); a collection
  inside the loop roots them, `x_extra[0 .. arity - xRegs)` included (`gc.rs:1896`; the row's
  `liveX` is the arity, `Relocated`), so the export arm keeps them as `FullRepr`;
* an installed NIF of the MFA first (`:1637`): no NIF row yet, so none is installed
  (`Runtime.nifLoaded`, R-RT-NIF; ROW-APPLY-NIF). `on_load::can_call_nif` is false only for a
  module behind an `-on_load` hook, and a certified image has none
  (`certified::gate_on_load_hooks`);
* then `erlang:apply/2,3`, which the resolver unwraps before any lookup (`is_apply`, `:1650`):
  no successor here. `RowSem.applyMfa .terms` unwraps it before it reads this (`resolveUnwrapped`),
  as `RowSem.applyFun` does for an export fun;
* the `on_load` control calls (`:1668-1723`) are not told apart: they fall into the arms below,
  which a certified image never returns through (`bif::gate_by_name` fail-stops first,
  `Halts`);
* then an admitted builtin before the exports: one admitted by name (`F0Builtin`) or one with
  argument rows (`F0ArgBuiltin`, `ARG_ADMITTED`, #1772), called with arguments the gate admits
  (`F0BifCall`; on other arguments of an `F0ArgBuiltin` the index-entry gate `gated_call` ends the
  instance, `RowSem.gate`). The resolver answers a builtin first
  only for `bif_first` names (`lookup_target_miss`, `:698-727`), and every F0 builtin is one (unit
  test `f0_builtins_are_bif_first`, `mach_verify/linear/tests.rs`, over `ADMITTED` and the
  argument-row names of `ARG_ADMITTED`); the
  OTP boot's export-first names (`BOOT_EXPORT_FIRST`, `:1718`, only `init` / `code`) are no F0
  builtin. Its result in `x_regs[0]` and `beamc_xret` returned, or `0` with the exception;
* else the export's x-entry, the arguments kept;
* else, for a name that is not BIF first (`prog.bifFirst`), `undef` (the `Missing` arm `:1748`,
  `undef` `:1429`): `error:undef`, `0` returned, no event, the world unchanged.
A BIF-first name that is neither admitted (by name or by an argument row) nor exported has no
successor: in a certified image the runtime gate fail-stops on it before returning (R-RT-BIF-GATE,
`certified.rs`, exit 78; `resolveMfaGate`), as for `bifDirect`'s keys. The export arm does not read
`bifFirst`: the lifter exports no name it shadows (`visible_exports`). It still answers an exported
name for which beamrt takes a builtin outside `ADMITTED` and `ARG_ADMITTED` (and an `on_load`
control call): the gate fail-stops there before returning, so the row is never violated in a
certified image; in an uncertified one the runtime runs the builtin and the arm is false for it.
Call tracing (`:1628-1634`) is not modelled: a certified image has no tracer, as for `applyMfa`.
`RowSem.applyMfa` (both `MfaSrc`s) and `RowSem.applyFun`'s export arm read this one text (#1773):
the arguments through `xWord`, past `xRegs` from the overflow buffer (#1949); the arity is at most
`xMax` at every caller (below it for `RowSem.applyMfa`: its `undef` arm; `RowSem.applyFun`'s
bound). -/
def resolveMfa (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (s : State W) (tr : Trace) (w₁ : W)
    (s' : State W) (modAtom funAtom arity : Nat) : Prop :=
  runtime.nifLoaded s.proc.world modAtom funAtom arity = false ∧
  ¬ (prog.atomName modAtom = "erlang" ∧ prog.atomName funAtom = "apply" ∧
    (arity = 2 ∨ arity = 3)) ∧
  if F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity ∨
      F0ArgBuiltin (prog.atomName modAtom) (prog.atomName funAtom) arity then
    ∃ vals outcome,
      ArgsRepr (heapView arch prog s)
        ((List.range arity).map (fun i => xWord abi s i)) vals ∧
      F0BifCall prog s.proc.pid modAtom funAtom vals ∧
      runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, tr) ∧
      match outcome with
      | .returned v => s'.m.regs arch.retReg = prog.xret ∧
          FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v
      | .raised e => s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e
  else
    match exportOf modAtom funAtom arity with
    | some entry =>
      tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = entry ∧
      (∀ i < arity, ∀ v, FullRepr (heapView arch prog s) (xWord abi s i) v →
        FullRepr (heapView arch prog s') (xWord abi s' i) v)
    | none =>
      tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
        ExcOf arch abi prog s' ⟨.error, .atom atomUndef, .nil⟩ ∧
        ¬ prog.bifFirst modAtom funAtom arity

/-- **The calling-state part of `resolveMfa`** (`THUNK-RETURN-ROWPRE`): what the MFA loop asks of
the state at the call, for the `pre` of every row that reaches it (`applyFun`'s export arm; K2's
`applyMfa` with #1773). The installed-NIF conjunct reads the runtime, not the state; the export arm
always has a successor, the `undef` arm wherever beamrt returns (`resolveMfaGate`). -/
def resolveMfaPre (arch : Arch) (abi : Abi) (prog : Prog) (s : State W)
    (modAtom funAtom arity : Nat) : Prop :=
  ¬ (prog.atomName modAtom = "erlang" ∧ prog.atomName funAtom = "apply" ∧
    (arity = 2 ∨ arity = 3)) ∧
  (F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity ∨
      F0ArgBuiltin (prog.atomName modAtom) (prog.atomName funAtom) arity →
    ∃ vals, ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => xWord abi s i)) vals)

/-- **The gate part of `resolveMfa`**, where the MFA loop returns. A builtin with argument rows only
(`F0ArgBuiltin`, not `F0Builtin`; ARG-ROW-NOT-IN-ROWSEM) runs when one row admits the arguments
(`F0ArgCall`), and a name that is neither admitted nor exported is not BIF first. On any other
arguments, and at a BIF-first name with no row, beamrt's gate (`gated_call`, `bif.rs`, R-RT-BIF-GATE)
ends the instance (exit 78, META-RT `failStopAt`), and the arm has no successor there. -/
def resolveMfaGate (arch : Arch) (abi : Abi) (prog : Prog)
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (s : State W)
    (modAtom funAtom arity : Nat) : Prop :=
  (F0ArgBuiltin (prog.atomName modAtom) (prog.atomName funAtom) arity →
    ∃ vals, ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => xWord abi s i)) vals ∧
      F0BifCall prog s.proc.pid modAtom funAtom vals) ∧
  (¬ (F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity ∨
      F0ArgBuiltin (prog.atomName modAtom) (prog.atomName funAtom) arity) →
    exportOf modAtom funAtom arity = none → ¬ prog.bifFirst modAtom funAtom arity)

theorem resolveMfaGate_of_resolveMfa {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s : State W} {tr : Trace} {w₁ : W}
    {s' : State W} {modAtom funAtom arity : Nat}
    (h : resolveMfa arch abi prog runtime exportOf s tr w₁ s' modAtom funAtom arity) :
    resolveMfaGate arch abi prog exportOf s modAtom funAtom arity := by
  obtain ⟨-, -, br⟩ := h
  refine ⟨fun hb => ?_, fun hb hx => ?_⟩
  · rw [if_pos (Or.inr hb)] at br
    obtain ⟨vals, -, hargs, hcall, -⟩ := br
    exact ⟨vals, hargs, hcall⟩
  · rw [if_neg hb, hx] at br
    exact br.2.2.2.2

theorem resolveMfaPre_of_resolveMfa {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s : State W} {tr : Trace} {w₁ : W}
    {s' : State W} {modAtom funAtom arity : Nat}
    (h : resolveMfa arch abi prog runtime exportOf s tr w₁ s' modAtom funAtom arity) :
    resolveMfaPre arch abi prog s modAtom funAtom arity := by
  obtain ⟨-, hap, br⟩ := h
  refine ⟨hap, fun hb => ?_⟩
  rw [if_pos hb] at br
  obtain ⟨vals, -, hargs, -⟩ := br
  exact ⟨vals, hargs⟩

/-- **ROW-APPLY-NIF, the statement** (K2 #1773; lead 12-17 22:31, direction only, the scope is
fixed with RC's facts on 12-18): what `resolveMfa` will say in place of its
`nifLoaded = false` conjunct. An installed NIF of the MFA is called first (`exports.rs:1635-1645`,
`lookup_export` then `can_call_nif`); a NIF function is admitted the way a builtin is, as a row of
the one builtin table `ADMITTED` keyed by MFA (`F0Builtin`, the mechanism of `erlang:display/1`'s
row; no second table and no second kind of row), and then its arm is the builtin arm: the
runtime's answer (`runtime.bifStep`, the same oracle and the same `FullRepr` reading), `beamc_xret`
returned with the result in `x_regs[0]`, or `0` with the exception. A NIF function with no row is
today's `gated_nif` stub (the certified image ends the instance on it, `certified.rs`), which this
statement gives no successor. Not wired in yet: `resolveMfa` keeps `nifLoaded = false` until the
Ready of #1773 proves the arm at its producers. -/
def ResolveMfaNif (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W) (s : State W)
    (tr : Trace) (w₁ : W) (s' : State W) (modAtom funAtom arity : Nat) : Prop :=
  runtime.nifLoaded s.proc.world modAtom funAtom arity = true ∧
  F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity ∧
  ∃ vals outcome,
    ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => xWord abi s i)) vals ∧
    runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, tr) ∧
    match outcome with
    | .returned v => s'.m.regs arch.retReg = prog.xret ∧
        FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v
    | .raised e => s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e

/-- **A local fun called on `vals`** (`resolve_local_fun`, `exports.rs`): the local arm of `RowSem.applyFun`, and
what `erlang:apply/2` of a local fun unwraps to (`resolveUnwrapped`). `fv` is the fun, `caps` its captures. -/
def resolveLocal (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (tr : Trace) (w₁ : W)
    (s' : State W) (fv : FullVal) (m index arity : Nat) (caps vals : List FullVal) : Prop :=
  if arity = vals.length then
    -- `resolve_local_fun` (`exports.rs:1804-1818`): more than `CTX_X_MAX_ARGS` arguments and
    -- captures raise `system_limit` (return `0`); else the captures go to
    -- `x_regs[Arity..]` through `Process::set_x` (`process.rs:1141-1149`), past `xRegs`
    -- into `x_extra`, and the x-entry is returned
    if abi.xMax < vals.length + caps.length then
      tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
      ExcOf arch abi prog s' ⟨.error, .atom atomSystemLimit, .nil⟩
    else
    -- captures past `xRegs` land in `x_extra` (the row's `bufWrites`; `RowSat`'s heap
    -- clauses are guarded by `XExtraSep` for it, `AbiRow.TouchesBuf`)
    tr = [] ∧ w₁ = s.proc.world ∧
    ∃ f, prog.modAtom f = m ∧ prog.funIndexAt f = some index ∧
      prog.funcAt (s'.m.regs arch.retReg) = some f ∧
      ArgsRepr (heapView arch prog s')
        ((List.range (vals.length + caps.length)).map (fun i => xWord abi s' i))
        (vals ++ caps)
  else
    tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
    ExcOf arch abi prog s' ⟨.error, .tuple [.atom atomBadarity,
      .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩

/-- **`erlang:apply/2,3` by the program's atom names**: beamrt's `is_apply` (`exports.rs`) at linked atoms. At an
atom outside the linked table, which has no name here, a certified image ends the instance
(`certified::gate_unlinked_apply`). -/
def Prog.isApply (prog : Prog) (modAtom funAtom arity : Nat) : Bool :=
  prog.atomName modAtom == "erlang" && prog.atomName funAtom == "apply" && (arity == 2 || arity == 3)

theorem Prog.isApply_iff {prog : Prog} {m f n : Nat} : prog.isApply m f n = true ↔
    prog.atomName m = "erlang" ∧ prog.atomName f = "apply" ∧ (n = 2 ∨ n = 3) := by
  simp only [Prog.isApply, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_assoc]

/-- A call with an argument count other than 2 and 3 is no `erlang:apply/2,3`. -/
theorem Prog.isApply_arity (prog : Prog) (m f : Nat) {n : Nat} (n2 : n ≠ 2) (n3 : n ≠ 3) :
    prog.isApply m f n = false := by
  simp [Prog.isApply, n2, n3]

/-- **`M:F` called on the values `xs`**: `resolveMfa` where the arguments are not the x registers of the call but the
elements of a list `erlang:apply/2,3` was given (`resolve_call` stores them with `Process::set_x` and takes its loop
again). The four answers are `resolveMfa`'s; an export's x-entry is returned with `xs` in the x registers. -/
def resolveVals (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (s : State W) (tr : Trace) (w₁ : W)
    (s' : State W) (modAtom funAtom : Nat) (xs : List FullVal) : Prop :=
  runtime.nifLoaded s.proc.world modAtom funAtom xs.length = false ∧
  if F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) xs.length ∨
      F0ArgBuiltin (prog.atomName modAtom) (prog.atomName funAtom) xs.length then
    ∃ outcome,
      F0BifCall prog s.proc.pid modAtom funAtom xs ∧
      runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom xs = (outcome, w₁, tr) ∧
      match outcome with
      | .returned v => s'.m.regs arch.retReg = prog.xret ∧
          FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v
      | .raised e => s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e
  else
    match exportOf modAtom funAtom xs.length with
    | some entry =>
      tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = entry ∧
      ArgsRepr (heapView arch prog s') ((List.range xs.length).map (fun i => xWord abi s' i)) xs
    | none =>
      tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
        ExcOf arch abi prog s' ⟨.error, .atom atomUndef, .nil⟩ ∧
        ¬ prog.bifFirst modAtom funAtom xs.length

/-- **What `erlang:apply/2,3` unwraps to, called** (APPLY-ERLANG-STUB): `resolve_call`'s loop after its `is_apply`
arm, which unwraps level by level what `FullMachine.unwrapApplyBy` unwraps at once. An `M:F(Args)` is looked up, by
name as the outer call (`argRowsByName`: `by_name` holds through the loop); a local fun is entered (`resolveLocal`);
an unwrapping that fails raises (`badarg`, `undef`, `badarity`, `badfun`, `system_limit`): `0`, no event, the world
unchanged. The levels' own events (`evApply`, `evFunCall`) are the source's, erased when observed
(`FullMachine.unwrapApplyBy_events`). A legacy fun has no representation (`FullRepr.not_legacy`), so the source's
`badfun` for one is never this row's. -/
def resolveUnwrapped (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (s : State W) (tr : Trace) (w₁ : W)
    (s' : State W) : FullMachine.Unwrapped → Prop
  | .call m f xs _ _ =>
    argRowsByName prog m f xs.length ∧ resolveVals arch abi prog runtime exportOf s tr w₁ s' m f xs
  | .localFun fv m index arity caps xs _ _ => resolveLocal arch abi prog s tr w₁ s' fv m index arity caps xs
  | .raise e _ _ =>
    tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e

/-- The gate part of `resolveUnwrapped`: the call `erlang:apply/2,3` unwraps to runs no builtin that only an argument
row admits, and a name that is neither admitted nor exported is not BIF first; elsewhere beamrt ends the instance
(`bif::gate_by_name`, `gated_call`). -/
def resolveUnwrappedGate (prog : Prog) (exportOf : Nat → Nat → Nat → Option (BitVec 64)) :
    FullMachine.Unwrapped → Prop
  | .call m f xs _ _ =>
    argRowsByName prog m f xs.length ∧
    (¬ (F0Builtin (prog.atomName m) (prog.atomName f) xs.length ∨
        F0ArgBuiltin (prog.atomName m) (prog.atomName f) xs.length) →
      exportOf m f xs.length = none → ¬ prog.bifFirst m f xs.length)
  | _ => True

theorem resolveUnwrappedGate_of_resolveUnwrapped {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {s : State W} {tr : Trace} {w₁ : W} {s' : State W}
    {u : FullMachine.Unwrapped} (h : resolveUnwrapped arch abi prog runtime exportOf s tr w₁ s' u) :
    resolveUnwrappedGate prog exportOf u := by
  cases u with
  | call m f xs evs cost =>
    obtain ⟨byName, -, br⟩ := h
    refine ⟨byName, fun hb hx => ?_⟩
    rw [if_neg hb, hx] at br
    exact br.2.2.2.2
  | localFun => trivial
  | raise => trivial

/-- **The interpretation of `RowSem`** (design §2): one definition, against FullSsa's `Runtime W`.
`w₁` is the world after the row's own effect (signals may then arrive, `RowSat`). -/
def RowSem.holds (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W) :
    RowSem → State W → Trace → W → State W → Prop
  | .yield, s, tr, w₁, _ => tr = [.evYield] ∧ w₁ = s.proc.world
  | .raise, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = theNonValue ∧
    (if arch.arg s.m 1 = 0 then
      -- Class 0 keeps the pending exception (`exports.rs:922-930`).
      ctxWord abi s' .excClass = ctxWord abi s .excClass ∧
        ctxWord abi s' .excReason = ctxWord abi s .excReason ∧
        ctxWord abi s' .excTrace = ctxWord abi s .excTrace
    else
      ctxWord abi s' .excClass = arch.arg s.m 1 ∧ ctxWord abi s' .excReason = arch.arg s.m 2 ∧
        ctxWord abi s' .excTrace = BitVec.ofNat 64 termNil.toNat)
  | .bifDirect, s, tr, w₁, s' =>
    ∃ modAtom funAtom arity vals outcome,
      prog.bifOfKey (arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) ∧
      -- The arguments are the C argument registers after the key (`Arch.arg` is `0` past
      -- `cArgs`): no behaviour for more arguments than those registers hold.
      2 + arity ≤ arch.cArgs.length ∧
      F0BifCall prog s.proc.pid modAtom funAtom vals ∧
      ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => arch.arg s.m (2 + i))) vals ∧
      runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, tr) ∧
      match outcome with
      | .returned v => FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v
      | .raised e => s'.m.regs arch.retReg = theNonValue ∧ ExcOf arch abi prog s' e
  | .applyMfa (.packed unpack) exportOf, s, tr, w₁, s' =>
    -- The packed MFA's atoms (`ApplyMfaPacked`'s thunk unpacks them and tail-jumps into
    -- `apply_mfa_or_arg_row`, the `ApplyMfa` resolver that reads the argument
    -- rows): `resolve_call`'s arity check is shared by both sources
    -- (`exports.rs:1624-1625`): an arity past the argument bank (`≥ CTX_X_MAX_ARGS = xMax`) is
    -- `undef`, as for `.terms`; else the MFA loop (`resolveMfa`).
    ∃ modAtom funAtom arity,
      unpack (arch.arg s.m 1) = some (modAtom, funAtom, arity) ∧
      if arity < abi.xMax then
        resolveMfa arch abi prog runtime exportOf s tr w₁ s' modAtom funAtom arity
      else
        tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
          ExcOf arch abi prog s' ⟨.error, .atom atomUndef, .nil⟩
  | .applyMfa .terms exportOf, s, tr, w₁, s' =>
    -- `beamrt_apply_mfa_thunk(ctx, M, F, Arity)`: `M` and `F` are terms (C arguments 1, 2), the
    -- arity an immediate (argument 3). `resolve_call`'s order (`exports.rs:1593-1625`): a non-atom
    -- `M` or `F` is `bad_apply` (`:1621-1622`, `:1439-1449`): `error:badarg`, `0` returned, no
    -- event, the world unchanged (raised before the collection, `:1571-1573`; the stacktrace frame
    -- `{erlang, apply, [M, F, Args], [error_info]}` it pushes is the runtime's, erased as in
    -- `Abi.traceRepr`); an arity past the argument bank (`≥ CTX_X_MAX_ARGS = xMax`) is `undef`
    -- (`:1624-1625`); else the MFA loop (`resolveMfa`), which takes no argument row here (`argRowsByName`).
    -- `erlang:apply/2,3` is unwrapped first, by the function the source machine unwraps it with
    -- (`resolveUnwrapped`); no NIF is installed for either arity, at any level of the loop.
    ∃ vm vf,
      FullRepr (heapView arch prog s) (arch.arg s.m 1) vm ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) vf ∧
      match vm, vf with
      | .atom modAtom, .atom funAtom =>
        if (arch.arg s.m 3).toNat < abi.xMax then
          if prog.isApply modAtom funAtom (arch.arg s.m 3).toNat then
            (∀ m f n, prog.isApply m f n = true → runtime.nifLoaded s.proc.world m f n = false) ∧
            ∃ vals,
              ArgsRepr (heapView arch prog s)
                ((List.range (arch.arg s.m 3).toNat).map (fun i => xWord abi s i)) vals ∧
              resolveUnwrapped arch abi prog runtime exportOf s tr w₁ s'
                (FullMachine.unwrapApplyBy prog.isApply modAtom funAtom vals)
          else
            argRowsByName prog modAtom funAtom (arch.arg s.m 3).toNat ∧
            resolveMfa arch abi prog runtime exportOf s tr w₁ s' modAtom funAtom (arch.arg s.m 3).toNat
        else
          tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
            ExcOf arch abi prog s' ⟨.error, .atom atomUndef, .nil⟩
      | _, _ =>
        tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
          ExcOf arch abi prog s' ⟨.error, .atom atomBadarg, .nil⟩
  | .grow, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    ∃ frame, prog.opAt s.func s.m.pc = some (.GrowStack frame) ∧
      (ctxWord abi s' .stackLimit).toNat + (frame.val + 15) / 16 * 16 ≤
        (ctxWord abi s .stackLimit).toNat ∧
      s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s' .stackLimit).toNat
  | .makeFun, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    ∃ f index caps,
      prog.funcAt (arch.arg s.m 1) = some f ∧ prog.funIndexAt f = some index ∧
      -- the captures are x registers `0..nfree`, from `xRegs` on in `x_extra`
      -- (`heap::make_fun_from_x`, `heap.rs:2298-2320`, reads `Process::x`). `make_fun_impl`
      -- first clamps `nfree` to `CTX_X_MAX_ARGS` (`exports.rs:1913`) and returns a closure of
      -- 256 captures; this row has no successor past 256 (a returning run outside the row: a
      -- `pre` conjunct, not a gate; erlc emits no lambda past 255 arguments and captures)
      (arch.arg s.m 3).toNat = caps.length ∧ caps.length ≤ abi.xMax ∧
      ArgsRepr (heapView arch prog s) ((List.range caps.length).map (fun i => xWord abi s i))
        caps ∧
      FullRepr (heapView arch prog s') (s'.m.regs arch.retReg)
        (.fn (.local (prog.modAtom f) index (arch.arg s.m 2).toNat) caps) ∧
      -- the closure's code word is the x-entry the call names, and the image has that lambda with
      -- this arity and capture count at that x-entry (beamrt looks the row up by `(x-entry, nfree)`,
      -- `program.rs` `local_fun`; in a certified image a call without a row ends the instance, #2409)
      prog.literals.lambda (prog.modAtom f) index (arch.arg s.m 2).toNat caps.length =
        some (wordU (arch.arg s.m 1))
  | .applyFun exportOf, s, tr, w₁, s' =>
    ∃ fv vals,
      FullRepr (heapView arch prog s) (arch.arg s.m 1) fv ∧
      -- the arguments are x registers `0..Arity`, from `xRegs` on in `x_extra` (`Process::x`)
      (arch.arg s.m 2).toNat = vals.length ∧ vals.length ≤ abi.xMax ∧
      ArgsRepr (heapView arch prog s) ((List.range vals.length).map (fun i => xWord abi s i))
        vals ∧
      match fv with
      | .fn (.local m index arity) caps =>
        resolveLocal arch abi prog s tr w₁ s' fv m index arity caps vals
      -- An export fun: `fun.word_term(2) != arity` is `badarity` (`exports.rs`), else the thunk jumps to
      -- `beamrt_apply_mfa_thunk` with its name: the dynamic call `M:F(vals)`, `erlang:apply/2,3` unwrapped
      -- as there (`.applyMfa .terms`; any other name is `.call m f vals`), no argument row taken
      | .fn (.exported m f arity) _ =>
        if arity = vals.length then
          (prog.isApply m f arity = true →
            ∀ m f n, prog.isApply m f n = true → runtime.nifLoaded s.proc.world m f n = false) ∧
          resolveUnwrapped arch abi prog runtime exportOf s tr w₁ s' (FullMachine.unwrapApplyBy prog.isApply m f vals)
        else
          tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
          ExcOf arch abi prog s' ⟨.error, .tuple [.atom atomBadarity,
            .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩
      | .fn (.legacy _) _ => False
      | _ => tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = 0 ∧
          ExcOf arch abi prog s' ⟨.error, .tuple [.atom atomBadfun, fv], .nil⟩
  | .gcAlloc, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    (s'.m.regs arch.heapReg).toNat + 8 * (arch.arg s.m 1).toNat ≤ (ctxWord abi s' .heapLimit).toNat
  | .termCmp, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    -- Deterministic (R-RT-BifCmp): a function of `exact`, the raw memory and the two words.
    s'.m.regs arch.retReg =
      runtime.termCmpWord (arch.arg s.m 3) s.m.mem (arch.arg s.m 1) (arch.arg s.m 2) ∧
    ∃ va vb, FullRepr (heapView arch prog s) (arch.arg s.m 1) va ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) vb ∧
      -- The term order over the linked atom table: any name list inside it (`atomCount`) that
      -- agrees with `prog.atomName`. An atom created at run time (id ≥ `atomCount`) has no name
      -- there, so `compareTerm` is `none` on it and the clause claims nothing: beamrt orders it by
      -- its real name (`term.rs:1019-1030`), which the linked table does not have (Fable P1-1).
      (arch.arg s.m 3 = 0 → ∀ (names : List String), names.length ≤ prog.atomCount →
        (∀ i n, names[i]? = some n → n = prog.atomName i) →
        ∀ o, va.compareTerm names vb = some o →
          (s'.m.regs arch.retReg).slt 0#64 = (o == .lt) ∧
            (s'.m.regs arch.retReg == 0#64) = (o == .eq) ∧
            -- The canonical value (`cmp_impl`: `Ordering as i64`).
            s'.m.regs arch.retReg = termCmpCanon o) ∧
      (arch.arg s.m 3 ≠ 0 → (s'.m.regs arch.retReg == 0#64) = va.exactEq vb ∧
        -- The canonical value (`cmp_impl`: `!eq_exact as u64`).
        s'.m.regs arch.retReg = if va.exactEq vb then 0#64 else 1#64)
  | .arith op, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    ∃ va vb, FullRepr (heapView arch prog s) (arch.arg s.m 1) va ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) vb ∧
      match arithClass (mixedArithmetic op.floatOp op.eval va vb) with
      | .ok v => FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v
      | .error e => s'.m.regs arch.retReg = theNonValue ∧ ExcOf arch abi prog s' e
  | .recvPeek, s, tr, w₁, s' =>
    -- Arrivals first (`fetch_signals`: on the priority hint, and again when the scan finds
    -- nothing; `Runtime.Fetches`), each kept message on its lane, then the peek over the grown
    -- queue. After `fetch_signals` finds a pending exit, `beamrt` exits immediately
    -- (`exit_helper`, #2649: `recv_peek_impl` on `prio_hint != 0`, `recv_peek_after_signals` on
    -- empty queue), so the `Fetches` chain leaves `exit = none`. On the `prio_hint == 0` fast
    -- path (`asm_ctx.rs:5915`) no fetch runs and an already-pending exit is preserved until the
    -- queue drains (`s'.proc.pendingExit = s.proc.pendingExit ∧ (mbA.peek = none → ...)`).
    -- The look is a request of its own (`Runtime.look`): from the world the fetches leave it finds
    -- no further arrival and leaves `w₁`.
    ∃ msgs ws wE, runtime.Fetches s.proc.pid s.proc.world msgs none wE ∧
      runtime.look wE s.proc.pid = some ([], w₁) ∧
      List.Forall₂ (fun w (m : Bool × FullVal) => FullRepr (heapView arch prog s') w m.2) ws
        msgs ∧
      let mbA := s.proc.mbox.arrive ws (msgs.map (·.1))
      tr = [] ∧ s'.proc.pendingExit = s.proc.pendingExit ∧
      (mbA.peek = none → s.proc.pendingExit = none) ∧
      s'.proc.mbox = mbA.setPeeked mbA.peek ∧
      s'.m.regs arch.retReg = (mbA.peek.map (·.word)).getD theNonValue
  | .recvNext, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧ s'.proc.mbox = s.proc.mbox.advance ∧
    s'.proc.pendingExit = s.proc.pendingExit ∧ s'.m.regs arch.retReg = 0
  | .recvRemove, s, tr, w₁, s' =>
    w₁ = s.proc.world ∧ s'.proc.pendingExit = s.proc.pendingExit ∧
    match s.proc.mbox.remove with
    | some (w, mb) => ∃ v, s'.proc.mbox = mb ∧
      s'.m.regs arch.retReg = w ∧ FullRepr (heapView arch prog s) w v ∧
      tr = [.evRecv s.proc.pid v]
    -- Nothing peeked (`recv_remove`'s `None`): `THE_NON_VALUE`, the mailbox as it was.
    | none => s'.proc.mbox = s.proc.mbox ∧ s'.m.regs arch.retReg = theNonValue ∧ tr = []
  | .recvWait, s, tr, w₁, s' =>
    -- The timeout (argument 1, `timeout_ms`): an integer the source accepts waits that long; `infinity`,
    -- `THE_NON_VALUE` (a `receive` without `after`), any other term (`FullSsa.waitValue`; the source raises
    -- `timeout_value` before it reaches the call) and a word that is no term wait for ever (`timeout_ms`'s `-1`).
    ∃ duration : Option Nat,
      (arch.arg s.m 1 = theNonValue ∧ duration = none ∨
        (∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv ∧
          duration = (FullMachine.timeoutValue runtime tv).join) ∨
        (¬ ∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv) ∧ duration = none) ∧
    -- First what has been fetched up to the answer: at the start of the slice that resumes the process
    -- (`prepare_slice`) and in the call. An exit pending after it goes to `exit_helper` (the `Killed`
    -- end): no successor here.
    ∃ msgs wE ws, runtime.Fetches s.proc.pid s.proc.world msgs none wE ∧
      List.Forall₂ (fun w (m : Bool × FullVal) => FullRepr (heapView arch prog s') w m.2) ws msgs ∧
      s.proc.pendingExit = none ∧ s'.proc.pendingExit = none ∧
    let mbF := s.proc.mbox.arrive ws (msgs.map (·.1))
    -- A timeout of 0 ends the wait whatever came (OTP 29.1.2 `msg_instrs.tab`, as in
    -- `Spec.waitTimeout`); what came stays in the mailbox for the next receive. It is no look.
    if duration = some 0 then
      s'.m.pc = s.m.pc + 1 ∧ w₁ = wE ∧
      tr = [] ∧ s'.proc.mbox = mbF.reset ∧ s'.m.regs arch.retReg = 1
    -- Every other poll is a look (`Runtime.look`, as `recvPeek`'s; `Runtime.waitIn`), and
    -- `Runtime.expired` is read in the world it leaves.
    else match runtime.look wE s.proc.pid with
    -- The process never looks again: nothing wakes it (a server that is idle for good, in a `receive`
    -- without `after`). The poll that suspended it has been taken; it stays at its call, as the source
    -- does (`Runtime.waitIn`'s `none`). This stands for no poll of beamrt.
    | none =>
      s'.m.pc = s.m.pc ∧ w₁ = wE ∧
      tr = [.evYield] ∧ s'.proc.mbox = mbF ∧ (∀ i, arch.arg s'.m i = arch.arg s.m i)
    | some (later, w) =>
    later = [] ∧ w₁ = w ∧
    -- A wait that follows no scan that came to its end begins here. What is there is old: the poll
    -- counts from the queue's end on and suspends.
    if s.proc.mbox.since = none then
      s'.m.pc = s.m.pc ∧
      tr = [.evYield] ∧ s'.proc.mbox = mbF.listen ∧ (∀ i, arch.arg s'.m i = arch.arg s.m i)
    -- The time is over: the wait has timed out, whatever came (OTP 29.1.2).
    else if duration.any (runtime.expired w₁ s.proc.pid) = true then
      s'.m.pc = s.m.pc + 1 ∧
      tr = [.evYield] ∧ s'.proc.mbox = mbF.reset ∧ s'.m.regs arch.retReg = 1
    -- A message came since the scan's end or the wait's start.
    else if s.proc.mbox.since.any (· < mbF.nextMessage) then
      s'.m.pc = s.m.pc + 1 ∧
      tr = [] ∧ s'.proc.mbox = mbF.heard ∧ s'.m.regs arch.retReg = 0
    -- Suspended: back at the call site (`Resume.poll`) with the poll's arguments and the
    -- mailbox after the fetches (the other registers, the reductions among them, as after any
    -- call); the scheduler resumes the process there and the row polls again
    -- (`Runtime.waitIn`'s `.blocked`, re-stepped by `resumeStep`).
    else
      s'.m.pc = s.m.pc ∧
      tr = [.evYield] ∧ s'.proc.mbox = mbF ∧ (∀ i, arch.arg s'.m i = arch.arg s.m i)
  | .send, s, tr, w₁, s' =>
    ∃ dest msg outcome,
      FullRepr (heapView arch prog s) (arch.arg s.m 1) dest ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) msg ∧
      runtime.send s.proc.world s.proc.pid dest msg = (outcome, w₁) ∧
      match outcome with
      | .returned _ => tr = [.evSend s.proc.pid dest msg] ∧ s'.m.regs arch.retReg = arch.arg s.m 2
      | .raised e => tr = [] ∧ s'.m.regs arch.retReg = theNonValue ∧ ExcOf arch abi prog s' e ∧ e.stacktrace = .nil
  | .prim, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    ((prog.primOf (arch.arg s.m 1).toNat = some primGetException ∧ arch.arg s.m 2 = 0 ∧
        ∃ e, ExcOf arch abi prog s e ∧ e.stacktrace = .nil ∧
          s'.m.regs arch.retReg = 1 ∧
          FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) (.atom (Beam.classAtom e.cls)) ∧
          FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 1)) e.reason ∧
          RawTrace (heapView arch prog s') (ctxWord abi s' (.xReg 2)) e.cls) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primReRaise ∧ arch.arg s.m 2 = 2 ∧
        ∃ cls reason, RawTrace (heapView arch prog s) (ctxWord abi s (.xReg 0)) cls ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 1)) reason ∧
          s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' ⟨cls, reason, .nil⟩) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primIsFunctionArity ∧ arch.arg s.m 2 = 2 ∧
        ∃ fv av, FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 0)) fv ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 1)) av ∧
          s'.m.regs arch.retReg = if isFunArityBool fv av then 1 else 0) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primHasMapFields ∧
        let n := (arch.arg s.m 2).toNat
        1 ≤ n ∧ n ≤ abi.xMax ∧
        ∃ args, xArgsRepr arch abi prog s n args ∧
          ((∃ vs proc' tr', evalMapPrim runtime s .hasMapFields args = .values vs proc' tr' ∧
              s'.m.regs arch.retReg = 1) ∨
           (∃ e proc' tr', evalMapPrim runtime s .hasMapFields args = .failed e proc' tr' ∧
              s'.m.regs arch.retReg = 0))) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primMapGetElements ∧
        let raw := (arch.arg s.m 2).toNat
        let n := raw % primBranchOnlyFlag
        let branchOnly := (raw / primBranchOnlyFlag) % 2 = 1
        2 ≤ n ∧ n ≤ abi.xMax ∧
        ∃ args, xArgsRepr arch abi prog s n args ∧
          ((∃ vs proc' tr', evalMapPrim runtime s .getMapElements args = .values vs proc' tr' ∧
              vs.length = n - 1 ∧ s'.m.regs arch.retReg = 1 ∧
              xArgsRepr arch abi prog s' (n - 1) vs) ∨
           (∃ e proc' tr', evalMapPrim runtime s .getMapElements args = .failed e proc' tr' ∧
              s'.m.regs arch.retReg = 0 ∧ (¬branchOnly → ExcOf arch abi prog s' e)))) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primMapPutAssoc ∧
        let n := (arch.arg s.m 2).toNat
        1 ≤ n ∧ n ≤ abi.xMax ∧ n % 2 = 1 ∧
        ∃ args, xArgsRepr arch abi prog s n args ∧
          ((∃ v proc' tr', evalMapPrim runtime s .putMapAssoc args = .values [v] proc' tr' ∧
              s'.m.regs arch.retReg = 1 ∧
              FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v) ∨
           (∃ e proc' tr', evalMapPrim runtime s .putMapAssoc args = .failed e proc' tr' ∧
              s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e))) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primMapPutExact ∧
        let n := (arch.arg s.m 2).toNat
        1 ≤ n ∧ n ≤ abi.xMax ∧ n % 2 = 1 ∧
        ∃ args, xArgsRepr arch abi prog s n args ∧
          ((∃ v proc' tr', evalMapPrim runtime s .putMapExact args = .values [v] proc' tr' ∧
              s'.m.regs arch.retReg = 1 ∧
              FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v) ∨
           (∃ e proc' tr', evalMapPrim runtime s .putMapExact args = .failed e proc' tr' ∧
              s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e))) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primUpdateRecord ∧
        ∃ size idxs, prog.primUpdateRecordOf (arch.arg s.m 1).toNat = some (size, idxs) ∧
          (∀ i ∈ idxs, i < size) ∧
          (arch.arg s.m 2).toNat = 1 + idxs.length ∧
          ∃ (t : FullVal) (vals : List FullVal),
            vals.length = idxs.length ∧
            FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 0)) t ∧
            (∀ k (hk : k < vals.length),
              FullRepr (heapView arch prog s) (ctxWord abi s (.xReg (1 + k))) vals[k]) ∧
            match t with
            | .tuple fields =>
              if fields.length = size then
                match updateTuple fields idxs vals with
                | some updated =>
                  s'.m.regs arch.retReg = 1 ∧
                  FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) (.tuple updated)
                | none => s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' ⟨.error, .atom atomBadarg, .nil⟩
              else s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' ⟨.error, .atom atomBadarg, .nil⟩
            | _ => s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' ⟨.error, .atom atomBadarg, .nil⟩) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primNifStart ∧ arch.arg s.m 2 = 3 ∧
        ∃ mv fv av, FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 0)) mv ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 1)) fv ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 2)) av ∧
          (match mv, fv, av with
           | .atom m, .atom f, .int n =>
             0 ≤ n → n ≤ 255 → runtime.nifLoaded s.proc.world m f n.toNat = false
           | _, _, _ => True) ∧
          s'.m.regs arch.retReg = 0) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primBsCreateBin ∧
        let n := (arch.arg s.m 2).toNat
        n ≤ abi.xMax ∧
        ∃ segs args, prog.primBsCreateBinOf (arch.arg s.m 1).toNat = some segs ∧
          n = bsCreateBinArity segs ∧
          bsCreateBinXArgs arch abi prog s segs 0 args ∧
          match BinSegment.build runtime.allAtom segs args with
          | some bits =>
            s'.m.regs arch.retReg = 1 ∧
            FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) (.bitstring ⟨bits⟩)
          | none =>
            s'.m.regs arch.retReg = 0 ∧
            ExcOf arch abi prog s' (bsCreateBinFailure segs args)) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primRaise ∧ arch.arg s.m 2 = 1 ∧
        ∃ cls reason,
          (∃ w, prog.primRaiseClass (arch.arg s.m 1).toNat = some w ∧ abi.excClassOf w = some cls) ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 0)) reason ∧
          s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' ⟨cls, reason, .nil⟩))
  | .bsStartMatch, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    (arch.arg s.m 1).toNat % 8 = 0 ∧ (s.m.regs arch.spReg).toNat ≤ (arch.arg s.m 1).toNat ∧
    (arch.arg s.m 1).toNat + 32 +
      8 * ((prog.saved arch s.func).length + (if arch.lr.isSome then 1 else 0)) ≤
      (s.m.regs arch.spReg).toNat + prog.frameSize s.func ∧
    ∃ v, FullRepr (heapView arch prog s) (arch.arg s.m 2) v
  | .bsMatch, s, tr, w₁, _s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    (arch.arg s.m 1).toNat % 8 = 0 ∧ (s.m.regs arch.spReg).toNat ≤ (arch.arg s.m 1).toNat ∧
    (arch.arg s.m 1).toNat + 32 +
      8 * ((prog.saved arch s.func).length + (if arch.lr.isSome then 1 else 0)) ≤
      (s.m.regs arch.spReg).toNat + prog.frameSize s.func
  | .unmodeled, _, _, _, _ => False

/-- **The domain of a row** (`THUNK-RETURN-ROWPRE`): the conditions on the calling state under
which `RowSem.holds` can have a successor, nothing about the successor, the trace, the world or the
runtime. `THUNK-RETURN` trusts the runtime only at a call whose state meets its row's `pre`
(`ThunkReturnX86`; AArch64's slot is `True`), and a certified run meets it at every call (`PreHere`).
Read before `Label`s too (`PreHere`), so no arm reads the op at the pc. Each arm is a
conjunction a later row condition extends in place. A map argument's layout is part of its
`FullRepr` (`flatMap` / `hamtMap`). Rule for every arm (Fable 12-17): a row whose `writtenSlots`
depend on the calling state (its argument registers) has in its `pre` that the written slots lie in
the caller's frame (below the save area, 8-aligned): `RowSat`'s frame rule has no successor otherwise
while beamrt writes and returns. `AbiTable.WellFormed` states it for every machine state at the pc,
which fails for such rows and must become per-state for them; today every row's `writtenSlots` is
empty. Not in `bifDirect`'s: `F0BifCall` (`F0Builtin`, or an argument row admitting the
arguments). A call outside it is
reachable, and beamrt fail-stops there (R-RT-BIF-GATE, exit 78, listed in META-RT `failStopAt`),
as the model does: a call there needs no successor; that condition is `RowSem.gate`'s. -/
def RowSem.pre (arch : Arch) (abi : Abi) (prog : Prog) : RowSem → State W → Prop
  | .yield, _ => True
  | .raise, _ => True
  | .bifDirect, s =>
    ∃ modAtom funAtom arity vals,
      prog.bifOfKey (arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) ∧
      2 + arity ≤ arch.cArgs.length ∧
      ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => arch.arg s.m (2 + i))) vals
  -- The MFA loop's calling-state part (`resolveMfaPre`, shared with `applyFun`'s export arm):
  -- from the packed word, or (`CallRt ApplyMfa`) from `M` / `F` terms; a non-atom `M` / `F`
  -- (`badarg`) and an arity past the bank (`undef`) always have a successor (#1773).
  | .applyMfa (.packed unpack) _, s =>
    ∃ modAtom funAtom arity,
      unpack (arch.arg s.m 1) = some (modAtom, funAtom, arity) ∧
      (arity < abi.xMax → resolveMfaPre arch abi prog s modAtom funAtom arity)
  | .applyMfa .terms _, s =>
    ∃ vm vf,
      FullRepr (heapView arch prog s) (arch.arg s.m 1) vm ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) vf ∧
      ∀ modAtom funAtom, vm = .atom modAtom → vf = .atom funAtom →
        (arch.arg s.m 3).toNat < abi.xMax →
        -- `erlang:apply/2,3`: its arguments are values, which decide what it unwraps to
        if prog.isApply modAtom funAtom (arch.arg s.m 3).toNat then
          ∃ vals, ArgsRepr (heapView arch prog s)
            ((List.range (arch.arg s.m 3).toNat).map (fun i => xWord abi s i)) vals
        else resolveMfaPre arch abi prog s modAtom funAtom (arch.arg s.m 3).toNat
  | .grow, _ => True
  | .makeFun, s =>
    ∃ f index caps,
      prog.funcAt (arch.arg s.m 1) = some f ∧ prog.funIndexAt f = some index ∧
      (arch.arg s.m 3).toNat = caps.length ∧ caps.length ≤ abi.xMax ∧
      ArgsRepr (heapView arch prog s) ((List.range caps.length).map (fun i => xWord abi s i))
        caps ∧
      -- the closure's arity word is a `u32` (`FullRepr.closure`); beamrt truncates and returns
      (arch.arg s.m 2).toNat < 2 ^ 32 ∧
      -- the image has the lambda at the x-entry with this arity and capture count: beamrt looks the
      -- row up by `(x-entry, nfree)` (`program.rs` `local_fun`; in a certified image a miss ends the instance, #2409)
      prog.literals.lambda (prog.modAtom f) index (arch.arg s.m 2).toNat caps.length =
        some (wordU (arch.arg s.m 1))
  | .applyFun _, s =>
    ∃ fv vals,
      FullRepr (heapView arch prog s) (arch.arg s.m 1) fv ∧
      (arch.arg s.m 2).toNat = vals.length ∧ vals.length ≤ abi.xMax ∧
      ArgsRepr (heapView arch prog s) ((List.range vals.length).map (fun i => xWord abi s i))
        vals
      -- no word represents a legacy fun, nor a remote one (`FullRepr.not_legacy`, `FullRepr.closure`)
      -- a local closure is this image's lambda by its representation (`FullRepr.closure`,
      -- `ClosureLambda.closure_is_lambda`)
  -- `beamrt_gc_alloc(ctx, need)` reads only `need` (argument 1, any u64) of the argument registers and
  -- returns once `need` words are free (`exports.rs:906-917`); its non-returns (out of memory, a
  -- pending exit after the collection) are `mayExhaust` / `mayExit`, not functions of the state
  -- (audit, K2)
  | .gcAlloc, _ => True
  -- `BifCmp` (R-RT-BifCmp, #1762): both operands are values (`cmp_on_os` decodes them); its
  -- result word is total in them (`Runtime.termCmpWord`), so no other calling-state condition.
  | .termCmp, s =>
    ∃ va vb, FullRepr (heapView arch prog s) (arch.arg s.m 1) va ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) vb
  -- `BifAdd` / `BifSub`: both operands are values; every other failure is an exception.
  | .arith _, s =>
    ∃ va vb, FullRepr (heapView arch prog s) (arch.arg s.m 1) va ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) vb
  -- The receive rows (F2): peek and next read no argument; remove needs a peeked message's word
  -- to be a value (with nothing peeked it returns `THE_NON_VALUE`); wait reads any timeout word
  -- (`THE_NON_VALUE`, a term, or no term at all, `timeout_ms`'s `-1`).
  | .recvPeek, _ => True
  | .recvNext, _ => True
  | .recvRemove, s =>
    ∀ w mb, s.proc.mbox.remove = some (w, mb) → ∃ v, FullRepr (heapView arch prog s) w v
  | .recvWait, _ => True
  -- `Send` (R-RT-SEND): both arguments are values (`send_impl` decodes them).
  | .send, s =>
    ∃ dest msg, FullRepr (heapView arch prog s) (arch.arg s.m 1) dest ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) msg
  -- `Prim`: the descriptor names one of the two primitives, with its own argument count.
  -- `GetException` needs a pending exception (its class word is one: `class_atom`), `ReRaise` a raw trace and
  -- a value.
  | .prim, s =>
    (prog.primOf (arch.arg s.m 1).toNat = some primGetException ∧ arch.arg s.m 2 = 0 ∧
        ∃ e, ExcOf arch abi prog s e ∧ e.stacktrace = .nil) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primReRaise ∧ arch.arg s.m 2 = 2 ∧
        ∃ cls reason, RawTrace (heapView arch prog s) (ctxWord abi s (.xReg 0)) cls ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 1)) reason) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primIsFunctionArity ∧ arch.arg s.m 2 = 2 ∧
        ∃ fv av, FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 0)) fv ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 1)) av) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primHasMapFields ∧
        let n := (arch.arg s.m 2).toNat
        1 ≤ n ∧ n ≤ abi.xMax ∧ ∃ args, xArgsRepr arch abi prog s n args) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primMapGetElements ∧
        let n := (arch.arg s.m 2).toNat % primBranchOnlyFlag
        2 ≤ n ∧ n ≤ abi.xMax ∧ ∃ args, xArgsRepr arch abi prog s n args) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primMapPutAssoc ∧
        let n := (arch.arg s.m 2).toNat
        1 ≤ n ∧ n ≤ abi.xMax ∧ n % 2 = 1 ∧ ∃ args, xArgsRepr arch abi prog s n args) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primMapPutExact ∧
        let n := (arch.arg s.m 2).toNat
        1 ≤ n ∧ n ≤ abi.xMax ∧ n % 2 = 1 ∧ ∃ args, xArgsRepr arch abi prog s n args) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primUpdateRecord ∧
        ∃ size idxs, prog.primUpdateRecordOf (arch.arg s.m 1).toNat = some (size, idxs) ∧
          (∀ i ∈ idxs, i < size) ∧
          (arch.arg s.m 2).toNat = 1 + idxs.length ∧
          ∃ (t : FullVal) (vals : List FullVal),
            vals.length = idxs.length ∧
            FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 0)) t ∧
            ∀ k (hk : k < vals.length),
              FullRepr (heapView arch prog s) (ctxWord abi s (.xReg (1 + k))) vals[k]) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primNifStart ∧ arch.arg s.m 2 = 3 ∧
        ∃ mv fv av, FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 0)) mv ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 1)) fv ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 2)) av) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primBsCreateBin ∧
        let n := (arch.arg s.m 2).toNat
        n ≤ abi.xMax ∧
        ∃ segs args, prog.primBsCreateBinOf (arch.arg s.m 1).toNat = some segs ∧
          n = bsCreateBinArity segs ∧
          bsCreateBinXArgs arch abi prog s segs 0 args) ∨
      (prog.primOf (arch.arg s.m 1).toNat = some primRaise ∧ arch.arg s.m 2 = 1 ∧
        ∃ cls reason,
          (∃ w, prog.primRaiseClass (arch.arg s.m 1).toNat = some w ∧ abi.excClassOf w = some cls) ∧
          FullRepr (heapView arch prog s) (ctxWord abi s (.xReg 0)) reason)
  | .bsStartMatch, s =>
    (arch.arg s.m 1).toNat % 8 = 0 ∧ (s.m.regs arch.spReg).toNat ≤ (arch.arg s.m 1).toNat ∧
    (arch.arg s.m 1).toNat + 32 +
      8 * ((prog.saved arch s.func).length + (if arch.lr.isSome then 1 else 0)) ≤
      (s.m.regs arch.spReg).toNat + prog.frameSize s.func ∧
    ∃ v, FullRepr (heapView arch prog s) (arch.arg s.m 2) v
  | .bsMatch, s =>
    (arch.arg s.m 1).toNat % 8 = 0 ∧ (s.m.regs arch.spReg).toNat ≤ (arch.arg s.m 1).toNat ∧
    (arch.arg s.m 1).toNat + 32 +
      8 * ((prog.saved arch s.func).length + (if arch.lr.isSome then 1 else 0)) ≤
      (s.m.regs arch.spReg).toNat + prog.frameSize s.func
  | .unmodeled, _ => False

/-- **Where beamrt does not return, inside `pre`** (the (a′) states): a row has no successor there
and beamrt does not return either. Two kinds. A builtin call the certified runtime does not run
(not `F0BifCall`: neither admitted by name, `F0Builtin` = `certified.rs` `ADMITTED`, nor by an
argument row of `ARG_ADMITTED` that admits the call's arguments, `F0ArgCall`, #1772 / #1790): the
**instance** fail-stops (R-RT-BIF-GATE, `admitted_call` at both BIF exits: `bif_fast.rs`
`gate_direct` for `bifDirect`, `bif.rs` `gated_call` for the MFA loop's builtin arm,
`resolveMfaGate`; → `fatal::gated`, exit 78, META-RT `failStopAt`); a certified `bifDirect` call
site is never there (strict: `tail_bif_direct`'s certificate gives `F0Builtin`, `TailBifDirect.lean`;
CUT: the producer refuses any other target, `E2.call_bif_direct_admitted`).
`grow`, no room for the frame: the **process**
ends with `system_limit` (`exports.rs:952-962` `grow_stack_impl` → `stack_exhausted`), the modelled
end `StackExit`, which THUNK-RETURN's grow clause marks `envEndAt .stackExhausted` (STACK-EXIT
closed). Every other row: `True`. `holds` implies `pre ∧ gate`
(`RowSem.dom_of_holds`); except for the debts marked in `pre`'s makeFun / applyFun arms, `pre ∧ gate`
is the part of `holds` that reads the calling state only. -/
def RowSem.gate (arch : Arch) (abi : Abi) (prog : Prog) : RowSem → State W → Prop
  | .bifDirect, s => ∀ modAtom funAtom arity,
      prog.bifOfKey (arch.arg s.m 1).toNat = some (modAtom, funAtom, arity) →
      ∃ vals,
        ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => arch.arg s.m (2 + i))) vals ∧
        F0BifCall prog s.proc.pid modAtom funAtom vals
  -- The MFA loop (`resolveMfaGate`), from either source and from `applyFun`'s export arm: beamrt's
  -- index-entry gate (`gated_call`) ends the instance on arguments no row admits, and at a BIF-first
  -- name with no row and no export. From `.terms` it ends the instance at every builtin that only an
  -- argument row admits (`argRowsByName`).
  | .applyMfa (.packed unpack) exportOf, s => ∀ modAtom funAtom arity,
      unpack (arch.arg s.m 1) = some (modAtom, funAtom, arity) → arity < abi.xMax →
      resolveMfaGate arch abi prog exportOf s modAtom funAtom arity
  | .applyMfa .terms exportOf, s =>
    ∃ vm vf,
      FullRepr (heapView arch prog s) (arch.arg s.m 1) vm ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) vf ∧
      ∀ modAtom funAtom, vm = .atom modAtom → vf = .atom funAtom →
        (arch.arg s.m 3).toNat < abi.xMax →
        -- through `erlang:apply/2,3`: of the call it unwraps to
        if prog.isApply modAtom funAtom (arch.arg s.m 3).toNat then
          ∃ vals, ArgsRepr (heapView arch prog s)
              ((List.range (arch.arg s.m 3).toNat).map (fun i => xWord abi s i)) vals ∧
            resolveUnwrappedGate prog exportOf (FullMachine.unwrapApplyBy prog.isApply modAtom funAtom vals)
        else
          argRowsByName prog modAtom funAtom (arch.arg s.m 3).toNat ∧
          resolveMfaGate arch abi prog exportOf s modAtom funAtom (arch.arg s.m 3).toNat
  | .applyFun exportOf, s =>
    ∃ (fv : FullVal) (vals : List FullVal),
      FullRepr (heapView arch prog s) (arch.arg s.m 1) fv ∧
      (arch.arg s.m 2).toNat = vals.length ∧
      ∀ m f arity caps, fv = .fn (.exported m f arity) caps → arity = vals.length →
        resolveUnwrappedGate prog exportOf (FullMachine.unwrapApplyBy prog.isApply m f vals)
  | .grow, s => ∀ frame, prog.opAt s.func s.m.pc = some (.GrowStack frame) →
      s.stackLo.toNat + abi.stackGuard + 16 + (frame.val + 15) / 16 * 16 ≤
        (ctxWord abi s .stackLimit).toNat
  | _, _ => True

/-- A local closure's arity is a `u32` (no legacy word represents a local closure). -/
theorem FullRepr.local_arity_lt {h : HeapView} {w : BitVec 64} {m index arity : Nat}
    {caps : List FullVal} (r : FullRepr h w (.fn (.local m index arity) caps)) : arity < 2 ^ 32 := by
  cases r with
  | legacy hl _ =>
    obtain ⟨old, -, hof⟩ := hl
    cases old <;> simp [FullVal.ofVal] at hof
  | closure _ _ _ _ _ _ _ _ ha => exact ha
  | entity _ _ e => cases e

/-- **A legacy fun has no word**: `FullRepr` reads one only through the legacy refinement, which represents no fun
(`RefinesVal` has no constructor for one). So a row that reads a fun never reads a legacy one. -/
theorem FullRepr.not_legacy {h : HeapView} {w : BitVec 64} {k : FunRef} {caps : List FullVal}
    (r : FullRepr h w (.fn k caps)) (e) : k ≠ .legacy e := by
  cases r with
  | legacy hl _ =>
    obtain ⟨old, repr, hof⟩ := hl
    generalize wordU w = u at repr
    cases repr <;> simp [FullVal.ofVal] at hof
  | closure => simp
  | exportFun => simp
  | entity _ _ e => cases e

/-- **`pre` is no stronger than `holds`' domain**: every state with a successor meets it. -/
theorem RowSem.pre_of_holds {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {sem : RowSem} {s : State W} {tr : Trace} {w₁ : W} {s' : State W}
    (h : sem.holds arch abi prog runtime s tr w₁ s') : sem.pre arch abi prog s := by
  cases sem with
  | yield => trivial
  | raise => trivial
  | bifDirect =>
    obtain ⟨m, f, a, vals, -, hk, hlen, -, hargs, -⟩ := h
    exact ⟨m, f, a, vals, hk, hlen, hargs⟩
  | applyMfa src exportOf =>
    cases src with
    | packed unpack =>
      obtain ⟨m, f, a, hun, br⟩ := h
      refine ⟨m, f, a, hun, fun hlt => ?_⟩
      rw [if_pos hlt] at br
      exact resolveMfaPre_of_resolveMfa br
    | terms =>
      obtain ⟨vm, vf, h1, h2, br⟩ := h
      refine ⟨vm, vf, h1, h2, ?_⟩
      rintro m f rfl rfl hlt
      dsimp only at br
      rw [if_pos hlt] at br
      split at br
      · rename_i ap
        rw [if_pos ap]
        obtain ⟨-, vals, repr, -⟩ := br
        exact ⟨vals, repr⟩
      · rename_i ap
        rw [if_neg ap]
        exact resolveMfaPre_of_resolveMfa br.2
  | grow => trivial
  | makeFun =>
    obtain ⟨-, -, f, index, caps, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨f, index, caps, h1, h2, h3, h4, h5, FullRepr.local_arity_lt h6, h7⟩
  | applyFun exportOf =>
    obtain ⟨fv, vals, h1, h2, h3, h4, br⟩ := h
    exact ⟨fv, vals, h1, h2, h3, h4⟩
  | gcAlloc => trivial
  | termCmp =>
    obtain ⟨-, -, -, va, vb, h1, h2, -⟩ := h
    exact ⟨va, vb, h1, h2⟩
  | arith op =>
    obtain ⟨-, -, va, vb, h1, h2, -⟩ := h
    exact ⟨va, vb, h1, h2⟩
  | recvPeek => trivial
  | recvNext => trivial
  | recvRemove =>
    obtain ⟨-, -, hm⟩ := h
    intro w mb hr
    rw [hr] at hm
    obtain ⟨v, -, -, hv, -⟩ := hm
    exact ⟨v, hv⟩
  | recvWait => trivial
  | send =>
    obtain ⟨dest, msg, -, h1, h2, -⟩ := h
    exact ⟨dest, msg, h1, h2⟩
  | prim =>
    obtain ⟨-, -, h1 | h2 | hifa | h3 | h4 | h5 | h6 | h7 | hns | h8 | h9⟩ := h
    · obtain ⟨hp, hn, e, he, ht, -⟩ := h1
      exact .inl ⟨hp, hn, e, he, ht⟩
    · obtain ⟨hp, hn, cls, reason, hr, hf, -⟩ := h2
      exact .inr (.inl ⟨hp, hn, cls, reason, hr, hf⟩)
    · obtain ⟨hp, hn, fv, av, h1, h2, -⟩ := hifa
      exact .inr (.inr (.inl ⟨hp, hn, fv, av, h1, h2⟩))
    · obtain ⟨hp, hge, hle, args, hargs, -⟩ := h3
      exact .inr (.inr (.inr (.inl ⟨hp, hge, hle, args, hargs⟩)))
    · obtain ⟨hp, hge, hle, args, hargs, -⟩ := h4
      exact .inr (.inr (.inr (.inr (.inl ⟨hp, hge, hle, args, hargs⟩))))
    · obtain ⟨hp, hge, hle, hodd, args, hargs, -⟩ := h5
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hp, hge, hle, hodd, args, hargs⟩)))))
    · obtain ⟨hp, hge, hle, hodd, args, hargs, -⟩ := h6
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hp, hge, hle, hodd, args, hargs⟩))))))
    · obtain ⟨hp, sz, idxs, hpay, hbd, hn, t, vals, hlen, ht, hvals, -⟩ := h7
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hp, sz, idxs, hpay, hbd, hn, t, vals, hlen, ht, hvals⟩)))))))
    · obtain ⟨hp, hn, mv, fv, av, h1, h2, h3, -⟩ := hns
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hp, hn, mv, fv, av, h1, h2, h3⟩))))))))
    · obtain ⟨hp, hle, segs, args, hpay, har, hargs, -⟩ := h8
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hp, hle, segs, args, hpay, har, hargs⟩)))))))))
    · obtain ⟨hp, hn, cls, reason, hcls, hf, -⟩ := h9
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨hp, hn, cls, reason, hcls, hf⟩)))))))))
  | bsStartMatch =>
    obtain ⟨-, -, ha, hs, hub, hv⟩ := h; exact ⟨ha, hs, hub, hv⟩
  | bsMatch =>
    obtain ⟨-, -, ha, hs, hub⟩ := h; exact ⟨ha, hs, hub⟩
  | unmodeled => exact h.elim

/-- **`pre ∧ gate` is necessary for a successor**: the calling-state part of `holds`. Its converse,
that beamrt returns a successor wherever `pre ∧ gate` holds, is beamrt's behaviour (META-RT,
trusted), not a Lean fact; that `pre ∧ gate` is all `holds` asks of the calling state is checked
arm by arm, including the input conditions inside its output conjuncts (Draft §2.4). -/
theorem RowSem.dom_of_holds {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {sem : RowSem} {s : State W} {tr : Trace} {w₁ : W} {s' : State W}
    (h : sem.holds arch abi prog runtime s tr w₁ s') :
    sem.pre arch abi prog s ∧ sem.gate arch abi prog s := by
  refine ⟨RowSem.pre_of_holds h, ?_⟩
  cases sem with
  | bifDirect =>
    obtain ⟨m, f, a, vals, -, hk, -, hcall, hargs, -⟩ := h
    intro m' f' a' hk'
    rw [hk] at hk'
    obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ f = f' ∧ a = a' := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hk'; exact hk'
    exact ⟨vals, hargs, hcall⟩
  | applyMfa src exportOf =>
    cases src with
    | packed unpack =>
      obtain ⟨m, f, a, hun, br⟩ := h
      intro m' f' a' hun' hlt
      rw [hun] at hun'
      obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ f = f' ∧ a = a' := by
        simp only [Option.some.injEq, Prod.mk.injEq] at hun'; exact hun'
      rw [if_pos hlt] at br
      exact resolveMfaGate_of_resolveMfa br
    | terms =>
      obtain ⟨vm, vf, h1, h2, br⟩ := h
      refine ⟨vm, vf, h1, h2, ?_⟩
      rintro m f rfl rfl hlt
      dsimp only at br
      rw [if_pos hlt] at br
      split at br
      · rename_i ap
        rw [if_pos ap]
        obtain ⟨-, vals, repr, un⟩ := br
        exact ⟨vals, repr, resolveUnwrappedGate_of_resolveUnwrapped un⟩
      · rename_i ap
        rw [if_neg ap]
        exact ⟨br.1, resolveMfaGate_of_resolveMfa br.2⟩
  | applyFun exportOf =>
    obtain ⟨fv, vals, h1, h2, -, -, br⟩ := h
    refine ⟨fv, vals, h1, h2, ?_⟩
    rintro m f arity caps rfl ha
    dsimp only at br
    rw [if_pos ha] at br
    exact resolveUnwrappedGate_of_resolveUnwrapped br.2
  | grow =>
    obtain ⟨-, -, frame, hop, h1, h2⟩ := h
    intro frame' hop'
    rw [hop] at hop'
    cases hop'
    omega
  | _ => trivial

/-- The words of the stack written by a row. -/
def Written (row : AbiRow) (m : MState) (a : Nat) : Prop :=
  ∃ base len, (base, len) ∈ row.writtenSlots m ∧ base.toNat ≤ a ∧ a + 8 ≤ base.toNat + len

/-- **HEAP-ALIGN** (R-RT-SEPARATED, lead 12-17 03:58): a runtime row keeps the heap register
8-aligned: aligned at the call, aligned at the return. beamrt keeps `heap_top` word-granular: it
moves it by whole words from the value compiled code passed (`alloc_words`, the list BIFs' direct
bumps) or sets it to a word of a `Layout::array::<u64>` young block (the collector's copy top, a
fresh young start), so an aligned top stays aligned. That compiled code's own bumps keep it aligned
is not this row's (`HEAP-BUMP-8`, `F0_HOP_PREMISES`). -/
def HeapAlignKept (arch : Arch) (s s' : State W) : Prop :=
  (s.m.regs arch.heapReg).toNat % 8 = 0 → (s'.m.regs arch.heapReg).toNat % 8 = 0

/-- **A step satisfies its row** (design §2). Signals may arrive in any row that runs Rust
(`mayExhaust`) and does not move the mailbox itself, exactly as the table's `signals` relation
allows: decoded messages appended to the mailbox on their lanes, the world moved on, a pending
exit set (the concrete table: the runtime's fetches, R-RT-FETCH). -/
def RowSat (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop)
    (row : AbiRow)
    (s : State W) (tr : Trace) (s' : State W) : Prop :=
  let k := s.m.pc + 1
  -- Where it resumes.
  (match row.resumes with
    | .next => s'.m.pc = k ∧ s'.func = s.func ∧ s'.frames = s.frames ∧ s'.entered = s.entered ∧
        s'.m.regs arch.spReg = s.m.regs arch.spReg
    -- At the next op, or back at the call site to poll again (`holds` decides which, and keeps
    -- the poll's arguments); the stack as after a row that resumes at the next op.
    | .poll => (s'.m.pc = k ∨ s'.m.pc = s.m.pc) ∧
        s'.func = s.func ∧ s'.frames = s.frames ∧ s'.entered = s.entered ∧
        s'.m.regs arch.spReg = s.m.regs arch.spReg ∧
        ∀ a, InStack arch s a → a % 8 = 0 → Written row s.m a ∨
          s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
          (row.collects = true ∧
            Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s k (row.liveX s.m) row.ctxWrites)
    -- From a fresh stack (`R-RT-RESTART-SP`): the runtime re-enters through Rust frames
    -- (`apply_entry` → `call_xentry`) whose size rustc decides, so SP is not a fixed value; it
    -- guarantees exactly `Init`'s stack inequalities (`scheduler.rs:2572-2585`,
    -- `asm_ctx.rs:331-366`, `exports.rs:994-1012`).
    | .restart => s'.m.pc = 0 ∧ s'.frames = [] ∧ s'.entered = false ∧
        s'.func < prog.funcs.length ∧ raOf arch s'.m = prog.entryRet ∧
        s'.stackLo.toNat ≤ (s'.m.regs arch.spReg).toNat ∧
        (s'.m.regs arch.spReg).toNat + arch.raPush ≤ s'.stackTop.toNat ∧
        ((s'.m.regs arch.spReg).toNat + arch.raPush) % 16 = 0 ∧
        s'.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s' .stackLimit).toNat ∧
        (ctxWord abi s' .stackLimit).toNat ≤ (s'.m.regs arch.spReg).toNat) ∧
  s'.outcome = .running ∧ s'.stackTop = s.stackTop ∧ s'.stackLo = s.stackLo ∧
  s'.m.env = prog.consts s'.func ∧
  s'.m.flags = none ∧ s'.m.mulOverflow = none ∧ s'.m.xflags = none ∧
  s'.proc.ctxAddr = s.proc.ctxAddr ∧
  s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg ∧
  (∀ r ∈ row.regsKept, s'.m.regs r = s.m.regs r) ∧
  -- `ctx` frame rule.
  (∀ f, CtxReal abi f → row.ctxWrites f = false → ctxWord abi s' f = ctxWord abi s f ∨
    (row.collects = true ∧ (f = .excReason ∨ f = .excTrace ∨ ∃ i, f = .xReg i))) ∧
  -- The stack: written slots, else unchanged, else (collecting) a relocated root. Only for a row
  -- that resumes at the next op: a restart writes its synthetic and Rust frames over the old
  -- stack, which keeps nothing once `frames = []`.
  (row.resumes = .next → ∀ a, InStack arch s a → a % 8 = 0 → Written row s.m a ∨
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
    (row.collects = true ∧
      Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s k (row.liveX s.m) row.ctxWrites)) ∧
  -- CSRs and the heap.
  (if row.collects then
    ((row.TouchesBuf abi s.m → XExtraSep abi prog s) →
      Relocated arch abi prog k (row.liveX s.m) s s' row.ctxWrites) ∧
    ((row.TouchesBuf abi s.m → XExtraSep abi prog s) →
      RelocFn arch abi prog k (row.liveX s.m) s s' row.ctxWrites) ∧
    (∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s k (row.liveX s.m) row.ctxWrites →
      s'.m.regs r = s.m.regs r)
  else
    (∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r) ∧ s'.proc.youngLo = s.proc.youngLo ∧
    ((row.TouchesBuf abi s.m → XExtraSep abi prog s) → ReprKept arch prog s s') ∧
    s'.proc.dict = s.proc.dict ∧ s'.proc.peers = s.proc.peers ∧
    (row.sem.ownsMailbox = false →
      s'.proc.mailbox.take s.proc.mailbox.length = s.proc.mailbox) ∧
    -- **R-RT-NC-VIEW** (12-19 new row text, RC, lead ruling 12-18 19:43): a row that does not
    -- collect changes no stable word of the heap view and no published binary byte; the heap
    -- register only rises (`grow`: only `ctx.stack_limit`, `exports.rs:952-973`; `BifCmp`:
    -- `cmp_impl` neither allocates nor writes, `exports.rs:1175-1191`; `Raise`: `raise_impl`
    -- writes the `ctx` exception words and the Rust `Vec` `raw_trace`, `exports.rs:58-76`,
    -- `:1073-1081`, `gc.rs:2316-2346`). A row admitted later as not collecting brings the same
    -- runtime evidence first. Like `ReprKept`, only under `XExtraSep` when the row writes the
    -- `x_extra` buffer.
    ((row.TouchesBuf abi s.m → XExtraSep abi prog s) →
      (heapView arch prog s).Le (heapView arch prog s'))) ∧
  -- The row's own effect, then signal arrival. A row that moves the mailbox itself
  -- (`ownsMailbox`: the receive rows) fetches inside its `holds`, so the arrivals here are the
  -- other rows' only.
  ∃ w₁, RowSem.holds arch abi prog runtime row.sem s tr w₁ s' ∧
    (if row.mayExhaust = true ∧ row.sem.ownsMailbox = false then
      ∃ msgs exit, signals runtime w₁ s.proc.pid msgs exit s'.proc.world ∧
        ArgsRepr (heapView arch prog s') (s'.proc.mailbox.drop s.proc.mailbox.length)
          (msgs.map (·.2)) ∧
        s.proc.mailbox.length ≤ s'.proc.mailbox.length ∧
        -- The mailbox's bookkeeping moves only by the kept arrivals, each on its lane.
        s'.proc.mbox.ctl = (s.proc.mbox.arrive (s'.proc.mailbox.drop s.proc.mailbox.length)
          (msgs.map (·.1))).ctl ∧
        s'.proc.pendingExit = (s.proc.pendingExit.orElse fun _ => exit)
    else
      -- (A receive row states its own mailbox and pending exit in `holds`.)
      s'.proc.world = w₁ ∧
        (row.sem.ownsMailbox = false →
          s'.proc.mailbox = s.proc.mailbox ∧ s'.proc.mbox.ctl = s.proc.mbox.ctl ∧
            s'.proc.pendingExit = s.proc.pendingExit)) ∧
    -- The pid is kept; a pending exit is set only by an exit fetched through `signals` (the
    -- receive rows fetch in `holds`).
    (s'.proc.pid = s.proc.pid ∧ ((s'.proc.pendingExit = s.proc.pendingExit ∨
      ∃ w msgs e w', signals runtime w s.proc.pid msgs (some e) w' ∧
        s'.proc.pendingExit = s.proc.pendingExit.orElse fun _ => some e) ∧
      -- **The per-row exit clause** (THUNK-RETURN / ENV-END v4 P1-2; R-RT-FETCH; lifts
      -- `NO-EXIT-SIGNAL`): a row other than `RecvPeek` that returns to compiled code returns with
      -- no exit pending if none was pending at the call. An exit fetched during the call (or a
      -- `max_heap_size` kill of a collection in it) ends the process inside the call, which is
      -- then no successor (`MachEv.Killed`): `beamrt_yield` resumes through `prepare_slice`
      -- (`scheduler.rs:2319-2343`: `fetch_signals`, a pending exit `finalize`d, system tasks, a
      -- second check; its suspend-time collection is checked there too) or in place
      -- (`:2400-2411`, only with nothing pending, inbound, wanted or queued); the call-site
      -- collections check right after (`exports.rs:1554-1557` apply, `:907-910` `gc_alloc`,
      -- `prim.rs:1701-1704`); the grow thunk's own `system_limit` exits at once
      -- (`exports.rs:976-987`); the BIF bodies allocate in heap fragments (`heap.rs:1453`, no
      -- collection) and `run_bif_xregs` returns without a pending check, so for `bifDirect` /
      -- `applyMfa` it rests on the admission condition that no admitted builtin fetches signals
      -- and then returns (RT-COLLECT-CONTRACT's THUNK-RETURN-EXIT text lists the ones that do);
      -- Every call that fetches checks `pending_exit` before returning (#2649: `recv_peek_impl`
      -- on `prio_hint != 0`, `marker_reserve_impl`, `OP_RECV_MARKER_RESERVE`), and the
      -- `prio_hint == 0` fast path of `beamrt_recv_peek_thunk` fetches nothing, so every row
      -- preserves `pendingExit = none`.
      (s.proc.pendingExit = none → s'.proc.pendingExit = none))) ∧
    -- The runtime never places the young generation over the stack or `ctx`.
    (Separated arch abi s → Separated arch abi s') ∧
    -- The heap outside the young generation stays in memory and separated (R-RT-SEPARATED).
    -- Taken together: a row keeps the old words in memory because they lie apart from what it writes.
    -- Guarded for a row that writes or roots the buffer (`AbiRow.TouchesBuf`, `XEXTRA-GUARD-SCOPE`):
    -- its words are apart from the heap only under `XExtraSep`.
    ((row.TouchesBuf abi s.m → XExtraSep abi prog s) →
      OffInMem prog s ∧ OffSeparated abi prog s → OffInMem prog s' ∧ OffSeparated abi prog s') ∧
    -- The off-heap binaries stay in memory and separated (R-RT-SEPARATED, MACHEV-BINS-IN-MEM).
    ((row.TouchesBuf abi s.m → XExtraSep abi prog s) →
      BinsInMem s ∧ BinsSeparated abi s → BinsInMem s' ∧ BinsSeparated abi s') ∧
    -- The overflow x registers (nparams item 3): written by the row (`bufWrites`), relocated as
    -- roots, or unchanged; and the buffer stays where it is and apart (`XExtraSep`).
    (XExtraPlaced abi s → ∀ j, j < xExtraCap abi → row.bufWrites j = false →
      xExtraWord abi s' j = xExtraWord abi s j ∨
        (row.collects = true ∧ j < row.liveX s.m - abi.xRegs)) ∧
    (XExtraSep abi prog s ∧ BinsSeparated abi s → XExtraSep abi prog s') ∧
    (XExtraPlaced abi s → XExtraPlaced abi s') ∧
    -- A row keeps the heap register word-aligned (R-RT-SEPARATED, HEAP-ALIGN).
    HeapAlignKept arch s s'

/-- **VIEW-PIN across a non-collecting row** (R-RT-NC-VIEW): the heap view only grows. -/
theorem RowSat.viewLe_of_nc {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {signals : Runtime W → W → EntityId → List (Bool × FullVal) → Option FullVal → W → Prop} {row : AbiRow} {s : State W}
    {tr : Trace} {s' : State W} (h : RowSat arch abi prog runtime signals row s tr s')
    (nc : row.collects = false) (hbuf : row.TouchesBuf abi s.m → XExtraSep abi prog s) :
    (heapView arch prog s).Le (heapView arch prog s') := by
  unfold RowSat at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hif, -⟩ := h
  rw [nc, if_neg Bool.false_ne_true] at hif
  exact hif.2.2.2.2.2.2 hbuf

/-- **The call-site premise** (design §3): SP inside the mapped stack `[stackLo, stackTop]` (not
`stack_limit`: a leaf that elides its stack check may run below it, R-STACK) and aligned
(`Arch.callAlign`),
`ctx` in its register, the frame established (except for `grow`; a frameless function never emits
`FrameEnter`), and at a collecting call a StackMap row for this site and every caller. Same
definition as V5's `failStopAt`. -/
def CallSiteOk (arch : Arch) (_abi : Abi) (prog : Prog) (row : AbiRow) (c : Callee)
    (s : State W) : Prop :=
  s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat ∧
  (s.m.regs arch.spReg).toNat ≤ s.stackTop.toNat ∧
  (s.m.regs arch.spReg).toNat % arch.callAlign c = 0 ∧
  s.m.regs arch.ctxReg = s.proc.ctxAddr ∧
  (match c with | .grow => True | _ => s.entered = true ∨ prog.frameSize s.func = 0) ∧
  (row.collects = true →
    (prog.stackRoots s.func (s.m.pc + 1)).isSome ∧
    ∀ fr ∈ s.frames, (prog.stackRoots fr.func fr.retOp).isSome)

/-- The write of op `j` of `ops`, if it writes memory, leaves the `ctx` heap-limit word of `s` as
it was, run from `s`'s machine state. The local ops that write memory are `Store` and, on x86-64
with `divCfg.save`, `DivRem` (the expansion's `push rax; push rdx`); every other local step keeps
the memory (`MachStep.mem_eq_of_not_write`). -/
def WriteKeptAt (abi : Abi) (s : State W) (ops : List mach.MachOp) (j : Nat) : Prop :=
  (∀ r b off, ops[j]? = some (.Store r b off) →
    (s.m.store64 r.val b.val off).mem.read64
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)) =
      s.m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit))) ∧
  (∀ rem, ops[j]? = some (.DivRem rem) →
    (s.m.divRem rem).mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)) =
      s.m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)))

/-- **The heap-limit word at the next write**: the first op at or after the pc that is not a
`Label` (`nextNonLabel`; the first hop's block `Label* op`) keeps the `ctx` heap-limit word if it
writes memory (`HeapLimitKept`, the premise of `localOp`). `Label` steps change neither the
registers nor the memory, so the write is the one run from `s`'s machine state (lead ruling
12-12 07:43, L1). Non-local edges that write the stack (`callFunc`, `frameEnter`, ...) are not
`localOp` and need no such fact: the stack is apart from `ctx` (`Separated`). -/
def StoreKept (abi : Abi) (prog : Prog) (s : State W) : Prop :=
  ∀ ops, prog.funcs[s.func]? = some ops → WriteKeptAt abi s ops (nextNonLabel ops s.m.pc)

/-- **The entry return address at the next top-level return**: when the first op at or after the
pc that is not a `Label` returns from the entry activation (a `Ret`, or a tail jump to `beamc_xret`
when `beamc_xret` is no function entry) with no caller frame, the return address is the boot one
(`raOf = entryRet`, the premise of the `retTop` / `xretTop` edges). `Label` steps keep the
registers and the memory. The source side's fact that the return steps (lead ruling 12-12 08:53):
local stores do not overwrite the entry return address slot. -/
def RetKept (arch : Arch) (prog : Prog) (s : State W) : Prop :=
  ∀ ops, prog.funcs[s.func]? = some ops → s.frames = [] →
    (ops[nextNonLabel ops s.m.pc]? = some .Ret ∨
      ∃ r, ops[nextNonLabel ops s.m.pc]? = some (.TailJmpInd r) ∧ s.m.regs r.val = prog.xret ∧
        prog.funcAt prog.xret = none) →
    raOf arch s.m = prog.entryRet


/-- **Table well-formedness** (design §2), decidable row by row: written slots lie in the
caller's frame below its CSR / LR save area (so never over a save slot or a return address), SP is
not in `regsKept`. -/
def AbiTable.WellFormed (arch : Arch) (prog : Prog) (tbl : AbiTable W) : Prop :=
  (∀ c, arch.spReg ∉ (tbl.row c).regsKept) ∧
  ∀ f pc c, tbl.calleeAt prog f pc = some c → ∀ (m : MState) a, m.pc = pc → Written (tbl.row c) m a →
      (c = .rt .BsStartMatch ∨ c = .rt .BsMatch →
        (arch.arg m 1).toNat % 8 = 0 ∧
        (m.regs arch.spReg).toNat ≤ (arch.arg m 1).toNat ∧
        (arch.arg m 1).toNat + 32 + 8 * ((prog.saved arch f).length + (if arch.lr.isSome then 1 else 0)) ≤
          (m.regs arch.spReg).toNat + prog.frameSize f) →
      (m.regs arch.spReg).toNat ≤ a ∧
      a + 8 + 8 * ((prog.saved arch f).length + (if arch.lr.isSome then 1 else 0)) ≤
        (m.regs arch.spReg).toNat + prog.frameSize f

/-- The `ctx` fields an OSBODY row writes: the common synchronised fields, the x registers `xw`
selects (every one by default), and `writes`. `OSBODY-XREG-WRITES`: a row whose collection keeps
live x registers (`liveX > 0`) names the x registers it really writes, so the others below
`liveX` are roots (`machRoots`) and `Relocated` keeps them. -/
def osBodyWrites (writes : List CtxField) (xw : Nat → Bool := fun _ => true) : CtxField → Bool
  | .savedPc | .savedSp | .heapTop | .heapLimit | .redsLeft => true
  | .xReg i => xw i
  | f => decide (f ∈ writes)

/-- The x registers the packed MFA's row writes (`ApplyMfaPacked`): `x0` only. The loop
collects first, with x registers `0..arity` as roots (`collect_at_call(p, live_x)`,
`exports.rs:1578`), then either returns an x-entry with the arguments in place, runs a builtin
whose result goes to `x_regs[0]` (`run_bif_xregs`), raises (`undef`: `fail` writes no x register): a
collecting row may change an x register it does not write (`RowSat`'s ctx clause), only the roots
below `liveX` are kept. The resolver's paths that rewrite `x[0..)` (`erlang:apply/2,3` unwrapped;
`resolve_unloaded_export`, an `on_load` pending module) are those where this row has no
successor or a certified image never goes (`resolveMfa` excludes `erlang:apply/2,3`;
`certified::gate_on_load_hooks`), see `ABI_ROWSAT.md` OSBODY-XREG-WRITES. `CallRt ApplyMfa` and
`CallRt ApplyFun` do unwrap `erlang:apply/2,3` (`resolveUnwrapped`): their rows write every x register. -/
def xWritesX0 : Nat → Bool := fun i => i == 0

/-- An OSBODY row (R-RT-OSBODY): every register but SP / `ctx` / the CSRs clobbered, the common
`ctx` fields synchronised; the x registers `xw` selects written (every one by default). -/
def osBodyRow (collects mayExit : Bool) (writes : List CtxField) (liveX : MState → Nat)
    (sem : RowSem) (xw : Nat → Bool := fun _ => true) : AbiRow where
  regsKept := []
  collects := collects
  ctxWrites := osBodyWrites writes xw
  writtenSlots _ := []
  liveX := liveX
  mayExit := mayExit
  mayExhaust := true
  resumes := .next
  sem := sem

/-- A row not written yet: no behaviour. -/
def unmodeledRow : AbiRow where
  regsKept := []
  collects := true
  ctxWrites _ := false
  writtenSlots _ := []
  liveX _ := 0
  mayExit := false
  mayExhaust := false
  resumes := .next
  sem := .unmodeled

/-! ## The runtime-entry table (`rt-row-family` v2.1, R1)

One row per runtime entry `MachEv` models, each with its kind (where its behaviour comes from and
what compiled code reads back) and its machine fields. `abiTable` reads its rows from here
(`rowOf ∘ entryOf`), so the table is the single place a row is stated. R2 moves the source of the
table to Rust (`mach_verify::linear::table::RT_ENTRIES`) with this as its checked mirror. -/

/-- The legal row kinds (no product of independent axes: every kind has one interpretation).
`specBool` has no row yet; `specValue` is `BifAdd` / `BifSub`'s (`RowSem.arith`), `specSign` `BifCmp`'s
(`RowSem.termCmp`), `resolver` is `MakeFun` / `ApplyFun`'s. -/
inductive RtKind where
  /-- A BIF through `CallBifDirect`: `bifStep`, the result in `retReg` or an exception. -/
  | oracleValue
  /-- A BIF or an export through `ApplyMfaPacked`: `bifStep` with the result in `x0` and `xret`
  returned, or `0` with an exception; else the export's x-entry. -/
  | oracleXRet
  /-- The Lean specification's value (`Prim.eval`, `FullPrim` arithmetic). -/
  | specValue
  /-- The Lean specification's boolean (branch-only `Prim`). -/
  | specBool
  /-- The term order's sign (`BifCmp`). -/
  | specSign
  /-- `ApplyMfa` / `ApplyFun` / `MakeFun`: APPLY-CALLEE-AGREE's clause. -/
  | resolver
  | rtYield
  | rtRaise
  | rtGcAlloc
  | rtGrow
  /-- `CallRt Send` (Front C's #1704 row). -/
  | rtSend
  /-- The receive thunks (`RecvPeek` / `recvNext` / `RecvRemove` / `RecvWait`, Front C's #1704
  rows; `rowOf` dispatches on the key, as for `resolver`). -/
  | rtRecv
  /-- The primitive thunk (`CallRt Prim`): the row is the primitive's its descriptor names. -/
  | primDispatch
  /-- Inline binary-match thunks (`CallRt BsStartMatch` / `CallRt BsMatch`, `exports.rs:2285,2299`):
  operate on a frame `BsMatchState` slot. -/
  | rtBs
  deriving DecidableEq

/-- The `Spec*` kinds. -/
def RtKind.isSpec : RtKind → Bool
  | .specValue | .specBool | .specSign => true
  | _ => false

/-- The source-level state footprint, a bit mask over three independent parts (Fable, v2.1). -/
def fpWorld : Nat := 1
def fpProcLocal : Nat := 2
def fpMailbox : Nat := 4

/-- The footprint the certified build admits today (v2.1: Oracle rows do not constrain the world
the oracle returns, so `World` is the certified level as it stands). -/
def certifiedFootprint : Nat := fpWorld

/-- One runtime entry. `rowOf` reads `kind`, `collects`, `ctxWrites` and `mayExit`; in R1
`footprint` and `suspends` are annotations no semantics reads yet (they become the admission
fields in R2). Two of them hold only for today's admitted rows: the dispatch thunks
`CallBifDirect` / `ApplyMfaPacked` say `suspends = false` of themselves: whether a call through
them may switch the process out is the builtin's column (`table.rs` `Admitted.suspends`, `call_suspends`), true for
those that yield part-way, whose fetches meanwhile are the row's `signals`; `Yield` says
`suspends = true` and is admitted by its own clause (`RowSem.yield`, scope S1). -/
structure RtEntry where
  key : Callee
  kind : RtKind
  footprint : Nat
  /-- The entry may collect. -/
  collects : Bool
  /-- The `ctx` fields the entry writes besides OSBODY's common ones (`osBodyWrites`). -/
  ctxWrites : List CtxField
  /-- The entry may switch the process out (EXC_TRAP / EXC_WAIT / EXC_HIBERNATE, a yield). -/
  suspends : Bool
  /-- A pending exit may leave through `exit_helper` on return. -/
  mayExit : Bool
  /-- The certified build may call it (Rust `RtEntry.admitted`, `encode::verify::certified_rt_symbol`);
  only an admitted row must stay within the certified footprint (`rtEntries_ok`). -/
  admitted : Bool

/-- The exception fields. -/
def excFields : List CtxField := [.excClass, .excReason, .excTrace]

/-- **The table**, keyed by callee: R-RT-Yield, R-RT-GcAlloc, R-RT-Raise, R-RT-CallBifDirect,
R-RT-XENTRY / ApplyMfaPacked, R-GROW, R-RT-BifCmp. Every other callee has no entry (`unmodeledRow`).

| callee | kind | collects | suspends | mayExit |
|---|---|---|---|---|
| `CallRt Yield` | rtYield | yes (`collect_at_suspend`) | yes | yes (killed while suspended) |
| `CallRt GcAlloc` | rtGcAlloc | yes | no | yes (`exit_helper`) |
| `CallRt Raise` | rtRaise | no | no | no |
| `CallFunc CallBifDirect` | oracleValue | yes (`resolve_mfa_impl`) | no | yes (`:1384`) |
| `CallFunc ApplyMfaPacked` | oracleXRet | yes (`collect_at_call`) | no | yes (`:1384`) |
| `GrowStack` | rtGrow | no | no | no (`grow_stack_impl` reads no pending exit; an exhausted reservation is `StackExit`: `system_limit`, the process ends, the instance continues) |
| `CallRt MakeFun` | resolver | yes (`make_fun_from_x`) | no | yes |
| `CallRt ApplyFun` | resolver | yes (`badarity` builds its tuple) | no | yes |
| `CallRt ApplyMfa` | resolver | yes (`collect_at_call`) | no | yes (`exit_helper`) |
| `CallRt BifCmp` | specSign | no | no | no (`cmp_on_os` returns the comparison word; the comparison allocates nothing and reads no pending exit) |
| `CallRt BifAdd` / `CallRt BifSub` | specValue | no | no | no (`add` / `sub` build on free words only, `alloc_words`; no pending exit is read) |
| `CallRt Send` | rtSend | no | no | no (R-RT-OSBODY, send: no pending exit is read) |
| `CallRt RecvPeek` | rtRecv | no | no | yes (R-RT-MAILBOX, `loop_rec`; `exit_helper`) |
| `CallFunc RecvNext` | rtRecv | no | no | no (R-RT-MAILBOX, `loop_rec_end`) |
| `CallRt RecvRemove` | rtRecv | no | no | no (R-RT-MAILBOX, `remove_message`) |
| `CallRt RecvWait` | rtRecv | yes | yes | yes (`WorldAhead.Ahead.recvWait`, blocking thunk, polls; `exit_helper`) |
| `CallRt Prim` | primDispatch | yes (`prim_impl`, before `GetException`; the bound over the primitives of `RowSem.prim`) | no | yes (`exit_helper` after that collection) | -/
def entryOf : Callee → Option RtEntry
  | .rt .Yield => some ⟨.rt .Yield, .rtYield, 0, true, [], true, true, true⟩
  | .rt .GcAlloc => some ⟨.rt .GcAlloc, .rtGcAlloc, 0, true, [], false, true, true⟩
  | .rt .Raise => some ⟨.rt .Raise, .rtRaise, 0, false, excFields, false, false, true⟩
  | .thunk .bifDirect =>
    some ⟨.thunk .bifDirect, .oracleValue, fpWorld, true, excFields, false, true, true⟩
  | .thunk .applyMfaPacked =>
    some ⟨.thunk .applyMfaPacked, .oracleXRet, fpWorld, true, excFields, false, true, true⟩
  | .grow => some ⟨.grow, .rtGrow, 0, false, [.stackLimit, .savedSp], false, false, true⟩
  -- R-RT-MakeFun / R-RT-ApplyFun (Front B, #1631): collects / mayExit / ctxWrites are #1631's row
  -- (`osBodyRow true true [] / excFields`). The columns #1631 did not state: kind `resolver` (both
  -- return through the resolver selectors `sel_make_fun` / `sel_dyn_call`, README rows); footprint 0
  -- for MakeFun (it builds on the caller's heap: no source state beyond the heap, which is
  -- `collects`), the world for ApplyFun (an export fun runs what `ApplyMfa` does, builtins too); suspends false, the thunk's own value as for ApplyMfaPacked
  -- (`blocking_thunk!` does not trap on a local closure; machev-probe on #1808: 6 MakeFun and 63
  -- ApplyFun calls, every one returned).
  | .rt .MakeFun => some ⟨.rt .MakeFun, .resolver, 0, true, [], false, true, true⟩
  | .rt .ApplyFun => some ⟨.rt .ApplyFun, .resolver, fpWorld, true, excFields, false, true, true⟩
  -- R-RT-ApplyMfa (K2 #1773): the dynamic `M:F(Args)`, the same resolver as `ApplyMfaPacked`
  -- (whose thunk tail-jumps into it), so its columns; kind `resolver` (`sel_dyn_call` /
  -- `sel_dyn_tail`).
  | .rt .ApplyMfa => some ⟨.rt .ApplyMfa, .resolver, fpWorld, true, excFields, false, true, true⟩
  | .rt .BifCmp => some ⟨.rt .BifCmp, .specSign, 0, false, [], false, false, true⟩
  -- R-RT-BifAdd/Sub/Mul: `+`, `-`, `*` on any two terms; admitted on the cut route (ARITH-CALL-RUN).
  | .rt .BifAdd => some ⟨.rt .BifAdd, .specValue, 0, false, excFields, false, false, true⟩
  | .rt .BifSub => some ⟨.rt .BifSub, .specValue, 0, false, excFields, false, false, true⟩
  -- `BifMul` (`beamrt_bif_mul`: `trapping_arith_helper!` / `blocking_thunk!`): traps with `Y_YIELD`
  -- on huge bignums and resumes inside the thunk. Modeled conservatively as collecting and suspending.
  | .rt .BifMul => some ⟨.rt .BifMul, .specValue, 0, true, excFields, true, false, true⟩
  -- The send row (Front C #1704; R-RT-SEND) and the receive rows (R-RT-MAILBOX), which are not admitted (CUT-UNADMITTED-ROWS).
  | .rt .Send => some ⟨.rt .Send, .rtSend, fpWorld, false, excFields, false, false, true⟩
  | .rt .RecvPeek => some ⟨.rt .RecvPeek, .rtRecv, fpMailbox, false, [], false, true, false⟩
  | .thunk .recvNext => some ⟨.thunk .recvNext, .rtRecv, fpMailbox, false, [], false, false, false⟩
  | .rt .RecvRemove => some ⟨.rt .RecvRemove, .rtRecv, fpMailbox, false, [], false, false, false⟩
  | .rt .RecvWait => some ⟨.rt .RecvWait, .rtRecv, fpMailbox, true, [], true, true, false⟩
  -- R-RT-GetException / R-RT-ReRaise: one thunk, one row, the bound of the two.
  | .rt .Prim => some ⟨.rt .Prim, .primDispatch, fpWorld, true, excFields, false, true, true⟩
  -- Inline binary matching (Front C `bs_match` PR 1; SF PR #2522; kept `admitted: false` until
  -- PR 3 tightens `RowSem` post-state and wires `RtOutBs`, `CutRtOps`, and `CertifiedRtCalls`).
  | .rt .BsStartMatch => some ⟨.rt .BsStartMatch, .rtBs, 0, false, [], false, false, false⟩
  | .rt .BsMatch => some ⟨.rt .BsMatch, .rtBs, 0, true, [], false, false, false⟩
  | _ => none

/-- The table as a list (the mirror the Rust table is checked against row by row). -/
def rtEntries : List RtEntry :=
  [.rt .Yield, .rt .GcAlloc, .rt .Raise, .thunk .bifDirect, .thunk .applyMfaPacked, .grow,
    .rt .MakeFun, .rt .ApplyFun, .rt .ApplyMfa, .rt .BifCmp, .rt .BifAdd, .rt .BifSub, .rt .BifMul, .rt .Send, .rt .RecvPeek, .thunk .recvNext,
    .rt .RecvRemove, .rt .RecvWait, .rt .Prim, .rt .BsStartMatch, .rt .BsMatch].filterMap entryOf

/-- **The row of an entry**: the kind gives the interpretation (`RowSem`), the entry its machine
fields; for `resolver` the key does (`MakeFun` → `.makeFun`, `ApplyFun` → `.applyFun`, `ApplyMfa` →
`.applyMfa .terms`, any other resolver key → `unmodeledRow`). `liveX`: Yield / GcAlloc / Raise
read no x register (`0`; GcAlloc sets them to NIL before a collection). `ApplyMfaPacked`,
`ApplyMfa` and `ApplyFun` may collect in the MFA loop with the arguments live
(`collect_at_call(p, live_x)`, `exports.rs:1578`, `live_x` the arity): `liveX` is the packed arity,
the dynamic call's `Arity` (`arch.arg 3`) and `ApplyFun`'s `Arity` (`arch.arg 2`), whose part past
`xRegs` is `x_extra` (`Relocated`'s buffer conjunct). An MFA arity `≥ xMax` is `undef` before the
collection (`exports.rs:1565`, `RowSem.applyMfa`): nothing is relocated there. `ApplyFun` also writes the
captures `x[Arity..Arity+nfree)` (`Process::set_x`), past `xRegs` into `x_extra`: `bufWrites` is
every buffer word (the precise range is `RowSem.applyFun`'s). `CallRt ApplyMfa` writes every x register and buffer
word: `erlang:apply/2,3` unwrapped stores its argument list there (`Process::set_x`; `resolveUnwrapped`). -/
def rowOf (arch : Arch) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Option RtEntry → AbiRow
  | none => unmodeledRow
  | some e =>
    match e.kind with
    | .rtGrow =>
      { regsKept := arch.growKeeps, collects := e.collects,
        ctxWrites := fun f => decide (f ∈ e.ctxWrites),
        writtenSlots := fun _ => [], liveX := fun _ => 0, mayExit := e.mayExit, mayExhaust := true,
        resumes := .next, sem := .grow }
    | .rtYield => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .yield
    | .rtGcAlloc => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .gcAlloc
    | .rtRaise => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .raise
    | .oracleValue => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .bifDirect
    | .oracleXRet =>
      osBodyRow e.collects e.mayExit e.ctxWrites
        (fun m => ((unpack (arch.arg m 1)).map (·.2.2)).getD 0) (.applyMfa (.packed unpack) exportOf)
        xWritesX0
    | .resolver =>
      match e.key with
      | .rt .MakeFun => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .makeFun
      | .rt .ApplyFun =>
        -- every x register and buffer word, as the dynamic `ApplyMfa` below
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun m => (arch.arg m 2).toNat)
            (.applyFun exportOf) with bufWrites := fun _ => true }
      | .rt .ApplyMfa =>
        -- every x register and buffer word: `erlang:apply/2,3` unwrapped stores the argument list there
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun m => (arch.arg m 3).toNat)
            (.applyMfa .terms exportOf) with bufWrites := fun _ => true }
      | _ => unmodeledRow
    -- BifCmp keeps the pinned heap-top and reductions registers (BIFCMP-ROW-TRUSTED (b)): the
    -- fast path of `beamrt_bif_cmp_thunk` does not touch them (`asm_ctx.rs:1816-2347`, x86-64;
    -- `:2350-2845`, AArch64) and the slow path `cmp_on_os` (`:1678-`) stores them into the context
    -- and reloads them; `bif_cmp_thunk_preserves_gp_and_fp_sentinels_across_fast_and_slow_paths`
    -- (`asm_ctx.rs:4580`) tests it.
    | .specSign => { osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .termCmp with
        regsKept := [arch.heapReg, arch.redsReg] }
    | .rtSend => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .send
    -- `liveX = 0`: `GetException` reads no x register (`nargs = 0`); `ReRaise` never collects.
    | .primDispatch => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .prim
    -- `recv_next` / `recv_remove` neither allocate nor fetch: no exhaustion, no exit.
    | .rtRecv =>
      match e.key with
      | .rt .RecvPeek => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .recvPeek
      | .thunk .recvNext =>
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .recvNext with mayExhaust := false }
      | .rt .RecvRemove =>
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .recvRemove with mayExhaust := false }
      | .rt .RecvWait =>
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .recvWait with resumes := .poll }
      | _ => unmodeledRow
    | .specValue =>
      match e.key with
      | .rt .BifAdd => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) (.arith .add)
      | .rt .BifSub => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) (.arith .sub)
      | .rt .BifMul => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) (.arith .mul)
      | _ => unmodeledRow
    | .specBool => unmodeledRow
    | .rtBs =>
      match e.key with
      | .rt .BsStartMatch =>
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .bsStartMatch with
          writtenSlots := fun m => [(arch.arg m 1, 32)] }
      | .rt .BsMatch =>
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .bsMatch with
          writtenSlots := fun m => [(arch.arg m 1, 32)] }
      | _ => unmodeledRow

/-- **The concrete table**: every row is `rowOf` of its entry (`entryOf`). Signals are the
runtime's fetches (`Runtime.Fetches`, R-RT-FETCH). -/
def abiTable (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : AbiTable W where
  thunkOf := thunkOf
  signals runtime w pid msgs exit w' := runtime.Fetches pid w msgs exit w'
  row c := rowOf arch unpack exportOf (entryOf c)

/-- `BifCmp`'s row does not collect (the `bifCmpNoCollect` premise of the F0 chain lemmas,
`Sim/F0/Chain.lean`). -/
theorem abiTable_bifCmp_noCollect {arch : Arch} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .BifCmp)).collects = false := rfl

/-- Every entry is in the list, under its own key (so `rtEntries_ok` covers every row). -/
theorem entryOf_mem {c : Callee} {e : RtEntry} (h : entryOf c = some e) :
    e ∈ rtEntries ∧ e.key = c := by
  rcases c with sym | k | _
  · cases sym <;> simp [entryOf] at h <;> subst h <;> simp [rtEntries, entryOf]
  · cases k <;> simp [entryOf] at h <;> subst h <;> simp [rtEntries, entryOf]
  · simp [entryOf] at h; subst h; simp [rtEntries, entryOf]

/-- Every admitted entry's footprint is within the certified one (a row in the model before it is
admitted, the receive rows' `fpMailbox`, need not be), and a `Spec` kind does not suspend
(Fable, v2.1). Not in the headline closure (`abiTable` reads only `rowOf` / `entryOf`): a check of
the table, not part of the statement. -/
theorem rtEntries_ok : ∀ e ∈ rtEntries, (e.admitted = true → e.footprint &&& certifiedFootprint = e.footprint) ∧
    (e.kind.isSpec = true → e.suspends = false ∨ e.key = .rt .BifMul) := by
  intro e he
  simp only [rtEntries, List.filterMap_cons, List.filterMap_nil, entryOf, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by decide, ?_⟩
    first
    | exact fun _ => .inl rfl
    | exact fun _ => .inr rfl
    | exact fun h => by cases h

/-- **Only `ApplyFun` writes or roots the overflow buffer** (tripwire, Fable on the nparams item 3
statement; `XEXTRA-GUARD-SCOPE` closed by the write-buffer PR, L1): every row of `abiTable` but
`ApplyFun` (which writes the captures `x[Arity..)` and roots its arguments in its MFA loop),
`ApplyMfaPacked` and the dynamic `CallRt ApplyMfa` (which root their arguments, `x_extra` past
`xRegs`; the latter also writes there the argument list of an `erlang:apply/2,3` it unwraps) has no
buffer writes and `liveX = 0`. `RowSat`'s clauses a buffer write can break are guarded by `XExtraSep`; a new row
that writes or roots the buffer breaks this theorem, and its PR must check those guards. -/
theorem abiTable_noBuffer_except (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (c : Callee) (m : MState) (j : Nat)
    (hf : c ≠ .rt .ApplyFun) (hm : c ≠ .thunk .applyMfaPacked) (ha : c ≠ .rt .ApplyMfa) :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row c).bufWrites j = false ∧
      ((abiTable (W := W) arch thunkOf unpack exportOf).row c).liveX m = 0 := by
  rcases c with sym | k | _ <;> (try cases sym) <;> (try cases k) <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd rfl hf | exact absurd rfl hm | exact absurd rfl ha

/-- The BIF requests a program's rows admit (`F0Builtin` by the linked atom names): the
admission set `FETCH-LOCAL` is stated over (R2b-a's column
`beamc_core::mach_verify::linear::table::Admitted::fetch_local`, pending K2's #1713). -/
def Prog.f0Adm (prog : Prog) : Nat → Nat → Nat → Prop :=
  fun m f a => F0Builtin (prog.atomName m) (prog.atomName f) a

/-- The admission set by a linked atom table (the headline's: the loader's names). -/
def linkF0Adm (names : List String) : Nat → Nat → Nat → Prop :=
  fun m f a => F0Builtin (names.getD m "") (names.getD f "") a

theorem Prog.f0Adm_eq_link {prog : Prog} {names : List String}
    (h : ∀ n, prog.atomName n = names.getD n "") : prog.f0Adm = linkF0Adm names := by
  funext m f a; simp only [Prog.f0Adm, linkF0Adm, h]


/-- **An argument row's call moves no fetched exit** (`F0ArgCall`, `ARG_ADMITTED`;
`SCOPE-LANDING-PENDING`, `TCB-ORACLE`): when it returns or raises, the process holds the fetched exit
it held before. `Runtime.ArrivalsOk.bifKeepsExit` says this of the builtins admitted by name and is
false of `process_flag/2` as a whole (`max_heap_size`), so the calls the argument rows admit are
stated apart, by their arguments, as `F0ArgFetchLocal` did for
`FETCH-LOCAL`. It covers the 8 rows of `f0ArgBuiltins` and no other: whoever adds a row checks it
again. Not in the headline's premises; `landing_alive_x86` and `landing_alive_x86_cut` take it.
`atomName` reads the loaded atom table. -/
def F0ArgKeepsExit (atomName : Nat → String) (runtime : Runtime W) : Prop :=
  ∀ self w callerMod modAtom funAtom args,
    F0ArgCall atomName self (atomName modAtom) (atomName funAtom) args →
    runtime.fetchedExit (runtime.bifStep w callerMod modAtom funAtom args).2.1 =
      runtime.fetchedExit w

/-- `ApplyMfaPacked` writes no buffer word either (its liveX is the packed arity). -/
theorem abiTable_applyMfaPacked_noBufWrite (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (j : Nat) :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .applyMfaPacked)).bufWrites j =
      false := rfl

/-- **A collecting row with live x registers writes none of them but `x0`** (tripwire for
`OSBODY-XREG-WRITES`, `SPEC_MISMATCH.jsonl`): every collecting row that writes an x register
`i > 0` (`osBodyWrites`, by default every one) has `liveX = 0`, so a live x register `0 < i <
liveX` of a collecting row is a root (`machRoots`) and `Relocated` keeps it. Today the collecting
row with `liveX > 0` is `ApplyMfaPacked` (the packed arity),
writing `x0` only (`xWritesX0`), besides the exceptions `CallRt ApplyMfa` and `CallRt ApplyFun` (`Arity`): they unwrap
`erlang:apply/2,3`, which stores the argument list in the x registers, so they count them all
written. What their callee reads there is stated by `RowSem.applyMfa` / `applyFun` itself, not by the frame: the
arguments kept at an export (`resolveMfa`), the list's elements at an export or a local fun it
unwraps to (`resolveVals`, `resolveLocal`). A row that gives a collecting row live x registers while still
counting them written breaks this theorem, and its PR names the x registers the row really
writes. Proved per row, independently of `abiTable_noBuffer`. -/
theorem abiTable_collect_xWrites (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (c : Callee) (m : MState) (i : Nat)
    (hc : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).collects = true)
    (hi : 0 < i) (ha : c ≠ .rt .ApplyMfa) (hf : c ≠ .rt .ApplyFun)
    (hw : ((abiTable (W := W) arch thunkOf unpack exportOf).row c).ctxWrites (.xReg i) = true) :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row c).liveX m = 0 := by
  rcases c with sym | k | _ <;> (try cases sym) <;> (try cases k) <;>
    first
    | rfl
    | exact absurd rfl ha
    | exact absurd rfl hf
    | (exfalso; revert hc; decide)
    | (exfalso; revert hw
       show xWritesX0 i = true → False
       simp only [xWritesX0, beq_iff_eq]; omega)

/-- The frame-size premise every function satisfies (`mach_verify` checks it): a nonzero frame
holds all saved CSR slots (and the AArch64 LR slot), fits in 31 bits and keeps SP 16-aligned. -/
def Prog.FrameFits (arch : Arch) (prog : Prog) : Prop :=
  ∀ f, prog.frameSize f = 0 ∨
    (8 * ((prog.saved arch f).length + (if arch.lr.isSome then 1 else 0)) ≤ prog.frameSize f ∧
      prog.frameSize f < 2 ^ 31)

/-- A function's entry state: op 0 of the function, empty ghost stack, frame not yet entered,
the boot return address in place, `ctx` in its register, no pending exit; SP inside the mapped
stack, entry-aligned (a call's SP plus its pushed return address is 16-aligned), and
`stack_limit` between the guard above `stackLo` and SP (R-STACK; supplied by the boot trampoline,
R-RT-BOOT-RET), and the young generation separated from the stack and `ctx` (`Separated`). The
entry template starts here, at boot (`Init`) and after a tail call (`Sim/F0/TailDirect.lean`). -/
def EntryInit (arch : Arch) (abi : Abi) (prog : Prog) (f : Nat) (s : State W) : Prop :=
  s.func = f ∧ s.m.pc = 0 ∧ s.frames = [] ∧ s.outcome = .running ∧ s.entered = false ∧
  raOf arch s.m = prog.entryRet ∧ s.m.env = prog.consts f ∧
  s.m.regs arch.ctxReg = s.proc.ctxAddr ∧ s.proc.pendingExit = none ∧
  2 ^ 31 + 64 ≤ s.stackLo.toNat ∧ s.stackLo.toNat ≤ (s.m.regs arch.spReg).toNat ∧
  (s.m.regs arch.spReg).toNat + arch.raPush ≤ s.stackTop.toNat ∧
  ((s.m.regs arch.spReg).toNat + arch.raPush) % 16 = 0 ∧
  s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s .stackLimit).toNat ∧
  (ctxWord abi s .stackLimit).toNat ≤ (s.m.regs arch.spReg).toNat ∧
  Separated arch abi s

/-- A run's initial state (boot): a function's entry state (`EntryInit`) whose heap outside the
young generation and the off-heap binaries are in memory and separated (`OffInMem`,
`OffSeparated`, `BinsInMem`, `BinsSeparated`; R-RT-SEPARATED, supplied by the loader and the boot
trampoline). These facts are taken here, once; every runtime row keeps them (`RowSat`). The flat
shape extends `EntryInit` by four conjuncts at the end. -/
def Init (arch : Arch) (abi : Abi) (prog : Prog) (f : Nat) (s : State W) : Prop :=
  s.func = f ∧ s.m.pc = 0 ∧ s.frames = [] ∧ s.outcome = .running ∧ s.entered = false ∧
  raOf arch s.m = prog.entryRet ∧ s.m.env = prog.consts f ∧
  s.m.regs arch.ctxReg = s.proc.ctxAddr ∧ s.proc.pendingExit = none ∧
  2 ^ 31 + 64 ≤ s.stackLo.toNat ∧ s.stackLo.toNat ≤ (s.m.regs arch.spReg).toNat ∧
  (s.m.regs arch.spReg).toNat + arch.raPush ≤ s.stackTop.toNat ∧
  ((s.m.regs arch.spReg).toNat + arch.raPush) % 16 = 0 ∧
  s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s .stackLimit).toNat ∧
  (ctxWord abi s .stackLimit).toNat ≤ (s.m.regs arch.spReg).toNat ∧
  Separated arch abi s ∧ OffInMem prog s ∧ OffSeparated abi prog s ∧
  BinsInMem s ∧ BinsSeparated abi s ∧ XExtraSep abi prog s

/-- The boot state is a function's entry state. -/
theorem Init.entry {arch : Arch} {abi : Abi} {prog : Prog} {f : Nat} {s : State W}
    (init : Init arch abi prog f s) : EntryInit arch abi prog f s := by
  obtain ⟨a, b, c, d, e, g, h, i, j, k, l, m, n, o, p, sep, -, -, -, -⟩ := init
  exact ⟨a, b, c, d, e, g, h, i, j, k, l, m, n, o, p, sep⟩

/-- **A blocked poll satisfies the receive-wait row** (a term, or none: argument 1 is `THE_NON_VALUE`,
`timeout_ms` `-1`): with no pending exit, a poll whose look finds
nothing, in a wait that has begun and to which nothing new came, a timeout other than `0` and no answer
"timed out", the row's poll edge exists, back at the call site with the scheduler event and the world
moved on, the arguments and the mailbox as they were: the machine counterpart of
`Spec.waitTimeout`'s `.blocked [.evYield] next`, which `resumeStep` re-steps. -/
theorem recvWait_blocked (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    {s : State W} {duration : Option Nat} {w₁ : W}
    (timeout : arch.arg s.m 1 = theNonValue ∧ duration = none ∨
      ∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv ∧
        duration = (FullMachine.timeoutValue runtime tv).join)
    {start : Nat} (begun : s.proc.mbox.since = some start) (quiet : ¬ start < s.proc.mbox.nextMessage)
    (positive : duration ≠ some 0)
    (noExit : s.proc.pendingExit = none)
    (looked : runtime.look s.proc.world s.proc.pid = some ([], w₁))
    (waits : ∀ ms, runtime.expired w₁ s.proc.pid ms = false) :
    RowSem.holds arch abi prog runtime .recvWait s [.evYield] w₁
      { s with m := { s.m with flags := none, mulOverflow := none, xflags := none } } := by
  refine ⟨duration, ?_, ?_⟩
  · rcases timeout with h | ⟨tv, h, ht⟩
    · exact .inl h
    · exact .inr (.inl ⟨tv, h, ht⟩)
  · refine ⟨[], s.proc.world, [], .done _, .nil, noExit, noExit, ?_⟩
    have running : duration.any (runtime.expired w₁ s.proc.pid) = false := by cases duration <;> simp [waits]
    simp only [List.map_nil, MailboxW.arrive_nil, begun, reduceCtorEq, Option.any_some, quiet, decide_false,
      Bool.false_eq_true, if_false, positive, running, looked]
    exact ⟨trivial, trivial, trivial, trivial, trivial, fun _ => by simp [Arch.arg]⟩

end MachEv

open MachEv in
/-- A local step leaves the `ctx` heap-limit word as it was. Only the runtime (in a runtime
call) moves the heap limit; a local op that would change it has no `MachEv` edge (lead ruling
12-12 06:35 (a)). This is not a runtime guard: native code would run such a store. The SSA →
`MachEv` hop's progress proves no such store occurs (every store's address is a heap, stack or
other `ctx` word; no production template writes `CTX_OFF_HEAP_LIMIT`, `abi.rs:105`). -/
def HeapLimitKept {W : Type} (abi : Abi) (s : State W) (m' : MState) : Prop :=
  m'.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit)) =
    s.m.mem.read64 (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff .heapLimit))

open MachEv in
/-- A step that keeps the memory keeps the heap-limit word. -/
theorem HeapLimitKept.of_mem {W : Type} {abi : Abi} {s : State W} {m' : MState}
    (h : m'.mem = s.m.mem) : HeapLimitKept abi s m' := by
  unfold HeapLimitKept; rw [h]

open MachEv in
/-- What a dense jump-table dispatch leaves (`MachEvStep.jumpTable`): the op at the target label
`k`, the memory, the constants and every register but `s0` (`arch.xScratch`) and the dispatch
register `r` kept; `s0`, `r` and the flag state anything. -/
def JumpTablePost (arch : Arch) (r k : Nat) (m m' : MState) : Prop :=
  m'.pc = k ∧ m'.mem = m.mem ∧ m'.env = m.env ∧
    ∀ x, x ≠ r → x ≠ arch.xScratch → m'.regs x = m.regs x

open MachEv in
/-- One `MachEv` edge. Every edge starts from a `running` state. -/
inductive MachEvStep {W : Type} (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W)
    (runtime : Runtime W) : State W → Trace → State W → Prop where
  /-- Local ops: `MachStep` in the current function. -/
  | localOp {s ops m'} : s.outcome = .running → prog.funcs[s.func]? = some ops →
      MachStep ops s.m m' → HeapLimitKept abi s m' →
      MachEvStep arch abi prog tbl runtime s [] { s with m := m' }
  /-- **The runtime-call edge**: the step satisfies its row, at a call site that satisfies
  `CallSiteOk`. -/
  | rtCall {s c tr s'} : s.outcome = .running → tbl.calleeAt prog s.func s.m.pc = some c →
      CallSiteOk arch abi prog (tbl.row c) c s →
      RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s' →
      MachEvStep arch abi prog tbl runtime s tr s'
  /-- A call to a function: the return address goes below SP, which must stay at or above
  `stackLo` (lead ruling 12-12 10:05, as `frameEnter`'s room); otherwise no edge (stuck). -/
  | callFunc {s f sp m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallFunc f sp) → tbl.thunkOf f.val = none →
      f.val < prog.funcs.length →
      s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat →
      CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f.val) m' →
      MachEvStep arch abi prog tbl runtime s []
        { s with m := m', func := f.val, entered := false,
                 frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames }
  | callInd {s r sp f m₁ m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallInd r sp) → prog.funcAt (s.m.regs r.val) = some f →
      f < prog.funcs.length →
      s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat →
      CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f) m₁ →
      XEntryPost arch abi s.proc.ctxAddr (ctxWord abi s .xExtra) (fun i => xWord abi s i)
        (prog.nparams f) m₁ m' →
      MachEvStep arch abi prog tbl runtime s []
        { s with m := m', func := f, entered := false,
                 frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames }
  /-- `Ret` to the caller: SP back at the callee's entry SP and the physical return address equal
  to the frame's. -/
  | ret {s fr rest m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some .Ret → s.frames = fr :: rest →
      s.m.regs arch.spReg = fr.sp → raOf arch s.m = prog.retAddr fr.func fr.retOp →
      RetPost arch s.m (prog.consts fr.func) fr.retOp m' →
      MachEvStep arch abi prog tbl runtime s []
        { s with m := m', func := fr.func, frames := rest, entered := true }
  /-- `Ret` from the entry function, to the boot trampoline (R-RT-BOOT-RET). -/
  | retTop {s} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some .Ret → s.frames = [] → raOf arch s.m = prog.entryRet →
      MachEvStep arch abi prog tbl runtime s [] { s with outcome := .returned (s.m.regs arch.retReg) }
  | tailFunc {s f m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.TailJmpFunc f) → tbl.thunkOf f.val = none →
      f.val < prog.funcs.length →
      TailPost arch s.m (prog.consts f.val) m' →
      MachEvStep arch abi prog tbl runtime s [] { s with m := m', func := f.val, entered := false }
  | tailInd {s r f m₁ m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.TailJmpInd r) → prog.funcAt (s.m.regs r.val) = some f →
      f < prog.funcs.length → TailPost arch s.m (prog.consts f) m₁ →
      XEntryPost arch abi s.proc.ctxAddr (ctxWord abi s .xExtra) (fun i => xWord abi s i)
        (prog.nparams f) m₁ m' →
      MachEvStep arch abi prog tbl runtime s [] { s with m := m', func := f, entered := false }
  /-- A tail jump to `beamc_xret` (R-RT-XENTRY): returns `x_regs[0]` to the caller, as `Ret`. -/
  | xret {s r fr rest m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.TailJmpInd r) → s.m.regs r.val = prog.xret →
      s.frames = fr :: rest →
      s.m.regs arch.spReg = fr.sp → raOf arch s.m = prog.retAddr fr.func fr.retOp →
      RetPost arch (s.m.set arch.retReg (ctxWord abi s (.xReg 0))) (prog.consts fr.func)
        fr.retOp m' →
      MachEvStep arch abi prog tbl runtime s []
        { s with m := m', func := fr.func, frames := rest, entered := true }
  | xretTop {s r} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.TailJmpInd r) → s.m.regs r.val = prog.xret →
      s.frames = [] → raOf arch s.m = prog.entryRet →
      MachEvStep arch abi prog tbl runtime s []
        { s with outcome := .returned (ctxWord abi s (.xReg 0)) }
  /-- A call to `beamc_xret` (R-RT-XENTRY; the T8 resolver's `CallInd cret` after a builtin, which
  returned `beamc_xret` with the result in `x_regs[0]`, E2-APPLYMFA-RESTATE): the call pushes the
  return address (`CallPost`, as `callInd`), and the stub, `mov rax, [r15 + x0]; ret` /
  `ldr x0, [x28, #x0]; ret` (`encode/x86_64.rs:1539`, `encode/aarch64.rs`, the runtime's copy
  `asm_ctx.rs:3981-3993`), loads `x_regs[0]` into the return register and returns to the next op
  (`RetPost`, as `xret`). The frames do not change: the stub runs no function. -/
  | callXret {s r sp m₁ m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallInd r sp) → s.m.regs r.val = prog.xret →
      prog.funcAt prog.xret = none →
      s.stackLo.toNat + arch.raPush ≤ (s.m.regs arch.spReg).toNat →
      CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts s.func) m₁ →
      RetPost arch (m₁.set arch.retReg (ctxWord abi s (.xReg 0))) (prog.consts s.func) (s.m.pc + 1) m' →
      MachEvStep arch abi prog tbl runtime s [] { s with m := m' }
  /-- `FrameEnter 0` / `FrameExit 0` emit nothing. -/
  | frameNop {s frame} : s.outcome = .running →
      (prog.opAt s.func s.m.pc = some (.FrameEnter frame) ∨
        prog.opAt s.func s.m.pc = some (.FrameExit frame)) → frame.val = 0 →
      MachEvStep arch abi prog tbl runtime s [] { s with m := s.m.adv, entered := true }
  | frameEnter {s frame m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.FrameEnter frame) → frame.val ≠ 0 →
      s.stackLo.toNat + frame.val ≤ (s.m.regs arch.spReg).toNat →
      FrameEnterPost arch (prog.saved arch s.func) frame.val s.m m' →
      MachEvStep arch abi prog tbl runtime s [] { s with m := m', entered := true }
  | frameExit {s frame m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.FrameExit frame) → frame.val ≠ 0 →
      FrameExitPost arch (prog.saved arch s.func) frame.val s.m m' →
      MachEvStep arch abi prog tbl runtime s [] { s with m := m' }
  | trap {s} : s.outcome = .running → prog.opAt s.func s.m.pc = some .Trap →
      MachEvStep arch abi prog tbl runtime s [] { s with outcome := .fault }
  /-- **A dense jump-table dispatch** (MACHEV-JUMP-TABLE): `TailJmpInd r` right after the dispatch
  label of a dense table, `r ≠ s0`, jumps to the label `ts[s0]` inside the function. The encoder's
  stub (`emit_jump_table`: x86-64 `lea r, [rip+T]; movsxd s0, [r + 4*s0]; add r, s0; jmp r`,
  AArch64 `adr; ldrsw; add; br`) reads the index `s0` (`arch.xScratch`, `RegInfo.s0`: `R10` / `x17`)
  and leaves `s0`, `r` and the flags anything; every other register and the memory are kept. No
  edge for an index out of range, no trusted premise. The tail-call edges (`tailInd` / `xret` /
  `xretTop`) are not excluded at a dispatch site: extra edges only add obligations to a proof that
  every edge is covered (tables stay `Uncovered` in the checker), never a behaviour the machine
  must show; the ISA side (Front B's `emit_jump_table` byte lemmas) states the machine's step as
  this edge. -/
  | jumpTable {s r ts l k ops m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.TailJmpInd r) → prog.denseAt s.func s.m.pc = some ts →
      r.val ≠ arch.xScratch → ts[(s.m.regs arch.xScratch).toNat]? = some l →
      prog.funcs[s.func]? = some ops → LabelAt ops l k →
      JumpTablePost arch r.val k s.m m' →
      MachEvStep arch abi prog tbl runtime s [] { s with m := m' }

namespace MachEv

variable {W : Type}

/-- **A running state off the runtime calls takes a `MachEv` step** (lead ruling 12-12 09:29):
at a running state whose op is no runtime call (`tbl.calleeAt prog s.func s.m.pc = none`; the
runtime calls, `CallRt`, `GrowStack` and a `CallFunc` to a native thunk, step by their rows or
end by `Killed`), some edge leaves it. The source side's progress (the SSA → `MachEv` hop);
the first hop builds the native block of that edge. No edge off the runtime calls reads the
runtime, so the fact is stated for every runtime (`MachEvStep.retarget`). -/
def CanStep (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (s : State W) : Prop :=
  s.outcome = .running → tbl.calleeAt prog s.func s.m.pc = none →
    ∀ runtime : Runtime W, ∃ tr s', MachEvStep arch abi prog tbl runtime s tr s'

/-- **No indirect entry** (the narrow build, lead ruling 12-12 12:00): a running state is at no
`CallInd`, and a `TailJmpInd` holds `beamc_xret` (an F0 `tail_mfa` returns through the builtin's
`xret`); so no `MachEv` path from a guarded state enters an x-entry (`callInd` / `tailInd`); nor is such a
`TailJmpInd` a dense table's dispatch (`jumpTable`). -/
def NoIndirect (prog : Prog) (s : State W) : Prop :=
  s.outcome = .running → (∀ r n, prog.opAt s.func s.m.pc ≠ some (.CallInd r n)) ∧
    (∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) → s.m.regs r.val = prog.xret) ∧
    -- nor a dense jump-table dispatch (MACHEV-JUMP-TABLE; the narrow build selects no table, #1348)
    ∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) → prog.denseAt s.func s.m.pc = none

theorem noIndirect_of_op {prog : Prog} {s : State W} {op : mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (h1 : ∀ r n, op ≠ .CallInd r n)
    (h2 : ∀ r, op ≠ .TailJmpInd r) : NoIndirect prog s :=
  fun _ => ⟨fun r n h => h1 r n (Option.some.inj (hop.symm.trans h)),
    fun r h => absurd (Option.some.inj (hop.symm.trans h)) (h2 r),
    fun r h => absurd (Option.some.inj (hop.symm.trans h)) (h2 r)⟩

theorem noIndirect_of_stopped {prog : Prog} {s : State W} (stopped : s.outcome ≠ .running) :
    NoIndirect prog s :=
  fun h => absurd h stopped

/-- **The guard** shared by LV's `guard` (`RankedSimulationRel`) and V5's `failStopAt`
(`FAILSTOP-SCOPE` (b)): at a runtime call, `CallSiteOk` holds for its row; at an op that
writes memory, the heap-limit word is kept (`StoreKept`, lead ruling 12-12 07:31); at a top-level
return, the return address is the boot one (`RetKept`, 08:53); off the runtime calls, a running
state steps (`CanStep`, 09:29). All four are facts the source side
(the SSA → `MachEv` hop) gives about the state's next step, which the first hop needs to build it. -/
def Guard (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (s : State W) : Prop :=
  (∀ c, tbl.calleeAt prog s.func s.m.pc = some c → CallSiteOk arch abi prog (tbl.row c) c s) ∧
    StoreKept abi prog s ∧ RetKept arch prog s ∧ CanStep arch abi prog tbl s ∧ NoIndirect prog s

end MachEv

/-- **An edge off the runtime calls does not read the runtime.** -/
theorem MachEvStep.retarget {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {tbl : MachEv.AbiTable W} {runtime : Runtime W} {s s' : MachEv.State W} {tr : Trace}
    (e : MachEvStep arch abi prog tbl runtime s tr s')
    (hc : tbl.calleeAt prog s.func s.m.pc = none) (runtime' : Runtime W) :
    MachEvStep arch abi prog tbl runtime' s tr s' := by
  cases e with
  | localOp a b c d => exact .localOp a b c d
  | rtCall _ hc' => rw [hc] at hc'; cases hc'
  | callFunc a b c d e g => exact .callFunc a b c d e g
  | callInd a b c d e g h => exact .callInd a b c d e g h
  | ret a b c d e f => exact .ret a b c d e f
  | retTop a b c d => exact .retTop a b c d
  | tailFunc a b c d e => exact .tailFunc a b c d e
  | tailInd a b c d e g => exact .tailInd a b c d e g
  | xret a b c d e f g => exact .xret a b c d e f g
  | xretTop a b c d e => exact .xretTop a b c d e
  | callXret a b c d e g i => exact .callXret a b c d e g i
  | frameNop a b c => exact .frameNop a b c
  | frameEnter a b c d e => exact .frameEnter a b c d e
  | frameExit a b c d => exact .frameExit a b c d
  | trap a b => exact .trap a b
  | jumpTable a b c d e f g h => exact .jumpTable a b c d e f g h

/-- A state with an edge off the runtime calls can step. -/
theorem MachEv.canStep_of_step {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
    {tbl : MachEv.AbiTable W} {runtime : Runtime W} {s s' : MachEv.State W} {tr : Trace}
    (e : MachEvStep arch abi prog tbl runtime s tr s') : MachEv.CanStep arch abi prog tbl s :=
  fun _ hc runtime' => ⟨tr, s', e.retarget hc runtime'⟩

/-- A state that is not running satisfies `CanStep` vacuously. -/
theorem MachEv.canStep_of_stopped {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi}
    {prog : MachEv.Prog} {tbl : MachEv.AbiTable W} {s : MachEv.State W}
    (stopped : s.outcome ≠ .running) : MachEv.CanStep arch abi prog tbl s :=
  fun h => (stopped h).elim


/-- How a `MachEv` run ends.

* `returned`: after a top-level return (R-RT-BOOT-RET) with no pending exit (a pending exit takes
  precedence, `scheduler.rs` `exit_reason_at_exit`: that return is `MachEv.Killed`); the word is a term, or `THE_NON_VALUE` with a recorded class
  (the uncaught exception).
* `nonValueNormal`: a returned `THE_NON_VALUE` whose class word is `0` (`EXC_NONE`) with no pending
  exit: the runtime's fallback exits the process with `normal` (`scheduler.rs`
  `exit_reason_at_exit`, its final `unwrap_or_else`). Compiled code is not expected to reach it
  (OPEN `MACHEV-NONVALUE-NORMAL`, V2 second hop); the constructor keeps `MachEv` as total as the
  runtime.

A process the runtime ends at a runtime call is not an `Ends`: a `GrowStack` whose stack
reservation is exhausted is `MachEv.StackExit` (`system_limit`, lead ruling 12-10 15:10), and a
pending exit at a call whose row `mayExit`, or at the top-level return, is `MachEv.Killed` (ENV-END
v4 P1-3, `SCOPE-LANDING-PENDING`): both are ends the
environment or a resource causes, with no source counterpart, so the conclusion lists them apart
(`EventABI.envEndAt`) and `terminal` asks no source run to match them.

Ordinary ops and `Trap` never end a run: a `fault` state has no edge and no end (stuck). -/
inductive MachEv.Ends {W : Type} (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) : MachEv.State W → Trace → Final → Prop where
  | returned {s w v} : s.outcome = .returned w → s.proc.pendingExit = none →
      FullRepr (MachEv.heapView arch prog s) w v →
      MachEv.Ends arch abi prog tbl s [.evReturn v] (.returned v)
  | uncaught {s e} : s.outcome = .returned MachEv.theNonValue → s.proc.pendingExit = none →
      MachEv.ctxWord abi s .excClass ≠ 0 → MachEv.ExcOf arch abi prog s e →
      MachEv.Ends arch abi prog tbl s [.evExit e] (.exited e)
  | nonValueNormal {s} : s.outcome = .returned MachEv.theNonValue → s.proc.pendingExit = none →
      MachEv.ctxWord abi s .excClass = 0 →
      MachEv.Ends arch abi prog tbl s [.evExit (MachEv.exitOf MachEv.normalReason)]
        (.exited (MachEv.exitOf MachEv.normalReason))

/-- An end has no pending exit (a pending exit at the top-level return is `MachEv.Killed`). -/
theorem MachEv.Ends.pending_none {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi}
    {prog : MachEv.Prog} {tbl : MachEv.AbiTable W} {s : MachEv.State W} {last : Trace}
    {final : Final} (e : MachEv.Ends arch abi prog tbl s last final) :
    s.proc.pendingExit = none := by
  cases e <;> assumption

/-- An instance-level fail-stop (OOM, panic): only at a runtime call whose row `mayExhaust`,
under `CallSiteOk`. Not an `Ends`: it is the permitted non-progress of `BackendSim.progress`. -/
def MachEv.Halts {W : Type} (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) (s : MachEv.State W) : Prop :=
  s.outcome = .running ∧ ∃ c, tbl.calleeAt prog s.func s.m.pc = some c ∧
    MachEv.CallSiteOk arch abi prog (tbl.row c) c s ∧ (tbl.row c).mayExhaust = true


/-- **The stack-reservation exit** (R-GROW, lead ruling 12-10 15:10): at a `GrowStack` under
`CallSiteOk`, when the stack cannot grow by `frame` within the reservation, the process exits with
`system_limit` (`evExit abi.growExit`) and the instance continues. The source language has no stack
limit, so this terminal has no `FullSsa` counterpart: the top-level conclusion lists it explicitly
(V5), scoped to `GrowStack` sites whose reservation is exhausted. Not an `Ends`, not a `Halts`.
`trace` describes the exit; the native side emits no event at `envEndAt .stackExhausted`, and the
trace takes no part in the `prefixes` comparison (the source has no such event). -/
def MachEv.StackExit {W : Type} (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) (s : MachEv.State W) (trace : Trace) : Prop :=
  s.outcome = .running ∧ tbl.calleeAt prog s.func s.m.pc = some .grow ∧
    MachEv.CallSiteOk arch abi prog (tbl.row .grow) .grow s ∧
    (∃ frame, prog.opAt s.func s.m.pc = some (.GrowStack frame) ∧
      (MachEv.ctxWord abi s .stackLimit).toNat < s.stackLo.toNat + abi.stackGuard + 16 +
        (frame.val + 15) / 16 * 16) ∧
    trace = [.evExit abi.growExit]

/-- **The kill by a fetched exit signal** (ENV-END v4 P1-3, R-RT-FETCH): with an exit pending
for the process (`pendingExit`, set only by a fetched exit OTP kills on), the runtime ends the
process (`exit_helper`) and the instance continues, at either of
* a runtime call whose row `mayExit`, under `CallSiteOk`. Row-agnostic: it also holds at a
  `RecvPeek` that has a message to peek, where the row steps; harmless as a permitted stop, and
  the per-row exit clause of THUNK-RETURN says where the runtime really ends;
* the top-level return (`SCOPE-LANDING-PENDING`, route (a), lead 12-15 23:20): `scheduler.rs`
  `exit_reason_at_exit` takes the pending exit over the returned value, so the process the source
  returned from is killed. It was `Ends.pendingAtReturn`, whose `.exited` final the source could
  not match.
The trace's reason is the runtime's and nothing reads it (the conclusion's `killed` end carries no
reason, ENV-END v4 P2-1). The exit comes from the environment, not the program, so this terminal
has no `FullSsa` counterpart: it is the `killed` branch of `EventABI.envEndAt` at the top level,
covered by `prefixes` only. Not an `Ends` (it was `Ends.exited` before ENV-END), not a `Halts`.
Empty on every state with no pending exit (`killed_absent`). -/
def MachEv.Killed {W : Type} (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) (s : MachEv.State W) (trace : Trace) : Prop :=
  ((s.outcome = .running ∧ ∃ c, tbl.calleeAt prog s.func s.m.pc = some c ∧
      MachEv.CallSiteOk arch abi prog (tbl.row c) c s ∧ (tbl.row c).mayExit = true) ∨
    (∃ w, s.outcome = .returned w)) ∧
    ∃ r, s.proc.pendingExit = some r ∧ trace = [.evExit (MachEv.exitOf r)]

/-- The second branch is reached: a top-level return with an exit pending is a kill. -/
theorem MachEv.killed_returned {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi}
    {prog : MachEv.Prog} {tbl : MachEv.AbiTable W} {s : MachEv.State W} {w : BitVec 64}
    {r : FullVal} (returned : s.outcome = .returned w) (pending : s.proc.pendingExit = some r) :
    MachEv.Killed arch abi prog tbl s [.evExit (MachEv.exitOf r)] :=
  ⟨.inr ⟨w, returned⟩, r, pending, rfl⟩

end BeamcProofs.Sim
