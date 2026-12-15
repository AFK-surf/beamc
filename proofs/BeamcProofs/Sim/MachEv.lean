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
  0 is `ctx`. -/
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
  /-- The runtime-call argument registers. -/
  cArgs : List Nat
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
  cArgs := [7, 6, 2, 1, 8, 9]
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
  cArgs := [0, 1, 2, 3, 4, 5, 6, 7]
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
  literals : Mem
  stackRoots : Nat → Nat → Option (List FLoc)
  modAtom : Nat → Nat
  bifOfKey : Nat → Option (Nat × Nat × Nat)
  /-- The linked atom table: the name of each atom id. Its agreement with the runtime's atom
  table is the existing link premise `LinkAgrees`, not a new trusted item. -/
  atomName : Nat → String
  /-- The number of BEAM parameters of each function (`PhysMachFunction.nparams`): how many
  `ctx` x registers its x-entry stub loads (`XEntryPost`, MACHEV-XENTRY-ARGS). -/
  nparams : Nat → Nat

def Prog.opAt (p : Prog) (f pc : Nat) : Option mach.MachOp :=
  p.funcs[f]? >>= fun ops => ops[pc]?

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
  deriving DecidableEq

/-- The trusted ABI constants (`beamc_core::abi`, locked by `offset_of!` assertions):
`ProcessCtx` field offsets, the size of the in-ctx x register file, the exception-class codes,
and how the runtime's raw trace and the `exc_trace` word denote a stack trace. -/
structure Abi where
  ctxOff : CtxField → Nat
  xRegs : Nat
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
(`CtxField.xReg` takes any number; x registers from `xRegs` on live in `x_extra`, modelled by
`Proc.xExtra`, not in `ctx`). Statements about every `ctx` word range over these. -/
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
  (`HeapFrag`, where runtime allocation goes when the young generation is full) and the message
  fragments. Only grows, except under a collection. -/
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
  /-- Link and monitor peer terms, `p.roots`, and the overflow x registers `x_extra`. -/
  peers : List (BitVec 64)
  xExtra : List (BitVec 64)
  /-- `pending_exit` / `exit_reason` (owned terms, not GC roots). -/
  pendingExit : Option FullVal
  /-- `live_x`: how many x registers are roots. -/
  liveX : Nat
  world : W
  /-- Ghost: the process's id, the recipient of its `evRecv` events (F2). -/
  pid : EntityId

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
  the stack reservation holds `ctx.x_extra` (`exports.rs:1708-1710`), the ghost `proc.xExtra`
  here, which lies below `stackLo` and so outside `[stackLo, stackTop)`. Leaf functions that elide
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

/-- **The x-entry stub** (MACHEV-XENTRY-ARGS; `encode_xentry`, `encode/x86_64.rs:1475-1507`,
`encode/aarch64.rs:1765`): an indirect call or tail jump to a compiled function enters through its
x-entry, which loads the first `n = nparams` BEAM arguments from the `ctx` x registers (`xWords i`,
read before the edge) into the argument registers `cArgs` (`mach::X86_ARGS` / `A64_ARGS`) and
jumps to op 0. Nothing else changes: the stub touches no other register, flag or memory word.
Only `n ≤ cArgs.length` is modelled: beyond the argument registers the stub also shifts the
x registers through scratch registers and `ctx.x_extra`, which has no behaviour here yet (the
strict selection checker rejects such functions, `ParamsBeyondArgRegs`). -/
def XEntryPost (arch : Arch) (xWords : Nat → BitVec 64) (n : Nat) (m m' : MState) : Prop :=
  n ≤ arch.cArgs.length ∧
  (∀ i r, i < n → arch.cArgs[i]? = some r → m'.regs r = xWords i) ∧
  (∀ r, r ∉ arch.cArgs.take n → m'.regs r = m.regs r) ∧
  m'.pc = m.pc ∧ m'.mem = m.mem ∧ m'.env = m.env ∧ m'.flags = m.flags ∧
  m'.mulOverflow = m.mulOverflow ∧ m'.xflags = m.xflags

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
rows keep it (`RowSat`), and the boot trampoline establishes it (`Init`). -/
def Separated (arch : Arch) (abi : Abi) (s : State W) : Prop :=
  (s.m.regs arch.heapReg).toNat ≤ (ctxWord abi s .heapLimit).toNat ∧
  (s.stackTop.toNat ≤ s.proc.youngLo.toNat ∨
    (ctxWord abi s .heapLimit).toNat ≤ s.stackLo.toNat) ∧
  ∀ f, CtxReal abi f → (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
    ((s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ s.proc.youngLo.toNat ∨
      (ctxWord abi s .heapLimit).toNat ≤
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat) ∧
    ((s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ s.stackLo.toNat ∨
      s.stackTop.toNat ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat)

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
not wrap: each word `[a, a + 8)` of `proc.off` (else the constant area). Taken at boot by `Init`
and kept by every runtime row through `RowSat` (README `R-RT-SEPARATED`): a collection moves and
grows `off`, so only the runtime contract gives it. -/
def OffSeparated (abi : Abi) (prog : Prog) (s : State W) : Prop :=
  ∀ a, ((s.proc.off a).orElse fun _ => prog.literals a).isSome →
    a + 8 ≤ 2 ^ 64 ∧
    (a + 8 ≤ s.proc.youngLo.toNat ∨ (ctxWord abi s .heapLimit).toNat ≤ a) ∧
    (a + 8 ≤ s.stackLo.toNat ∨ s.stackTop.toNat ≤ a) ∧
    ∀ f, CtxReal abi f →
      a + 8 ≤ (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat ∨
        (s.proc.ctxAddr + BitVec.ofNat 64 (abi.ctxOff f)).toNat + 8 ≤ a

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

/-- What a term representation may read (design §1): the words of the young generation
`[youngLo, heap reg)` (each wholly below the heap top) from machine memory, otherwise `proc.off`, otherwise the constant area; the off-heap binaries
from `proc.bins`. The live stack is not in the view: frame-allocated tuples (`stack_alloc`) are
off in the certified build, and when they are enabled they come with their own `FullRepr`
constructor carrying their frame's lifetime, so that a representation survives `FrameExit`. -/
def heapView (arch : Arch) (prog : Prog) (s : State W) : HeapView where
  stable a :=
    if s.proc.youngLo.toNat ≤ a ∧ a + 8 ≤ (s.m.regs arch.heapReg).toNat then
      Memory.words s.m.mem a
    else (s.proc.off a).orElse fun _ => prog.literals a
  bins := s.proc.bins

/-- The pending exception recorded in `ctx`: its class code, its reason word and its trace. -/
def ExcOf (arch : Arch) (abi : Abi) (prog : Prog) (s : State W) (e : Exception) : Prop :=
  abi.excClassOf (ctxWord abi s .excClass) = some e.cls ∧
  FullRepr (heapView arch prog s) (ctxWord abi s .excReason) e.reason ∧
  abi.traceRepr (heapView arch prog s) (ctxWord abi s .excTrace) s.proc.excTrace e.stacktrace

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
  WordsKeep h h' (s.proc.xExtra.take (liveX - abi.xRegs)) s'.proc.xExtra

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
  /-- `CallFunc ApplyMfaPacked`: resolve the packed MFA in argument 1 with the arguments in the
  x registers: an x-entry, or run a BIF and return `beamc_xret` with the result in `x_regs[0]`,
  or `0` with a pending exception. -/
  | applyMfa (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64))
  /-- `GrowStack frame` (R-GROW): lower `stack_limit` by at least `frame` rounded up to 16
  (`exports.rs:889-913`), never below the guard above `stackLo`. -/
  | grow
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
  /-- `CallRt RecvWait` (`recv_wait_body`, `scheduler.rs:4461`), as `Spec.waitTimeout`: with an
  unexamined message `0` (scan again); timeout `0` resets the scan and returns `1`; else the
  runtime's `wait` (`Runtime.wait`): arrivals (scan again, `0`), a timeout (reset, `1`). Blocking
  (`BLOCK`, a suspended process) returns to the call site (`Resume.poll`) with the scheduler event:
  the process polls again when the scheduler resumes it, as the resumed source re-steps its
  suspended state. -/
  | recvWait
  /-- `CallRt Send` (`send_impl`, `exports.rs:1916`): `scheduler::send` of argument 2 to argument
  1 through the runtime's `send` (the source's door, `FullPrim` `.send`); returns the message word,
  or `THE_NON_VALUE` with `badarg` pending. A message to the process itself arrives later, by a
  fetch (`deliver_to_pid` pushes it on the inbound queue). -/
  | send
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
  mayExit : Bool
  mayExhaust : Bool
  resumes : Resume
  sem : RowSem

/-- The table, the native-thunk ids, and signal arrival: `signals runtime w pid msgs exit w'` says that,
during a row that runs Rust, the messages `msgs` (lane, decoded term) arrive at process `pid` and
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
      F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity ∧
      ArgsRepr (heapView arch prog s) ((List.range arity).map (fun i => arch.arg s.m (2 + i))) vals ∧
      runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, tr) ∧
      match outcome with
      | .returned v => FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v
      | .raised e => s'.m.regs arch.retReg = theNonValue ∧ ExcOf arch abi prog s' e
  | .applyMfa unpack exportOf, s, tr, w₁, s' =>
    ∃ modAtom funAtom arity,
      unpack (arch.arg s.m 1) = some (modAtom, funAtom, arity) ∧
      -- The arguments are the `ctx` x registers only: arguments from `xRegs` on are in
      -- `x_extra` (`Proc.xExtra`), which this row does not read yet (no behaviour past it).
      arity ≤ abi.xRegs ∧
      -- The resolver's order (`exports.rs` `resolve_call` / `lookup_target_miss`): a builtin
      -- before the exports (an OTP module's export of a BIF is a stub). An installed NIF of the
      -- builtin's module would come first: none, by R-RT-ApplyMfaPacked's model clause.
      if F0Builtin (prog.atomName modAtom) (prog.atomName funAtom) arity then
        ∃ vals outcome,
          ArgsRepr (heapView arch prog s)
            ((List.range arity).map (fun i => ctxWord abi s (.xReg i))) vals ∧
          runtime.bifStep s.proc.world (prog.modAtom s.func) modAtom funAtom vals = (outcome, w₁, tr) ∧
          match outcome with
          | .returned v => s'.m.regs arch.retReg = prog.xret ∧
              FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v
          | .raised e => s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e
      else
        match exportOf modAtom funAtom arity with
        | some entry =>
          tr = [] ∧ w₁ = s.proc.world ∧ s'.m.regs arch.retReg = entry ∧
          (∀ i < arity, ∀ v, FullRepr (heapView arch prog s) (ctxWord abi s (.xReg i)) v →
            FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg i)) v)
        | none => False
  | .grow, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    ∃ frame, prog.opAt s.func s.m.pc = some (.GrowStack frame) ∧
      (ctxWord abi s' .stackLimit).toNat + (frame.val + 15) / 16 * 16 ≤
        (ctxWord abi s .stackLimit).toNat ∧
      s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s' .stackLimit).toNat
  | .recvPeek, s, tr, w₁, s' =>
    -- Arrivals first (`fetch_signals`: on the priority hint, and again when the scan finds
    -- nothing; `Runtime.Fetches`), each kept message on its lane, then the peek over the grown
    -- queue. Nothing to peek with an exit pending goes to `exit_helper` (the `Killed` end): no
    -- successor here.
    ∃ msgs exit ws, runtime.Fetches s.proc.pid s.proc.world msgs exit w₁ ∧
      List.Forall₂ (fun w (m : Bool × FullVal) => FullRepr (heapView arch prog s') w m.2) ws
        msgs ∧
      let mbA := s.proc.mbox.arrive ws (msgs.map (·.1))
      let pend := s.proc.pendingExit.orElse fun _ => exit
      tr = [] ∧ s'.proc.pendingExit = pend ∧ (mbA.peek = none → pend = none) ∧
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
    -- The timeout (argument 1, `timeout_ms`): `THE_NON_VALUE` (a `receive` without `after`) and
    -- `infinity` wait for ever; a timeout the source accepts waits that long; any other term
    -- (the source raises `timeout_value` before reaching the call) any duration; a word that is
    -- no term at all for ever (`timeout_ms`'s `-1`).
    ∃ duration : Option Nat,
      (arch.arg s.m 1 = theNonValue ∧ duration = none ∨
        (∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv ∧
          (FullMachine.timeoutValue runtime tv = some duration ∨ FullMachine.timeoutValue runtime tv = none)) ∨
        (¬ ∃ tv, FullRepr (heapView arch prog s) (arch.arg s.m 1) tv) ∧ duration = none) ∧
    -- `recv_wait_body` starts with `fetch_signals` (`Runtime.Fetches`, each kept message on its
    -- lane); an exit pending after it goes to `exit_helper` (the `Killed` end): no successor
    -- here. A poll back at the call site (`.blocked`, or arrivals ignored) re-enters this row from
    -- the fetch.
    ∃ msgs exit wF ws, runtime.Fetches s.proc.pid s.proc.world msgs exit wF ∧
      List.Forall₂ (fun w (m : Bool × FullVal) => FullRepr (heapView arch prog s') w m.2) ws
        msgs ∧
      (s.proc.pendingExit.orElse fun _ => exit) = none ∧
      s'.proc.pendingExit = s.proc.pendingExit ∧
    let mbF := s.proc.mbox.arrive ws (msgs.map (·.1))
    -- `ignore_msgs` (argument 2, a clauseless `receive after T`): messages, old or new, do not
    -- end the wait (`recv_wait_body`, `scheduler.rs:4470`).
    let listens := arch.arg s.m 2 = 0
    if listens ∧ mbF.peek.isSome then
      s'.m.pc = s.m.pc + 1 ∧
      tr = [] ∧ w₁ = wF ∧ s'.proc.mbox = mbF ∧ s'.m.regs arch.retReg = 0
    else if duration = some 0 then
      s'.m.pc = s.m.pc + 1 ∧
      tr = [] ∧ w₁ = wF ∧ s'.proc.mbox = mbF.reset ∧
        s'.m.regs arch.retReg = 1
    else
      ∃ outcome, runtime.wait wF s.proc.pid duration = (outcome, w₁) ∧
      tr = [.evYield] ∧
      match outcome with
      | .timedOut => s'.m.pc = s.m.pc + 1 ∧ duration.isSome ∧ s'.proc.mbox = mbF.reset ∧
          s'.m.regs arch.retReg = 1
      -- Woken or still blocked: back at the call site (`Resume.poll`) with the poll's arguments
      -- and the mailbox after the fetch (the other registers, the reductions among them, as after
      -- any call); the scheduler resumes the process there and the row polls again, from the fetch
      -- (`Spec.waitTimeout`'s `.blocked [.evYield] next`, re-stepped by `resumeStep`). A wake
      -- brings no message itself: `fetch` is the runtime's only door (`blocking_thunk!` re-runs
      -- `recv_wait_body` from `fetch_signals`), so `.arrived`'s messages are not enqueued here.
      | .arrived _ | .blocked => s'.m.pc = s.m.pc ∧ (∀ i, arch.arg s'.m i = arch.arg s.m i) ∧
          s'.proc.mbox = mbF
  | .send, s, tr, w₁, s' =>
    ∃ dest msg outcome,
      FullRepr (heapView arch prog s) (arch.arg s.m 1) dest ∧
      FullRepr (heapView arch prog s) (arch.arg s.m 2) msg ∧
      runtime.send s.proc.world s.proc.pid dest msg = (outcome, w₁) ∧
      match outcome with
      | .returned _ => tr = [.evSend s.proc.pid dest msg] ∧ s'.m.regs arch.retReg = arch.arg s.m 2
      | .raised e => tr = [] ∧ s'.m.regs arch.retReg = theNonValue ∧ ExcOf arch abi prog s' e
  | .unmodeled, _, _, _, _ => False

/-- The words of the stack written by a row. -/
def Written (row : AbiRow) (m : MState) (a : Nat) : Prop :=
  ∃ base len, (base, len) ∈ row.writtenSlots m ∧ base.toNat ≤ a ∧ a + 8 ≤ base.toNat + len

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
    Relocated arch abi prog k (row.liveX s.m) s s' row.ctxWrites ∧
    (∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s k (row.liveX s.m) row.ctxWrites →
      s'.m.regs r = s.m.regs r)
  else
    (∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r) ∧ s'.proc.youngLo = s.proc.youngLo ∧
    ReprKept arch prog s s' ∧ s'.proc.dict = s.proc.dict ∧ s'.proc.peers = s.proc.peers ∧
    s'.proc.xExtra = s.proc.xExtra ∧
    (row.sem.ownsMailbox = false →
      s'.proc.mailbox.take s.proc.mailbox.length = s.proc.mailbox)) ∧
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
    (s'.proc.pid = s.proc.pid ∧ (s'.proc.pendingExit = s.proc.pendingExit ∨
      ∃ w msgs e w', signals runtime w s.proc.pid msgs (some e) w' ∧
        s'.proc.pendingExit = s.proc.pendingExit.orElse fun _ => some e)) ∧
    -- The runtime never places the young generation over the stack or `ctx`.
    (Separated arch abi s → Separated arch abi s') ∧
    -- The heap outside the young generation stays in memory and separated (R-RT-SEPARATED).
    -- Taken together: a row keeps the old words in memory because they lie apart from what it writes.
    (OffInMem prog s ∧ OffSeparated abi prog s → OffInMem prog s' ∧ OffSeparated abi prog s') ∧
    -- The off-heap binaries stay in memory and separated (R-RT-SEPARATED, MACHEV-BINS-IN-MEM).
    (BinsInMem s ∧ BinsSeparated abi s → BinsInMem s' ∧ BinsSeparated abi s')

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
      (m.regs arch.spReg).toNat ≤ a ∧
      a + 8 + 8 * ((prog.saved arch f).length + (if arch.lr.isSome then 1 else 0)) ≤
        (m.regs arch.spReg).toNat + prog.frameSize f

/-- The `ctx` fields an OSBODY row writes: the common synchronised fields, every x register, and
`writes`. -/
def osBodyWrites (writes : List CtxField) : CtxField → Bool
  | .savedPc | .savedSp | .heapTop | .heapLimit | .redsLeft | .xReg _ => true
  | f => decide (f ∈ writes)

/-- An OSBODY row (R-RT-OSBODY): every register but SP / `ctx` / the CSRs clobbered, the common
`ctx` fields synchronised. -/
def osBodyRow (collects mayExit : Bool) (writes : List CtxField) (liveX : MState → Nat)
    (sem : RowSem) : AbiRow where
  regsKept := []
  collects := collects
  ctxWrites := osBodyWrites writes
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

/-- **The concrete table** (F0 and F2 rows; every other callee is `unmodeledRow` until its row is
written). `xArgs` gives the x-register file size for the root count of the resolver row. Signals
are the runtime's fetches (`Runtime.Fetches`, R-RT-FETCH).

| callee | README row | collects | mayExit |
|---|---|---|---|
| `CallRt Yield` | R-RT-OSBODY, scheduler yield | yes (`collect_at_suspend`) | yes (killed while suspended) |
| `CallRt Raise` | R-RT-OSBODY, raise | no | no |
| `CallFunc CallBifDirect` | R-RT-CallBifDirect | yes (`resolve_mfa_impl`) | yes (`:1384`) |
| `CallFunc ApplyMfaPacked` | R-RT-XENTRY / ApplyMfa | yes (`collect_at_call`) | yes (`:1384`) |
| `GrowStack` | R-GROW | no | no (`grow_stack_impl` never reads `pending_exit`; exhaustion is `MachEv.StackExit`) |
| `CallRt Send` | R-RT-OSBODY, send | no | no |
| `CallRt RecvPeek` | R-RT-MAILBOX, `loop_rec` | no | yes (`exit_helper`) |
| `CallFunc RecvNext` | R-RT-MAILBOX, `loop_rec_end` | no | no |
| `CallRt RecvRemove` | R-RT-MAILBOX, `remove_message` | no | no |
| `CallRt RecvWait` | RT-RECVWAIT (blocking thunk, polls) | yes (suspends) | yes (`exit_helper`) | -/
def abiTable (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : AbiTable W where
  thunkOf := thunkOf
  signals runtime w pid msgs exit w' := runtime.Fetches pid w msgs exit w'
  row
    | .rt .Yield => osBodyRow true true [] (fun _ => 0) .yield
    | .rt .Raise => osBodyRow false false [.excClass, .excReason, .excTrace] (fun _ => 0) .raise
    | .thunk .bifDirect =>
      osBodyRow true true [.excClass, .excReason, .excTrace] (fun _ => 0) .bifDirect
    -- `liveX = 0`: the builtin branch consumes the arguments and returns in `x_regs[0]`, so they are
    -- no roots after the call; the export branch's argument preservation is `RowSem.applyMfa`'s own
    -- clause. Roots `liveX` would add are kept by `Relocated`, which the builtin's result in `x0`
    -- contradicts (G4-try, 12-13: no `RowSat` successor for a builtin whose result ≠ its argument).
    | .thunk .applyMfaPacked =>
      osBodyRow true true [.excClass, .excReason, .excTrace] (fun _ => 0)
        (.applyMfa unpack exportOf)
    | .grow =>
      { regsKept := arch.growKeeps, collects := false,
        ctxWrites := fun f => decide (f = .stackLimit ∨ f = .savedSp),
        writtenSlots := fun _ => [], liveX := fun _ => 0, mayExit := false, mayExhaust := true,
        resumes := .next, sem := .grow }
    | .rt .Send => osBodyRow false false [.excClass, .excReason, .excTrace] (fun _ => 0) .send
    | .rt .RecvPeek => osBodyRow false true [] (fun _ => 0) .recvPeek
    -- `recv_next` / `recv_remove` neither allocate nor fetch: no exhaustion, no exit.
    | .thunk .recvNext => { osBodyRow false false [] (fun _ => 0) .recvNext with mayExhaust := false }
    | .rt .RecvRemove =>
      { osBodyRow false false [] (fun _ => 0) .recvRemove with mayExhaust := false }
    | .rt .RecvWait => { osBodyRow true true [] (fun _ => 0) .recvWait with resumes := .poll }
    | _ => unmodeledRow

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
  BinsInMem s ∧ BinsSeparated abi s

/-- The boot state is a function's entry state. -/
theorem Init.entry {arch : Arch} {abi : Abi} {prog : Prog} {f : Nat} {s : State W}
    (init : Init arch abi prog f s) : EntryInit arch abi prog f s := by
  obtain ⟨a, b, c, d, e, g, h, i, j, k, l, m, n, o, p, sep, -, -, -, -⟩ := init
  exact ⟨a, b, c, d, e, g, h, i, j, k, l, m, n, o, p, sep⟩

/-- **A blocked poll satisfies the receive-wait row** (a timeout the source accepts): with no
pending exit, no arrival fetched, no unexamined message (or messages ignored), a timeout other
than `0` and a `Runtime.wait` that blocks,
the row's poll edge exists, back at the call site with the scheduler event and the world moved on,
the arguments and the mailbox as they were: the machine counterpart of `Spec.waitTimeout`'s
`.blocked [.evYield] next`, which `resumeStep` re-steps. -/
theorem recvWait_blocked (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    {s : State W} {tv : FullVal} {duration : Option Nat} {w₁ : W}
    (timeout : FullRepr (heapView arch prog s) (arch.arg s.m 1) tv)
    (decoded : FullMachine.timeoutValue runtime tv = some duration)
    (quiet : ¬ (arch.arg s.m 2 = 0 ∧ s.proc.mbox.peek.isSome = true)) (positive : duration ≠ some 0)
    (noExit : s.proc.pendingExit = none)
    (blocks : runtime.wait s.proc.world s.proc.pid duration = (.blocked, w₁)) :
    RowSem.holds arch abi prog runtime .recvWait s [.evYield] w₁
      { s with m := { s.m with flags := none, mulOverflow := none, xflags := none } } := by
  refine ⟨duration, .inr (.inl ⟨tv, timeout, .inl decoded⟩), [], none, s.proc.world, [], .done _,
    List.Forall₂.nil, by rw [noExit]; rfl, rfl, ?_⟩
  simp only [MailboxW.arrive_nil, quiet, if_false, positive, ite_false]
  first
    | exact ⟨.blocked, blocks, rfl, rfl, fun _ => rfl, rfl⟩
    | (refine ⟨.blocked, blocks, ?_⟩; simp [Arch.arg])

/-- **A `receive` without `after` blocks too** (argument 1 `THE_NON_VALUE`, `timeout_ms` `-1`):
with no unexamined message and a `Runtime.wait` with no deadline that blocks, the poll edge exists. -/
theorem recvWait_blocked_forever (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    {s : State W} {w₁ : W}
    (noTimeout : arch.arg s.m 1 = theNonValue)
    (quiet : ¬ (arch.arg s.m 2 = 0 ∧ s.proc.mbox.peek.isSome = true))
    (noExit : s.proc.pendingExit = none)
    (blocks : runtime.wait s.proc.world s.proc.pid none = (.blocked, w₁)) :
    RowSem.holds arch abi prog runtime .recvWait s [.evYield] w₁
      { s with m := { s.m with flags := none, mulOverflow := none, xflags := none } } := by
  refine ⟨none, .inl ⟨noTimeout, rfl⟩, [], none, s.proc.world, [], .done _,
    List.Forall₂.nil, by rw [noExit]; rfl, rfl, ?_⟩
  simp only [MailboxW.arrive_nil, quiet, if_false, ite_false, reduceCtorEq]
  first
    | exact ⟨.blocked, blocks, rfl, rfl, fun _ => rfl, rfl⟩
    | (refine ⟨.blocked, blocks, ?_⟩; simp [Arch.arg])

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
      XEntryPost arch (fun i => ctxWord abi s (.xReg i)) (prog.nparams f) m₁ m' →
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
      XEntryPost arch (fun i => ctxWord abi s (.xReg i)) (prog.nparams f) m₁ m' →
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
`xret`); so no `MachEv` path from a guarded state enters an x-entry (`callInd` / `tailInd`). -/
def NoIndirect (prog : Prog) (s : State W) : Prop :=
  s.outcome = .running → (∀ r n, prog.opAt s.func s.m.pc ≠ some (.CallInd r n)) ∧
    ∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) → s.m.regs r.val = prog.xret

theorem noIndirect_of_op {prog : Prog} {s : State W} {op : mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (h1 : ∀ r n, op ≠ .CallInd r n)
    (h2 : ∀ r, op ≠ .TailJmpInd r) : NoIndirect prog s :=
  fun _ => ⟨fun r n h => h1 r n (Option.some.inj (hop.symm.trans h)),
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
  | frameNop a b c => exact .frameNop a b c
  | frameEnter a b c d e => exact .frameEnter a b c d e
  | frameExit a b c d => exact .frameExit a b c d
  | trap a b => exact .trap a b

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

* `returned`: after a top-level return (R-RT-BOOT-RET). A pending exit takes precedence
  (`scheduler.rs` `exit_reason_at_exit`); else the word is a term, or `THE_NON_VALUE` with a recorded class
  (the uncaught exception).
* `nonValueNormal`: a returned `THE_NON_VALUE` whose class word is `0` (`EXC_NONE`) with no pending
  exit: the runtime's fallback exits the process with `normal` (`scheduler.rs`
  `exit_reason_at_exit`, its final `unwrap_or_else`). Compiled code is not expected to reach it
  (OPEN `MACHEV-NONVALUE-NORMAL`, V2 second hop); the constructor keeps `MachEv` as total as the
  runtime.

A process the runtime ends at a runtime call is not an `Ends`: a `GrowStack` whose stack
reservation is exhausted is `MachEv.StackExit` (`system_limit`, lead ruling 12-10 15:10), and a
pending exit at a call whose row `mayExit` is `MachEv.Killed` (ENV-END v4 P1-3): both are ends the
environment or a resource causes, with no source counterpart, so the conclusion lists them apart
(`EventABI.envEndAt`) and `terminal` asks no source run to match them.

Ordinary ops and `Trap` never end a run: a `fault` state has no edge and no end (stuck). -/
inductive MachEv.Ends {W : Type} (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) : MachEv.State W → Trace → Final → Prop where
  /-- An exit pending at the top-level return (`scheduler.rs` `exit_reason_at_exit` takes it over
  the returned value). It is a signal kill with **no source counterpart**: the source returned. It
  is unreachable only under `NO-EXIT-SIGNAL` (`MachRel.noExit`), and must leave `Ends` before that
  premise is lifted (`SCOPE-LANDING-PENDING`, Fable 12-15 P1-2). -/
  | pendingAtReturn {s w r} : s.outcome = .returned w → s.proc.pendingExit = some r →
      MachEv.Ends arch abi prog tbl s [.evExit (MachEv.exitOf r)] (.exited (MachEv.exitOf r))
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
(V5), scoped to `GrowStack` sites whose reservation is exhausted. Not an `Ends`, not a `Halts`. -/
def MachEv.StackExit {W : Type} (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) (s : MachEv.State W) (trace : Trace) : Prop :=
  s.outcome = .running ∧ tbl.calleeAt prog s.func s.m.pc = some .grow ∧
    MachEv.CallSiteOk arch abi prog (tbl.row .grow) .grow s ∧
    (∃ frame, prog.opAt s.func s.m.pc = some (.GrowStack frame) ∧
      (MachEv.ctxWord abi s .stackLimit).toNat < s.stackLo.toNat + abi.stackGuard + 16 +
        (frame.val + 15) / 16 * 16) ∧
    trace = [.evExit abi.growExit]

/-- **The kill by a fetched exit signal** (ENV-END v4 P1-3, R-RT-FETCH): at a runtime call whose
row `mayExit`, under `CallSiteOk`, with an exit pending for the process (`pendingExit`, set only by
a fetched exit OTP kills on), the runtime ends the process (`exit_helper`) and the instance
continues. The trace's reason is the runtime's and nothing reads it (the conclusion's `killed` end
carries no reason, ENV-END v4 P2-1). Row-agnostic: it also holds at a `RecvPeek` that has a
message to peek, where the row steps; harmless as a permitted stop, and the per-row exit clause of
THUNK-RETURN (P1-2) says where the runtime really ends. The exit comes from the environment, not
the program, so this terminal has no
`FullSsa` counterpart: it is the `killed` branch of `EventABI.envEndAt` at the top level, covered
by `prefixes` only. Not an `Ends` (it was `Ends.exited` before ENV-END), not a `Halts`. Empty on
every state with no pending exit (`killed_absent`), so under `NO-EXIT-SIGNAL` no related state of
the F0 hops is killed. -/
def MachEv.Killed {W : Type} (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) (s : MachEv.State W) (trace : Trace) : Prop :=
  s.outcome = .running ∧ ∃ c, tbl.calleeAt prog s.func s.m.pc = some c ∧
    MachEv.CallSiteOk arch abi prog (tbl.row c) c s ∧ (tbl.row c).mayExit = true ∧
    ∃ r, s.proc.pendingExit = some r ∧ trace = [.evExit (MachEv.exitOf r)]

end BeamcProofs.Sim
