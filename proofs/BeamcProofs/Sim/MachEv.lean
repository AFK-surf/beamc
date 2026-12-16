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
site satisfying `CallSiteOk`; `exited` and `Halts` need `CallSiteOk` and the row's `mayExit` /
`mayExhaust`. `AbiTable.WellFormed` is a decidable per-row condition. The semantic effect of a row
is named by a `RowSem` and interpreted once (`RowSem.holds`) against the same `Runtime W` FullSsa
uses. The concrete table is `abiTable`; rows outside F0 are `unmodeled` (no behaviour) until their
row is written, so a program calling them has no `MachEv` run and is not certified.

Definitions only: no theorems, no `sorry`.
-/
import BeamcProofs.Sim.MachToIsa
import BeamcProofs.Sim.MachToIsa.EventTrace
import BeamcProofs.Sim.FullRepr
import BeamcProofs.Spec.F0Builtins
import BeamcProofs.Spec.FullCompare
import BeamcProofs.Spec.FullBinary
import BeamcProofs.Spec.FullPrim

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
  /-- The FunT index of a lambda function (`beamrt::program::local_fun`'s `new_index` for its
  x-entry; the lift's `funIndexOf`): the identity `beamrt_make_fun` gives its closures. `none`
  (the default, no closure) leaves `RowSem.makeFun` / `applyFun` with no behaviour. -/
  funIndexAt : Nat → Option Nat := fun _ => none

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
  /-- The mailbox: message words in arrival order and the receive cursor. -/
  mailbox : List (BitVec 64)
  cursor : Nat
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

/-- The word `beamrt_bif_cmp` returns for an order (`cmp_impl`, `exports.rs:1161`:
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

/-- Where a row resumes: at the next op, or (hibernate) from a fresh stack at a function entry. -/
inductive Resume where
  | next
  | restart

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
  /-- `CallRt MakeFun` (R-RT-MakeFun, `beamrt_make_fun(ctx, xentry, user_arity, nfree)`,
  `exports.rs` `make_fun_impl`): a fresh closure over `x_regs[0..nfree)` of the lambda whose
  x-entry is argument 1, returned in the return register. It never raises (`mach.rs`
  `sel_make_fun`); its identity is the FunT index (`Prog.funIndexAt`), as `fun_entry` interns it
  from `program::local_fun`. No event. -/
  | makeFun
  /-- `CallRt ApplyFun` (R-RT-ApplyFun, `beamrt_apply_fun(ctx, Fun, Arity)`, `exports.rs`
  `resolve_fun_impl` / `resolve_local_fun`): a local closure of that arity returns its x-entry
  with its captures loaded into `x_regs[Arity..]` and the arguments kept; a wrong arity is
  `badarity`, a non-closure `badfun` (return `0`, exception pending). An exported fun
  (`HDR_EXPORT`) has no behaviour yet (no `FullRepr` for it). No event (`evFunCall` erased). -/
  | applyFun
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
  /-- `CallRt BsStartMatch` (R-RT-BsStartMatch, `beamrt_bs_start_match(ctx, ms, bin)`, `exports.rs`
  `bs_start_match_impl`, `binary.rs` `BsMatchState::start`): on a bitstring, writes the 32-byte
  match state at argument 1 over its
  bits and returns `true`; on any other term returns `false` and writes nothing. No allocation,
  no exception, no event. The runtime writes wherever argument 1 points: the row's
  `writtenSlots = [(arg 1, 32)]` is what lets the stack frame rule allow it, and that argument is a
  slot of the caller's own frame because the selector passes `RtArg::FrameAddr(ms)` (`mach.rs`
  `bs_match_call` / `sel_bs_start_match`), a checker-side fact the admitting PR states (Fable P2-2).
  The row has a domain (argument 2 represents a term): the admitting PR states it under
  `THUNK-RETURN-ROWPRE`. -/
  | bsStartMatch
  /-- `CallRt BsMatch` (R-RT-BsMatch, `beamrt_bs_match(ctx, ms, op, size, flags)`, `exports.rs`
  `bs_match_impl`, `binary.rs` `bs_match`): one step of the match state at argument 1 by op code
  argument 2 (`BSM_*`) with size argument 3 and BEAM field flags argument 4 (`ssa::BS_FLAG_*`,
  translated by `prim::rt_flags`). A match returns the extracted term and advances the state; a
  failed match returns `THE_NON_VALUE` and leaves the state unchanged (`bsmStep`). No exception, no
  event. The ops `bsmStep` does not model (`GET_UTF16/32`, which admission refuses, and every op
  the compiler never passes) have no behaviour. `op` is compared as the whole 64-bit argument
  register while the runtime reads a `u32`: dirty upper bits give no behaviour, the conservative
  direction (Fable P2-4). The row has a domain (`MatchStateAt` at argument 1, a modeled op code):
  the admitting PR states it under `THUNK-RETURN-ROWPRE`. -/
  | bsMatch
  | unmodeled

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

/-- The table, the native-thunk ids, and signal arrival: `signals w msgs exit w'` says that,
during a row that runs Rust, the messages `msgs` (decoded terms) arrive and the exit `exit` may be
set while the world moves from `w` to `w'`. The concrete table admits no arrival (a run of one
process with no other senders); it becomes `Runtime.fetch` with `SIGNAL-FETCH-COMMUTE` (F2). -/
structure AbiTable (W : Type) where
  row : Callee → AbiRow
  thunkOf : Nat → Option ThunkKind
  signals : W → List FullVal → Option FullVal → W → Prop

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

/-- **The data address of a root binary** at `p` (`binary.rs` `parts`): a heap binary's data words
at `p + 16` (`HEAP_BIN_DATA = 2`); a ProcBin's payload, the `data` word at `rc + 32`
(`RC_BINARY_DATA_OFFSET`) of the `RcBinary` its third word names. -/
def RootData (h : HeapView) (mem : Memory) (p : Nat) (d : BitVec 64) : Prop :=
  (∃ n, h.stable p = some (makeHeader hdrHeapBin n) ∧ d = BitVec.ofNat 64 (p + 16)) ∨
  (h.stable p = some (makeHeader hdrRefcBin 2) ∧ ∃ rc, h.stable (p + 16) = some (UInt64.ofNat rc) ∧
    Memory.words mem (rc + 32) = some (UInt64.ofNat d.toNat))

/-- **A match state** (`binary.rs` `BsMatchState`, `#[repr(C)]`, 32 bytes: `bin` at 0, `base` at 8,
`offset` at 16, `end` at 24) at address `a` whose unread bits are `rest`: `bin` is a boxed root
binary (`BinRoot`, never a sub-binary: `BsMatchState::start` unwraps it) holding `root`; `base` is
that root's data address (`RootData`), the word `bs_match` reads the integer, float and UTF-8 bits
through (`ms.base()`, Fable P1-1 on #1846); and `rest` is `root`'s bits `[offset, end)` (absolute
bit offsets into the root). -/
def MatchStateAt (h : HeapView) (mem : Memory) (a : BitVec 64) (rest : BitSlice) : Prop :=
  ∃ p root, p % 8 = 0 ∧ p < 2 ^ 64 ∧ mem.read64 a = BitVec.ofNat 64 (p + 2) ∧ BinRoot h p root ∧
    RootData h mem p (mem.read64 (a + 8)) ∧
    (mem.read64 (a + 16)).toNat ≤ (mem.read64 (a + 24)).toNat ∧
    root.extract (mem.read64 (a + 16)).toNat
      ((mem.read64 (a + 24)).toNat - (mem.read64 (a + 16)).toNat) = some rest

/-- The `BSM_*` op codes the compiler passes to `beamrt_bs_match` (`lower_rt.rs` `bs_match_code`,
`binary.rs`). -/
def bsmGetInteger : Nat := 0
def bsmGetFloat : Nat := 1
def bsmGetBinary : Nat := 2
def bsmGetUtf8 : Nat := 3
def bsmGetTail : Nat := 8
/-- `BSM_SIZE_ALL` (`binary.rs`): all remaining bits. -/
def bsmSizeAll : Nat := 2 ^ 64 - 1
/-- `BIG_ARITY_MAX` (`erl_term.h:466`): an integer of more 64-bit digits fails the match
(`read_integer`, as OTP's `erts_bs_get_integer_2`). -/
def bsmBigArityMax : Nat := 65535

/-- **One `bs_match` step** on the unread bits `rest` (`binary.rs` `bs_match`), BEAM field flags
`flags` (`ssa::BS_FLAG_LITTLE = 0x02`, `SIGNED = 0x04`, `NATIVE = 0x10`; native is little-endian on
every target). `none`: an op this row does not model (no behaviour). `some none`: no match
(`THE_NON_VALUE`, the state unchanged). `some (some (v, rest'))`: the value and the bits left.
`GET_INTEGER` of `n` bits reads `rest`'s first `n` bits as `BitSlice.integer`; a width past
`BIG_ARITY_MAX` digits is not modeled (the runtime may fail it by value). `GET_FLOAT` is the
specification's `floatDecode` (`Spec/FullPrim.lean`, OTP's `erts_bs_get_float_2`: width 0 is `0.0`
consuming nothing, else 16 / 32 / 64 widened to a double, an infinity or NaN no match); `GET_UTF8`
is the specification's `utf8Decode` (OTP's `erts_bs_get_utf8`: overlong forms, surrogates and
values above `10FFFF` no match), the code point as an integer. `GET_BINARY` of `n` bits
(`SIZE_ALL`: all) returns them as a bitstring, `GET_TAIL` all of them. `SKIP` (code 6) and
`GET_UTF16` / `GET_UTF32` (codes 4, 5) are not modeled: admission refuses them. The compiler never
passes `SKIP` to the thunk (`mach.rs` `sel_bs_skip` is inline; hello88 has no such call site, R3
12-17; SF's probe of `sfrows:bs_thunk_rows/0`, 12-17), nor UTF16 / UTF32 in hello88. -/
def bsmStep (op size flags : Nat) (rest : BitSlice) : Option (Option (FullVal × BitSlice)) :=
  let little := flags &&& 0x12 != 0
  let signed := flags &&& 0x04 != 0
  let take (n : Nat) (v : BitSlice → FullVal) : Option (FullVal × BitSlice) :=
    if n ≤ rest.bits.length then some (v ⟨rest.bits.take n⟩, ⟨rest.bits.drop n⟩) else none
  if op = bsmGetInteger then
    if size ≤ 64 * bsmBigArityMax then
      some (take size fun b => .int (b.integer (if little then .little else .big) signed))
    else none
  else if op = bsmGetFloat then
    some ((floatDecode (if little then .little else .big) size rest.bits).map fun (v, w) =>
      (.floatBits v, ⟨rest.bits.drop w⟩))
  else if op = bsmGetUtf8 then
    some ((utf8Decode rest.bits).map fun (cp, w) => (.int cp, ⟨rest.bits.drop w⟩))
  else if op = bsmGetBinary then
    some (take (if size = bsmSizeAll then rest.bits.length else size) .bitstring)
  else if op = bsmGetTail then some (take rest.bits.length .bitstring)
  else none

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
  | .makeFun, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    ∃ f index caps,
      prog.funcAt (arch.arg s.m 1) = some f ∧ prog.funIndexAt f = some index ∧
      (arch.arg s.m 3).toNat = caps.length ∧ caps.length ≤ abi.xRegs ∧
      ArgsRepr (heapView arch prog s) ((List.range caps.length).map (fun i => ctxWord abi s (.xReg i)))
        caps ∧
      FullRepr (heapView arch prog s') (s'.m.regs arch.retReg)
        (.fn (.local (prog.modAtom f) index (arch.arg s.m 2).toNat) caps)
  | .applyFun, s, tr, w₁, s' =>
    ∃ fv vals,
      FullRepr (heapView arch prog s) (arch.arg s.m 1) fv ∧
      (arch.arg s.m 2).toNat = vals.length ∧ vals.length ≤ abi.xRegs ∧
      ArgsRepr (heapView arch prog s) ((List.range vals.length).map (fun i => ctxWord abi s (.xReg i)))
        vals ∧
      match fv with
      | .fn (.local m index arity) caps =>
        if arity = vals.length then
          tr = [] ∧ w₁ = s.proc.world ∧ vals.length + caps.length ≤ abi.xRegs ∧
          ∃ f, prog.modAtom f = m ∧ prog.funIndexAt f = some index ∧
            prog.funcAt (s'.m.regs arch.retReg) = some f ∧
            ArgsRepr (heapView arch prog s')
              ((List.range (vals.length + caps.length)).map (fun i => ctxWord abi s' (.xReg i)))
              (vals ++ caps)
        else
          s'.m.regs arch.retReg = 0 ∧
          ExcOf arch abi prog s' ⟨.error, .tuple [.atom atomBadarity,
            .tuple [fv, vals.foldr FullVal.cons .nil]], .nil⟩
      | .fn _ _ => False
      | _ => s'.m.regs arch.retReg = 0 ∧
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
      -- The term order over the linked atom table: any name list that agrees with
      -- `prog.atomName` where it is defined.
      (arch.arg s.m 3 = 0 → ∀ (names : List String),
        (∀ i n, names[i]? = some n → n = prog.atomName i) →
        ∀ o, va.compareTerm names vb = some o →
          (s'.m.regs arch.retReg).slt 0#64 = (o == .lt) ∧
            (s'.m.regs arch.retReg == 0#64) = (o == .eq) ∧
            -- The canonical value (`cmp_impl`: `Ordering as i64`).
            s'.m.regs arch.retReg = termCmpCanon o) ∧
      (arch.arg s.m 3 ≠ 0 → (s'.m.regs arch.retReg == 0#64) = va.exactEq vb ∧
        -- The canonical value (`cmp_impl`: `!eq_exact as u64`).
        s'.m.regs arch.retReg = if va.exactEq vb then 0#64 else 1#64)
  | .bsStartMatch, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    ∃ v, FullRepr (heapView arch prog s) (arch.arg s.m 2) v ∧
      match v with
      | .bitstring b =>
        FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) (.atom atomTrue) ∧
        MatchStateAt (heapView arch prog s') s'.m.mem (arch.arg s.m 1) b
      | _ => FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) (.atom atomFalse) ∧
        ∀ i < 32, s'.m.mem (arch.arg s.m 1 + BitVec.ofNat 64 i) = s.m.mem (arch.arg s.m 1 + BitVec.ofNat 64 i)
  | .bsMatch, s, tr, w₁, s' =>
    tr = [] ∧ w₁ = s.proc.world ∧
    ∃ rest, MatchStateAt (heapView arch prog s) s.m.mem (arch.arg s.m 1) rest ∧
      match bsmStep (arch.arg s.m 2).toNat (arch.arg s.m 3).toNat (arch.arg s.m 4).toNat rest with
      | some (some (v, rest')) =>
        FullRepr (heapView arch prog s') (s'.m.regs arch.retReg) v ∧
        MatchStateAt (heapView arch prog s') s'.m.mem (arch.arg s.m 1) rest'
      | some none =>
        s'.m.regs arch.retReg = theNonValue ∧
        MatchStateAt (heapView arch prog s') s'.m.mem (arch.arg s.m 1) rest
      | none => False
  | .unmodeled, _, _, _, _ => False

/-- The words of the stack written by a row. -/
def Written (row : AbiRow) (m : MState) (a : Nat) : Prop :=
  ∃ base len, (base, len) ∈ row.writtenSlots m ∧ base.toNat ≤ a ∧ a + 8 ≤ base.toNat + len

/-- **A step satisfies its row** (design §2). Signals may arrive in any row that runs Rust
(`mayExhaust`), exactly as the table's `signals` relation allows: decoded messages appended to the
mailbox, the world moved on, a pending exit set (the concrete table admits none; with
`Runtime.fetch` it becomes `SIGNAL-FETCH-COMMUTE`, F2). -/
def RowSat (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (signals : W → List FullVal → Option FullVal → W → Prop) (row : AbiRow)
    (s : State W) (tr : Trace) (s' : State W) : Prop :=
  let k := s.m.pc + 1
  -- Where it resumes.
  (match row.resumes with
    | .next => s'.m.pc = k ∧ s'.func = s.func ∧ s'.frames = s.frames ∧ s'.entered = s.entered ∧
        s'.m.regs arch.spReg = s.m.regs arch.spReg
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
    s'.proc.mailbox.take s.proc.mailbox.length = s.proc.mailbox) ∧
  -- The row's own effect, then signal arrival.
  ∃ w₁, RowSem.holds arch abi prog runtime row.sem s tr w₁ s' ∧
    (if row.mayExhaust then
      ∃ msgs exit, signals w₁ msgs exit s'.proc.world ∧
        ArgsRepr (heapView arch prog s') (s'.proc.mailbox.drop s.proc.mailbox.length) msgs ∧
        s.proc.mailbox.length ≤ s'.proc.mailbox.length ∧
        s'.proc.pendingExit = (s.proc.pendingExit.orElse fun _ => exit)
    else
      s'.proc.world = w₁ ∧ s'.proc.mailbox = s.proc.mailbox ∧
        s'.proc.pendingExit = s.proc.pendingExit) ∧
    s'.proc.cursor = s.proc.cursor ∧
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

/-! ## The runtime-entry table (`rt-row-family` v2.1, R1)

One row per runtime entry `MachEv` models, each with its kind (where its behaviour comes from and
what compiled code reads back) and its machine fields. `abiTable` reads its rows from here
(`rowOf ∘ entryOf`), so the table is the single place a row is stated. R2 moves the source of the
table to Rust (`mach_verify::linear::table::RT_ENTRIES`) with this as its checked mirror. -/

/-- The legal row kinds (no product of independent axes: every kind has one interpretation).
`specValue`, `specBool` and `resolver` have no row yet; `specSign` is `BifCmp`'s (`RowSem.termCmp`). -/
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
  /-- The binary-match thunks (`BsStartMatch` / `BsMatch`, G4-bsmatch; `rowOf` dispatches on the
  key, as for `resolver`): they write the caller's 32-byte match-state slot (argument 1). -/
  | rtBsMatch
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
`CallBifDirect` / `ApplyMfaPacked` say `suspends = false` because every admitted F0 builtin
returns without switching the process out (per BIF in R2, not on the thunk); `Yield` says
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
| `CallRt BifCmp` | specSign | no | no | no (`cmp_on_os` returns the comparison word; the comparison allocates nothing and reads no pending exit) | -/
def entryOf : Callee → Option RtEntry
  | .rt .Yield => some ⟨.rt .Yield, .rtYield, 0, true, [], true, true, true⟩
  | .rt .GcAlloc => some ⟨.rt .GcAlloc, .rtGcAlloc, 0, true, [], false, true, false⟩
  | .rt .Raise => some ⟨.rt .Raise, .rtRaise, 0, false, excFields, false, false, true⟩
  | .thunk .bifDirect =>
    some ⟨.thunk .bifDirect, .oracleValue, fpWorld, true, excFields, false, true, false⟩
  | .thunk .applyMfaPacked =>
    some ⟨.thunk .applyMfaPacked, .oracleXRet, fpWorld, true, excFields, false, true, true⟩
  | .grow => some ⟨.grow, .rtGrow, 0, false, [.stackLimit, .savedSp], false, false, false⟩
  -- R-RT-MakeFun / R-RT-ApplyFun (Front B, #1631): collects / mayExit / ctxWrites are #1631's row
  -- (`osBodyRow true true [] / excFields`). The columns #1631 did not state: kind `resolver` (both
  -- return through the resolver selectors `sel_make_fun` / `sel_dyn_call`, README rows); footprint 0
  -- (MakeFun builds on the caller's heap, ApplyFun reads the closure cell: no source state beyond
  -- the heap, which is `collects`); suspends false, the thunk's own value as for ApplyMfaPacked
  -- (`blocking_thunk!` does not trap on a local closure; machev-probe on #1808: 6 MakeFun and 63
  -- ApplyFun calls, every one returned).
  | .rt .MakeFun => some ⟨.rt .MakeFun, .resolver, 0, true, [], false, true, false⟩
  | .rt .ApplyFun => some ⟨.rt .ApplyFun, .resolver, 0, true, excFields, false, true, false⟩
  | .rt .BifCmp => some ⟨.rt .BifCmp, .specSign, 0, false, [], false, false, false⟩
  -- R-RT-BsStartMatch / R-RT-BsMatch (G4-bsmatch): footprint 0 (the match state is a slot of the
  -- caller's frame, the extracted terms are built on the caller's heap); no exception fields;
  -- neither collects: `BsStartMatch` allocates nothing, and every allocation of `bs_match`
  -- (`make_int` / `make_uint` / `make_bignum` / `make_float` / `make_binary` / `make_sub_binary`)
  -- goes through `TermAlloc for Process::alloc_words` (`process.rs:1188-1201`), which on a full
  -- young heap allocates in an overflow fragment (`proc.off`, as BifAdd / BifSub) and lowers
  -- `heap_limit`, never collecting inside Rust code (machev-probe C19: the GC count is the same
  -- before and after every call; lead 12-17 04:11);
  -- `mayExit` false: `@os_body` (`asm_ctx.rs:3682-3713`) and `return_to_compiled` (`asm_ctx.rs:1029`) switch stacks, call and return
  -- without reading a pending exit, as for Send, Raise and GrowStack (Fable P2-1 on #1846, lead
  -- 12-17 04:12; machev-probe: every call of both rows returns). Not admitted.
  | .rt .BsStartMatch => some ⟨.rt .BsStartMatch, .rtBsMatch, 0, false, [], false, false, false⟩
  | .rt .BsMatch => some ⟨.rt .BsMatch, .rtBsMatch, 0, false, [], false, false, false⟩
  | _ => none

/-- The table as a list (the mirror the Rust table is checked against row by row). -/
def rtEntries : List RtEntry :=
  [.rt .Yield, .rt .GcAlloc, .rt .Raise, .thunk .bifDirect, .thunk .applyMfaPacked, .grow,
    .rt .MakeFun, .rt .ApplyFun, .rt .BifCmp, .rt .BsStartMatch, .rt .BsMatch].filterMap entryOf

/-- **The row of an entry**: the kind gives the interpretation (`RowSem`), the entry its machine
fields; for `resolver` the key does (`MakeFun` → `.makeFun`, `ApplyFun` → `.applyFun`, any other
resolver key → `unmodeledRow`). `liveX = 0` for every row today: Yield / GcAlloc / Raise read no x register, GcAlloc sets
them to NIL before a collection, and the BIF branch of `ApplyMfaPacked` consumes its arguments and
returns in `x_regs[0]` (G4-try, 12-13; the export branch keeps its arguments by its own clause). -/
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
    | .oracleXRet => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) (.applyMfa unpack exportOf)
    | .resolver =>
      match e.key with
      | .rt .MakeFun => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .makeFun
      | .rt .ApplyFun => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .applyFun
      | _ => unmodeledRow
    | .specSign => osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .termCmp
    | .specValue | .specBool | .rtSend | .rtRecv => unmodeledRow
    | .rtBsMatch =>
      match e.key with
      | .rt .BsStartMatch =>
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .bsStartMatch with
          writtenSlots := fun m => [(arch.arg m 1, 32)] }
      | .rt .BsMatch =>
        { osBodyRow e.collects e.mayExit e.ctxWrites (fun _ => 0) .bsMatch with
          writtenSlots := fun m => [(arch.arg m 1, 32)] }
      | _ => unmodeledRow

/-- **The concrete table**: every row is `rowOf` of its entry (`entryOf`). -/
def abiTable (arch : Arch) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : AbiTable W where
  thunkOf := thunkOf
  signals w msgs exit w' := msgs = [] ∧ exit = none ∧ w' = w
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
admitted, the receive rows' `fpMailbox`, need not be; with today's eight rows the unconditional form
still holds, the guard makes room for Front C's #1704 rows), and a `Spec` kind does not suspend
(Fable, v2.1). Not in the headline closure (`abiTable` reads only `rowOf` / `entryOf`): a check of
the table, not part of the statement. -/
theorem rtEntries_ok : ∀ e ∈ rtEntries, (e.admitted = true → e.footprint &&& certifiedFootprint = e.footprint) ∧
    (e.kind.isSpec = true → e.suspends = false) := by decide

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
end by `Ends.exited`), some edge leaves it. The source side's progress (the SSA → `MachEv` hop);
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
* `exited`: at a runtime call whose row `mayExit`, under `CallSiteOk`: the pending exit. A
  `GrowStack` whose stack reservation is exhausted is `MachEv.StackExit` (the process exits with
  `system_limit`, the instance continues), a separate resource terminal with no source
  counterpart (lead ruling 12-10 15:10). Exits caused by signals arriving during the call
  come with the non-message signal design (Front C, after 12-11 00:00) as a further constructor.

Ordinary ops and `Trap` never end a run: a `fault` state has no edge and no end (stuck). -/
inductive MachEv.Ends {W : Type} (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog)
    (tbl : MachEv.AbiTable W) : MachEv.State W → Trace → Final → Prop where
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
  | exited {s c e} : s.outcome = .running → tbl.calleeAt prog s.func s.m.pc = some c →
      MachEv.CallSiteOk arch abi prog (tbl.row c) c s → (tbl.row c).mayExit = true →
      (∃ r, s.proc.pendingExit = some r ∧ e = MachEv.exitOf r) →
      MachEv.Ends arch abi prog tbl s [.evExit e] (.exited e)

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

end BeamcProofs.Sim
