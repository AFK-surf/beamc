/-
`MachEv`: the machine-level event LTS over whole `mach::MachOp` programs (V2 spec r2 §3).

`MachStep` (`Sim/MachToIsa.lean`) covers the local, straight-line and intra-function branch ops
of one function. `MachEv` adds the control, call, runtime-call, frame and trap ops on top of it:

* physical return addresses: a call pushes `Prog.retAddr cur (pc+1)` (x86-64 `call`: SP − 8 and a
  store at the new SP; AArch64 `bl`/`blr`: `x30`), and `Ret` reads it back (`raOf`). A ghost call
  stack of `MachFrame`s (caller, return op, SP after the push) must agree with it on every `Ret`;
* the current function, whose op list and constants (`MState.env`) are switched on call, tail and
  return edges;
* the runtime world `W` and an outcome (`running` / `returned` / `fault`).

Runtime helpers stay abstract: `RtContract` classifies each `RtSym` and native-thunk id by a single
function (`kind`, `thunk`) and gives the trusted effect relations over the whole `State` (so the
collector and the exception unwinder can see the call stack). `RtContract.WellFormed` pins those
relations to the `R-RT-*` register models of `proofs/README.md`.

Quantification: the MachEv → lowered hop is proved for every `rt` with `WellFormed arch rt`; the
ISA → MachEv hop instantiates one `rt` (the native runtime model) and proves both its
`WellFormed` and the refinement, so a degenerate `rt` cannot make the composition vacuous.
Definitions only: no theorems yet.
-/
import BeamcProofs.Sim.MachToIsa
import BeamcProofs.Sim.MachToIsa.EventTrace
import BeamcProofs.Sim.FullRepr

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open beamc_core BeamcProofs.Spec

namespace MachEv

/-- How a `MachEv` run ends. `Trap` (`ud2` / `brk #0`, see `Sim/MachToIsa/Trap.lean`) is
`fault`; `Ret` with an empty frame stack is `returned` with the return register's word. -/
inductive Outcome where
  | running
  | returned (v : BitVec 64)
  | fault

/-- How a runtime symbol behaves (one class per symbol: no overlap, no gap). -/
inductive RtKind where
  /-- No event, no world effect (`Prim`, `MakeFun`, `BsMatch`, `BifAdd`/`BifSub` …). -/
  | silent
  /-- `BifCmp` (R-RT-BifCmp): no `@os_body`, preserves every allocatable register outside
  `Arch.cmpClobbers`, never collects. -/
  | cmp
  /-- `GcAlloc`: a GC safepoint. -/
  | gc
  /-- Through the BIF oracle (`Runtime.invokeBif`). -/
  | bif
  /-- An `ObsEvent` (`Yield`, `Send`, receive …). -/
  | observable
  /-- Raises: records the exception in `ctx` and returns (`Raise`). -/
  | raise

/-- Native thunks reached by `CallFunc` to a reserved id (not a compiled function). -/
inductive ThunkKind where
  /-- `beamrt_call_bif_direct` (`NativeThunk::CallBifDirect`): BEAM-ABI BIF call. -/
  | bifDirect
  /-- `ApplyMfaPacked` (`mach.rs` ≈3064). -/
  | applyMfaPacked
  /-- `RecvNext` (`mach.rs` ≈11818). -/
  | recvNext
  /-- `FlatMapGet1` / `FlatMapPut1` (`mach/flatmap.rs` ≈806, ≈888). -/
  | flatMapGet1
  | flatMapPut1

/-- The target facts `MachEv` needs.

* `spReg` / `retReg`: Mach register numbers of the stack pointer and the BEAM-ABI return
  register.
* `havoc`: registers whose value is arbitrary after a call, tail or return edge. AArch64
  cross-function branches may pass a linker veneer that clobbers `x16`/`x17`; x86-64 has none.
* `csrs`: the canonical callee-saved GPRs in ascending CSR slot order (`mach::csr_regs`).
* `csrSaveSlotOffset frame n k`: byte offset from the post-`FrameEnter` SP of ascending saved
  slot `k` out of `n` saved CSRs (`beamrt::gc::csr_save_slot_offset`). -/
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
  /-- The pinned `ctx` register (`r15` / `x28`), preserved by every runtime call (R-RT-OSBODY). -/
  ctxReg : Nat
  /-- Registers R-GROW preserves besides SP / `ctx` / the CSRs: the argument registers (x86-64
  `rdi rsi rdx rcx r8 r9`; AArch64 `x0..x7`), the pinned heap-top / reds registers (`r13 r14`;
  `x26 x27`, callee-saved and untouched by the thunk) and, on AArch64, `x30` (the encoder moves
  the link to `x10` before `bl`, and the thunk returns with `x30` restored from it). -/
  growKeeps : List Nat
  /-- R-RT-BifCmp: every register `BifCmp` may change, allocatable or not: its argument and
  return registers, the fast-path scratch (`r10 r11`; `x15..x17`), the slow path's FP scratch
  (`xmm14 xmm15`; `d30 d31`) and, on AArch64, the link `x30` (`CallRt` is a `bl`) and the
  veneer registers. -/
  cmpClobbers : List Nat
  /-- Every register a process-stack thunk may change (`R-RT-FLATMAP`, `R-RT-RECVNEXT`), besides
  the heap-top register for `FlatMapPut1`; on AArch64 this includes the link `x30` (the thunk is
  entered by `bl`) and the veneer registers `x16 x17`. -/
  thunkClobbers : ThunkKind → List Nat
  /-- The heap-top register (`r13` / `x26`). -/
  heapReg : Nat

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
  growKeeps := [7, 6, 2, 1, 8, 9, 13, 14]
  cmpClobbers := [0, 1, 2, 6, 7, 10, 11, 46, 47]
  thunkClobbers
    | .flatMapGet1 => [0, 10, 11]
    | .flatMapPut1 => [0, 7, 10, 11]
    | .recvNext => [0, 1, 10]
    | _ => []
  heapReg := 13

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
  growKeeps := [0, 1, 2, 3, 4, 5, 6, 7, 26, 27, 30]
  cmpClobbers := [0, 1, 2, 3, 15, 16, 17, 30, 62, 63]
  thunkClobbers
    | .flatMapGet1 => [0, 15, 16, 17, 30]
    | .flatMapPut1 => [0, 15, 16, 17, 30]
    | .recvNext => [0, 9, 10, 11, 16, 17, 30]
    | _ => []
  heapReg := 26

/-- The CSRs selected by a function's `saved_csr_mask` (bit `i` = `csrs[i]`), in ascending
slot order. -/
def savedCsrs : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, mask => (if mask % 2 = 1 then [r] else []) ++ savedCsrs rs (mask / 2)

/-- The whole program: per-function op lists and constants, the per-function saved-CSR mask,
the resolution of indirect-call / indirect-tail targets (x-entry address → function, entered at
op 0: the address the selector loads is the function's x-entry, whose first op is the body's
op 0; runtime exports resolve the same way, `R-RT-XENTRY`), and the abstract code address of each
op (`retAddr f k`: the address of op `k` of function `f`, instantiated by the ISA hop from the
layout witness), with `entryRet` the return address the boot trampoline passes. -/
structure Prog where
  funcs : List (List mach.MachOp)
  consts : Nat → MachConsts
  savedCsrMask : Nat → Nat
  funcAt : BitVec 64 → Option Nat
  retAddr : Nat → Nat → BitVec 64
  entryRet : BitVec 64
  /-- Each function's frame size (`PhysMachFunction.frame_size`). -/
  frameSize : Nat → Nat

def Prog.opAt (p : Prog) (f pc : Nat) : Option mach.MachOp :=
  p.funcs[f]? >>= fun ops => ops[pc]?

/-- The CSRs saved by function `f`'s frame. -/
def Prog.saved (p : Prog) (arch : Arch) (f : Nat) : List Nat :=
  savedCsrs arch.csrs (p.savedCsrMask f)

/-- The ops `MachStep` does not describe (defined semantically, not by enumeration): they are
exactly the ops with their own `MachEvStep` edge. `localOp` needs only a `MachStep`, so an op
added to `MachStep` later becomes local without changing this file. -/
def IsControl (op : mach.MachOp) : Prop :=
  ∀ (ops : List mach.MachOp) (m m' : MState), ops[m.pc]? = some op → ¬ MachStep ops m m'

/-- Events a non-BIF runtime helper may produce: `EventEdge.observable`'s set plus the scheduler
`evYield` of `CallRt Yield`. A native `EventEdge.reduction` (the whole reds check of a reds site)
corresponds to the MachEv path `AluRI Sub reds` · `Jcc` · (`CallRt Yield` when taken), whose
trace is the same `yieldTrace`; `eraseRuntimeEvents` drops it on both sides. -/
def ObsEvent : Event → Prop
  | .evApply .. | .evFunCall .. | .evSend .. | .evRecv .. | .evYield => True
  | _ => False

/-- The ops that call into the runtime: only these may end a run with an exit or a fail-stop. -/
def IsRuntimeCall (prog : Prog) (thunk : Nat → Option ThunkKind) (f pc : Nat) : Prop :=
  (∃ sym sp, prog.opAt f pc = some (.CallRt sym sp)) ∨
  (∃ frame, prog.opAt f pc = some (.GrowStack frame)) ∨
  (∃ g sp k, prog.opAt f pc = some (.CallFunc g sp) ∧ thunk g.val = some k)

end MachEv

/-- A ghost call-stack entry: the caller, the op to return to, and the SP right after the call
pushed its return address (the callee's entry SP). Every `Ret` checks it against the physical
return address (`MachEv.raOf`). -/
structure MachFrame where
  func : Nat
  retOp : Nat
  sp : BitVec 64

namespace MachEv

structure State (W : Type) where
  m : MState
  func : Nat
  frames : List MachFrame
  world : W
  outcome : Outcome
  /-- Ghost: the top of the process stack (fixed at boot; the stack never moves, R-GROW). The
  live stack is `[SP, stackTop)`. -/
  stackTop : BitVec 64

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

/-- The word at `l` is unchanged, or a collection moved the term it represents: it represented
`v` before and represents the same `v` after (`R-GC-CSR` / `P-RGC1`). -/
def Relocated {W : Type} (s s' : State W) (l : Loc) : Prop :=
  s'.read l = s.read l ∨ ∃ v, FullRepr s.m.mem (s.read l) v ∧ FullRepr s'.m.mem (s'.read l) v

/-- An aligned word of the live process stack `[SP, stackTop)`. -/
def InStack {W : Type} (arch : Arch) (s : State W) (a : BitVec 64) : Prop :=
  a.toNat % 8 = 0 ∧ (s.m.regs arch.spReg).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.stackTop.toNat

/-- The trusted runtime contract, over whole `State`s (the collector reads return addresses and
StackMap rows along the stack, `P-RGC1` / `R-GC-CSR`; the unwinder walks it too). `abi` is the
BIF-oracle and event boundary (`EventABI` over `State W`). Every field is constrained by
`WellFormed`, row by row against `proofs/README.md` (facts: C2, `rt-contract-facts`,
main `6adb6a5a`). -/
structure RtContract (W : Type) where
  /-- The class of each runtime symbol. -/
  kind : mach.RtSym → RtKind
  /-- Whether the entry may run a collection (R-RT facts Q1: `GcAlloc`, `Prim` for
  `OP_BS_CREATE_BIN` / `OP_GET_EXCEPTION`, `ApplyMfa(Packed)`, `ApplyFun` through an export,
  `CallBifDirect`, and `Yield` / `RecvWait` while suspended). -/
  collects : mach.RtSym → Bool
  /-- Whether the entry writes the caller's frame (`BsStartMatch` / `BsMatch` write their match
  state slot). -/
  writesFrame : mach.RtSym → Bool
  /-- The native thunk behind a reserved `CallFunc` id, if any. -/
  thunk : Nat → Option ThunkKind
  /-- The root locations at the current call site: the StackMap rows of this call site and of
  every caller frame (read through the ghost frames), stack slots and `PhysReg` CSRs. -/
  roots : State W → List Loc
  /-- `RtKind.silent` / `.raise` / `.cmp` helpers. -/
  silentStep : mach.RtSym → State W → State W → Prop
  abi : EventABI (State W) W
  /-- Native thunks other than `bifDirect`. -/
  thunkStep : ThunkKind → State W → Trace → State W → Prop
  /-- R-GROW: `beamrt_grow_stack(ctx, frame)` and the resume on `ctx.saved_sp`. -/
  grow : Nat → State W → State W → Prop
  /-- A runtime call that leaves the process: a pending exit through `exit_helper`,
  `system_limit` from R-GROW, a kill while suspended. -/
  exitAt : State W → Trace → Exception → Prop
  /-- An instance-level fail-stop at a runtime call (the collector's `fatal::out_of_memory`
  `_exit`s the OS process). Same definition as V5's `failStopAt` / `FAILSTOP-SCOPE` once it lands. -/
  failStop : State W → Prop
  /-- How a top-level return ends the run (R-RT-BOOT-RET). -/
  final : State W → BitVec 64 → Trace → Final → Prop

/-- What every runtime return keeps: pc + 1 in the same function, frames and outcome, constants,
SP, flags forgotten. -/
def ResumeNext {W : Type} (arch : Arch) (s s' : State W) : Prop :=
  s'.m.pc = s.m.pc + 1 ∧ s'.func = s.func ∧ s'.frames = s.frames ∧ s'.outcome = s.outcome ∧
  s'.stackTop = s.stackTop ∧ s'.m.env = s.m.env ∧
  s'.m.regs arch.spReg = s.m.regs arch.spReg ∧
  s'.m.flags = none ∧ s'.m.mulOverflow = none ∧ s'.m.xflags = none

/-- The live stack after a runtime call: non-root words are unchanged (outside the caller's own
frame when the entry writes it); with `collect`, root words and CSRs may only be `Relocated`. -/
def StackKept {W : Type} (arch : Arch) (prog : Prog) (rt : RtContract W) (collect frameW : Bool)
    (s s' : State W) : Prop :=
  (∀ a, InStack arch s a →
    (frameW = true ∧ a.toNat < (s.m.regs arch.spReg).toNat + prog.frameSize s.func) ∨
    s'.read (.slot a) = s.read (.slot a) ∨
    (collect = true ∧ Loc.slot a ∈ rt.roots s ∧ Relocated s s' (.slot a))) ∧
  (∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r ∨
    (collect = true ∧ Loc.reg r ∈ rt.roots s ∧ Relocated s s' (.reg r)))

/-- R-RT-OSBODY: `ctx` preserved, CSRs reloaded from `cs_regs` (equal, or `Relocated` by a
collection), the live stack kept, every other register arbitrary (`heap_top` / `reds_left`
reloaded; AArch64 `x29`, `d8..d15` zeroed after a suspension). -/
def OsBodyPost {W : Type} (arch : Arch) (prog : Prog) (rt : RtContract W) (collect frameW : Bool)
    (s s' : State W) : Prop :=
  ResumeNext arch s s' ∧ s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg ∧
  StackKept arch prog rt collect frameW s s'

/-- `THE_NON_VALUE` (`abi::THE_NON_VALUE`). -/
def theNonValue : BitVec 64 := 0x13

/-- The constraints tying an `RtContract` to the `R-RT-*` rows (`proofs/README.md`). -/
structure RtContract.WellFormed {W : Type} (arch : Arch) (prog : Prog) (rt : RtContract W) :
    Prop where
  /-- R-RT-OSBODY (and the helper rows): silent / raise helpers, no world effect. -/
  silent : ∀ sym s s', rt.silentStep sym s s' → rt.kind sym ≠ .cmp →
    OsBodyPost arch prog rt (rt.collects sym) (rt.writesFrame sym) s s' ∧ s'.world = s.world
  /-- R-RT-BifCmp: only `cmpClobbers` change; no collection, stack kept, no world effect. -/
  cmp : ∀ sym s s', rt.silentStep sym s s' → rt.kind sym = .cmp →
    ResumeNext arch s s' ∧ (∀ r, r ∉ arch.cmpClobbers → s'.m.regs r = s.m.regs r) ∧
    StackKept arch prog rt false false s s' ∧ s'.world = s.world
  /-- R-RT-GcAlloc: a collecting OSBODY entry, no world effect. -/
  gc : ∀ s words s', rt.abi.gcAt s words s' →
    OsBodyPost arch prog rt true false s s' ∧ s'.world = s.world
  /-- BIF resume (`CallRt` BIF helpers and R-RT-CallBifDirect): collecting OSBODY entry; the result
  in `retReg` represents the returned term, or is `THE_NON_VALUE` on an exception. -/
  bifResume : ∀ s outcome s', rt.abi.resumeBif s outcome s' →
    OsBodyPost arch prog rt true false s s' ∧
    (match outcome with
      | .returned v => FullRepr s'.m.mem (s'.m.regs arch.retReg) v
      | .raised _ => s'.m.regs arch.retReg = theNonValue)
  /-- Observable entries (`Yield`, `Send`, receive …): OSBODY, collecting only as `collects`
  says (a suspension may collect). -/
  observable : ∀ sym s e w w' s', rt.kind sym = .observable →
    rt.abi.otherEvent s e w w' s' → OsBodyPost arch prog rt (rt.collects sym) false s s'
  /-- Process-stack thunks (R-RT-FLATMAP, R-RT-RECVNEXT): only their clobber set changes (and
  the heap top for `FlatMapPut1`), the live stack is kept, nothing is collected; other thunks
  (`ApplyMfaPacked` → `ApplyMfa`) are collecting OSBODY entries. -/
  thunk : ∀ k s tr s', rt.thunkStep k s tr s' →
    (k = .flatMapGet1 ∨ k = .flatMapPut1 ∨ k = .recvNext) ∧ ResumeNext arch s s' ∧
      (∀ r, r ∉ arch.thunkClobbers k → (k = .flatMapPut1 → r ≠ arch.heapReg) →
        s'.m.regs r = s.m.regs r) ∧
      StackKept arch prog rt false false s s' ∧ tr = [] ∧ s'.world = s.world ∨
    k = .applyMfaPacked ∧ OsBodyPost arch prog rt true false s s'
  /-- R-GROW: resumes at pc + 1 on the same SP (the stack never moves); `ctx`, the CSRs and
  `growKeeps` preserved, the stack kept, no collection, no world effect. -/
  grow : ∀ frame s s', rt.grow frame s s' →
    ResumeNext arch s s' ∧ s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg ∧
    (∀ r ∈ arch.growKeeps, s'.m.regs r = s.m.regs r) ∧
    StackKept arch prog rt false false s s' ∧ s'.world = s.world
  /-- Exits only at runtime calls, with the exit event as their trace. -/
  exitAt : ∀ s tr e, rt.exitAt s tr e →
    IsRuntimeCall prog rt.thunk s.func s.m.pc ∧ tr = [.evExit e]
  failStop : ∀ s, rt.failStop s → IsRuntimeCall prog rt.thunk s.func s.m.pc
  /-- R-RT-BOOT-RET: a returned term, or `THE_NON_VALUE` with the recorded exception. -/
  final : ∀ s w tr f, rt.final s w tr f →
    (∃ v, FullRepr s.m.mem w v ∧ tr = [.evReturn v] ∧ f = .returned v) ∨
    (w = theNonValue ∧ ∃ e, tr = [.evExit e] ∧ f = .exited e)

/-- The frame-size premise every function satisfies (`mach_verify` checks it): a nonzero frame
holds all saved CSR slots (and the AArch64 LR slot) and fits in 31 bits. -/
def Prog.FrameFits (arch : Arch) (prog : Prog) : Prop :=
  ∀ f, prog.frameSize f = 0 ∨
    (8 * ((prog.saved arch f).length + (if arch.lr.isSome then 1 else 0)) ≤ prog.frameSize f ∧
      prog.frameSize f < 2 ^ 31)

/-- A run's initial state: op 0 of the entry function, empty ghost stack, the boot return
address in place. -/
def Init {W : Type} (arch : Arch) (prog : Prog) (f : Nat) (s : State W) : Prop :=
  s.func = f ∧ s.m.pc = 0 ∧ s.frames = [] ∧ s.outcome = .running ∧ raOf arch s.m = prog.entryRet ∧
  s.m.env = prog.consts f

end MachEv

open MachEv in
/-- One `MachEv` edge. Every edge starts from a `running` state. -/
inductive MachEvStep {W : Type} (arch : Arch) (prog : Prog) (rt : RtContract W)
    (runtime : Runtime W) : State W → Trace → State W → Prop where
  /-- Local ops: `MachStep` in the current function. -/
  | localOp {s ops m'} : s.outcome = .running → prog.funcs[s.func]? = some ops →
      MachStep ops s.m m' →
      MachEvStep arch prog rt runtime s [] { s with m := m' }
  /-- Silent / raising runtime helper. -/
  | helper {s sym sp s'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallRt sym sp) →
      (rt.kind sym = .silent ∨ rt.kind sym = .raise ∨ rt.kind sym = .cmp) →
      rt.silentStep sym s s' →
      MachEvStep arch prog rt runtime s [] s'
  /-- `CallRt` of a GC helper: a GC safepoint. -/
  | gc {s sym sp words s'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallRt sym sp) → rt.kind sym = .gc →
      rt.abi.gcAt s words s' →
      MachEvStep arch prog rt runtime s [.evGcSafepoint words] s'
  /-- A BIF through the runtime oracle (as `EventEdge.bif`): a `CallRt` of a BIF helper, or a
  `CallFunc` to the `bifDirect` thunk (direct BIF call / BIF tail call). -/
  | bifCall {s call req outcome next s'} : s.outcome = .running →
      ((∃ sym sp, prog.opAt s.func s.m.pc = some (.CallRt sym sp) ∧ rt.kind sym = .bif) ∨
        (∃ g sp, prog.opAt s.func s.m.pc = some (.CallFunc g sp) ∧
          rt.thunk g.val = some .bifDirect)) →
      rt.abi.bifAt s = some call →
      BifRequest.at runtime.atoms (rt.abi.definingModule s) call.modAtom call.funAtom
        call.args = req →
      runtime.invokeBif s.world req = (outcome, next) →
      rt.abi.resumeBif s outcome s' →
      MachEvStep arch prog rt runtime s [req.event outcome] { s' with world := next }
  /-- Other observable helper (as `EventEdge.observable`, plus `evYield`). -/
  | obs {s sym sp event next s'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallRt sym sp) → rt.kind sym = .observable →
      ObsEvent event → rt.abi.otherEvent s event s.world next s' →
      MachEvStep arch prog rt runtime s [event] { s' with world := next }
  /-- Another native thunk reached by `CallFunc` to a reserved id. -/
  | thunkCall {s g sp k tr s'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallFunc g sp) → rt.thunk g.val = some k →
      k ≠ .bifDirect → rt.thunkStep k s tr s' →
      MachEvStep arch prog rt runtime s tr s'
  | callFunc {s f sp m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallFunc f sp) → rt.thunk f.val = none →
      f.val < prog.funcs.length →
      CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f.val) m' →
      MachEvStep arch prog rt runtime s []
        { s with m := m', func := f.val,
                 frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames }
  | callInd {s r sp f m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.CallInd r sp) → prog.funcAt (s.m.regs r.val) = some f →
      f < prog.funcs.length →
      CallPost arch (prog.retAddr s.func (s.m.pc + 1)) s.m (prog.consts f) m' →
      MachEvStep arch prog rt runtime s []
        { s with m := m', func := f,
                 frames := ⟨s.func, s.m.pc + 1, m'.regs arch.spReg⟩ :: s.frames }
  /-- `Ret` to the caller: SP back at the callee's entry SP and the physical return address equal
  to the frame's. -/
  | ret {s fr rest m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some .Ret → s.frames = fr :: rest →
      s.m.regs arch.spReg = fr.sp → raOf arch s.m = prog.retAddr fr.func fr.retOp →
      RetPost arch s.m (prog.consts fr.func) fr.retOp m' →
      MachEvStep arch prog rt runtime s [] { s with m := m', func := fr.func, frames := rest }
  /-- `Ret` from the entry function, to the boot trampoline. The SP / CSR state the trampoline
  expects is part of R-RT-BOOT-RET (not checked here). -/
  | retTop {s} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some .Ret → s.frames = [] → raOf arch s.m = prog.entryRet →
      MachEvStep arch prog rt runtime s [] { s with outcome := .returned (s.m.regs arch.retReg) }
  | tailFunc {s f m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.TailJmpFunc f) → rt.thunk f.val = none →
      f.val < prog.funcs.length →
      TailPost arch s.m (prog.consts f.val) m' →
      MachEvStep arch prog rt runtime s [] { s with m := m', func := f.val }
  | tailInd {s r f m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.TailJmpInd r) → prog.funcAt (s.m.regs r.val) = some f →
      f < prog.funcs.length → TailPost arch s.m (prog.consts f) m' →
      MachEvStep arch prog rt runtime s [] { s with m := m', func := f }
  /-- `FrameEnter 0` / `FrameExit 0` emit nothing. -/
  | frameNop {s frame} : s.outcome = .running →
      (prog.opAt s.func s.m.pc = some (.FrameEnter frame) ∨
        prog.opAt s.func s.m.pc = some (.FrameExit frame)) → frame.val = 0 →
      MachEvStep arch prog rt runtime s [] { s with m := s.m.adv }
  | frameEnter {s frame m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.FrameEnter frame) → frame.val ≠ 0 →
      FrameEnterPost arch (prog.saved arch s.func) frame.val s.m m' →
      MachEvStep arch prog rt runtime s [] { s with m := m' }
  | frameExit {s frame m'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.FrameExit frame) → frame.val ≠ 0 →
      FrameExitPost arch (prog.saved arch s.func) frame.val s.m m' →
      MachEvStep arch prog rt runtime s [] { s with m := m' }
  /-- `GrowStack frame`: trusted R-GROW relation. -/
  | grow {s frame s'} : s.outcome = .running →
      prog.opAt s.func s.m.pc = some (.GrowStack frame) → rt.grow frame.val s s' →
      MachEvStep arch prog rt runtime s [] s'
  | trap {s} : s.outcome = .running → prog.opAt s.func s.m.pc = some .Trap →
      MachEvStep arch prog rt runtime s [] { s with outcome := .fault }

/-- How a `MachEv` run ends:
* after a top-level `Ret` (`outcome = returned w`), as the contract `final` reads the result;
* at a runtime call that leaves the process (`exitAt`: a pending exit, `system_limit`, a kill).
Ordinary ops and `Trap` never end a run: a `fault` state has no edge and no end (stuck). -/
inductive MachEv.Ends {W : Type} (arch : MachEv.Arch) (prog : MachEv.Prog)
    (rt : MachEv.RtContract W) : MachEv.State W → Trace → Final → Prop where
  | returned {s w trace final} : s.outcome = .returned w → rt.final s w trace final →
      MachEv.Ends arch prog rt s trace final
  | exited {s trace e} : s.outcome = .running →
      MachEv.IsRuntimeCall prog rt.thunk s.func s.m.pc → rt.exitAt s trace e →
      MachEv.Ends arch prog rt s trace (.exited e)

/-- An instance-level fail-stop: only at a runtime call, only under the contract `failStop`
(resource exhaustion). Not an `Ends`: it is the permitted non-progress of `BackendSim.progress`. -/
def MachEv.Halts {W : Type} (prog : MachEv.Prog) (rt : MachEv.RtContract W)
    (s : MachEv.State W) : Prop :=
  s.outcome = .running ∧ MachEv.IsRuntimeCall prog rt.thunk s.func s.m.pc ∧ rt.failStop s

end BeamcProofs.Sim
