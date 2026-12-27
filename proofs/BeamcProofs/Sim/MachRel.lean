/-
`MachRel`: the boundary relation of the MachEv → lowered `FullSsa` hop (F0 ledger rows 21, 22),
over `MachEv` r4.

`MachRel arch abi prog cert bootSp s t` relates a `MachEv.State` `s` to a lowered `FullSsa` state
`t` (`FullMachine.State`) at a **template boundary**: `t` is about to execute row `pc` of its
function and `s` is at the first Mach op of the template instance that implements that row. It is
the `R` of `TemplateSim` (`Refine/TemplateSim.lean`); each template's in-flight relation `Rin` is
defined with its lemma.

The relation is parametric in a certificate `Cert`, one `FuncCert` per Mach function: what
`mach_verify::linear` checks for that function (its lowered SSA function, where it sits in the
`FullSsa` program, the template boundaries and return points, the validated regalloc locations).

Clauses:

* **Control.** `s` runs the Mach function of `t`'s function, at the op the certificate gives for
  `t`'s row, with that function's constants, and `ctx` in its register.
* **Values.** Every SSA value the `FullSsa` registers hold (read through
  `CoreToFullSsa.operand`) that has a location at this row holds there a word representing it at
  its SSA type (`LaneRepr` over `MachEv.heapView`). Registers read the register file; spill slots
  are relative to the current SP. `SsaSym.RegsTyped` is carried too; it is established by K2's
  `typed_reachable_f0`, whose premises (the `WfTyped` / `verify_code` source for `lower_rt`'s
  output, and the bridge from `F0Row` to the BEAM fragment) stay explicit premises of whoever
  cites it, not assumptions of this relation.
* **Frames.** The ghost Mach frames and the `FullSsa` continuations correspond one to one,
  innermost first: function, return op, the caller's values across the call (spill slots relative
  to the caller's SP, or CSRs read from the save slot of the outermost callee below that saved
  them, `callerCsr`).
* **Stack.** Each activation's entry SP is its frame's recorded SP (`bootSp` for the entry
  function); the current SP is the entry SP, minus the frame after `FrameEnter` (`s.entered`); the
  caller's SP at a call is the callee's entry SP plus the pushed return address; every return
  address is where the target keeps it. Entry SPs are entry-aligned, inside
  `[stackLo, stackTop]`, and `stack_limit` lies between the guard above `stackLo` and the entry SP
  (R-STACK): this is what yields `CallSiteOk` at every runtime call of a template.
* **Entry.** Every boundary is after the function's entry template (`entered`: `FrameEnter` has
  run, or the frame is zero). The entry template (`table.rs` `entry`: stack check, `FrameEnter`,
  argument moves) runs from op 0 (`MachEv.Init`, or a call) to the first row's boundary and is part
  of no row's instance; a silent first row shares that boundary (`Sim/F0/Entry.lean`).
* **Separation.** The young generation lies below `heap_limit` and outside the process stack and
  the `ctx` words (`MachEv.Separated`): a frame-slot or x-register store keeps `heapView`.
* **Process.** The machine may be a few fetches ahead of the source (`ahead`: the machine's
  world is the source's after `pending`, its mailbox words the source's messages and then
  `pending`; SIGNAL-FETCH-COMMUTE, message half); no pending exit.

Not covered yet (the relation requires their absence): exception handlers and caught exceptions
(`try` / `catch`), multi-value continuations (`workerDsts`).

**Left to the certificate's well-formedness (`Cert.WellFormed`, written with the template
lemmas, checked by `mach_verify::linear`):** completeness: every value used at or after row
`pc` has a `loc` there, and every value live across a call has a `locAcross` (otherwise `ValsRel`
holds vacuously); the `FullSsa` row at each certified `pc` is the
lowering of `fc.fn` at `fc.base` (`CoreToFullSsa.ModuleFunctionAt`); `prog.modAtom` agrees with
`fc.modAtom`; `Term` values live across a collecting call are in its StackMap row; slot offsets
are multiples of 8 below the save area; frames have the target's parity; AArch64 callers have
nonzero frames (so their return address is in the LR slot). Every boundary is after the entry
template (`entered`); `opAt` of the first row is the op after it (`Sim/F0/CertWF.lean`).

**Left to the top theorem's premises:** the entry function's arguments in the argument
registers (`MachEv.Init` does not fix them), an empty mailbox and equal worlds at boot.

**Typing.** `RegsTyped` of the current frame is kept by K2's single-step preservation
(`typed_reachable_f0` / `_f1`); a caller frame's `RegsTyped` holds at the call and is frozen in
its continuation (the call's destination is written only on return).

**F0 restrictions this relation relies on, open items:** `ApplyMfaPacked` resolves the F0
builtins to the BIF branch (`RowSem.applyMfa` resolves a builtin before the exports, as
beamrt's resolver does): the x-entry branch needs `MachEv`'s
indirect entry to load `ctx.x_regs` into the argument registers (R-RT-XENTRY), which comes with
F1. The uncaught exit after `Raise` is matched up to the stack trace: by Front C's ruling
(2026-12-10) `evExit`'s `stacktrace` is erased by the observation relation (V5, `Top/Pipeline.lean`),
so `Abi.traceRepr` stays opaque.

Definitions only: no theorems, no `sorry`.
-/
import BeamcProofs.Sim.MachEv
import BeamcProofs.SsaSym.Typed

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

open BeamcProofs.Spec FullMachine
open BeamcCore.Opt

namespace MachRel

open MachEv

/-- Where an SSA value is at a boundary: a frame location, or a constant word that is not kept
anywhere and is materialised at its uses (`plan.skip_def` with a known constant, `mach.rs:3094`). -/
inductive VLoc where
  | at (l : FLoc)
  | imm (w : BitVec 64)

/-- What `mach_verify::linear` certifies for one Mach function. -/
structure FuncCert where
  /-- The lowered SSA function it implements. -/
  fn : ssa.SsaFunction
  /-- Its module and its base row in that module's `FullSsa` program
  (`CoreToFullSsa.ModuleFunctionAt`). -/
  modAtom : Nat
  base : Nat
  /-- The entry parameters (`CoreToFullSsa.slot`). -/
  entry : List ssa.ValId
  /-- Template boundaries: the Mach op where the instance implementing `FullSsa` row `pc`
  starts. -/
  opAt : Nat → Option Nat
  /-- Return points: the Mach op a call returns to, by the `FullSsa` row the continuation resumes
  at (the call row + 1). -/
  retOpAt : Nat → Option Nat
  /-- The location of SSA value `id` at the boundary before row `pc`; `none` when it is not live
  there. -/
  loc : Nat → ssa.ValId → Option VLoc
  /-- The location of `id` across the call whose continuation resumes at row `pc` (a spill slot or
  a CSR). -/
  locAcross : Nat → ssa.ValId → Option VLoc

/-- The certificate of a program: the `FuncCert` of each Mach function. -/
structure Cert where
  funcs : Nat → Option FuncCert

variable {W : Type}

/-- The function whose activation sits directly below boundary `d`: the current function for
`d = 0`, else the function of frame `d - 1`. Boundary `d` is the call from frame `d` (or from
the boot trampoline when `d = s.frames.length`) into that function. -/
def calleeAt (s : MachEv.State W) : Nat → Nat
  | 0 => s.func
  | d + 1 => (s.frames[d]?.map (·.func)).getD 0

/-- The entry SP of the activation below boundary `d`. -/
def entrySpAt (s : MachEv.State W) (bootSp : BitVec 64) (d : Nat) : BitVec 64 :=
  (s.frames[d]?.map (·.sp)).getD bootSp

/-- The return address into the caller at boundary `d`. -/
def retAddrAt (prog : Prog) (s : MachEv.State W) (d : Nat) : BitVec 64 :=
  (s.frames[d]?.map (fun fr => prog.retAddr fr.func fr.retOp)).getD prog.entryRet

/-- The SP after `FrameEnter` of function `g` entered with SP `entry`. -/
def bodySp (prog : Prog) (g : Nat) (entry : BitVec 64) : BitVec 64 :=
  entry - BitVec.ofNat 64 (prog.frameSize g)

/-- The save slot of CSR `r` in the frame of `g` entered with SP `entry`, if `g` saves `r`. -/
def csrSlot (arch : Arch) (prog : Prog) (g : Nat) (entry : BitVec 64) (r : Nat) :
    Option (BitVec 64) :=
  let saved := prog.saved arch g
  (saved.idxOf? r).map fun k =>
    bodySp prog g entry +
      BitVec.ofNat 64 (arch.csrSaveSlotOffset (prog.frameSize g) saved.length k)

/-- Whether the activation below boundary `d` has run its `FrameEnter`. -/
def enteredAt (s : MachEv.State W) : Nat → Bool
  | 0 => s.entered
  | _ + 1 => true

/-- The value of CSR `r` as the caller above boundary `d` left it: in the save slot of the
outermost callee below it that has saved `r`, else still in the register. -/
def callerCsr (arch : Arch) (prog : Prog) (s : MachEv.State W) (bootSp : BitVec 64) (d r : Nat) :
    BitVec 64 :=
  match ((List.range (d + 1)).reverse.findSome? fun j =>
      if enteredAt s j then csrSlot arch prog (calleeAt s j) (entrySpAt s bootSp j) r
      else none) with
  | some a => s.m.mem.read64 a
  | none => s.m.regs r

/-- Where the return address into the caller at boundary `d` is kept. -/
def raLoc (arch : Arch) (prog : Prog) (s : MachEv.State W) (bootSp : BitVec 64) (d : Nat) : Loc :=
  match arch.raReg, arch.lr with
  | some r, some (_, slot) =>
    let g := calleeAt s d
    if enteredAt s d ∧ prog.frameSize g ≠ 0 then
      .slot (bodySp prog g (entrySpAt s bootSp d) + BitVec.ofNat 64 (slot (prog.frameSize g)))
    else .reg r
  | some r, none => .reg r
  | none, _ => .slot (entrySpAt s bootSp d)

/-- The word at a location of the current function. -/
def curWord (arch : Arch) (s : MachEv.State W) : FLoc → BitVec 64
  | .reg r => s.m.regs r
  | .slot off => s.m.mem.read64 (s.m.regs arch.spReg + BitVec.ofNat 64 off)

/-- The word of a value location of the current function. -/
def vlocWord (arch : Arch) (s : MachEv.State W) : VLoc → BitVec 64
  | .at l => curWord arch s l
  | .imm w => w

/-- The word at a location of the caller above boundary `d`, as it left it. -/
def callerWord (arch : Arch) (prog : Prog) (s : MachEv.State W) (bootSp : BitVec 64) (d : Nat) :
    FLoc → BitVec 64
  | .reg r => callerCsr arch prog s bootSp d r
  | .slot off =>
    s.m.mem.read64 (entrySpAt s bootSp d + BitVec.ofNat 64 arch.raPush + BitVec.ofNat 64 off)

/-- Every SSA value of `fc.fn` that `regs` holds and that has a location under `locOf` is
represented at its type by the word there. -/
def ValsRel {L : Type} (fc : FuncCert) (regs : RegFile) (locOf : ssa.ValId → Option L)
    (word : L → BitVec 64) (h : HeapView) : Prop :=
  ∀ id x l, (Opt.Extracted.CoreToFullSsa.operand fc.entry id).read regs = some x →
    locOf id = some l → ∃ t, SsaSym.TyIs fc.fn id t ∧ LaneRepr h t (word l) x

/-- The stack facts of the activation below boundary `d`: its entry SP is entry-aligned and in
the mapped stack, and `stack_limit` lies between the guard and it (R-STACK). -/
def EntryOk (arch : Arch) (abi : Abi) (prog : Prog) (s : MachEv.State W) (bootSp : BitVec 64)
    (d : Nat) : Prop :=
  let e := entrySpAt s bootSp d
  (e.toNat + arch.raPush) % 16 = 0 ∧ s.stackLo.toNat ≤ e.toNat ∧
  e.toNat + arch.raPush ≤ s.stackTop.toNat ∧
  -- The caller's prologue check leaves `slack ≥ raPush` above `stack_limit` (`mach.rs:516`).
  (ctxWord abi s .stackLimit).toNat ≤ e.toNat ∧
  -- An activation that has run `FrameEnter` fits above `stackLo` (no wrap): the prologue check
  -- or the leaf bound established it, and `stack_limit` only decreases.
  (enteredAt s d = true → s.stackLo.toNat + prog.frameSize (calleeAt s d) + arch.raPush ≤ e.toNat)

/-- The caller's SP at the call into boundary `d` is the callee's entry SP plus the pushed return
address, and is the caller's body SP. -/
def ShapeAt (arch : Arch) (prog : Prog) (s : MachEv.State W) (bootSp : BitVec 64) (d : Nat) : Prop :=
  ∀ fr, s.frames[d]? = some fr →
    entrySpAt s bootSp d + BitVec.ofNat 64 arch.raPush =
      bodySp prog fr.func (entrySpAt s bootSp (d + 1))

/-- The caller in frame `d` and its continuation `c` correspond. -/
structure FrameRel (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (bootSp : BitVec 64)
    (s : MachEv.State W) (d : Nat) (fr : MachFrame) (c : Continuation) : Prop where
  func : ∃ fc, cert.funcs fr.func = some fc ∧ c.frame.point.modAtom = fc.modAtom ∧
    fc.retOpAt c.frame.point.pc = some fr.retOp ∧
    ValsRel fc c.frame.regs (fc.locAcross c.frame.point.pc)
      (fun | .at l => callerWord arch prog s bootSp d l | .imm w => w) (heapView arch prog s) ∧
    (∀ id r, fc.locAcross c.frame.point.pc id = some (.at (.reg r)) → r ∈ arch.csrs) ∧
    SsaSym.RegsTyped fc.fn fc.entry c.frame.regs
  shape : ShapeAt arch prog s bootSp d
  entry : EntryOk arch abi prog s bootSp (d + 1)
  /-- Not covered yet: handlers, caught exceptions, multi-value continuations. -/
  plain : c.callHandler = none ∧ c.workerDsts = none ∧ c.frame.handlers = [] ∧
    c.frame.caught = none

/-- The ghost frames and the continuations correspond, innermost first, from depth `d`. -/
def FramesRel (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert) (bootSp : BitVec 64)
    (s : MachEv.State W) : Nat → List MachFrame → List Continuation → Prop
  | _, [], [] => True
  | d, fr :: frs, c :: cs =>
    FrameRel arch abi prog cert bootSp s d fr c ∧ FramesRel arch abi prog cert bootSp s (d + 1) frs cs
  | _, _, _ => False

end MachRel

open MachEv MachRel in
/-- **The boundary relation.** `s` is at the start of the template instance of `t`'s current
row. -/
structure MachRel {W : Type} (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert)
    (runtime : Runtime W) (bootSp : BitVec 64) (s : MachEv.State W) (t : FullMachine.State W) :
    Prop where
  running : s.outcome = .running
  here : ∃ fc, cert.funcs s.func = some fc ∧
    t.frame.point.modAtom = fc.modAtom ∧ fc.opAt t.frame.point.pc = some s.m.pc ∧
    s.m.env = prog.consts s.func ∧
    ValsRel fc t.frame.regs (fc.loc t.frame.point.pc) (vlocWord arch s) (heapView arch prog s) ∧
    SsaSym.RegsTyped fc.fn fc.entry t.frame.regs
  /-- The current activation: SP, return addresses, callers, stack facts. -/
  sp : s.m.regs arch.spReg =
    (if s.entered then bodySp prog s.func (entrySpAt s bootSp 0) else entrySpAt s bootSp 0)
  ras : ∀ d, d ≤ s.frames.length → s.read (raLoc arch prog s bootSp d) = retAddrAt prog s d
  frames : FramesRel arch abi prog cert bootSp s 0 s.frames t.stack
  entry : EntryOk arch abi prog s bootSp 0
  ctx : s.m.regs arch.ctxReg = s.proc.ctxAddr ∧ s.stackLo.toNat + abi.stackGuard + 16 ≤
    (ctxWord abi s .stackLimit).toNat ∧
    -- The prologue check `sp - (frame + slack)` cannot wrap (frames are below 2^31, R-STACK).
    2 ^ 31 + 64 ≤ s.stackLo.toNat
  /-- Every boundary is after the function's entry template (`table.rs` `entry`): `FrameEnter`
  has run, or the frame is zero. The entry template runs from the function's entry op (`Init`, or
  a call) to the first row's boundary; it is not part of any row's instance. -/
  entered : s.entered = true ∨ prog.frameSize s.func = 0
  /-- The young generation is disjoint from the stack and `ctx` (`MachEv.Separated`). -/
  sep : Separated arch abi s
  /-- The `x_extra` buffer's place (`MachEv.XExtraPlaced`, nparams item 3). -/
  xplace : XExtraPlaced abi s
  /-- Not covered yet: handlers and caught exceptions in the current frame. -/
  plain : t.frame.handlers = [] ∧ t.frame.caught = none
  /-- **Arrivals ahead** (SIGNAL-FETCH-COMMUTE, message half): the machine fetches at rows the
  source has no counterpart for (Yield), so it may have drained `pending` that the source has not
  seen. The machine's world is the source's after those fetches, and its mailbox words represent the
  source's messages followed by `pending` (the F0 source never fetches: no receive is certified).
  Limits, for the rows that come next: it cannot hold across a self-send (after `send` the source's
  world has `pending ++ [m]` queued, the machine's `[m]`; no chain of whole drains leads from one to
  the other; the CUT route's `Runtime.Apart` is wide enough); `pending.map (·.2)` drops the lane, harmless
  while no row reads the mailbox, needed by receive; and it fetches for `s.proc.pid` with nothing
  here saying `s.proc.pid = t.process.pid`, which the source's look will need; and the first
  BIF call that returns into compiled code must re-establish it across the call, which needs the
  BIF to commute with the pending drains on the after-worlds too (`Runtime.FetchLocal` states only
  the answer), the same wall as the self-send. -/
  ahead : ∃ pending, runtime.Fetches s.proc.pid t.process.world pending none s.proc.world ∧
    ArgsRepr (heapView arch prog s) s.proc.mailbox
      (t.process.mailbox.messages.map (·.value) ++ pending.map (·.2))
  noExit : s.proc.pendingExit = none

end BeamcProofs.Sim
