import BeamcProofs.RouteB.Checker.MachInv
import BeamcProofs.Sim.MachEv
import BeamcProofs.Refine.Resumable

/-!
# What the non-`StepEffect` segment steps do to the machine (E2 T6–T10, L1 / P1 12-14)

`StepEffect` (`MachInv`) is the effect of a straight-line step. The other steps of a segment are
stated in `MachEv`'s own vocabulary (P1 12-14 04:54), next to it:

* **T7** a direct call (`Barrier B_CALL_DIRECT`): the machine runs the callee and comes back to
  `pc + 1` (`CallBack`): the same function, frames, SP, `ctx`, CSRs and environment; the caller's
  frame words kept, or relocated roots; every other register, the flags and the heap the callee's
  (the walk opens a new epoch). `CalleeOk f`, the function-level rank induction's hypothesis,
  delivers it.
* **T6 / T8 / T9** a runtime row (`Gc`, `Barrier B_CALL_BIF`, `Barrier B_SEND`, `CallRt Raise`):
  the op run is one edge of the row (`RowStep`: `CallSiteOk` and `RowSat`); a GC check's hot path
  takes no edge (`Relocated.refl`).
* **T10** an exit (`End`): the function ends (`ExitStep`).
-/

namespace BeamcProofs.RouteB.Checker.SegEnds

open BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top (RelSeg)

variable {W : Type}

/-- An 8-byte word of the caller's frame at a call from `s`: at or above the call's SP, below the
stack top (`[SP_at_call, stackTop)`). -/
def InCallerFrame (arch : Arch) (s : State W) (a : Nat) : Prop :=
  (s.m.regs arch.spReg).toNat ≤ a ∧ a + 8 ≤ s.stackTop.toNat

/-- **T7: a direct call comes back** to `pc + 1` of the same activation (the state; the run that
gets there is `CallOutcome.back`'s). The caller's frame words
are unchanged or are roots of the call site that the callee relocated (a collection inside the
callee, as `GcAlloc`'s row). -/
structure CallBack (arch : Arch) (abi : Abi) (prog : Prog) (liveX : Nat) (s s' : State W) : Prop where
  pc : s'.m.pc = s.m.pc + 1
  func : s'.func = s.func
  frames : s'.frames = s.frames
  entered : s'.entered = s.entered
  running : s'.outcome = .running
  sp : s'.m.regs arch.spReg = s.m.regs arch.spReg
  ctx : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  csrs : ∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r
  env : s'.m.env = s.m.env
  stackTop : s'.stackTop = s.stackTop
  stackLo : s'.stackLo = s.stackLo
  ctxAddr : s'.proc.ctxAddr = s.proc.ctxAddr
  callerStack : ∀ a, InCallerFrame arch s a → a % 8 = 0 →
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
      Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) liveX
  /-- The call site's roots keep their values (relocated by a collection inside the callee). -/
  roots : ∀ l ∈ machRoots arch abi prog s (s.m.pc + 1) liveX, ∀ v,
    FullRepr (heapView arch prog s) (s.read l) v → FullRepr (heapView arch prog s') (s'.read l) v

/-- **What a direct call from `s` does** (T7; the shape `CalleeOk f` delivers, D 12-14): it comes
back to the op after the call with trace `tr` (`back`), or the callee's run reaches a state that no
longer runs (`stops`: a fault, or the outcome `retTop` / an exit row set), or the process ends in it
(`ends`, `MachEv.Ends`). A callee that runs forever has no such outcome: the walk only consumes
finite runs (its divergence is the prefix the callee's own walk covers). -/
inductive CallOutcome (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W)
    (liveX : Nat) (s : State W) : Trace → Prop
  | back {n tr s'} : RelSeg (MachEvStep arch abi prog tbl runtime) s n tr s' →
      CallBack arch abi prog liveX s s' → CallOutcome arch abi prog tbl runtime liveX s tr
  | stops {n tr s'} : RelSeg (MachEvStep arch abi prog tbl runtime) s n tr s' →
      s'.outcome ≠ .running → CallOutcome arch abi prog tbl runtime liveX s tr
  | ends {n tr s' tr' fin} : RelSeg (MachEvStep arch abi prog tbl runtime) s n tr s' →
      MachEv.Ends arch abi prog tbl s' tr' fin → CallOutcome arch abi prog tbl runtime liveX s (tr ++ tr')

/-- **T6 / T8 / T9: one edge of row `c`**, at a call site the row accepts. -/
def RowStep (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W) (tbl : AbiTable W)
    (c : Callee) (s : State W) (tr : Trace) (s' : State W) : Prop :=
  CallSiteOk arch abi prog (tbl.row c) c s ∧ RowSat arch abi prog runtime tbl.signals (tbl.row c) s tr s'

/-- E2-ROOM: after a GC check's run, the allocation of `room` bytes fits below the heap limit. -/
def RoomAfter (abi : Abi) (arch : Arch) (room : Nat) (s : State W) : Prop :=
  (s.m.regs arch.heapReg).toNat + room ≤ (ctxWord abi s .heapLimit).toNat

/-- **T10: the function ends** from `s`: the entry function's `Ret` (`retTop`) and its end
(`MachEv.Ends`, final `fin`), a `Ret` back to the caller (`s'`), a tail call into `f` (`s'`), or a
`Trap` (no edge, no end). -/
inductive ExitStep (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W) :
    State W → Trace → Option (State W) → Option Final → Prop
  | ends {s s₁ tr fin} : prog.opAt s.func s.m.pc = some .Ret → s.frames = [] →
      MachEvStep arch abi prog tbl runtime s [] s₁ → MachEv.Ends arch abi prog tbl s₁ tr fin →
      ExitStep arch abi prog tbl runtime s tr none (some fin)
  | ret {s s' fr} : prog.opAt s.func s.m.pc = some .Ret → s.frames = fr :: s'.frames →
      MachEvStep arch abi prog tbl runtime s [] s' →
      ExitStep arch abi prog tbl runtime s [] (some s') none
  | tail {s s' f} : prog.opAt s.func s.m.pc = some (.TailJmpFunc f) →
      MachEvStep arch abi prog tbl runtime s [] s' → s'.func = f.val →
      ExitStep arch abi prog tbl runtime s [] (some s') none
  | trap {s} : prog.opAt s.func s.m.pc = some .Trap → ExitStep arch abi prog tbl runtime s [] none none

end BeamcProofs.RouteB.Checker.SegEnds
