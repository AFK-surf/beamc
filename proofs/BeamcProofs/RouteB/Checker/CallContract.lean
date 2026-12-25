import BeamcProofs.Sim.MachEv

/-!
# The call contract (T7): a call back at the next op

`CallBack` is what any call (a runtime row that resumes at the next op, or a compiled callee's run)
does, seen from the caller back at the op after the call; `CalleeOk` is a compiled callee's
contract, over runs `Within` the caller's depth (a restart row inside the callee ends the caller's
walk instead). Moved out of L1's `E2/Glue.lean` so that the callee induction (`Checker/Callee.lean`)
stands on `Sim.MachEv` alone (P1 12-15).
-/

namespace BeamcProofs.RouteB.Checker.CallContract

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable W}


/-- Runs of the machine: the trace is the concatenation of the edges'. -/
inductive Run (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable W)
    (runtime : Runtime W) : State W → Trace → State W → Prop where
  | refl (s) : Run arch abi prog tbl runtime s [] s
  | step {s tr s' tr' s''} : MachEvStep arch abi prog tbl runtime s tr s' →
      Run arch abi prog tbl runtime s' tr' s'' → Run arch abi prog tbl runtime s (tr ++ tr') s''

/-- **What a call does, back at the next op** (P1's rule 6/10 ruling, with (a) the caller's stack,
(b) the `ctx` frame rule, (c) the heap view): the call resumes at the next op in the same function
and frames with SP and `ctx` kept; every `ctx` word the row does not write is kept (a collecting
row may relocate the exception words and x registers); every stack word is in the row's written
slots, unchanged, or (collecting) a relocated root; a collecting call keeps only `Relocated` and the
non-root CSRs, a non-collecting one every CSR, the young generation's start and every
representation (`ReprKept`). `move`: a collecting call moves equal words of the roots to equal words, as one
function (`RelocFn`). This is `RowSat`'s frame, for any row (`rowSat_callBack`, given `XExtraSep`); a
compiled callee's run gives it through its contract (`CalleeOk`, T7) with the summary row of a
compiled callee, which writes every `ctx` word: after a compiled call no `ctx` word is assumed kept
except through `StackLim`. The outcome (returned /
raised) is the row's own (`bifDirect_result`). -/
structure CallBack (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (row : AbiRow)
    (s s' : State W) : Prop where
  pc : s'.m.pc = s.m.pc + 1
  func : s'.func = s.func
  frames : s'.frames = s.frames
  running : s'.outcome = .running
  sp : s'.m.regs arch.spReg = s.m.regs arch.spReg
  ctx : s'.m.regs arch.ctxReg = s.m.regs arch.ctxReg
  ctxAddr : s'.proc.ctxAddr = s.proc.ctxAddr
  entered : s.entered = true → s'.entered = true
  ctxw : ∀ f, CtxReal abi f → row.ctxWrites f = false → ctxWord abi s' f = ctxWord abi s f ∨
    (row.collects = true ∧ (f = .excReason ∨ f = .excTrace ∨ ∃ i, f = .xReg i))
  stack : ∀ a, InStack arch s a → a % 8 = 0 → Written row s.m a ∨
    s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a) ∨
    (row.collects = true ∧
      Loc.slot (BitVec.ofNat 64 a) ∈ machRoots arch abi prog s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites)
  heap : if row.collects then
      Relocated arch abi prog (s.m.pc + 1) (row.liveX s.m) s s' row.ctxWrites ∧
      (∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites →
        s'.m.regs r = s.m.regs r)
    else
      (∀ r ∈ arch.csrs, s'.m.regs r = s.m.regs r) ∧ s'.proc.youngLo = s.proc.youngLo ∧
      ReprKept arch prog s s'
  move : row.collects = true → RelocFn arch abi prog (s.m.pc + 1) (row.liveX s.m) s s' row.ctxWrites

/-- **A runtime row that resumes at the next op is a `CallBack`.** -/
theorem rowSat_callBack {runtime : Runtime W} {sig} {row : AbiRow} {s s' : State W} {tr : Trace}
    (h : RowSat arch abi prog runtime sig row s tr s') (next : row.resumes = .next)
    (xs : XExtraSep abi prog s) :
    CallBack arch abi prog row s s' := by
  unfold RowSat at h
  obtain ⟨hres, hrun, -, -, -, -, -, -, hca, hctx, -, hctxw, hstack, hheap, -⟩ := h
  rw [next] at hres
  obtain ⟨pc, func, frames, hent, sp⟩ := hres
  refine ⟨pc, func, frames, hrun, sp, hctx, hca, fun h => hent.trans h, hctxw, fun a ha h8 => hstack next a ha h8, ?_,
    fun hc => ?_⟩
  swap
  · simp only [hc, if_true] at hheap
    exact hheap.2.1 fun _ => xs
  cases hc : row.collects
  · simp only [hc] at hheap ⊢
    exact ⟨hheap.1, hheap.2.1, hheap.2.2.1 fun _ => xs⟩
  · simp only [hc, if_true] at hheap ⊢
    exact ⟨hheap.1 fun _ => xs, hheap.2.2⟩



/-- The first return of a run to the op after `s`'s, in `s`'s function and frames. -/
def BackAt (s s' : State W) : Prop :=
  s'.func = s.func ∧ s'.frames = s.frames ∧ s'.m.pc = s.m.pc + 1

/-- **Runs inside a callee** of `n` edges above depth `d`: every state but the last has more than
`d` frames. A callee's run from the call edge to its return is one, with `d` the caller's depth:
it neither returns earlier nor leaves through a restart row (`frames = []`), which ends the caller's
walk instead (P1 12-15 17:30). -/
inductive Within (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable W)
    (runtime : Runtime W) (d : Nat) : Nat → State W → Trace → State W → Prop where
  | refl (s) : Within arch abi prog tbl runtime d 0 s [] s
  | step {n s tr s' tr' s''} : d < s.frames.length → MachEvStep arch abi prog tbl runtime s tr s' →
      Within arch abi prog tbl runtime d n s' tr' s'' →
      Within arch abi prog tbl runtime d (n + 1) s (tr ++ tr') s''

theorem Within.run {d n : Nat} {s : State W} {tr : Trace} {s' : State W}
    (h : Within arch abi prog tbl runtime d n s tr s') : Run arch abi prog tbl runtime s tr s' := by
  induction h with
  | refl s => exact .refl s
  | step _ e _ ih => exact .step e ih

/-- **The stack limit across a call** (Fable's P1-2 on #1734): a callee may lower `stack_limit`
(`GrowStack`, `.grow`: by at least its frame, never into the guard), so it is a written `ctx` word
of the callee's summary row; what the caller needs back is the R-STACK bound, explicitly: given the
bound before, `stackLo` is kept, `stack_limit` stays above the guard and does not rise (so it stays
below the caller's SP, which the call keeps). -/
def StackLim (abi : MachEv.Abi) (s s' : State W) : Prop :=
  s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s .stackLimit).toNat →
    s'.stackLo = s.stackLo ∧ s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s' .stackLimit).toNat ∧
    (ctxWord abi s' .stackLimit).toNat ≤ (ctxWord abi s .stackLimit).toNat

/-- **The callee's contract** (P1 12-14 14:40, discharged by the function-level induction,
`Checker/Callee.lean`, for every call site whose caller is in its walk, `Pre`): from the state after
the call edge, every run inside the callee that ends back at the op after the call is a `CallBack` as
a collecting row (`row` names the frame the callee keeps: every `ctx` word written — a callee raises,
grows its stack and calls `OSBODY` rows —, no written slots, its roots relocated), keeps the
stack-limit bound (`StackLim`). It says nothing of the return register: an SSA function may return a
raw `I64` / `F64` / `Bool` word, which represents no term and may equal `theNonValue`'s, or no value
(LV 12-22). What the callee returns, or that it raised, is its own simulation's. -/
def CalleeOk (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (tbl : MachEv.AbiTable W)
    (runtime : Runtime W) (row : AbiRow) (s : State W) : Prop :=
  ∀ (n : Nat) (tr : Trace) s₁ s', MachEvStep arch abi prog tbl runtime s [] s₁ →
    Within arch abi prog tbl runtime s.frames.length n s₁ tr s' → BackAt s s' →
    CallBack arch abi prog row s s' ∧ StackLim abi s s'

end BeamcProofs.RouteB.Checker.CallContract
