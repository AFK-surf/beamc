import BeamcProofs.Sim.MachEv

/-!
# The call contract (T7): a call back at the next op

`CallBack` is what any call (a runtime row that resumes at the next op, or a compiled callee's run)
does, seen from the caller back at the op after the call. That a compiled callee's run does it is proved on the whole
program's run (`Checker/CalleeRun.lean`), from the frame facts of `Checker/Callee.lean`.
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
compiled callee's run gives it (`Callee.exit_callBack`) with the summary row of a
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
      Relocated arch abi prog (s.m.pc + 1) (row.liveX s.m) s s' row.ctxWrites false ∧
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
  · simp only [hc, ite_true] at hheap ⊢
    obtain ⟨r0, r1, _, _, r4, r5⟩ := hheap.1 fun _ => xs
    exact ⟨⟨r0, r1, by simp, by simp, r4, r5⟩, hheap.2.2⟩


/-- The roots of the caller's own frame at the op after the call: its StackMap row, on SP. -/
def ownRoots (arch : MachEv.Arch) (prog : MachEv.Prog) (s : State W) : List Loc :=
  ((prog.stackRoots s.func (s.m.pc + 1)).getD []).map (FLoc.at (s.m.regs arch.spReg))

/-- They are the machine's roots of a call with no pending caller that writes every `ctx` field. -/
theorem machRoots_own {s : State W} :
    machRoots arch abi prog { s with frames := [] } (s.m.pc + 1) 0 (fun _ => true) = ownRoots arch prog s := by
  rw [machRoots_frames_nil rfl]
  simp [ownRoots]

theorem mem_machRoots_of_own {s : State W} {l : Loc} (h : l ∈ ownRoots arch prog s) {liveX : Nat}
    {written : CtxField → Bool} : l ∈ machRoots arch abi prog s (s.m.pc + 1) liveX written := by
  unfold machRoots
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

/-- **What a call does to the roots of the caller's own frame**, whether its row collects or not: they move with their
values, equal words to equal words, and a CSR that is no root of the machine keeps its word. -/
structure RootsMove (arch : MachEv.Arch) (abi : MachEv.Abi) (prog : MachEv.Prog) (row : AbiRow) (s s' : State W) :
    Prop where
  csrs : ∀ r ∈ arch.csrs, Loc.reg r ∉ machRoots arch abi prog s (s.m.pc + 1) (row.liveX s.m) row.ctxWrites →
    s'.m.regs r = s.m.regs r
  repr : ∀ l ∈ ownRoots arch prog s, ∀ v, FullRepr (heapView arch prog s) (s.read l) v →
    FullRepr (heapView arch prog s') (s'.read l) v
  move : ∃ g : BitVec 64 → BitVec 64, (∀ w, w &&& 3#64 = 3#64 → g w = w) ∧ ∀ l ∈ ownRoots arch prog s,
    (s.read l &&& 3#64 = 3#64 ∨ ∃ v, FullRepr (heapView arch prog s) (s.read l) v) → s'.read l = g (s.read l)

/-- A row that collects moves them as it moves every root. -/
theorem CallBack.rootsMove {row : AbiRow} {s s' : State W} (cb : CallBack arch abi prog row s s')
    (hc : row.collects = true) : RootsMove arch abi prog row s s' := by
  have hh := cb.heap
  simp only [hc, ↓reduceIte] at hh
  obtain ⟨g, g0, gm⟩ := cb.move hc
  exact ⟨hh.2, fun l hl => hh.1.1 l (mem_machRoots_of_own hl), g, g0, fun l hl => gm l (mem_machRoots_of_own hl)⟩

/-- The first return of a run to the op after `s`'s, in `s`'s function and frames. -/
def BackAt (s s' : State W) : Prop :=
  s'.func = s.func ∧ s'.frames = s.frames ∧ s'.m.pc = s.m.pc + 1

/-- **The stack limit across a call** (Fable's P1-2 on #1734): a callee may lower `stack_limit`
(`GrowStack`, `.grow`: by at least its frame, never into the guard), so it is a written `ctx` word
of the callee's summary row; what the caller needs back is the R-STACK bound, explicitly: given the
bound before, `stackLo` is kept, `stack_limit` stays above the guard and does not rise (so it stays
below the caller's SP, which the call keeps). -/
def StackLim (abi : MachEv.Abi) (s s' : State W) : Prop :=
  s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s .stackLimit).toNat →
    s'.stackLo = s.stackLo ∧ s.stackLo.toNat + abi.stackGuard + 16 ≤ (ctxWord abi s' .stackLimit).toNat ∧
    (ctxWord abi s' .stackLimit).toNat ≤ (ctxWord abi s .stackLimit).toNat

end BeamcProofs.RouteB.Checker.CallContract
