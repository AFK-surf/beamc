import BeamcProofs.RouteB.Checker.EnterArm
import BeamcProofs.RouteB.Checker.CallArm
import BeamcProofs.RouteB.Checker.KeptStep

/-!
# A `CallInd` enters a function by its x-entry (a non-tail `ApplyMfa` whose resolver found an export; x86-64)

The call pushes its return address below SP, and the x-entry stub loads the parameters, the ones past the argument
registers into the x registers of `ctx`. So the machine is at the function's op 0 with the caller's callee-saved
registers, its heap view, its live stack and its stack limit as they were.

* `Entered`: what the edge leaves; `callInd_enters`: the edge;
* `Entered.slots`, `Entered.kept`: the caller's roots and all a pending caller asks (`CalleeRun.Kept`).
-/

namespace BeamcProofs.RouteB.Checker.ApplyEnterEdge

open Aeneas.Std
open BeamcProofs.RouteB.Checker.Callee
open BeamcProofs.RouteB.Checker.CalleeRun
open BeamcProofs.RouteB.Checker.EnterArm (xreg_keep xreg_out)
open BeamcProofs.RouteB.Checker.RunFrames
open BeamcProofs.RouteB.Checker.RunProbe
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec (Runtime Trace)

variable {W : Type} {prog : Prog} {tbl : AbiTable W} {dep : Nat → Nat → Bool} {runtime : Runtime W}

/-- **The machine at the entry of `f`**, which the `CallInd` at `s` entered by its x-entry. -/
structure Entered (prog : Prog) (f : Nat) (s s' : MachEv.State W) : Prop where
  func : s'.func = f
  frames : s'.frames = frameOf Arch.x86 s :: s.frames
  outcome : s'.outcome = s.outcome
  entered : s'.entered = false
  proc : s'.proc = s.proc
  top : s'.stackTop = s.stackTop
  lo : s'.stackLo = s.stackLo
  pc : s'.m.pc = 0
  regs : ∀ r, (r ∈ Arch.x86.csrs ∨ r = Arch.x86.ctxReg ∨ r = Arch.x86.heapReg) → s'.m.regs r = s.m.regs r
  view : heapView Arch.x86 prog s' = heapView Arch.x86 prog s
  words : ∀ a, InStack Arch.x86 s a → s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a)
  lim : lim s' = lim s
  post : ∃ m₁, XEntryPost Arch.x86 abiReal s.proc.ctxAddr (ctxWord abiReal s .xExtra) (fun i => xWord abiReal s i)
    (prog.nparams f) m₁ s'.m

/-- The registers a caller keeps things in are none of the stub's, and survive a call. -/
theorem keeps_x86 : ∀ r, (r ∈ Arch.x86.csrs ∨ r = Arch.x86.ctxReg ∨ r = Arch.x86.heapReg) →
    (r ∉ Arch.x86.cArgs ∧ r ≠ Arch.x86.xScratch ∧ r ≠ Arch.x86.xScratch2) ∧
      r ∉ Arch.x86.havoc ∧ r ≠ Arch.x86.spReg ∧ Arch.x86.raReg ≠ some r := by
  have h1 : ∀ r ∈ Arch.x86.csrs, (r ∉ Arch.x86.cArgs ∧ r ≠ Arch.x86.xScratch ∧ r ≠ Arch.x86.xScratch2) ∧
      r ∉ Arch.x86.havoc ∧ r ≠ Arch.x86.spReg ∧ Arch.x86.raReg ≠ some r := by decide
  rintro r (h | rfl | rfl)
  · exact h1 r h
  · decide
  · decide

/-- **The `CallInd` whose register holds the x-entry of `f`** enters `f`, and emits nothing. -/
theorem callInd_enters {s s' : MachEv.State W} {tr : Trace} {r : U8} {n : U32} {f : Nat}
    (hop : prog.opAt s.func s.m.pc = some (.CallInd r n)) (hf : prog.funcAt (s.m.regs r.val) = some f)
    (hnone : prog.funcAt prog.xret = none) (sep : Separated Arch.x86 abiReal s) (ap : CtxApart abiReal s)
    (x : XExtraSep abiReal prog s) (top : (s.m.regs 4).toNat ≤ s.stackTop.toNat) (hn : prog.nparams f ≤ 22)
    (x16 : 16 ≤ abiReal.xRegs) (e : MachEvStep Arch.x86 abiReal prog tbl runtime s tr s') :
    tr = [] ∧ Entered prog f s s' := by
  cases e with
  | localOp _ hops h _ => exact (BeamcProofs.Sim.F0.opAt_nonLocal hops h hop trivial).elim
  | rtCall _ hc => simp [AbiTable.calleeAt, hop] at hc
  | callXret _ hop' hx =>
    rw [hop] at hop'
    cases hop'
    rw [hx, hnone] at hf
    cases hf
  | callInd _ hop' hf' _ room post xp =>
    rename_i r' n' f' m₁ m' _ _
    rw [hop] at hop'
    cases hop'
    obtain rfl : f = f' := Option.some.inj (hf.symm.trans hf')
    have hs := (s.m.regs 4).isLt
    have ht := s.stackTop.isLt
    have room' : s.stackLo.toNat + 8 ≤ (s.m.regs 4).toNat := room
    have sub8 : (s.m.regs 4 - BitVec.ofNat 64 8).toNat = (s.m.regs 4).toNat - 8 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have mem : m₁.mem = s.m.mem.write64 (s.m.regs 4 - BitVec.ofNat 64 8) (prog.retAddr s.func (s.m.pc + 1)) := post.2.1
    have sp1 : m₁.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush := post.1
    have sp : m'.regs Arch.x86.spReg = s.m.regs Arch.x86.spReg - BitVec.ofNat 64 Arch.x86.raPush :=
      (xreg_keep xp (by decide)).trans sp1
    have heap1 : m₁.regs Arch.x86.heapReg = s.m.regs Arch.x86.heapReg := by
      obtain ⟨-, h1, h2, h3⟩ := keeps_x86 _ (.inr (.inr rfl))
      exact post.2.2.1 _ h1 h2 h3
    have regs : ∀ r, (r ∈ Arch.x86.csrs ∨ r = Arch.x86.ctxReg ∨ r = Arch.x86.heapReg) → m'.regs r = s.m.regs r := by
      intro r hr
      obtain ⟨h0, h1, h2, h3⟩ := keeps_x86 r hr
      exact (xreg_keep xp h0).trans (post.2.2.1 _ h1 h2 h3)
    have xm := xp.2.2.2.2.1
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, xp.2.2.2.1.trans post.2.2.2.1, regs, ?_, fun a ha => ?_, ?_, m₁, xp⟩
    · show (⟨s.func, s.m.pc + 1, m'.regs Arch.x86.spReg⟩ :: s.frames : List MachFrame) = _
      rw [sp]
      rfl
    · have v1 := (CallArm.call_mem (prog := prog) (f := f)
        (fr := ⟨s.func, s.m.pc + 1, m'.regs Arch.x86.spReg⟩ :: s.frames) sep (fun _ => rfl) room top post heap1).1
      let s₁ : MachEv.State W := { s with
        m := m₁, func := f, entered := false, frames := ⟨s.func, s.m.pc + 1, m'.regs Arch.x86.spReg⟩ :: s.frames }
      refine Eq.trans (XEnter.heapView_xentry (s := s₁) xm rfl ((regs _ (.inr (.inr rfl))).trans heap1.symm)
        fun j hj => ?_) v1
      have h6 : Arch.x86.cArgs.length = 6 := rfl
      have h := xreg_out (xeA := ctxWord abiReal s .xExtra) sep x16 (j := j) (by omega)
      rw [← heap1] at h
      exact h
    · have ka : KeepsAbove (s.m.regs 4).toNat s.stackTop.toNat s.m.mem m'.mem := by
        rw [xm, mem]
        exact keepsAbove_xentry x xp.1 (by omega) ap
          (KeepsAbove.refl.write (below_bytes (by rw [sub8]; omega) (by omega)))
      exact ka.read ha.1 ha.2 ht
    · refine lim_congr rfl fun i hi => ?_
      show m'.mem _ = _
      rw [xm, lim_xentry ap x xp.1 i hi]
      by_contra hne
      have h1 := stack_word (s := s) (b := s.m.regs 4 - BitVec.ofNat 64 8) (by omega) (by omega) mem _ hne
      have h2 := (lim_bytes ap i hi).2
      omega
  | _ => simp_all

/-- The caller's slot roots lie in its live stack. -/
theorem Entered.slots {f : Nat} {s s' : MachEv.State W} (E : Entered prog f s s') (fc : FrameCert Arch.x86 prog)
    (chain : ChainUp Arch.x86 prog s) : SameRoots Arch.x86 prog s s s' := by
  intro i x b hi hx hl
  have h := E.words b.toNat (slotsIn_of saveLayout_x86 fc chain i x b hi hx hl)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h

/-- **The function's entry state has kept its caller.** -/
theorem Entered.kept {f : Nat} {s s' : MachEv.State W} (E : Entered prog f s s') (fc : FrameCert Arch.x86 prog)
    (chain : ChainUp Arch.x86 prog s) (P' : ProbeInv prog tbl dep s') : Kept Arch.x86 abiReal prog s s' :=
  CalleeEntry.kept_of_edge E.frames E.proc (E.regs _ (.inr (.inl rfl))) E.view (fun a ha _ => E.words a ha)
    (E.slots fc chain) (KeptStep.stackLim_of E.lo P' (by rw [E.lim])) ⟨E.top, E.lo⟩

end BeamcProofs.RouteB.Checker.ApplyEnterEdge
