import BeamcProofs.RouteB.Checker.CalleeKept
import BeamcProofs.RouteB.Checker.CalleeOwn

/-!
# `entry` and `own` with the frame certificate (CUT-P-CALLEE; LV, on P1's `CalleeFrame`)

* `kept_entry`: the edge out of a `CallFunc` site gives `Kept` for the callee's entry state
  (`kept_callFunc`), its frame premises from the call site's facts (`SiteOk`) and the certificate;
* `kept_silent_of`: a silent step in the callee keeps `Kept` (`kept_silent`); left are the step's own
  facts: no register root in the caller's levels (`noReg`, CSR-PHYSREG-ROOT), the caller's stack words untouched, the heap view grown, the stack limit.

On the cut route `CallFunc` is the only op that pushes a frame: a resolver hands back `beamc_xret`,
whose `CallInd` runs no function (`callXret`).
-/

namespace BeamcProofs.RouteB.Checker.CalleeRun

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace)
open BeamcProofs.RouteB.Checker.CallContract
open BeamcProofs.RouteB.Checker.Callee

variable {World : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {tbl : MachEv.AbiTable World} {runtime : Runtime World}

/-- **`entry`**: a `CallFunc` edge starts the callee with its caller kept. -/
theorem kept_entry (lay : SaveLayout arch) (c : FrameCert arch prog) (k : CallKeeps arch)
    (push : arch.raReg = none → arch.raPush = 8) {s s1 : MachEv.State World} {tr : Trace}
    (site : SiteOk arch abi prog s) {f n : Aeneas.Std.U32}
    (hop : prog.opAt s.func s.m.pc = some (.CallFunc f n)) (hth : tbl.thunkOf f.val = none)
    (e : MachEvStep arch abi prog tbl runtime s tr s1) : Kept arch abi prog s s1 := by
  have top : (s.m.regs arch.spReg).toNat ≤ s.stackTop.toNat := by
    have := chain_le site.chain.2
    omega
  cases e with
  | callFunc _ hop' _ _ room post =>
    rw [hop] at hop'
    cases hop'
    exact CalleeEntry.kept_callFunc site.up site.sep push room top post (regsOk_of c k s)
      (slotsIn_of lay c site.chain)
  | localOp _ hops h _ =>
    exfalso
    simp only [Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop
    cases h <;> simp_all
  | rtCall _ hc => exfalso; simp [AbiTable.calleeAt, hop, hth] at hc
  | _ => exfalso; simp_all

/-- **`own`, a silent step.** -/
theorem kept_silent_of (lay : SaveLayout arch) (c : FrameCert arch prog)
    {s t t' : MachEv.State World} (noReg : ∀ i r, FLoc.reg r ∉ rowAt prog s i) (chain : ChainUp arch prog s)
    (h : Kept arch abi prog s t) (frames : t'.frames = t.frames) (proc : t'.proc = t.proc)
    (ctx : t'.m.regs arch.ctxReg = t.m.regs arch.ctxReg)
    (view : (heapView arch prog t).Le (heapView arch prog t'))
    (above : ∀ b : BitVec 64, (s.m.regs arch.spReg).toNat ≤ b.toNat →
      b.toNat + 8 ≤ s.stackTop.toNat → t'.m.mem.read64 b = t.m.mem.read64 b)
    (slim : StackLim abi t t') (lims : t'.stackTop = t.stackTop ∧ t'.stackLo = t.stackLo) :
    Kept arch abi prog s t' :=
  CalleeOwn.kept_silent h frames proc ctx view above noReg (slotsIn_of lay c chain) slim lims

end BeamcProofs.RouteB.Checker.CalleeRun
