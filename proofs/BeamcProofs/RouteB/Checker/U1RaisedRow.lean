import BeamcProofs.RouteB.Checker.U1Raised
import BeamcProofs.RouteB.E2.BifRowOut

/-!
# U1, the raised half, by row (P1, `TAILMFA-U1`, lead 12-16 22:27)

`u1raised_of_barrier` (`U1Raised.lean`) is stated for the direct-BIF row (`bifDirect`, argument
registers `arg 2..`, exception sentinel `THE_NON_VALUE`). The tail BIF call through
`ApplyMfaPacked` (`TailMfa`, what a certified image runs today) is the same step on another row:
arguments in the `ctx` x registers, sentinel `0`. Both rows give `E2.BifRowOut` (BAR-ROW /
BAR-ROW-MFA), so the lemma here takes the row's `BifRowOut` with its argument words and sentinel,
and nothing about which row it is.
-/

namespace BeamcProofs.RouteB.Checker.Rule6

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace BifOutcome Process FullVal)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Spec.FullSsa (Operand Operand.read)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand)
open BeamcProofs.RouteB.E2 (BifRowOut)

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

/-- **The raised outcome from a row's `BifRowOut`.** When the return register holds the row's
sentinel after the call, the BIF raised: a return would leave `retReg ≠ sent`. The src `callBif`
on a process whose world is the machine's, with the values the argument words represent, raises
with the machine call's trace. -/
theorem barrier_raised_of_rowOut {runtime : Runtime W} {s s' : MachEv.State W} {tr : Trace}
    {w₁ : W} {m f : Nat} {argWords : List (BitVec 64)} {resWord sent : BitVec 64}
    (ro : BifRowOut arch abi prog runtime s tr w₁ s' m f argWords resWord sent)
    {P : Process W} (world : P.world = s.proc.world) {args : List FullVal}
    (rep : ArgsRepr (heapView arch prog s) argWords args)
    (hs : s'.m.regs arch.retReg = sent) :
    ∃ e, runtime.callBif P (prog.modAtom s.func) m f args = (.raised e, { P with world := w₁ }, tr) := by
  obtain ⟨vals, outcome, hargs, hstep, hret, -⟩ := ro.out
  obtain rfl : vals = args := argsRepr_functional hargs rep
  cases outcome with
  | returned v => exact absurd hs (hret v rfl).2
  | raised e =>
    refine ⟨e, ?_⟩
    rw [← world] at hstep
    exact Runtime.callBif_of_bifStep hstep

/-- **U1, the raised outcome at the composition layer, for any BIF row.** At a paired barrier whose
row gives `BifRowOut` with argument words `argWords` (one per src operand) that represent the src
operands, and whose return register holds the row's sentinel after the call, the src operands
read to `vs` and the src `callBif` raises with the machine call's trace. The conclusion is
`u1raised`'s (`SrcWalk.lean`, `src_taken_sound`), as in `u1raised_of_barrier`. -/
theorem u1raised_of_rowOut {runtime : Runtime W} {sm sm' : MachEv.State W} {tr : Trace} {w₁ : W}
    {m f : Nat} {argWords : List (BitVec 64)} {resWord sent : BitVec 64}
    (ro : BifRowOut arch abi prog runtime sm tr w₁ sm' m f argWords resWord sent)
    {s : BeamcProofs.Spec.FullMachine.State W}
    (world : s.process.world = sm.proc.world) (modm : prog.modAtom sm.func = s.currentModule)
    {entry : List BeamcCore.Opt.ssa.ValId} {xs : List BeamcCore.Opt.ssa.ValId}
    (hlen : argWords.length = xs.length)
    (args : ∀ i (hi : i < xs.length), ∃ v, s.frame.regs (slot entry xs[i]) = some v ∧
      FullRepr (heapView arch prog sm) (argWords[i]'(by omega)) v)
    (hs : sm'.m.regs arch.retReg = sent) :
    ∃ vs exc process, (xs.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs ∧
      runtime.callBif s.process s.currentModule m f vs = (.raised exc, process, tr) := by
  obtain ⟨vs, hvs, hf⟩ := operands_read (regs := s.frame.regs) (entry := entry) xs (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨v, hv, -⟩ := args i hi
    exact ⟨v, hv⟩)
  have hlv : xs.length = vs.length := hf.length_eq
  have rep : ArgsRepr (heapView arch prog sm) argWords vs := by
    apply List.forall₂_of_length_eq_of_get (by omega)
    intro i h₁ h₂
    simp only [List.get_eq_getElem]
    have hi : i < xs.length := by omega
    obtain ⟨v, hv, hr⟩ := args i hi
    have hr' : s.frame.regs (slot entry xs[i]) = some vs[i] := by
      have := hf.get hi h₂
      simpa only [List.get_eq_getElem] using this
    rw [hv] at hr'
    cases hr'
    exact hr
  obtain ⟨e, hcb⟩ := barrier_raised_of_rowOut ro world rep hs
  rw [modm] at hcb
  exact ⟨vs, e, _, hvs, hcb⟩

end BeamcProofs.RouteB.Checker.Rule6
