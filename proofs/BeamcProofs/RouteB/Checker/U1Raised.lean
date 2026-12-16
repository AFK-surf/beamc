import BeamcProofs.RouteB.Checker.Rule6Result
import BeamcProofs.Spec.FullMachine
import BeamcProofs.Spec.FullSsaSpec
import BeamcProofs.Opt.Extracted.CoreToFullSsa
import BeamcProofs.Opt.FullPassSound.Trace

/-!
# U1, the raised half (P1): `u1raised_of_barrier`

`SsaSym/SrcWalk.lean` `src_taken_sound` takes `u1raised`: at a src `CallBif dst ma fa xs (some t)`
row whose exception check decided `raised`, the src operands read to some `vs` and the src
`callBif` raises, with a trace that erases to `[]`. That premise only mentions the src state; it is
discharged where the src walk and the target run are seen together (the function-level
simulation, LV, lead 12-16 06:06). This file gives that layer the whole step as one lemma, from
four facts the layer has at a paired BIF barrier:

* `RowSat` of the machine's `bifDirect` row (`row.sem = .bifDirect`, key `(ma, fa, |xs|)`);
* the src process and module are the machine's (`world`, `modm`);
* the argument registers represent the src operands (`args`: the barrier pairing's `ArgsDenote`
  in the composition's coherent valuation, at the `Term` lane, with the valuation's words being
  the machine's argument registers, RC #1680 BARRIER-ARGS-AT-EPOCH);
* the return register holds `THE_NON_VALUE` after the call (`nv`: the walk's justified
  `SetCC(Eq, result, THE_NON_VALUE)` read through the coherent valuation);

plus the trace fact the composition already carries for the machine call (`erase`).

The conclusion is exactly `u1raised`'s body (`SrcWalk.lean`, `src_taken_sound`).
-/

namespace BeamcProofs.RouteB.Checker.Rule6

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace BifOutcome Process FullVal)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Spec.FullSsa (Operand Operand.read)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand)

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}

/-- Every src operand reads: the operand list reads to `vs`, pointwise the register values. -/
theorem operands_read {regs : RegFile} {entry : List BeamcCore.Opt.ssa.ValId} :
    ∀ (l : List BeamcCore.Opt.ssa.ValId), (∀ x ∈ l, ∃ v, regs (slot entry x) = some v) →
      ∃ vs, (l.map (operand entry)).mapM (Operand.read regs) = some vs ∧
        List.Forall₂ (fun x v => regs (slot entry x) = some v) l vs
  | [], _ => ⟨[], rfl, .nil⟩
  | x :: l, h => by
    obtain ⟨v, hv⟩ := h x (List.mem_cons_self ..)
    obtain ⟨vs, hvs, hf⟩ := operands_read l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨v :: vs, ?_, .cons hv hf⟩
    simp only [List.map_cons, List.mapM_cons, operand, Operand.read, hv, hvs]
    rfl

/-- **U1, the raised outcome at the composition layer.** At a paired `bifDirect` row whose
argument registers represent the src operands and whose return register holds `THE_NON_VALUE`
after the call, the src operands read to `vs` and the src `callBif` raises with the machine call's
trace `tr` itself (P2 (b+), 12-16: the src side carries the trace; the composition layer pairs it
with the machine barrier's event, so no `eraseInternalEvents` premise or conclusion). The conclusion is `u1raised`'s (`SrcWalk.lean`, `src_taken_sound`). -/
theorem u1raised_of_barrier {runtime : Runtime W} {sig} {row : AbiRow} {sm sm' : MachEv.State W}
    {tr : Trace} (h : RowSat arch abi prog runtime sig row sm tr sm') (sem : row.sem = .bifDirect)
    {s : BeamcProofs.Spec.FullMachine.State W}
    (world : s.process.world = sm.proc.world) (modm : prog.modAtom sm.func = s.currentModule)
    {entry : List BeamcCore.Opt.ssa.ValId} {ma fa : Aeneas.Std.U32}
    {xs : List BeamcCore.Opt.ssa.ValId}
    (key : prog.bifOfKey (arch.arg sm.m 1).toNat = some (ma.val, fa.val, xs.length))
    (args : ∀ i (hi : i < xs.length), ∃ v, s.frame.regs (slot entry xs[i]) = some v ∧
      FullRepr (heapView arch prog sm) (arch.arg sm.m (2 + i)) v)
    (nv : sm'.m.regs arch.retReg = theNonValue) :
    ∃ vs exc process, (xs.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs ∧
      runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, tr) := by
  obtain ⟨vs, hvs, hf⟩ := operands_read (regs := s.frame.regs) (entry := entry) xs (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨v, hv, -⟩ := args i hi
    exact ⟨v, hv⟩)
  have hlen : xs.length = vs.length := hf.length_eq
  have rep : ArgsRepr (heapView arch prog sm)
      ((List.range vs.length).map (fun i => arch.arg sm.m (2 + i))) vs := by
    apply List.forall₂_of_length_eq_of_get (by simp)
    intro i h₁ h₂
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    have hi : i < xs.length := by omega
    obtain ⟨v, hv, hr⟩ := args i hi
    have hr' : s.frame.regs (slot entry xs[i]) = some vs[i] := by
      have := hf.get hi h₂
      simpa only [List.get_eq_getElem] using this
    rw [hv] at hr'
    cases hr'
    exact hr
  rw [hlen] at key
  obtain ⟨e, w₁, hcb⟩ := barrier_raised_of_nonValue h sem world key rep nv
  rw [modm] at hcb
  exact ⟨vs, e, _, hvs, hcb⟩

end BeamcProofs.RouteB.Checker.Rule6
