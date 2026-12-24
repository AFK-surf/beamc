import BeamcProofs.RouteB.Checker.CalleeFrame
import BeamcProofs.RouteB.Checker.CutWhole
import BeamcProofs.RouteB.Checker.MidState
import BeamcProofs.Sim.F0.TailDirect

/-!
# The callee's entry words at a call and at a tail call (`EntryCsr`; CUT-P-ENDS / WHOLE-STACK, LV)

`CutWhole.EntryCsr` relates the running activation's entry words to the registers of the pending calls. The callee's
contract starts with the registers it is entered with as entry words (`CutBoot.entry_contract`). Consumers: `StepW`'s
`.call` and `.tail` clauses, with `StepArm.enter_arm`.

* `entryCsr_call`: at a call the pushed caller is the machine at the call, and the call keeps the registers;
* `entryCsr_tail`: at a tail call the registers are back at the activation's own entry words (`back`; the end check's,
  `CsrWords.exit_csrs`), which its callers know;
* `entryCsr_congr`: the entry words are read at the callee-saved registers, and a later view keeps them. What a
  collection inside the activation does to them is its own step's (`StayRuns`, `CallRuns`: `eC` to `eC'`).
-/

namespace BeamcProofs.RouteB.Checker.EntryCsrOf

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- `EntryCsr` reads the entry words at the callee-saved registers only, and it holds in every later view. -/
theorem entryCsr_congr {eC eC' : Nat → BitVec 64} (h : ∀ r ∈ P.arch.csrs, eC' r = eC r) {t t' : MachEv.State World}
    (view : (MachEv.heapView P.arch P.prog t).Le (MachEv.heapView P.arch P.prog t')) :
    ∀ {ks : List (Kont World)}, EntryCsr P mabi eC ks t → EntryCsr P mabi eC' ks t'
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨⟨fun r hr hn => (h r hr).trans (h1.keep r hr hn), fun i r v hi hr hx hl hv => by
      rw [h r hr]
      exact FullRepr.mono view (h1.root i r v hi hr hx hl hv)⟩, h2⟩

/-- **A call**: the callee's entry registers are what the caller held at the call (`hK`: the pushed state is the
machine at the call, `hC`: with the caller's own entry words). -/
theorem entryCsr_call (keeps : ∀ r ∈ P.arch.csrs, r ∉ P.arch.havoc ∧ r ≠ P.arch.spReg ∧ P.arch.raReg ≠ some r)
    {s s' : MachEv.State World} {env : MachConsts} {ra : BitVec 64}
    (post : MachEv.CallPost P.arch ra s.m env s'.m) {K : Kont World} {ks : List (Kont World)}
    (hK : K.call.m.regs = s.m.regs) {eC : Nat → BitVec 64} (hC : K.entryCsr = eC)
    (view : (MachEv.heapView P.arch P.prog K.call).Le (MachEv.heapView P.arch P.prog s'))
    (h : EntryCsr P mabi eC ks K.call) : EntryCsr P mabi (fun r => s'.m.regs r) (K :: ks) s' := by
  subst hC
  have reg : ∀ r ∈ P.arch.csrs, s'.m.regs r = K.call.m.regs r := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := keeps r hr
    rw [hK]
    exact post.2.2.1 r h1 h2 h3
  refine ⟨⟨fun r hr _ => reg r hr, fun i r v _ hr _ _ hv => ?_⟩, h⟩
  show FullRepr _ (s'.m.regs r) v
  rw [reg r hr]
  exact FullRepr.mono view hv

/-- **A tail call**: the callee's entry registers are the activation's own entry words. `s`: the machine at the
`TailJmpFunc`, `σt` with its pc moved. -/
theorem entryCsr_tail (keeps : ∀ r ∈ P.arch.csrs, r ∉ P.arch.havoc) (heap : P.arch.heapReg ∉ P.arch.havoc)
    {σt s s' : MachEv.State World} {q : Nat}
    (hs : s = movePc σt q) {f : Aeneas.Std.U32} (hop : P.prog.opAt s.func s.m.pc = some (.TailJmpFunc f))
    {tr : BeamcProofs.Spec.Trace} (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    {eC : Nat → BitVec 64} (back : ∀ r ∈ P.arch.csrs, σt.m.regs r = eC r) {ks : List (Kont World)}
    (h : EntryCsr P mabi eC ks σt) : EntryCsr P mabi (fun r => s'.m.regs r) ks s' := by
  obtain ⟨-, m', post, rfl⟩ := F0.step_tailFunc hop e
  subst hs
  refine entryCsr_congr (fun r hr => (post.1 r (keeps r hr)).trans (back r hr)) ?_ h
  rw [MachEv.heapView_congr (s := σt) (s' := { movePc σt q with m := m', func := f, entered := false })
    post.2.1 rfl (post.1 _ heap)]
  exact BeamcProofs.Sim.HeapView.Le.refl _

/-- The callee-saved registers survive a call and a tail call on x86-64. -/
theorem csrs_keep_x86 : ∀ r ∈ MachEv.Arch.x86.csrs,
    r ∉ MachEv.Arch.x86.havoc ∧ r ≠ MachEv.Arch.x86.spReg ∧ MachEv.Arch.x86.raReg ≠ some r := by
  decide

/-- The same on AArch64. -/
theorem csrs_keep_a64 : ∀ r ∈ MachEv.Arch.a64.csrs,
    r ∉ MachEv.Arch.a64.havoc ∧ r ≠ MachEv.Arch.a64.spReg ∧ MachEv.Arch.a64.raReg ≠ some r := by
  decide

end BeamcProofs.RouteB.Checker.EntryCsrOf
