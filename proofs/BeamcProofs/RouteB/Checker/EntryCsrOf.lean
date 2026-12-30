import BeamcProofs.RouteB.Checker.CalleeFrame
import BeamcProofs.RouteB.Checker.CutWhole
import BeamcProofs.RouteB.Checker.MidState
import BeamcProofs.Sim.F0.TailDirect

/-!
# The callee's entry words at a call and at a tail call (`EntryCsr`; CUT-P-ENDS / WHOLE-STACK, LV)

`CutWhole.EntryCsr` relates the running activation's entry words to the registers of the pending calls. The callee's
contract starts with the registers it is entered with as entry words (`CutBoot.entry_contract`). Consumers: `StepW`'s
`.call` and `.tail` clauses, with `StepArm.enter_arm`.

* `entryCsr_enter`: a callee entered with the callee-saved registers the pushed caller holds;
* `entryCsr_call`: at a call the pushed caller is the machine at the call, and the call keeps the registers;
* `entryCsr_tail`: at a tail call the registers are back at the activation's own entry words (`back`; the end check's,
  `CsrWords.exit_csrs`), which its callers know;
* `entryCsr_congr`: the entry words are read at the callee-saved registers, and a later view keeps them, where the
  pending call's slot roots read the same (`SameRoots`). What a collection inside the activation does to them is its
  own step's (`StayRuns`, `CallRuns`: `eC` to `eC'`).
-/

namespace BeamcProofs.RouteB.Checker.EntryCsrOf

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.Callee (FrameCert SameRoots lvlLoc lvlLoc_reg regRoot_csr)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi}

/-- `EntryCsr` reads the entry words at the callee-saved registers only, and it holds in every later view. -/
theorem entryCsr_congr {eC eC' : Nat → BitVec 64} (h : ∀ r ∈ P.arch.csrs, eC' r = eC r) {t t' : MachEv.State World}
    (c : FrameCert P.arch P.prog) (view : (MachEv.heapView P.arch P.prog t).Le (MachEv.heapView P.arch P.prog t')) :
    ∀ {ks : List (Kont World)}, (∀ K ∈ ks.head?, SameRoots P.arch P.prog K.call t t') →
      EntryCsr P mabi eC ks t → EntryCsr P mabi eC' ks t'
  | [], _, _ => trivial
  | K :: _, same, ⟨h1, h2⟩ => ⟨⟨fun r hr hn => (h r hr).trans (h1.keep r hr hn), fun i r v hi hr hx hl hv => by
      rw [h r hr]
      exact FullRepr.mono view (h1.root i r v hi hr hx hl hv),
      h1.move.congr fun i x hi hx => by
        show entryWord eC' t' (lvlLoc P.arch P.prog K.call 0 i x) = entryWord eC t (lvlLoc P.arch P.prog K.call 0 i x)
        cases hl : lvlLoc P.arch P.prog K.call 0 i x with
        | slot b => exact same K rfl i x b hi hx hl
        | reg r =>
          obtain rfl := lvlLoc_reg hl
          exact h r (regRoot_csr c hx)⟩, h2⟩

/-- **A callee entered with the callee-saved registers its pushed caller holds** (`reg`), whatever the way there: a call,
or an indirect call through an x-entry stub, which loads the parameters. -/
theorem entryCsr_enter {s' : MachEv.State World} {K : Kont World} {ks : List (Kont World)}
    (reg : ∀ r ∈ P.arch.csrs, s'.m.regs r = K.call.m.regs r) (c : FrameCert P.arch P.prog)
    (slots : SameRoots P.arch P.prog K.call K.call s')
    (view : (MachEv.heapView P.arch P.prog K.call).Le (MachEv.heapView P.arch P.prog s'))
    (h : EntryCsr P mabi K.entryCsr ks K.call) : EntryCsr P mabi (fun r => s'.m.regs r) (K :: ks) s' := by
  refine ⟨⟨fun r hr _ => reg r hr, fun i r v _ hr _ _ hv => ?_,
    (Callee.RootsMoved.refl K.call).congr fun i x hi hx => ?_⟩, h⟩
  · show FullRepr _ (s'.m.regs r) v
    rw [reg r hr]
    exact FullRepr.mono view hv
  · show entryWord (fun r => s'.m.regs r) s' (lvlLoc P.arch P.prog K.call 0 i x) =
      K.call.read (lvlLoc P.arch P.prog K.call 0 i x)
    cases hl : lvlLoc P.arch P.prog K.call 0 i x with
    | slot b => exact slots i x b hi hx hl
    | reg r =>
      obtain rfl := lvlLoc_reg hl
      exact reg r (regRoot_csr c hx)

/-- **A call**: the callee's entry registers are what the caller held at the call (`hK`: the pushed state is the
machine at the call, `hC`: with the caller's own entry words; `slots`: the call writes only below the caller's live
stack). -/
theorem entryCsr_call (keeps : ∀ r ∈ P.arch.csrs, r ∉ P.arch.havoc ∧ r ≠ P.arch.spReg ∧ P.arch.raReg ≠ some r)
    {s s' : MachEv.State World} {env : MachConsts} {ra : BitVec 64}
    (post : MachEv.CallPost P.arch ra s.m env s'.m) {K : Kont World} {ks : List (Kont World)}
    (hK : K.call.m.regs = s.m.regs) {eC : Nat → BitVec 64} (hC : K.entryCsr = eC)
    (c : FrameCert P.arch P.prog) (slots : SameRoots P.arch P.prog K.call K.call s')
    (view : (MachEv.heapView P.arch P.prog K.call).Le (MachEv.heapView P.arch P.prog s'))
    (h : EntryCsr P mabi eC ks K.call) : EntryCsr P mabi (fun r => s'.m.regs r) (K :: ks) s' := by
  subst hC
  refine entryCsr_enter (fun r hr => ?_) c slots view h
  obtain ⟨h1, h2, h3⟩ := keeps r hr
  rw [hK]
  exact post.2.2.1 r h1 h2 h3

/-- **A tail call**: the callee's entry registers are the activation's own entry words. `s`: the machine at the
`TailJmpFunc`, `σt` with its pc moved. -/
theorem entryCsr_tail (c : FrameCert P.arch P.prog) (keeps : ∀ r ∈ P.arch.csrs, r ∉ P.arch.havoc)
    (heap : P.arch.heapReg ∉ P.arch.havoc)
    {σt s s' : MachEv.State World} {q : Nat}
    (hs : s = movePc σt q) {f : Aeneas.Std.U32} (hop : P.prog.opAt s.func s.m.pc = some (.TailJmpFunc f))
    {tr : BeamcProofs.Spec.Trace} (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    {eC : Nat → BitVec 64} (back : ∀ r ∈ P.arch.csrs, σt.m.regs r = eC r) {ks : List (Kont World)}
    (h : EntryCsr P mabi eC ks σt) : EntryCsr P mabi (fun r => s'.m.regs r) ks s' := by
  obtain ⟨-, m', post, rfl⟩ := F0.step_tailFunc hop e
  subst hs
  refine entryCsr_congr (t := σt) (fun r hr => (post.1 r (keeps r hr)).trans (back r hr)) c ?_
    (fun _ _ => .of_mem post.2.1) h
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
