/-
**`TERMCMP-ROW-CARRY`** (P1, 12-16; with BIFCMP-EPOCH-CARRY): the facts `bifCmp_at` records at the
`CallRt BifCmp` row, carried to the W_TERM_CMP decision, as the `row` premise of L1's
`term_cmp_path_sound`.

At the call the operands `arg 1`, `arg 2` represent terms `va`, `vb` in the call's heap view, and
the result word has their order / `=:=` as its sign (`bifCmp_at`). At the decision the src
compare's operands represent terms `va'`, `vb'` in the decision's heap view. Between the two the
machine view only grows (no collection lies between them: the checker's `floor ≤ e`, and the
steps' `StepPrem.vle`, STORE-REGION; across the comparison's own boundary the row does not
collect), so `FullRepr.mono` moves the call's representations to the decision's view and
`FullRepr.functional` makes them the same terms. The word is the path node's word: the memory is
the path's prophecy at the call's point (CMPMEM-COH, `CMPMEM-PROPHECY`), the operands' words are the arguments, and the environment
takes the runtime's comparison (`TERMCMP-ENV-WORD`).

The walk's environment keeps the view of its path start or last collection across a `B_BIFCMP`
boundary (`cohAtP_newEpochCarry`), so a term represented in the environment's view is one the call
sees: that direction is `termCmp_row_carry_view`, and `termCmp_node_run` is its form at a path node.
-/
import BeamcProofs.RouteB.E2.TermCmp
import BeamcProofs.Sim.FullReprFacts

namespace BeamcProofs.RouteB.E2.TermCmp

open BeamcProofs.Sim BeamcProofs.Spec BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Sim.ReprRules

variable {W : Type} {arch : MachEv.Arch} {abi : MachEv.Abi} {prog : MachEv.Prog}
  {runtime : Runtime W} {s s' : MachEv.State W} {tr : Trace} {w₁ : W}

/-- **`TERMCMP-ROW-CARRY`**: the row's facts at the call give `term_cmp_path_sound`'s `row` for the
terms the decision's operands represent, provided the view only grew from the call to the
decision (`le`). -/
theorem termCmp_row_carry {x : Nat} (hx : x < 2)
    (h : MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s')
    (h3 : arch.arg s.m 3 = BitVec.ofNat 64 x)
    (names : List String) (hlen : names.length ≤ prog.atomCount)
    (hn : ∀ i n, names[i]? = some n → n = prog.atomName i)
    {E : WEnv} (hE : E.termCmpWord = runtime.termCmpWord) {M : Memory} (hM : M = s.m.mem)
    {wa wb : BitVec 64} (ha : wa = arch.arg s.m 1) (hb : wb = arch.arg s.m 2)
    {hdec : HeapView} (le : (MachEv.heapView arch prog s).Le hdec)
    {va' vb' : FullVal} (ra' : FullRepr hdec wa va') (rb' : FullRepr hdec wb vb') :
    BifCmpResult names (decide (x ≠ 0)) va' vb'
      (E.termCmpWord (BitVec.ofNat 64 x) M wa wb) := by
  obtain ⟨va, vb, ra, rb, r⟩ := bifCmp_at hx h h3 names hlen hn
  have e1 : va = va' := FullRepr.functional (FullRepr.mono le ra) (by rw [← ha]; exact ra')
  have e2 : vb = vb' := FullRepr.functional (FullRepr.mono le rb) (by rw [← hb]; exact rb')
  subst e1 e2
  rw [hE, hM, ha, hb]
  exact r

/-- **`TERMCMP-ROW-CARRY` from an earlier view**: the row's facts at the call, for the terms the
operand words represent in a view `hv` that the call's view extends (`le`). -/
theorem termCmp_row_carry_view {x : Nat} (hx : x < 2)
    (h : MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s')
    (h3 : arch.arg s.m 3 = BitVec.ofNat 64 x)
    (names : List String) (hlen : names.length ≤ prog.atomCount)
    (hn : ∀ i n, names[i]? = some n → n = prog.atomName i)
    {E : WEnv} (hE : E.termCmpWord = runtime.termCmpWord) {M : Memory} (hM : M = s.m.mem)
    {wa wb : BitVec 64} (ha : wa = arch.arg s.m 1) (hb : wb = arch.arg s.m 2)
    {hv : HeapView} (le : hv.Le (MachEv.heapView arch prog s))
    {va vb : FullVal} (ra : FullRepr hv wa va) (rb : FullRepr hv wb vb) :
    BifCmpResult names (decide (x ≠ 0)) va vb
      (E.termCmpWord (BitVec.ofNat 64 x) M wa wb) :=
  termCmp_row_carry hx h h3 names hlen hn hE hM ha hb (HeapView.Le.refl _)
    (FullRepr.mono le ra) (FullRepr.mono le rb)

/-- **The run's fact of a resolved comparison node**: the node `TermCmp(x, a, b, e, n)` of a call
whose memory is the slot's and whose arguments are the operand nodes' words holds a word that
`beamrt_bif_cmp` may return for any terms those words represent in the environment's view. -/
theorem termCmp_node_run {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64} (tv : TermCmpVal A E ρ)
    {i : Nat} {k a b : Aeneas.Std.U32} {e n x : Nat} (hnode : A[i]? = some (.Opaque k a b))
    (hk : u k = termCmpCode e n x) (hx : x < 2) (he : e < termCmpEpochs) (hw : n < termCmpWrites)
    (h : MachEv.RowSem.holds arch abi prog runtime .termCmp s tr w₁ s')
    (h3 : arch.arg s.m 3 = BitVec.ofNat 64 x)
    (names : List String) (hlen : names.length ≤ prog.atomCount)
    (hn : ∀ i n, names[i]? = some n → n = prog.atomName i)
    (hE : E.termCmpWord = runtime.termCmpWord) (hM : E.cmpMem e n = some s.m.mem)
    (ha : ρ (u a) = arch.arg s.m 1) (hb : ρ (u b) = arch.arg s.m 2)
    (le : E.view.Le (MachEv.heapView arch prog s))
    {va vb : FullVal} (ra : FullRepr E.view (ρ (u a)) va) (rb : FullRepr E.view (ρ (u b)) vb) :
    BifCmpResult names (decide (x ≠ 0)) va vb (ρ i) := by
  rw [tv i k a b e n x s.m.mem hnode hk hx he hw hM]
  exact termCmp_row_carry_view hx h h3 names hlen hn hE rfl ha hb le ra rb

end BeamcProofs.RouteB.E2.TermCmp
