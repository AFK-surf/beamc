import BeamcProofs.RouteB.Checker.Walk
import BeamcProofs.Sim.FullReprFacts

/-!
# EPOCH-CARRY-SOUND (P1, 12-19): a comparison resolved in epoch `e` still decides in `ep ≥ e`

BIFCMP-EPOCH-CARRY (Rust: `path_check::term_cmp_rule` with `gc_floor`) lets a resolved runtime
term comparison `TermCmp(exact, wa, wb, e, n)` decide a src compare in any epoch from the last
collection at or before the decision's epoch `ep` up to `ep` (`floor ≤ e ≤ ep`). Its Lean
obligation: the comparison's two operand words denote at the decision the values they denoted at
the call.

Between the call and the decision no collection lies (the floor), so every walk step between is
not a `Gc` step and its `StepPrem.vle` (VIEW-PIN: the machine's heap view only grows, STORE-REGION)
applies; `B_BIFCMP` boundaries between keep the view (`BifCmpWalk.cohAt_bifcmp`). A growing view
keeps every representation (`FullRepr.mono`) and a word represents one value in a view
(`FullRepr.functional`).

* `viewLe_chain`: views along steps that each grow the view;
* `epochCarry_sound`: the operand word's value at the decision is its value at the call;
* `epochCarry_walk`: the same along the target walk (`StepPrem`) with no `Gc` step between.
-/

namespace BeamcProofs.RouteB.E2.EpochCarry

open BeamcProofs.Sim

/-- **Views along steps that only grow** (`i ≤ j`). -/
theorem viewLe_chain {H : Nat → HeapView} {i j : Nat} (hij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → (H k).Le (H (k + 1))) : (H i).Le (H j) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨fun _ _ h => h, fun _ bs h => ⟨bs, h, List.prefix_refl _⟩⟩
  | succ j hij ih =>
    exact BeamcProofs.CertCheck.Walk.heapViewLe_trans
      (ih (fun k h1 h2 => step k h1 (by omega))) (step j hij (by omega))

/-- **EPOCH-CARRY-SOUND**: a word that represents `v` in the view at the call (step `i`) and `v'`
in the view at the decision (step `j ≥ i`), every step between growing the view, has `v = v'`. -/
theorem epochCarry_sound {H : Nat → HeapView} {i j : Nat} (hij : i ≤ j)
    (step : ∀ k, i ≤ k → k < j → (H k).Le (H (k + 1)))
    {w : BitVec 64} {v v' : BeamcProofs.Spec.FullVal}
    (r : FullRepr (H i) w v) (r' : FullRepr (H j) w v') : v = v' :=
  FullRepr.functional (FullRepr.mono (viewLe_chain hij step) r) r'

/-- **EPOCH-CARRY-SOUND along the target walk**: with the walk's step premises `p k` (VIEW-PIN,
`StepPrem.vle`) at the views `H k`, and no `Gc` step between the call and the decision (the
checker's floor: `ps.gc_epochs` records every collection), an operand word represents at the
decision the value it represented at the call. The chain is one walk's `StepPrem`s: a barrier
event ends it (the walk's `Barrier` step only resolves the arguments; the call, and a collection,
is `finish_barrier` at `tgt_event`, outside `StepPrem`). Carrying past an event needs that event's
`Le`, which a collecting barrier does not give, so no carry crosses a collection, as the Rust
floor counts collecting barriers (reviewer B 12-19). For any walk predicate `Q`: only `vle` is read,
so it applies at `WalkEnv`, where the premises can be met (EFF-ENV-FIXED). -/
theorem epochCarry_walk {Zn : Nat → BeamcProofs.CertCheck.Region.Zones}
    {R : Nat → BeamcProofs.SsaSym.W.Reads} {H : Nat → HeapView}
    {ma : Nat → Option Memory} {P : Nat → Nat → Option (BitVec 64)}
    {lits : BeamcCore.CertCheck.certcheck_word.Lits} {s : BeamcCore.CertCheck.opt_verify.seg.Segment}
    {xs : Nat → BeamcProofs.RouteB.Checker.Walk.WState}
    {stps : Nat → BeamcCore.CertCheck.opt_verify.seg.SymStep}
    {Q : BeamcProofs.SsaSym.W.WEnv → Prop} {i j : Nat} (hij : i ≤ j)
    (p : ∀ k, i ≤ k → k < j → BeamcProofs.RouteB.Checker.Walk.StepPrem (Zn k) (Zn (k + 1)) (R k)
      (R (k + 1)) (H k) (H (k + 1)) ma (P k) (P (k + 1)) lits s (xs k) (xs (k + 1)) (stps k) Q)
    (noGc : ∀ k, i ≤ k → k < j → ∀ kk ro ke rm, (stps k).kind ≠ .Gc kk ro ke rm)
    {w : BitVec 64} {v v' : BeamcProofs.Spec.FullVal}
    (r : FullRepr (H i) w v) (r' : FullRepr (H j) w v') : v = v' :=
  epochCarry_sound hij (fun k h1 h2 => (p k h1 h2).vle (noGc k h1 h2)) r r'

end BeamcProofs.RouteB.E2.EpochCarry
