import BeamcProofs.RouteB.Checker.Walk
import BeamcProofs.Sim.FullReprFacts

/-!
# EPOCH-CARRY-SOUND (P1, 12-19): a comparison resolved in epoch `e` still decides in `ep ≥ e`

BIFCMP-EPOCH-CARRY (Rust: `path_check::term_cmp_rule` with `gc_floor`) lets a resolved runtime
term comparison `TermCmp(exact, wa, wb, e, n)` decide a src compare in any epoch from the last
collection at or before the decision's epoch `ep` up to `ep` (`floor ≤ e ≤ ep`). Its Lean
obligation: the comparison's two operand words denote at the decision the values they denoted at
the call.

Between the call and the decision no collection lies (the floor), so every silent walk step between
is not a `Gc` step and its `StepPrem.vle` (VIEW-PIN: the machine's heap view only grows, STORE-REGION)
applies. A step that opens a new epoch without a collection is a `B_BIFCMP` boundary (the comparison's
own is step `i`), an event with no `StepPrem` (`notBif`): its runtime row grows the view
(`MachEv.RowSat.viewLe_of_nc`, R-RT-NC-VIEW). A growing view
keeps every representation (`FullRepr.mono`) and a word represents one value in a view
(`FullRepr.functional`).

* `viewLe_chain`: views along steps that each grow the view;
* `epochCarry_sound`: the operand word's value at the decision is its value at the call;
* `epochCarry_walk`: the same along the target walk, each step silent (`StepPrem`) and no `Gc`, or a
  `B_BIFCMP` boundary whose row grows the view.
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

/-- **EPOCH-CARRY-SOUND along the target walk**, from the comparison's call (step `i`, itself a
`B_BIFCMP` boundary) to the decision: each step `k` between either is silent, with its premises
(VIEW-PIN, `StepPrem.vle`) at the views `H k` and no `Gc` (the checker's floor: `ps.gc_epochs` records
every collection), or is a `B_BIFCMP` boundary, whose row grows the view
(`MachEv.RowSat.viewLe_of_nc`). Then an operand word represents at the decision the value it
represented at the call. Every other barrier event collects and does not give `Le`, so no carry
crosses a collection, as the Rust floor counts collecting barriers (reviewer B 12-19). For any walk predicate `Q`: only `vle` is read,
so it applies at `WalkEnv`, where the premises can be met (EFF-ENV-FIXED). -/
theorem epochCarry_walk {Zn : Nat → BeamcProofs.CertCheck.Region.Zones}
    {R : Nat → BeamcProofs.SsaSym.W.Reads} {H : Nat → HeapView}
    {ma : Nat → Option Memory} {P : Nat → Nat → Option (BitVec 64)}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {lits : BeamcCore.CertCheck.certcheck_word.Lits} {s : BeamcCore.CertCheck.opt_verify.seg.Segment}
    {xs : Nat → BeamcProofs.RouteB.Checker.Walk.WState}
    {stps : Nat → BeamcCore.CertCheck.opt_verify.seg.SymStep}
    {Q : BeamcProofs.SsaSym.W.WEnv → Prop} {i j : Nat} (hij : i ≤ j)
    (p : ∀ k, i ≤ k → k < j →
      (BeamcProofs.RouteB.Checker.Walk.StepPrem (Zn k) (Zn (k + 1)) (R k) (R (k + 1)) (H k) (H (k + 1))
        ma (P k) (P (k + 1)) vn lits s (xs k) (xs (k + 1)) (stps k) Q ∧
        ∀ kk ro ke rm, (stps k).kind ≠ .Gc kk ro ke rm) ∨
      ((∃ imm args ro, (stps k).kind =
          .Barrier BeamcCore.CertCheck.mach_verify.segprod.B_BIFCMP imm args ro) ∧
        (H k).Le (H (k + 1))))
    {w : BitVec 64} {v v' : BeamcProofs.Spec.FullVal}
    (r : FullRepr (H i) w v) (r' : FullRepr (H j) w v') : v = v' :=
  epochCarry_sound hij (fun k h1 h2 => (p k h1 h2).elim (fun h => h.1.vle h.2) And.right) r r'

end BeamcProofs.RouteB.E2.EpochCarry
