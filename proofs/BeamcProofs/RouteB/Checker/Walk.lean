import BeamcProofs.CertCheck.Walk
import BeamcProofs.CertCheck.Collect

/-!
# The target walk keeps `Coh` (rule 5 closure, `walk_coh`) — STATEMENT DRAFT

Shape agreed with P1 (12-14 20:54, 23:40) and LV (consumer, `CutCompose.lean` #1663). The walk's
loop state after `j` iterations of `next_event_loop` on one path is `xs j`; `R j` the machine reads
before target step `j` (index `j` = the `ArmRun` trace's `tr[j]`, the choice `CutShape.choiceAt`).

Per iteration, by the kind of the step at the cursor:
* `Stutter` / `Join` / `Float` (no failure): a machine step, its `StepEffect` given for **every**
  coherent environment (`eff`; E2's `segprod_sound`, L1 / LV) — `CertCheck.Walk.cohAt_write`;
* `Float` with a failure predicate, `Branch`: a substitution (`cohAt_subst`), a branch's new facts
  true (`branch`, **`BRANCH-FACTS`**) — `cohAt_branch`;
* `Barrier`: the arguments' substitutions (`cohAt_resolveAll`), then P1's rule 6 (`bar`);
* `Gc`: `Collect.cohCollect` with the collection's premises (`gc`);
* `End`: the operands' substitutions (`cohAt_resolveAll`).
Every intermediate arena satisfies `Facts` and every state `InArena` (**`STATE-IN-ARENA`**).

The proof is the induction over `iter` with the step lemmas above (in progress: `sorry`).
`LitsTrue ρ ps.lits` is a separate conjunct proved alongside (`litsTrue_extend` /
`litsTrue_collect`, P1 00:19), not part of `Coh`.
-/

namespace BeamcProofs.RouteB.Checker.Walk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk

/-- The target walk's loop state (`next_event_loop`'s tuple). -/
abbrev WState := Arena × MState × certcheck_mach.Cursor × certcheck_mach.Ev × Bool

/-- One iteration of the target walk that continues. -/
def Iter (s : opt_verify.seg.Segment) (choices : Slice U32) (x x' : WState) : Prop :=
  certcheck_mach.next_event_loop.body s choices x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 =
    ok (ControlFlow.cont x')

/-- The segment step at the cursor. -/
def stepAt (s : opt_verify.seg.Segment) (x : WState) : Option opt_verify.seg.SymStep :=
  s.steps.val[x.2.2.1.step.val]?

/-- The machine-step kinds (`apply_writes` with the step's writes). -/
def IsWriteStep (stp : opt_verify.seg.SymStep) : Prop :=
  stp.kind = .Stutter ∨ stp.kind = .Join ∨ stp.kind = .Float

/-- The checker's `MState` part of a walk state as `CohAt`'s pair. -/
abbrev pair (x : WState) : Arena × MState := (x.1, x.2.1)

/-- **`walk_coh` (statement draft)**: the walk keeps a coherent valuation along an accepted
path's target steps. -/
theorem walk_coh (s : opt_verify.seg.Segment) (choices : Slice U32) (xs : Nat → WState)
    (R : Nat → Reads) (i : Nat)
    (iter : ∀ j < i, Iter s choices (xs j) (xs (j + 1)))
    (fa : ∀ j ≤ i, Facts (xs j).1)
    (sia : ∀ j ≤ i, InArena (pair (xs j)))
    (eff : ∀ j < i, ∀ stp, stepAt s (xs j) = some stp → IsWriteStep stp →
      ∀ E ρ φ, Coh (R j) (xs j).1 (xs j).2.1 E ρ φ →
        StepEffect (wArena (xs j).1) E (R j) (R (j + 1)) stp.writes.val)
    (branch : ∀ j < i, ∀ stp c t e, stepAt s (xs j) = some stp → stp.kind = .Branch c t e →
      R (j + 1) = R j ∧ ∀ ar1 st1 E ρ φ, Coh (R j) ar1 st1 E ρ φ →
        BeamcProofs.CertCheck.Region.RegionFactsE E ρ (xs (j + 1)).2.1)
    (bar : ∀ j < i, ∀ stp op imm args, stepAt s (xs j) = some stp →
      stp.kind = .Barrier op imm args → ∀ E ρ φ, Coh (R j) (xs j).1 (xs j).2.1 E ρ φ →
        ∃ E' ρ' φ', Coh (R (j + 1)) (xs (j + 1)).1 (xs (j + 1)).2.1 E' ρ' φ' ∧ BeamcProofs.CertCheck.Extend.OpqFree E')
    (gc : ∀ j < i, ∀ stp k roots kept room, stepAt s (xs j) = some stp →
      stp.kind = .Gc k roots kept room → CohAt (R j) (pair (xs j)) →
        CohAt (R (j + 1)) (pair (xs (j + 1))))
    (start : CohAt (R 0) (pair (xs 0))) :
    CohAt (R i) (pair (xs i)) := by
  sorry

end BeamcProofs.RouteB.Checker.Walk
