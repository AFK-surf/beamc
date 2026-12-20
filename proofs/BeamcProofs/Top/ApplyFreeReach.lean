import BeamcProofs.Top.ApplyFreeInit

/-!
# Every reachable state of a certified run is `ApplyFree` (APPLY-VIA-CALLFUN-MACH step 5)

`Reach`: the states a run of `FullSsa.step` reaches whose every step's builtin events name a builtin
of `applyFreeBasis` (`TraceOk`). `reach_applyFree`: from an `ApplyFree` start in an `ApplyFree`
program, every such state is `ApplyFree` (`Sim.ApplyFree.step_ok`, step 3).
`applyFun_premises`: an `ApplyFree` fun meets what `tail_fun_top` (#2020) asks of the applied fun,
`notLegacy` and `notApplyFun`, over a Mach program whose atom names are the table's.

The conditions this leaves, named for the wiring of `ApplyFun` into the certified set
(U-RT-FUN-ROWS):
* `TraceOk` of every step: the runtime gate R-RT-BIF-GATE (`certified.rs`) ends the instance at
  a builtin outside `ADMITTED` before it returns, so a certified run's source steps up to the gate
  only call admitted builtins (or pure-table ones, which emit no event);
* `SendApplyFree` (a failed `send` raises `badarg`) and `ArrivalsApplyFree` (messages from other
  processes of the same certified image, a closed-world multi-process invariant `ArrivalsOk`);
* `AdmittedBifsApplyFree` (R-RT-BIF-APPLYFREE, `TCB-ORACLE`);
* a fresh boot mailbox (`peeked = none`).
-/

namespace BeamcProofs.Top.ApplyFreeReach

open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim.ApplyFree

variable {World : Type} {names : Nat → String}

/-- The states a run reaches through steps whose builtin events are admitted. -/
inductive Reach (names : Nat → String) (runtime : Runtime World) (p : Program) :
    State World → State World → Prop where
  | refl (s : State World) : Reach names runtime p s s
  | step {s t u : State World} {tr : Trace} : FullSsa.step runtime p s = .next tr t →
      TraceOk names tr → Reach names runtime p t u → Reach names runtime p s u

/-- **Every reachable state is `ApplyFree`.** -/
theorem reach_applyFree {runtime : Runtime World} (hbif : AdmittedBifsApplyFree runtime names)
    (hsend : SendApplyFree names runtime) (harr : ArrivalsApplyFree names runtime) {p : Program}
    (hp : Program.ApplyFree names p) {s u : State World} (h : State.ApplyFree names s)
    (hr : Reach names runtime p s u) : State.ApplyFree names u := by
  induction hr with
  | refl => exact h
  | step hstep htr _ ih =>
    have hok := step_ok hbif hsend harr hp h
    rw [hstep] at hok
    exact ih (hok htr)

/-- A register of an `ApplyFree` state holds an `ApplyFree` value. -/
theorem read_of_state {s : State World} (h : State.ApplyFree names s) {o : Operand}
    (ho : Operand.ApplyFree names o) {v : FullVal} (hr : o.read s.frame.regs = some v) :
    v.ApplyFree names :=
  read_applyFree h.1.1 ho hr

/-- **What `tail_fun_top` asks of the applied fun** (`notLegacy`, `notApplyFun`) holds of an
`ApplyFree` fun, over a Mach atom table that agrees with `names`. -/
theorem applyFun_premises {fv : FullVal} (hfv : fv.ApplyFree names) {atomName : Nat → String}
    (agree : ∀ n, atomName n = names n) (arity : Nat) :
    (∀ e caps, fv ≠ .fn (.legacy e) caps) ∧
    (∀ m f caps, fv = .fn (.exported m f arity) caps →
      ¬ (atomName m = "erlang" ∧ atomName f = "apply" ∧ (arity = 2 ∨ arity = 3))) := by
  refine ⟨fun e caps => hfv.not_legacy e caps, ?_⟩
  intro m f caps he
  rw [agree, agree]
  exact hfv.not_apply he

end BeamcProofs.Top.ApplyFreeReach
