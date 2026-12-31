import BeamcProofs.Opt.FullPassSound.Gvn.ReferencePreemption
import BeamcProofs.Sim.BeamToSsa.LiftOptimized

namespace BeamcProofs.Sim.BeamToSsa.LiftClosedRewriteStages

open Aeneas.Std Result BeamcCore.Opt beamc_core
open Spec FullMachine
open BeamcProofs.Opt.Extracted BeamcProofs.Opt.FullPassSound

/-- With two blocks and a non-jump terminator in the second, a single merge
can only splice the second block into the first. -/
theorem single_merge_two_blocks {input output : ssa.SsaFunction} {first second : ssa.SsaBlock}
    (plan : MergeBlocks.Output input output 1#u32) (rows : input.blocks.val = [first, second])
    (noJump : ∀ dst args, second.term ≠ .Jump dst args) :
    ∃ edit : MergeBlocks.Join input.blocks plan.rows 0#usize plan.initial plan.table,
      edit.b = 1#usize ∧ edit.predecessor = first ∧ edit.successor = second ∧
        plan.preds.val[edit.b.val]? = some 1#u32 := by
  obtain ⟨a, edit, incoming⟩ := LiftOptimized.single_merge_history plan.history rfl
  have aInside := (List.getElem?_eq_some_iff.mp edit.beforePred).1
  have bInside := (List.getElem?_eq_some_iff.mp edit.beforeSucc).1
  rw [rows] at aInside bInside
  change a.val < 2 at aInside
  change edit.b.val < 2 at bInside
  have aZero : a.val = 0 := by
    by_contra different
    have aOne : a.val = 1 := by omega
    have row := edit.beforePred
    rw [rows, aOne] at row
    have same : second = edit.predecessor := Option.some.inj row
    exact noJump _ _ (same.symm ▸ edit.jump)
  have distinct := edit.distinct
  have bOne : edit.b.val = 1 := by omega
  obtain rfl : a = 0#usize := UScalar.eq_of_val_eq aZero
  have pred := edit.beforePred
  have succ := edit.beforeSucc
  rw [rows] at pred succ
  rw [bOne] at succ
  exact ⟨edit, UScalar.eq_of_val_eq bOne, (Option.some.inj pred).symm,
    (Option.some.inj succ).symm, incoming⟩

/-- A deterministic path that reaches a terminal step rules out an infinite
run from the same state. Its finite prefix may include visible events. -/
theorem no_infinite_of_terminal_path {State : Type} {step : StepFn State}
    {path : Nat → State} {last : Nat} {trace : Trace} {result : Final}
    (next : ∀ i < last, ∃ events, step (path i) = .next events (path (i + 1)))
    (terminal : step (path last) = .done trace result)
    {states : Nat → State} {events : Nat → Trace} (infinite : InfiniteRun step (path 0) states events) :
    False := by
  have same (i : Nat) (inside : i ≤ last) : states i = path i := by
    induction i with
    | zero => exact infinite.1
    | succ i ih =>
      obtain ⟨_, transition⟩ := next i (by omega)
      have running := infinite.2 i
      rw [ih (by omega)] at running
      exact (TracedStep.next_deterministic running transition).2
  have running := infinite.2 last
  rw [same last (Nat.le_refl _), terminal] at running
  cases running

/-- A projected target with a terminal path at every valid entry supplies
the progress of a closed optimizing stage. -/
theorem ofTerminatingTarget {contract : ProgramPassContract}
    {core : ssa.SsaProgram} {external : Exports} {source target : FullSsa.Program}
    (lowering : CoreToFullSsa.program (funIndex := none) core external = some target)
    (boundary : StageBoundary source target)
    (refines : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ForwardRewrite.Refines runtime source target
          (State.initial s process call.args) (State.initial t process call.args))
    (terminates : ∀ {World : Type} (runtime : Runtime World) (call : ExportedCall)
      (process : Process World) {t : Point}, call.entry target = some t →
      ∀ states events, ¬ InfiniteRun (FullSsa.step runtime target)
        (State.initial t process call.args) states events) :
    ProductionOptStage contract source target :=
  .ofRefines boundary refines {
    infinite := by
      intro World runtime _ _ call process t s _ ht _ states events run
      exact (terminates runtime call process ht states events run).elim
    preemption := fun runtime _ _ _ => ⟨Gvn.reference_preemption lowering runtime⟩ }

end BeamcProofs.Sim.BeamToSsa.LiftClosedRewriteStages
