import BeamcProofs.Opt.Extracted.ExportsKept
import BeamcProofs.Opt.Extracted.OptimizerPrefixStage
import BeamcProofs.Opt.Extracted.InlineTcoExecution
import BeamcProofs.Opt.Extracted.PipelineInline
import BeamcProofs.Opt.Extracted.PipelineSroa
import BeamcProofs.Opt.Extracted.SroaChainStage
import BeamcProofs.Opt.Extracted.DualAbiProduction

/-! # The optimizer prefix adds no export names (`NO-APPLY-FACT-NOT-THREADED`, optimizer half)

From the optimizer's input to the program that enters the scalar rounds, every pass
rewrites only the function vector: begin, fold, inline and TCO, SROA and dual-ABI
specialization, the checkpoints and the round preparation. -/

set_option Elab.async false

namespace BeamcProofs.Opt.Extracted.ExportsKept

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.FullPassSound.Fold (ExportsWithin)
open Pipeline (replaceFunction)

/-- Every result of one inlining attempt keeps the input's tables. -/
theorem inline_site_shape {p q : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    {key : opt.inline.InlineKey} {b : Bool}
    (run : opt.inline.inline_site p fx key = ok (b, q, fx')) :
    q = { p with functions := q.functions } := by
  cases b
  · obtain ⟨rfl, _⟩ := Pipeline.inline_declined run
    rfl
  · obtain ⟨applied⟩ := InlineSite.production run
    exact applied.steps.metadata

private theorem program_of_ok {α γ : Type} {a a' : α} {r q : ssa.SsaProgram} {c c' : γ}
    (run : (ok (a, r, c) : Result (α × ssa.SsaProgram × γ)) = ok (a', q, c')) : q = r :=
  (congrArg (fun t : α × ssa.SsaProgram × γ => t.2.1) (Result.ok_injective run)).symm

/-- Every result of tail-call conversion keeps the input's tables. -/
theorem tco_shape {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts} {n : U32}
    (run : opt.tco.tco p fi fx = ok (n, q, fx')) :
    q = { p with functions := q.functions } := by
  unfold opt.tco.tco at run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  split at run
  · rw [program_of_ok run]
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · iterate 3
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      iterate 3
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      rw [program_of_ok run]
    · rw [program_of_ok run]

private abbrev InlineRows :=
  ssa.SsaProgram × opt.facts.Facts × opt.OptStats × alloc.vec.Vec U32 ×
    opt.util.BitSet × alloc.vec.Vec opt.inline.InlineKey × alloc.vec.Vec opt.dualabi.Spec ×
    opt.util.BitSet × Bool × Bool

private theorem inline_loop {start : opt.OptRun} {i : Usize} {rows : InlineRows}
    (executed : opt.opt_inline_loop start i = ok rows) : ExportsWithin rows.1 start.p := by
  unfold opt.opt_inline_loop at executed
  refine loop_partial _ (fun (current, _) => ExportsWithin current.p start.p)
    (fun rows : InlineRows => ExportsWithin rows.1 start.p) ?_ _ (.refl _) _ executed
  rintro ⟨current, index⟩ kept
  constructor
  · intro result stop
    simp only [opt.opt_inline_loop.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · cases ok_injective stop
      exact kept
  · rintro ⟨updated, nextIndex⟩ advance
    simp only [opt.opt_inline_loop.body] at advance
    split at advance
    · obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨_, program, _⟩, edit, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases ok_injective advance
      exact (of_shape (inline_site_shape edit) rfl).trans kept
    · cases ok_injective advance

theorem opt_inline {run out : opt.OptRun} (ran : opt.opt_inline run = ok out) :
    ExportsWithin out.p run.p := by
  unfold opt.opt_inline at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  split at ran
  · cases ok_injective ran
    exact .refl _
  · obtain ⟨rows, loop, ran⟩ := (bind_eq_ok _ _ _).mp ran
    rcases rows with ⟨_, _, _, _, _, _, _, _, _, _⟩
    cases ok_injective ran
    exact inline_loop loop

theorem tco_row {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    (row : InlineTco.Row p q fi facts next) : ExportsWithin q p :=
  have converted : ExportsWithin row.converted (replaceFunction p fi row.resumed) :=
    of_shape (tco_shape row.tco) rfl
  ExportsWithin.trans (of_shape row.output rfl) ((replace row.converted fi row.resultFunction).trans
    (converted.trans (replace p fi row.resumed)))

theorem tco_history {initial last : opt.OptRun} {i : Usize}
    (history : InlineTco.History initial last i) : ExportsWithin last.p initial.p := by
  induction history with
  | start => exact .refl _
  | step _ _ run _ prior =>
    obtain ⟨row⟩ := InlineTco.row_of_run run
    exact (tco_row row).trans prior

theorem opt_inline_tco {run out : opt.OptRun} (ran : opt.opt_inline_tco run = ok out) :
    ExportsWithin out.p run.p := by
  obtain ⟨start, last, _, reached, history, final⟩ := InlineTco.recorded_history_of_run ran
  have entered : ExportsWithin start.p run.p := by
    rcases reached with ⟨_, rfl⟩ | ⟨_, inlined⟩
    · exact .refl _
    · exact opt_inline inlined
  exact (ExportsWithin.of_eq (congrArg ssa.SsaProgram.exports final.symm)).trans
    ((tco_history history).trans entered)

theorem sroa {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ExportsWithin q p := by
  obtain ⟨callers, sequence, steps⟩ := Sroa.sroa_application_stages (World := Unit) run
  have kept : ∀ {j : Usize} {t : ssa.SsaProgram}, Sroa.PlanSequence plans callers p j t →
      ExportsWithin t p := by
    intro j t sequence
    induction sequence with
    | initial => exact .refl _
    | advance _ step _ prior =>
      rcases steps step with same | ⟨_, _, applied, _⟩
      · exact (ExportsWithin.of_eq (congrArg ssa.SsaProgram.exports same)).trans prior
      · exact (of_shape applied.metadata rfl).trans prior
  exact kept sequence

theorem dual_abi {p q : ssa.SsaProgram} {facts finalFacts : opt.facts.Facts}
    {ws : Slice witness.FuncTypeWitness} {marks finalMarks : opt.util.BitSet}
    {out : alloc.vec.Vec opt.dualabi.Spec}
    (run : opt.dualabi.dual_abi p facts ws marks = ok (out, q, finalFacts, finalMarks)) :
    ExportsWithin q p := by
  have kept : ∀ {j : Nat} {t : ssa.SsaProgram} {specs : List opt.dualabi.Spec},
      DualAbi.WitnessSequence ws p j t specs → ExportsWithin t p := by
    intro j t specs sequence
    induction sequence with
    | initial => exact .refl _
    | advance _ step prior =>
      cases step with
      | skip => exact prior
      | apply _ _ _ applied =>
        obtain ⟨specialized⟩ := DualAbi.apply_witness_production applied
        exact (of_shape specialized.metadata rfl).trans prior
  exact kept (DualAbi.production_sequence run)

theorem opt_sroa_dualabi {run out : opt.OptRun} {plan : witness.ProgramWitness}
    (ran : opt.opt_sroa_dualabi run plan = ok out) : ExportsWithin out.p run.p := by
  rcases Pipeline.sroa_dualabi_execution ran with rfl | ⟨_, _, _, _, _, _, _, sroaRun, ⟨_, _, abi⟩, _⟩
  · exact .refl _
  · exact (dual_abi abi).trans (sroa sroaRun)

/-- The program entering the scalar rounds has no export names beyond the optimizer's input. -/
theorem prepared {p output : ssa.SsaProgram} {plan : witness.ProgramWitness} {stats : opt.OptStats}
    (execution : OptimizerPrefix.Execution p plan output stats) :
    ExportsWithin execution.prepared.p p := by
  obtain ⟨_, _, folded⟩ := OptFold.history_of_run execution.foldRun
  have checkpoint {run out : opt.OptRun} (ran : opt.opt_checkpoint run = ok out) :
      ExportsWithin out.p run.p :=
    .of_eq (congrArg ssa.SsaProgram.exports (Pipeline.checkpoint_preserves_program ran))
  exact (ExportsWithin.of_eq (congrArg ssa.SsaProgram.exports execution.prepared_program)).trans
    ((opt_sroa_dualabi execution.specializeRun).trans ((checkpoint execution.inlineCheck).trans
      ((opt_inline_tco execution.inlineRun).trans ((checkpoint execution.foldCheck).trans
        (folded.exports_within.trans execution.begin_exports_within)))))

end BeamcProofs.Opt.Extracted.ExportsKept
