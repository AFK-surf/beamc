import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution

/-!
This certificate uses the extracted GVN result, the extracted verifier,
and the linked reference translations of the original and optimized programs.
The input contract records the result representations of the four keyed
operations whose production keys can otherwise identify different representations.
In the verifier-accepted counterexample, GVN substitutes a Term-annotated
unbox result for an I64 result and reference lowering of the comparison fails.
The certificate therefore checks the representation domain in addition to
successful verification and the bounds of the extracted graph indices.
-/

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

variable {input optimized : ssa.SsaProgram} {index : Usize} {removed : U32}
  {run : GvnExecution input optimized index removed} {source target : Program}

/-- The edited function satisfies the production verifier, the representation
assumptions of GVN's keys, and the word-width bounds of the extracted graphs. -/
structure GvnInputDomain (run : GvnExecution input optimized index removed) : Prop where
  checked : ssa.verify.verify_code run.original = .ok 0#u8
  representations : checkGvnResultRepresentations run.original = true
  instructionsFit : instructionCount run.original.blocks.val < 2 ^ 32
  gvnEdgesFit : ∀ starts edges : alloc.vec.Vec U32,
    opt.cfg.dom_intervals (UScalar.cast .Usize run.segments.total) starts.deref edges.deref =
      .ok (run.segments.dom_pre, run.segments.dom_last) → edges.val.length < 2 ^ 32
  verifierEdgesFit : ∀ graph, ssa.verify.build_segments run.original = .ok graph →
    graph.slist.val.length < 2 ^ 32

private theorem LinkedGvn.scan_sound (linked : LinkedGvn run source target) (domain : GvnInputDomain run)
    (runtime : Runtime World) : ScanSound (linked := linked) runtime := by
  obtain ⟨aliases, marks, operands⟩ := run.scan_certified (runtime := runtime) linked.selected.original
    domain.checked domain.representations domain.instructionsFit domain.gvnEdgesFit domain.verifierEdgesFit
  exact ⟨domain.checked, domain.instructionsFit, domain.verifierEdgesFit, aliases, marks, operands⟩

private noncomputable def applyLinked (source target program : Program) : Program := by
  classical
  exact if program = source then target else program

private theorem applyLinked_at (source target : Program) :
    applyLinked source target source = target := by
  simp [applyLinked]

private theorem applyLinked_else {source target program : Program} (different : program ≠ source) :
    applyLinked source target program = program := by
  simp [applyLinked, different]

private def unchangedPass : CertifiedPass :=
  .ofStepEquality id (fun _ _ _ => rfl)

private def identitySimulation (runtime : Runtime World) (program : Program) :
    StutteringSimulation (step runtime program) (step runtime program) :=
  unchangedPass.simulation runtime program

private def moveSimulation {first second : StepFn T} {source : StepFn S}
    (same : first = second) (simulation : StutteringSimulation first source) :
    StutteringSimulation second source :=
  same ▸ simulation

private theorem moveSimulation_related {first second : StepFn T} {source : StepFn S}
    (same : first = second) (simulation : StutteringSimulation first source) :
    (moveSimulation same simulation).related = simulation.related := by
  cases same
  rfl

variable {edit : FunctionEdit input optimized index}

private noncomputable def linkedSimulation (linked : LinkedReference edit source target)
    (replay : ∀ {W : Type} (runtime : Runtime W), ReferenceReplay linked runtime)
    (runtime : Runtime World) (program : Program) :
    StutteringSimulation (step runtime (applyLinked source target program)) (step runtime program) := by
  classical
  by_cases same : program = source
  · subst program
    exact moveSimulation (congrArg (step runtime) (applyLinked_at source target).symm)
      (linked.simulationOfReplay (replay runtime))
  · exact moveSimulation (congrArg (step runtime) (applyLinked_else same).symm)
      (identitySimulation runtime program)

private theorem linkedSimulation_initial (linked : LinkedReference edit source target)
    (replay : ∀ {W : Type} (runtime : Runtime W), ReferenceReplay linked runtime)
    (runtime : Runtime World) (program : Program) (call : ExportedCall) (process : Process World)
    {t s : Point} (valid : call.ValidFor program)
    (targetEntry : call.entry (applyLinked source target program) = some t)
    (sourceEntry : call.entry program = some s) :
    (linkedSimulation linked replay runtime program).related (State.initial t process call.args)
      (State.initial s process call.args) := by
  classical
  by_cases selected : program = source
  · subst program
    rw [applyLinked_at] at targetEntry
    simpa [linkedSimulation, moveSimulation_related, LinkedReference.simulationOfReplay] using
      linked.initial (runtime := runtime) call process valid sourceEntry targetEntry
  · rw [applyLinked_else selected, sourceEntry] at targetEntry
    have same : t = s := (Option.some.inj targetEntry).symm
    subst t
    unfold linkedSimulation
    rw [dite_eq_right selected, moveSimulation_related]
    exact unchangedPass.initial runtime program (State.initial s process call.args)

/-- Build a certificate for an actual linked edit, using the finite
silent replay and matching step for each certified source execution. -/
noncomputable def LinkedReference.programPass (linked : LinkedReference edit source target)
    (replay : ∀ {W : Type} (runtime : Runtime W), ReferenceReplay linked runtime) :
    ProgramPass where
  apply := applyLinked source target
  simulation := fun runtime program _ => linkedSimulation linked replay runtime program
  exports := by
    intro program call
    by_cases same : program = source
    · subst program
      rw [applyLinked_at, edit.pcLayout.exportedCall_entry call
        (edit.reference_tables linked.closureRelocation linked.sourceTranslation linked.targetTranslation).1]
      cases call.entry source <;> rfl
    · rw [applyLinked_else same]
  signatures := by
    intro program
    by_cases same : program = source
    · subst program
      rw [applyLinked_at, (edit.reference_tables linked.closureRelocation linked.sourceTranslation linked.targetTranslation).2.1]
      exact edit.pcLayout.closure_signatures source.funs
    · rw [applyLinked_else same]
  atoms := by
    intro program
    by_cases same : program = source
    · subst program
      rw [applyLinked_at]
      exact (edit.reference_tables linked.closureRelocation linked.sourceTranslation linked.targetTranslation).2.2
    · rw [applyLinked_else same]
  initial := by
    intro World runtime program _ call process t s valid targetEntry sourceEntry
    exact linkedSimulation_initial linked replay runtime program call process valid targetEntry sourceEntry
  preemption := by
    intro World runtime program _ certificate
    by_cases same : program = source
    · subst program
      rw [applyLinked_at]
      exact reference_preemption linked.targetTranslation runtime
    · rwa [applyLinked_else same]

theorem LinkedReference.programPass_apply (linked : LinkedReference edit source target)
    (replay : ∀ {W : Type} (runtime : Runtime W), ReferenceReplay linked runtime) :
    (linked.programPass replay).apply source = target :=
  applyLinked_at _ _

/-- Applying this certificate at the linked GVN source gives its actual result. -/
noncomputable def LinkedGvn.programPass (linked : LinkedGvn run source target) (domain : GvnInputDomain run) :
    ProgramPass :=
  linked.reference.programPass (fun runtime => LinkedGvn.source_replay (linked.scan_sound domain runtime))

/-- A successful invocation of the extracted production GVN pass admits
a whole-program certificate on its verified input domain. The optimized
reference program is obtained by lowering the real output. -/
theorem production_gvn_program_pass {runtime : Runtime World}
    {input optimized : ssa.SsaProgram} {index : Usize} {removed : U32} {source : Program}
    {external : Exports} (executed : opt.gvn.gvn input index = .ok (removed, optimized))
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (domain : ∀ run : GvnExecution input optimized index removed, GvnInputDomain run) :
    ∃ (run : GvnExecution input optimized index removed) (target : Program) (pass : ProgramPass),
      CoreToFullSsa.program optimized (run.pcLayout.exports external) = some target ∧
      pass.apply source = target := by
  obtain ⟨run⟩ := production_gvn_execution executed
  have checked := domain run
  obtain ⟨target, after⟩ := run.reference_lowering (runtime := runtime) before checked.checked
    checked.representations checked.instructionsFit checked.gvnEdgesFit checked.verifierEdgesFit
  obtain ⟨selected⟩ := run.selected_code before after
  let linked : LinkedGvn run source target := ⟨external, before, after, entries, selected⟩
  exact ⟨run, target, linked.programPass checked, after, applyLinked_at _ _⟩

end BeamcProofs.Opt.FullPassSound.Gvn
