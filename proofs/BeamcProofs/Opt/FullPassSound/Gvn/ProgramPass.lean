import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution

/-!
This certificate uses the extracted GVN result, the extracted verifier,
and the linked reference translations of the original and optimized programs.
The production key encodes its destination type, so equal keys already
guarantee agreement between the two SSA destination representations.
-/

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

variable {input optimized : ssa.SsaProgram} {index : Usize} {removed : U32}
  {run : GvnExecution input optimized index removed} {source target : Program}

/-- The edited function satisfies the production verifier and the word-width bounds of the extracted graphs. -/
structure GvnInputDomain (run : GvnExecution input optimized index removed) : Prop where
  checked : BeamcProofs.Opt.Preserve.VerifiedFacts run.original
  instructionsFit : instructionCount run.original.blocks.val < 2 ^ 32
  gvnEdgesFit : SegmentEdgesFit run.original run.segments
  verifierEdgesFit : ∀ graph, ssa.verify.build_segments run.original = .ok graph →
    graph.slist.val.length < 2 ^ 32

private theorem LinkedGvn.scan_sound (linked : LinkedGvn run source target) (domain : GvnInputDomain run)
    (runtime : Runtime World) : ScanSound (linked := linked) runtime := by
  obtain ⟨aliases, marks, operands⟩ := run.scan_certified (runtime := runtime) linked.selected.original
    domain.checked domain.instructionsFit domain.gvnEdgesFit domain.verifierEdgesFit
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

private theorem moveSimulation_rank {first second : StepFn T} {source : StepFn S}
    (same : first = second) (simulation : StutteringSimulation first source) :
    (moveSimulation same simulation).rank = simulation.rank := by
  cases same
  rfl

private noncomputable def linkedSimulation
    (simulate : ∀ {W : Type} (runtime : Runtime W),
      StutteringSimulation (step runtime target) (step runtime source))
    (runtime : Runtime World) (program : Program) :
    StutteringSimulation (step runtime (applyLinked source target program)) (step runtime program) := by
  classical
  by_cases same : program = source
  · subst program
    exact moveSimulation (congrArg (step runtime) (applyLinked_at source target).symm) (simulate runtime)
  · exact moveSimulation (congrArg (step runtime) (applyLinked_else same).symm)
      (identitySimulation runtime program)

private theorem linkedSimulation_initial
    (simulate : ∀ {W : Type} (runtime : Runtime W),
      StutteringSimulation (step runtime target) (step runtime source))
    (atEntry : ∀ {W : Type} (runtime : Runtime W) (call : ExportedCall) (process : Process W) {t s : Point},
      call.ValidFor source → call.entry target = some t → call.entry source = some s →
      (simulate runtime).related (State.initial t process call.args) (State.initial s process call.args))
    (runtime : Runtime World) (program : Program) (call : ExportedCall) (process : Process World)
    {t s : Point} (valid : call.ValidFor program)
    (targetEntry : call.entry (applyLinked source target program) = some t)
    (sourceEntry : call.entry program = some s) :
    (linkedSimulation simulate runtime program).related (State.initial t process call.args)
      (State.initial s process call.args) := by
  classical
  by_cases selected : program = source
  · subst program
    rw [applyLinked_at] at targetEntry
    simpa [linkedSimulation, moveSimulation_related] using
      atEntry runtime call process valid targetEntry sourceEntry
  · rw [applyLinked_else selected, sourceEntry] at targetEntry
    have same : t = s := (Option.some.inj targetEntry).symm
    subst t
    unfold linkedSimulation
    rw [dite_eq_right selected, moveSimulation_related]
    exact unchangedPass.initial runtime program (State.initial s process call.args)

/-- A linked reference simulation becomes a program pass using the relocated
metadata and the reference preemption certificate for the exact output. -/
noncomputable def linkedProgramPass (layout : PcLayout) {external : Exports}
    (translation : CoreToFullSsa.program (funIndex := none) optimized external = some target)
    (tables : target.exports = layout.exports source.exports ∧
      target.funs = layout.closures source.funs ∧ target.atomTable = source.atomTable)
    (simulate : ∀ {W : Type} (runtime : Runtime W),
      StutteringSimulation (step runtime target) (step runtime source))
    (atEntry : ∀ {W : Type} (runtime : Runtime W) (call : ExportedCall) (process : Process W) {t s : Point},
      call.ValidFor source → call.entry target = some t → call.entry source = some s →
      (simulate runtime).related (State.initial t process call.args) (State.initial s process call.args)) :
    ProgramPass where
  apply := applyLinked source target
  simulation := fun runtime program _ => linkedSimulation simulate runtime program
  exports := by
    intro program call
    by_cases same : program = source
    · subst program
      rw [applyLinked_at, layout.exportedCall_entry call tables.1]
      cases call.entry source <;> rfl
    · rw [applyLinked_else same]
  signatures := by
    intro program
    by_cases same : program = source
    · subst program
      rw [applyLinked_at, tables.2.1]
      exact layout.closure_signatures source.funs
    · rw [applyLinked_else same]
  atoms := by
    intro program
    by_cases same : program = source
    · subst program
      rw [applyLinked_at]
      exact tables.2.2
    · rw [applyLinked_else same]
  initial := by
    intro World runtime program _ call process t s valid targetEntry sourceEntry
    exact linkedSimulation_initial simulate atEntry runtime program call process valid targetEntry sourceEntry
  preemption := by
    intro World runtime program _ certificate
    by_cases same : program = source
    · subst program
      rw [applyLinked_at]
      exact reference_preemption translation runtime
    · rwa [applyLinked_else same]

theorem linkedProgramPass_apply (layout : PcLayout) {external : Exports}
    (translation : CoreToFullSsa.program (funIndex := none) optimized external = some target)
    (tables : target.exports = layout.exports source.exports ∧
      target.funs = layout.closures source.funs ∧ target.atomTable = source.atomTable)
    (simulate : ∀ {W : Type} (runtime : Runtime W),
      StutteringSimulation (step runtime target) (step runtime source))
    (atEntry : ∀ {W : Type} (runtime : Runtime W) (call : ExportedCall) (process : Process W) {t s : Point},
      call.ValidFor source → call.entry target = some t → call.entry source = some s →
      (simulate runtime).related (State.initial t process call.args) (State.initial s process call.args)) :
    (linkedProgramPass layout translation tables simulate atEntry).apply source = target :=
  applyLinked_at _ _

variable {edit : FunctionEdit input optimized index}

/-- Build a certificate for an actual linked edit using its finite source
replay and the matched machine step. -/
noncomputable def LinkedReference.programPass (linked : LinkedReference edit source target)
    (replay : ∀ {W : Type} (runtime : Runtime W), ReferenceReplay linked runtime) : ProgramPass :=
  linkedProgramPass edit.pcLayout linked.targetTranslation
    (edit.reference_tables linked.closureRelocation linked.sourceTranslation linked.targetTranslation)
    (fun runtime => linked.simulationOfReplay (replay runtime))
    (by
      intro W runtime call process t s valid targetEntry sourceEntry
      simpa only [LinkedReference.simulationOfReplay] using
        linked.initial (runtime := runtime) call process valid sourceEntry targetEntry)

theorem LinkedReference.programPass_apply (linked : LinkedReference edit source target)
    (replay : ∀ {W : Type} (runtime : Runtime W), ReferenceReplay linked runtime) :
    (linked.programPass replay).apply source = target :=
  applyLinked_at _ _

theorem LinkedReference.programPass_bounded (linked : LinkedReference edit source target)
    (replay : ∀ {W : Type} (runtime : Runtime W), ReferenceReplay linked runtime)
    {W : Type} (runtime : Runtime W) (program : Program) (compatible : program.RuntimeLinked runtime)
    (t s : State W) :
    ((linked.programPass replay).simulation runtime program compatible).rank t s ≤ 0 := by
  change (linkedSimulation (fun rt => linked.simulationOfReplay (replay rt)) runtime program).rank t s ≤ 0
  unfold linkedSimulation
  split
  · rename_i hEq
    subst hEq
    rw [moveSimulation_rank]
    exact Nat.le_refl 0
  · rw [moveSimulation_rank]
    exact Nat.le_refl 0

/-- The replay behind `LinkedGvn.programPass`, exposed so that the stage can hand over its
simulation (`Gvn/ReplayHop.lean`). -/
theorem LinkedGvn.replay (linked : LinkedGvn run source target) (domain : GvnInputDomain run)
    (runtime : Runtime World) : ReferenceReplay linked.reference runtime :=
  LinkedGvn.source_replay (linked.scan_sound domain runtime)

/-- Applying this certificate at the linked GVN source gives its actual result. -/
noncomputable def LinkedGvn.programPass (linked : LinkedGvn run source target) (domain : GvnInputDomain run) :
    ProgramPass :=
  linked.reference.programPass (fun runtime => LinkedGvn.source_replay (linked.scan_sound domain runtime))

theorem LinkedGvn.programPass_apply (linked : LinkedGvn run source target)
    (domain : GvnInputDomain run) : (linked.programPass domain).apply source = target :=
  linked.reference.programPass_apply (fun runtime => LinkedGvn.source_replay (linked.scan_sound domain runtime))

/-- A successful invocation of the extracted production GVN pass admits
a whole-program certificate on its verified input domain. The optimized
reference program is obtained by lowering the real output. -/
theorem production_gvn_program_pass {runtime : Runtime World}
    {input optimized : ssa.SsaProgram} {index : Usize} {removed : U32} {source : Program}
    {external : Exports} (executed : opt.gvn.gvn input index = .ok (removed, optimized))
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (entries : ReferenceExternalEntries input external)
    (domain : ∀ run : GvnExecution input optimized index removed, GvnInputDomain run) :
    ∃ (run : GvnExecution input optimized index removed) (target : Program) (pass : ProgramPass),
      CoreToFullSsa.program (funIndex := none) optimized (run.pcLayout.exports external) = some target ∧
      pass.apply source = target := by
  obtain ⟨run⟩ := production_gvn_execution executed
  have checked := domain run
  obtain ⟨target, after⟩ := run.reference_lowering (runtime := runtime) before checked.checked
    checked.instructionsFit checked.gvnEdgesFit checked.verifierEdgesFit
  obtain ⟨selected⟩ := run.selected_code before after
  let linked : LinkedGvn run source target := ⟨external, before, after, entries, selected⟩
  exact ⟨run, target, linked.programPass checked, after, linked.programPass_apply checked⟩

end BeamcProofs.Opt.FullPassSound.Gvn
