import BeamcProofs.Opt.FullPassSound.Gvn.ProgramPass
import BeamcProofs.Opt.FullPassSound.All12.ProductionStage
import BeamcProofs.Opt.FullPassSound.Gvn.ReplayHop

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- Verification and table-width premises on the function selected by the
production GVN driver. The two bounds concern the distinct, extracted edge
tables built by GVN and by the SSA verifier. -/
structure VerifiedInput (p : ssa.SsaProgram) (fi : Usize) : Prop where
  checked : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8
  instructionsFit : ∀ f, p.functions.val[fi.val]? = some f → instructionCount f.blocks.val < 2 ^ 32
  gvnEdgesFit : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ graph, opt.cfg.build_seg f = ok graph → SegmentEdgesFit f graph
  verifierEdgesFit : ∀ f, p.functions.val[fi.val]? = some f →
    ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32

theorem VerifiedInput.domain {p q : ssa.SsaProgram} {fi : Usize} {n : U32}
    (verified : VerifiedInput p fi) (run : GvnExecution p q fi n) : GvnInputDomain run :=
  ⟨BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify (verified.checked _ run.sourceAt), verified.instructionsFit _ run.sourceAt,
    verified.gvnEdgesFit _ run.sourceAt _ run.segmentGraph, verified.verifierEdgesFit _ run.sourceAt⟩

/-- Recover the linked code witness from the production edit and its two
successful lowerings. -/
theorem GvnExecution.linked_after {p q : ssa.SsaProgram} {fi : Usize} {n : U32}
    (run : GvnExecution p q fi n) {external : Exports} {source target : Program}
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q (run.pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries p external) :
    Nonempty (LinkedGvn run source target) := by
  obtain ⟨code⟩ := run.selected_code sourceLink targetLink
  exact ⟨⟨external, sourceLink, targetLink, entries, code⟩⟩

/-- The actual extracted writeback determines the two linked code slices.
The full GVN program-pass certificate supplies the stage's trace and
preemption properties. -/
theorem GvnExecution.verified_stage {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {n : U32} (run : GvnExecution p q fi n)
    {external : Exports} {source target : Program} (domain : GvnInputDomain run)
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q (run.pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries p external) :
    ProductionOptStageR contract source target := by
  obtain ⟨linked⟩ := run.linked_after sourceLink targetLink entries
  exact .ofReplay fun runtime _ =>
    .of linked.reference (linked.replay domain runtime)

/-- A successful production GVN invocation on verified input produces a
lowerable whole program and a stage with its actual relocated exports. -/
theorem verified_lowering_stage {contract : ProgramPassContract} {World : Type}
    (runtime : Runtime World) {p q : ssa.SsaProgram} {fi : Usize} {n : U32}
    (executed : opt.gvn.gvn p fi = ok (n, q)) (verified : VerifiedInput p fi)
    {external : Exports} {source : Program}
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (entries : ReferenceExternalEntries p external) :
    ∃ (run : GvnExecution p q fi n) (target : Program),
      CoreToFullSsa.program (funIndex := none) q (run.pcLayout.exports external) = some target ∧
      ProductionOptStageR contract source target := by
  obtain ⟨run⟩ := production_gvn_execution executed
  have domain := verified.domain run
  obtain ⟨target, targetLink⟩ := run.reference_lowering (runtime := runtime) sourceLink
    domain.checked domain.instructionsFit domain.gvnEdgesFit domain.verifierEdgesFit
  exact ⟨run, target, targetLink, run.verified_stage domain sourceLink targetLink entries⟩

end BeamcProofs.Opt.FullPassSound.Gvn

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine FullSsa Extracted

/-- With no external code pointers, the driver's external resolver stays
fixed across the actual GVN edit. Internal exports are relocated by the
reference lowering. -/
theorem ProductionOptStageR.ofGvnVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {n : U32}
    (executed : opt.gvn.gvn p fi = ok (n, q)) (verified : Gvn.VerifiedInput p fi)
    {external : Exports} {source target : Program}
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (noExternal : ∀ modAtom funAtom arity pc, external modAtom funAtom arity = .function pc → False) :
    ProductionOptStageR contract source target := by
  obtain ⟨run⟩ := Gvn.production_gvn_execution executed
  have same : run.pcLayout.exports external = external := by
    funext m f a
    unfold PcLayout.exports
    cases found : external m f a with
    | function pc => exact (noExternal m f a pc found).elim
    | _ => rfl
  refine run.verified_stage (verified.domain run) sourceLink (same.symm ▸ targetLink) ?_
  intro m f a pc entry
  exact (noExternal m f a pc entry).elim

theorem ProductionOptStage.ofGvnVerified {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {n : U32}
    (executed : opt.gvn.gvn p fi = ok (n, q)) (verified : Gvn.VerifiedInput p fi)
    {external : Exports} {source target : Program}
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) q external = some target)
    (noExternal : ∀ modAtom funAtom arity pc, external modAtom funAtom arity = .function pc → False) :
    ProductionOptStage contract source target :=
  (ProductionOptStageR.ofGvnVerified executed verified sourceLink targetLink noExternal).toProductionOptStage

end BeamcProofs.Opt.FullPassSound
