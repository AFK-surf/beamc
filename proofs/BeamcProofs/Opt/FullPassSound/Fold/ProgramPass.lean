import BeamcProofs.Opt.FullPassSound.Fold.Linked
import BeamcProofs.Opt.FullPassSound.Fold.ReplayFacts
import BeamcProofs.Opt.FullPassSound.Gvn.ReferenceLowering
import BeamcProofs.Opt.FullPassSound.Fold.RederiveReference

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa Extracted
open Gvn (ReferenceExternalEntries instructionCount reference_external_relocation)

variable {input output : ssa.SsaProgram} {fi : Usize}
  {initial final : opt.facts.Facts} {useExec : Bool}
  {run : FoldExecution input output fi initial final useExec} {source target : Program}
  {external : Exports}

/-- Validate the tables consumed by Fold against its actual input and
rederive the value facts used by the row sweep. -/
theorem LinkedFold.rederived_values (linked : LinkedFold run source target)
    (runtime : Runtime World)
    (verified : ssa.verify.verify_code linked.edit.original = ok 0#u8)
    (codeFit : instructionCount linked.edit.original.blocks.val < 2 ^ 32)
    (rowFit : linked.edit.original.blocks.val.length < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments linked.edit.original = ok g → g.slist.val.length < 2 ^ 32)
    (orderFit : ∀ cfg, opt.cfg.build linked.edit.original = ok cfg → cfg.rpo.val.length < 2 ^ 32)
    (transfers : ReferenceTransferInput linked.code.original runtime fi input)
    (float : FoldFloatTestsAreBoxed linked.code.original runtime input fi initial)
    (returned : CallDestinationFacts linked.code.original runtime fi initial.rets)
    (known : ValueFacts (ReferenceSlotValues linked.code.original runtime fi) initial.vals) :
    ValueFacts (ReferenceSlotValues linked.code.original runtime fi) final.vals :=
  reference_rederive (linked.original.symm ▸ run.sourceAt) linked.code.originalLink verified codeFit
    rowFit edgesFit orderFit transfers float returned known run.refined

/-- Link the exact output of the extracted Fold invocation and carry its
relocated exports into the next pass. The successful lowering covers
every transformed instruction, including any inlined BIFs. -/
theorem production_fold_program_pass
    (executed : opt.fold.fold_function input fi initial useExec = ok (output, final))
    (before : CoreToFullSsa.program input external = some source)
    (entries : ReferenceExternalEntries input external)
    (declarations : Dce.checkClosureDeclarations input output = true)
    (lowered : ∀ edit : FunctionEdit input output fi, ∃ target,
      CoreToFullSsa.program output (edit.pcLayout.exports external) = some target)
    (replay : ∀ (run : FoldExecution input output fi initial final useExec)
      (target : Program) (linked : LinkedFold run source target) {W : Type} (runtime : Runtime W),
      FoldReplayFacts linked runtime) :
    ∃ (exports : Exports) (target : Program) (pass : ProgramPass),
      ReferenceExternalEntries output exports ∧
      CoreToFullSsa.program output exports = some target ∧
      pass.apply source = target := by
  obtain ⟨run⟩ := fold_execution executed
  obtain ⟨edit, original, shape⟩ := run.function_edit
  obtain ⟨target, after⟩ := lowered edit
  obtain ⟨linked⟩ := linked_fold original shape before after entries declarations
  have relocated := reference_external_relocation edit.replacement (layout := edit.pcLayout)
    (fun _ _ placed => FunctionPlacement.entry (run := edit) placed) entries
  exact ⟨edit.pcLayout.exports external, target, linked.programPassOfFacts (replay run target linked), relocated, after,
    linked.programPassOfFacts_apply (replay run target linked)⟩

end BeamcProofs.Opt.FullPassSound.Fold
