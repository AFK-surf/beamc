import BeamcProofs.Opt.Extracted.FoldLiteralStage
import BeamcProofs.Opt.FullPassSound.Fold.InstalledLocalReplay

/-!
# The Fold stage on its general domain

`ProductionOptStageR.ofFoldLiteralInputsWithBitmap` covers a function only when its rows are
literal boxes (`LiteralFoldInput`), so no function that Fold actually improves in a real
program. The general Fold replay (`ProductionFoldReplay`, `Fold/InstalledLocalReplay.lean`) has
no such restriction; `ofFoldProduction` connects it to the resumable stage interface the
optimizer chain uses. Its premise is the replay domain of the actual linked edit, as
`PipelineDriverFold.FoldSite` states it, for every runtime that satisfies the stage's contract;
`FoldSite.of_checked` lists where each part comes from.

Stated on the reference lowering `CoreToFullSsa.program`, like the rest of the optimizer stages;
returning Fold to the certified build needs the `programExt` restatement (scoreboard row
`OPT-EXT-DOMAIN`).
-/

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted Gvn Fold

/-- **The real Fold scan on its general domain** is a resumable program stage: the replay
domain of every linked edit of the run supplies the replay rules. -/
theorem ProductionOptStageR.ofFoldProduction {contract : ProgramPassContract}
    {p q : ssa.SsaProgram} {fi : Usize} {facts final : opt.facts.Facts}
    {external : Exports} {source target : Program} {useExec : Bool}
    (run : opt.fold.fold_function p fi facts useExec = ok (q, final))
    (before : CoreToFullSsa.program (funIndex := none) p external = some source)
    (after : CoreToFullSsa.program (funIndex := none) q external = some target)
    (externalOutside : ∀ m n arity pc, external m n arity ≠ .function pc)
    (declarations : Dce.checkClosureDeclarations p q = true)
    (replay : ∀ {World : Type} {execution : FoldExecution p q fi facts final useExec}
      (linked : LinkedFold execution source target) (runtime : Runtime World), contract runtime →
      ProductionFoldReplay linked runtime ∧ BifDestinationFacts linked.code.original runtime fi) :
    ProductionOptStageR contract source target := by
  obtain ⟨actual⟩ := fold_execution run
  obtain ⟨edit, original, shape⟩ := actual.function_edit
  have exportsFixed (layout : PcLayout) : layout.exports external = external := by
    funext m n arity
    unfold PcLayout.exports
    cases found : external m n arity with
    | function pc => exact (externalOutside m n arity pc found).elim
    | _ => rfl
  have translated : CoreToFullSsa.program (funIndex := none) q (edit.pcLayout.exports external) = some target := by
    rw [exportsFixed]
    exact after
  have entries : ReferenceExternalEntries p external := fun m n a pc atExternal =>
    (externalOutside m n a pc atExternal).elim
  obtain ⟨placed⟩ := linked_fold original shape before translated entries declarations
  have afterPlaced : CoreToFullSsa.program (funIndex := none) q (placed.edit.pcLayout.exports external) = some target := by
    rw [exportsFixed]
    exact after
  let linked : LinkedFold actual source target := { placed with linked := {
    placed.linked with
      external
      sourceTranslation := before
      targetTranslation := afterPlaced
      externalEntries := entries } }
  exact .ofReplay fun runtime valid =>
    have domain := replay linked runtime valid
    .of linked.linked (linked.replay_of_rules ((domain.1.replay domain.2).facts domain.2).rules)

end BeamcProofs.Opt.FullPassSound
