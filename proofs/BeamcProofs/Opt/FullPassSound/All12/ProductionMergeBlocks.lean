import BeamcProofs.Opt.FullPassSound.All12.ProductionStage
import BeamcProofs.Opt.Extracted.MergeBlocks

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted

/-- Lift the extracted production `opt.rewrite.merge_blocks` refinement into a
`ProductionOptStage`. -/
theorem ProductionOptStage.ofMergeBlocks {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    {source target : FullSsa.Program}
    (boundary : StageBoundary source target)
    (links : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor source → call.entry target = some t → call.entry source = some s →
        ∃ layout : ProgramSimulation.Relocation,
          ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ (outputRows : MergeBlocks.Output input output count) u v,
            ProgramSimulation.PairedReachable (FullSsa.step runtime source) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            ProgramSimulation.StateAgreement layout u v →
            MergeBlocks.Site runtime source target layout outputRows u v)
    (progress : StageProgress contract source target) :
    ProductionOptStage contract source target :=
  .ofRefines boundary (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
    obtain ⟨layout, start, cover⟩ := links runtime valid linked call process validCall ht hs
    exact MergeBlocks.semantic_refinement runtime run source target layout _ _ start cover) progress

end BeamcProofs.Opt.FullPassSound
