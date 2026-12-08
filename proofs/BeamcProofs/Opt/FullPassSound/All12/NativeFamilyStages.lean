import BeamcProofs.Opt.Extracted.EscapeRefinement
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary

namespace BeamcProofs.Opt.FullPassSound

open Aeneas.Std Result BeamcCore.Opt
open Spec FullMachine
open Opt.Extracted

/-- Lift the extracted production `opt.escape.apply` pass into a
`ProductionOptStage`. Because escape flags preserve the `CoreToFullSsa`
projection identically (`EscapeFlags.program_projection`), no extra boundary or
progress obligations are required. -/
theorem ProductionOptStage.ofEscapeApply (contract : ProgramPassContract)
    {p q : ssa.SsaProgram} {fx : opt.facts.Facts}
    {hints : Slice witness.EscapeWitness} {claims : Slice witness.NoEscapeParam}
    {stats : opt.escape.EscapeStats}
    (run : opt.escape.apply p fx hints claims = ok (stats, q))
    {external : Exports} {source target : FullSsa.Program}
    (before : CoreToFullSsa.program p external = some source)
    (after : CoreToFullSsa.program q external = some target) :
    ProductionOptStage contract source target := by
  have same : source = target := by
    rw [EscapeFlags.program_projection (EscapeFlags.apply_rows run).1 external, after] at before
    exact Option.some.inj before.symm
  exact .ofIdentity contract same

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

/-- Fully closed `MergeBlocks` stage constructor: derives BOTH
`InfiniteTraceRefinesAt` (from `MergeBlocks.Site` coverage via `mergeBlocks_infinite`)
AND `PreemptionCertificate` (from `CoreToFullSsa.program` lowering via
`preemption_of_core_lowering`), requiring zero `StageProgress`,
`PairedStepProgress`, or `preemption` premises. -/
theorem ProductionOptStage.ofMergeBlocksClosed {contract : ProgramPassContract}
    {input output : ssa.SsaFunction} {count : U32}
    (run : opt.rewrite.merge_blocks input = ok (count, output))
    {targetCore : ssa.SsaProgram} {external : Exports} {source target : FullSsa.Program}
    (targetLowered : CoreToFullSsa.program targetCore external = some target)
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
            MergeBlocks.Site runtime source target layout outputRows u v) :
    ProductionOptStage contract source target :=
  .ofMergeBlocks run boundary links
    (.ofCoreLowering targetLowered (fun {_} runtime valid linked call process {_ _} validCall ht hs => by
      obtain ⟨layout, start, cover⟩ :=
        links runtime valid linked call process validCall ht hs
      exact mergeBlocks_infinite runtime run layout _ _ start cover))

end BeamcProofs.Opt.FullPassSound
