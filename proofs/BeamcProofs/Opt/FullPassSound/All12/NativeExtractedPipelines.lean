import BeamcProofs.Opt.Extracted.RemoveUnreachableDriver
import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages
import BeamcProofs.Opt.FullPassSound.All12.NativeRefinement
import BeamcProofs.Opt.Extracted.MergeBlocksStage

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState RedsBackend redsNat)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace selected_backend_trace)

/-- End-to-end multi-stage composition theorem demonstrating zero-friction
chaining of identity/projection-invariant stages (`ofEscapeApply`) and fully
closed extracted stages (`ofRemoveUnreachableConcrete` + `ofMergeBlocksClosed`,
with `StageBoundary.ofCorePrograms` and automatic infinite/preemption discharge)
directly through `beam_bytes_after_production_pipeline_to_native` to native ISA
(x86-64 / AArch64) finite/infinite trace refinement and soft-realtime preemption
bounds. -/
theorem beam_bytes_after_multi_stage_extracted_pipeline_to_native
    {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ : BeamcCore.Opt.ssa.SsaProgram}
    {fx : BeamcCore.Opt.opt.facts.Facts}
    {hints : Slice BeamcCore.Opt.witness.EscapeWitness}
    {claims : Slice BeamcCore.Opt.witness.NoEscapeParam}
    {stats : BeamcCore.Opt.opt.escape.EscapeStats}
    {ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction} {mbCount : U32}
    {ext₀ ext₃ : Exports} {ruIdx : Usize} {source mid₁ mid₂ target : FullSsa.Program}
    (escapeRun : BeamcCore.Opt.opt.escape.apply p₀ fx hints claims = ok (stats, p₁))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program p₀ ext₀ = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program p₁ ext₀ = some mid₁)
    (ruRun : BeamcCore.Opt.opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (ruOriginal : p₁.functions.val[ruIdx.val]? = some ruIn)
    (ruReplace : p₂ = { p₁ with functions := p₁.functions.set ruIdx ruOut })
    (lower₂ : Opt.Extracted.CoreToFullSsa.program p₂ ext₀ = some mid₂)
    (ruWf : Opt.Extracted.RemoveUnreachableConcrete.RuProgramWf p₁ ruIdx ext₀)
    (mbRun : BeamcCore.Opt.opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (lower₃ : Opt.Extracted.CoreToFullSsa.program p₃ ext₃ = some target)
    (mbAtoms : p₃.atom_table = p₂.atom_table)
    (mbSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₃).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs)
    (mbExports : ∀ call : ExportedCall, (call.entry target).isSome = (call.entry mid₂).isSome)
    (mbLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → mid₂.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor mid₂ → call.entry target = some t → call.entry mid₂ = some s →
        ∃ layout : Opt.Extracted.ProgramSimulation.Relocation,
          Opt.Extracted.ProgramSimulation.StateAgreement layout
            (State.initial s process call.args) (State.initial t process call.args) ∧
          ∀ (outputRows : Opt.Extracted.MergeBlocks.Output mbIn mbOut mbCount) u v,
            Opt.Extracted.ProgramSimulation.PairedReachable (FullSsa.step runtime mid₂) (FullSsa.step runtime target)
              (State.initial s process call.args) (State.initial t process call.args) u v →
            Opt.Extracted.ProgramSimulation.StateAgreement layout u v →
            Opt.Extracted.MergeBlocks.Site runtime mid₂ target layout outputRows u v)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ original sourceEntry, Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
        Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  let stage₁ : ProductionOptStage contract source mid₁ :=
    .ofEscapeApply contract escapeRun lower₀ lower₁
  let stage₂ : ProductionOptStage contract mid₁ mid₂ :=
    .ofRemoveUnreachableConcrete ruRun ruOriginal ruReplace lower₁ lower₂ ruWf
  let stage₃ : ProductionOptStage contract mid₂ target :=
    .ofMergeBlocksClosed mbRun lower₃
      (.ofCorePrograms lower₂ lower₃ mbAtoms mbSigs mbExports) mbLinks
  let pipeline : ProductionPipeline contract source target :=
    .cons stage₁ (.cons stage₂ (.cons stage₃ (.nil target)))
  exact beam_bytes_after_production_pipeline_to_native pipeline passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource selected call process linked valid entry initial

/-- `remove_unreachable` keeps the function header, so a table with each
function at its own id keeps that property. -/
theorem remove_unreachable_ids {p q : BeamcCore.Opt.ssa.SsaProgram} {fi : Usize}
    {f f' : BeamcCore.Opt.ssa.SsaFunction} (run : BeamcCore.Opt.opt.rewrite.remove_unreachable f = ok f')
    (sourceAt : p.functions.val[fi.val]? = some f) (replace : q = { p with functions := p.functions.set fi f' })
    (ids : Gvn.FunctionIds p) : Gvn.FunctionIds q := by
  have sameId : f'.id = f.id := by
    rcases Opt.Extracted.RemoveUnreachable.production_layout run with same | nonempty
    · rw [same]
    · obtain ⟨layout⟩ := nonempty
      rw [layout.shape]
  rw [replace]
  exact Gvn.FunctionIds.set ids sourceAt sameId

/-- The five extracted stages of the full family, as one production
pipeline. The `merge_blocks` stage takes the arity of the exports that enter
the merged function from the export table and the external resolver
(`export_arity_of_table`); the lowering fills every other entry of it
(`lowered_entry_readable`). -/
theorem full_family_extracted_pipeline
    {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ p₄ p₅ : BeamcCore.Opt.ssa.SsaProgram}
    {fx sroaFx sroaUpdated : BeamcCore.Opt.opt.facts.Facts}
    {hints : Slice BeamcCore.Opt.witness.EscapeWitness}
    {claims : Slice BeamcCore.Opt.witness.NoEscapeParam}
    {stats : BeamcCore.Opt.opt.escape.EscapeStats}
    {plans : Slice BeamcCore.Opt.witness.SroaReturnPlan}
    {visited marked : BeamcCore.Opt.opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {sroaCount : U32}
    (sroaProg : BeamcCore.Opt.ssa.SsaProgram → FullSsa.Program)
    {sinkIn sinkOut ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction}
    {sinkMoves mbCount : U32}
    (sinkProg : BeamcCore.Opt.ssa.SsaFunction → FullSsa.Program)
    {ext₀ ext₂ ext₃ : Exports} {ruIdx mbIdx : Usize}
    {source mid₁ mid₂ mid₃ mid₄ target : FullSsa.Program}
    (escapeRun : BeamcCore.Opt.opt.escape.apply p₀ fx hints claims = ok (stats, p₁))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program p₀ ext₀ = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program p₁ ext₀ = some mid₁)
    (hSroaP : sroaProg p₁ = mid₁) (hSroaQ : sroaProg p₂ = mid₂)
    (sroaRun : BeamcCore.Opt.opt.sroa.sroa p₁ sroaFx plans visited wrappers =
      ok (sroaCount, p₂, sroaUpdated, marked, more))
    (lower₂ : Opt.Extracted.CoreToFullSsa.program p₂ ext₂ = some mid₂)
    (sroaAtoms : p₂.atom_table = p₁.atom_table)
    (sroaSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₁).funs)
    (sroaExports : ∀ call : ExportedCall, (call.entry mid₂).isSome = (call.entry mid₁).isSome)
    (sroaLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (sroaProg p₁).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (sroaProg p₁) →
        call.entry (sroaProg p₂) = some t → call.entry (sroaProg p₁) = some s →
        ∃ (initial : BeamcCore.Opt.ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p₁ = State.initial s process call.args ∧
          initial p₂ = State.initial t process call.args ∧
          (∀ {before after fi arity} (out : Opt.Extracted.Sroa.AppliedOne before after fi arity),
            Nonempty (Opt.Extracted.Sroa.ApplicationLink runtime (sroaProg before) (sroaProg after)
              (initial before) (initial after) out)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (sroaProg p₁) (sroaProg p₂) related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (hSinkBefore : sinkProg sinkIn = mid₂) (hSinkAfter : sinkProg sinkOut = mid₃)
    (sinkRun : BeamcCore.Opt.opt.sink.sink_boxes sinkIn = ok (sinkMoves, sinkOut))
    (lower₃ : Opt.Extracted.CoreToFullSsa.program p₃ ext₃ = some mid₃)
    (sinkAtoms : p₃.atom_table = p₂.atom_table)
    (sinkSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₃).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs)
    (sinkExports : ∀ call : ExportedCall, (call.entry mid₃).isSome = (call.entry mid₂).isSome)
    (sinkLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (sinkProg sinkIn).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (sinkProg sinkIn) →
        call.entry (sinkProg sinkOut) = some t → call.entry (sinkProg sinkIn) = some s →
        ∃ root : BeamcCore.Opt.ssa.SsaFunction → State World,
          root sinkIn = State.initial s process call.args ∧
          root sinkOut = State.initial t process call.args ∧
          ∀ {input output : BeamcCore.Opt.ssa.SsaFunction} {count : U32}
            (sweep : Opt.Extracted.SinkLayout.Sweep input output count),
            ∃ (layout : Opt.Extracted.ProgramSimulation.Relocation)
              (rank : State World → State World → Nat),
              Opt.Extracted.ProgramSimulation.StateAgreement layout (root input) (root output) ∧
              (∀ u v, Opt.Extracted.ProgramSimulation.PairedReachable
                  (FullSsa.step runtime (sinkProg input)) (FullSsa.step runtime (sinkProg output))
                  (root input) (root output) u v →
                Opt.Extracted.ProgramSimulation.StateAgreement layout u v →
                Opt.Extracted.SinkSimulation.Site runtime (sinkProg input) (sinkProg output)
                  layout sweep u v) ∧
              (∀ {sCur tCur : State World}
                  (atDest : Opt.Extracted.SinkSimulation.ProjectedSite sweep output (sinkProg output) tCur)
                  (value : FullVal),
                rank (atDest.advance value) sCur < rank tCur sCur))
    (ruRun : BeamcCore.Opt.opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (ruOriginal : p₃.functions.val[ruIdx.val]? = some ruIn)
    (ruReplace : p₄ = { p₃ with functions := p₃.functions.set ruIdx ruOut })
    (lower₄ : Opt.Extracted.CoreToFullSsa.program p₄ ext₃ = some mid₄)
    (ruVerified : BeamcCore.Opt.ssa.verify.verify_code ruIn = ok 0#u8)
    (ruIds : Gvn.FunctionIds p₃)
    (ruExternal : ∀ n a pc, ext₃ ruIn.mod_atom.val n a = .function pc → False)
    (ruMakeFuns : ∀ graph, BeamcCore.Opt.opt.cfg.all_succs ruIn = ok graph →
      ∀ idx n, (idx, n) ∈ ruIn.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns →
        (∃ b blk, ruIn.blocks.val[b]? = some blk ∧ Opt.Extracted.Reaches graph b ∧
          ∃ m, (idx, m) ∈ Opt.Extracted.TcoConcrete.blockMakeFuns blk) ∨
        ∃ (j : Nat) (g : BeamcCore.Opt.ssa.SsaFunction), j ≠ ruIdx.val ∧ p₃.functions.val[j]? = some g ∧
          ∃ m, (idx, m) ∈ g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns)
    (mbRun : BeamcCore.Opt.opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (mbOriginal : p₄.functions.val[mbIdx.val]? = some mbIn)
    (mbReplace : p₅ = { p₄ with functions := p₄.functions.set mbIdx mbOut })
    (lower₅ : Opt.Extracted.CoreToFullSsa.program p₅ ext₃ = some target)
    (mbEntries : Gvn.ReferenceExternalEntries p₄ ext₃)
    (mbVerified : BeamcCore.Opt.ssa.verify.verify_code mbIn = ok 0#u8)
    (mbFits : Gvn.instructionCount mbIn.blocks.val < 2 ^ 32)
    (mbEdgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments mbIn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (mbExportArity : ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink p₄).exportId m n a = some id →
      id.val = mbIdx.val → ∀ g, p₄.functions.val[mbIdx.val]? = some g → a = g.param_types.val.length)
    (mbExternal : ∀ n a pc, ext₃ mbIn.mod_atom.val n a = .function pc → False) :
    ProductionPipeline contract source target := by
  let stage₁ : ProductionOptStage contract source mid₁ :=
    .ofEscapeApply contract escapeRun lower₀ lower₁
  let stage₂ : ProductionOptStage contract mid₁ mid₂ := by
    rw [← hSroaP, ← hSroaQ]
    exact .ofSroaClosed sroaRun sroaProg (hSroaQ.symm ▸ lower₂)
      (hSroaP.symm ▸ hSroaQ.symm ▸ .ofCorePrograms lower₁ lower₂ sroaAtoms sroaSigs sroaExports)
      sroaLinks
  let stage₃ : ProductionOptStage contract mid₂ mid₃ := by
    rw [← hSinkBefore, ← hSinkAfter]
    exact .ofSinkClosed sinkRun sinkProg (hSinkAfter.symm ▸ lower₃)
      (hSinkBefore.symm ▸ hSinkAfter.symm ▸ .ofCorePrograms lower₂ lower₃ sinkAtoms sinkSigs sinkExports)
      sinkLinks
  let stage₄ : ProductionOptStage contract mid₃ mid₄ :=
    .ofRemoveUnreachableVerified ruRun ruOriginal ruReplace lower₃ lower₄ ruVerified ruIds
      ruExternal ruMakeFuns
  have mbIds : Gvn.FunctionIds p₄ := remove_unreachable_ids ruRun ruOriginal ruReplace ruIds
  have mbExported : Gvn.ExportArity p₄ mid₄ mbIn :=
    Gvn.export_arity_of_table lower₄ mbIds mbOriginal mbVerified mbExportArity mbExternal
  let stage₅ : ProductionOptStage contract mid₄ target :=
    .ofMergeBlocksVerified mbRun mbOriginal mbReplace lower₄ lower₅ mbEntries mbVerified mbFits mbEdgesFit
      mbIds mbExported
  exact .cons stage₁ (.cons stage₂ (.cons stage₃ (.cons stage₄ (.cons stage₅ (.nil target)))))

/-- End-to-end 5-stage composition theorem combining every family of closed
extracted stages — projection-invariant (`ofEscapeApply`), `ForwardRewrite`-based
(`ofSroaClosed`), multi-sweep `Sink` (`ofSinkClosed`), the zero-callback verified
`remove_unreachable` stage (`ofRemoveUnreachableVerified`), and the verified
`merge_blocks` stage (`ofMergeBlocksVerified`), which needs only that the
export rows naming the merged function carry its arity and that the external
resolver places no function in its module —
directly into `beam_bytes_after_production_pipeline_to_native` for x86-64 /
AArch64 native ISA finite/infinite trace refinement and soft-realtime preemption
bounds. -/
theorem beam_bytes_after_full_family_extracted_pipeline_to_native
    {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ p₄ p₅ : BeamcCore.Opt.ssa.SsaProgram}
    {fx sroaFx sroaUpdated : BeamcCore.Opt.opt.facts.Facts}
    {hints : Slice BeamcCore.Opt.witness.EscapeWitness}
    {claims : Slice BeamcCore.Opt.witness.NoEscapeParam}
    {stats : BeamcCore.Opt.opt.escape.EscapeStats}
    {plans : Slice BeamcCore.Opt.witness.SroaReturnPlan}
    {visited marked : BeamcCore.Opt.opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {sroaCount : U32}
    (sroaProg : BeamcCore.Opt.ssa.SsaProgram → FullSsa.Program)
    {sinkIn sinkOut ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction}
    {sinkMoves mbCount : U32}
    (sinkProg : BeamcCore.Opt.ssa.SsaFunction → FullSsa.Program)
    {ext₀ ext₂ ext₃ : Exports} {ruIdx mbIdx : Usize}
    {source mid₁ mid₂ mid₃ mid₄ target : FullSsa.Program}
    (escapeRun : BeamcCore.Opt.opt.escape.apply p₀ fx hints claims = ok (stats, p₁))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program p₀ ext₀ = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program p₁ ext₀ = some mid₁)
    (hSroaP : sroaProg p₁ = mid₁) (hSroaQ : sroaProg p₂ = mid₂)
    (sroaRun : BeamcCore.Opt.opt.sroa.sroa p₁ sroaFx plans visited wrappers =
      ok (sroaCount, p₂, sroaUpdated, marked, more))
    (lower₂ : Opt.Extracted.CoreToFullSsa.program p₂ ext₂ = some mid₂)
    (sroaAtoms : p₂.atom_table = p₁.atom_table)
    (sroaSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₁).funs)
    (sroaExports : ∀ call : ExportedCall, (call.entry mid₂).isSome = (call.entry mid₁).isSome)
    (sroaLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (sroaProg p₁).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (sroaProg p₁) →
        call.entry (sroaProg p₂) = some t → call.entry (sroaProg p₁) = some s →
        ∃ (initial : BeamcCore.Opt.ssa.SsaProgram → State World)
          (related : State World → State World → Prop) (rank : State World → State World → Nat),
          initial p₁ = State.initial s process call.args ∧
          initial p₂ = State.initial t process call.args ∧
          (∀ {before after fi arity} (out : Opt.Extracted.Sroa.AppliedOne before after fi arity),
            Nonempty (Opt.Extracted.Sroa.ApplicationLink runtime (sroaProg before) (sroaProg after)
              (initial before) (initial after) out)) ∧
          related (State.initial s process call.args) (State.initial t process call.args) ∧
          PairedStepProgress runtime (sroaProg p₁) (sroaProg p₂) related rank
            (State.initial s process call.args) (State.initial t process call.args))
    (hSinkBefore : sinkProg sinkIn = mid₂) (hSinkAfter : sinkProg sinkOut = mid₃)
    (sinkRun : BeamcCore.Opt.opt.sink.sink_boxes sinkIn = ok (sinkMoves, sinkOut))
    (lower₃ : Opt.Extracted.CoreToFullSsa.program p₃ ext₃ = some mid₃)
    (sinkAtoms : p₃.atom_table = p₂.atom_table)
    (sinkSigs : funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₃).funs =
      funSignatures (Opt.Extracted.CoreToFullSsa.programLink p₂).funs)
    (sinkExports : ∀ call : ExportedCall, (call.entry mid₃).isSome = (call.entry mid₂).isSome)
    (sinkLinks : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → (sinkProg sinkIn).RuntimeLinked runtime →
      ∀ (call : ExportedCall) (process : Process World) {t s : Point},
        call.ValidFor (sinkProg sinkIn) →
        call.entry (sinkProg sinkOut) = some t → call.entry (sinkProg sinkIn) = some s →
        ∃ root : BeamcCore.Opt.ssa.SsaFunction → State World,
          root sinkIn = State.initial s process call.args ∧
          root sinkOut = State.initial t process call.args ∧
          ∀ {input output : BeamcCore.Opt.ssa.SsaFunction} {count : U32}
            (sweep : Opt.Extracted.SinkLayout.Sweep input output count),
            ∃ (layout : Opt.Extracted.ProgramSimulation.Relocation)
              (rank : State World → State World → Nat),
              Opt.Extracted.ProgramSimulation.StateAgreement layout (root input) (root output) ∧
              (∀ u v, Opt.Extracted.ProgramSimulation.PairedReachable
                  (FullSsa.step runtime (sinkProg input)) (FullSsa.step runtime (sinkProg output))
                  (root input) (root output) u v →
                Opt.Extracted.ProgramSimulation.StateAgreement layout u v →
                Opt.Extracted.SinkSimulation.Site runtime (sinkProg input) (sinkProg output)
                  layout sweep u v) ∧
              (∀ {sCur tCur : State World}
                  (atDest : Opt.Extracted.SinkSimulation.ProjectedSite sweep output (sinkProg output) tCur)
                  (value : FullVal),
                rank (atDest.advance value) sCur < rank tCur sCur))
    (ruRun : BeamcCore.Opt.opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (ruOriginal : p₃.functions.val[ruIdx.val]? = some ruIn)
    (ruReplace : p₄ = { p₃ with functions := p₃.functions.set ruIdx ruOut })
    (lower₄ : Opt.Extracted.CoreToFullSsa.program p₄ ext₃ = some mid₄)
    (ruVerified : BeamcCore.Opt.ssa.verify.verify_code ruIn = ok 0#u8)
    (ruIds : Gvn.FunctionIds p₃)
    (ruExternal : ∀ n a pc, ext₃ ruIn.mod_atom.val n a = .function pc → False)
    (ruMakeFuns : ∀ graph, BeamcCore.Opt.opt.cfg.all_succs ruIn = ok graph →
      ∀ idx n, (idx, n) ∈ ruIn.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns →
        (∃ b blk, ruIn.blocks.val[b]? = some blk ∧ Opt.Extracted.Reaches graph b ∧
          ∃ m, (idx, m) ∈ Opt.Extracted.TcoConcrete.blockMakeFuns blk) ∨
        ∃ (j : Nat) (g : BeamcCore.Opt.ssa.SsaFunction), j ≠ ruIdx.val ∧ p₃.functions.val[j]? = some g ∧
          ∃ m, (idx, m) ∈ g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns)
    (mbRun : BeamcCore.Opt.opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (mbOriginal : p₄.functions.val[mbIdx.val]? = some mbIn)
    (mbReplace : p₅ = { p₄ with functions := p₄.functions.set mbIdx mbOut })
    (lower₅ : Opt.Extracted.CoreToFullSsa.program p₅ ext₃ = some target)
    (mbEntries : Gvn.ReferenceExternalEntries p₄ ext₃)
    (mbVerified : BeamcCore.Opt.ssa.verify.verify_code mbIn = ok 0#u8)
    (mbFits : Gvn.instructionCount mbIn.blocks.val < 2 ^ 32)
    (mbEdgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments mbIn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (mbExportArity : ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink p₄).exportId m n a = some id →
      id.val = mbIdx.val → ∀ g, p₄.functions.val[mbIdx.val]? = some g → a = g.param_types.val.length)
    (mbExternal : ∀ n a pc, ext₃ mbIn.mod_atom.val n a = .function pc → False)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes target) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes target).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes target))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes target) = some targetEntry)
    {native} (initial : selected.represents (State.initial targetEntry process call.args) native) :
    ∃ original sourceEntry, Sim.BeamToSsa.ByteProgram link bytes original ∧
      call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces link bytes runtime (State.initial sourceEntry process call.args)) ∧
      (∀ (nativeStates : Nat → EventState isa.St World) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite link bytes runtime (State.initial sourceEntry process call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes target)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
        Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  exact beam_bytes_after_production_pipeline_to_native
    (full_family_extracted_pipeline sroaProg sinkProg escapeRun lower₀ lower₁ hSroaP hSroaQ sroaRun
      lower₂ sroaAtoms sroaSigs sroaExports sroaLinks hSinkBefore hSinkAfter sinkRun lower₃
      sinkAtoms sinkSigs sinkExports sinkLinks ruRun ruOriginal ruReplace lower₄ ruVerified
      ruIds ruExternal ruMakeFuns mbRun mbOriginal mbReplace lower₅ mbEntries mbVerified mbFits
      mbEdgesFit mbExportArity mbExternal)
    passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource selected call process linked valid entry initial

end BeamcProofs.Opt.FullPassSound
