import BeamcProofs.Opt.FullPassSound.All12.NativeExtractedPipelines
import BeamcProofs.Opt.Extracted.TcoDriver
import BeamcProofs.Opt.Extracted.BsmVerifiedStatic
/-
  The extracted native family with `opt.tco.tco` and `opt.bsm.hoist_starts`
  as the sixth and seventh zero-callback stages.

  The verified TCO stage takes its entry-parameter distinctness from the SSA
  verifier. Its input keeps the headers of the program before
  `remove_unreachable` (`family_headers`), so the id, export and external
  tables stated once there also hold for it.
-/

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState RedsBackend redsNat)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace selected_backend_trace)

/-- `ofNativeTcoVerified` with the distinct entry parameters taken from the
SSA verifier. -/
theorem ProductionOptStage.ofNativeTcoVerifiedEntry {contract : ProgramPassContract}
    {p q : BeamcCore.Opt.ssa.SsaProgram} {fi : Usize} {before after : BeamcCore.Opt.opt.facts.Facts}
    {count : U32} {external : Exports} {source target : FullSsa.Program}
    (run : BeamcCore.Opt.opt.tco.tco p fi before = ok (count, q, after))
    (sourceLink : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : Opt.Extracted.CoreToFullSsa.program (funIndex := none) q external = some target)
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (idMatchesIndex : Gvn.FunctionIds p)
    (exportArityFi : ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max)
    (convBoxed : ∀ f, p.functions.val[fi.val]? = some f → f.conv = .Boxed) :
    ProductionOptStage contract source target :=
  .ofNativeTcoVerified run sourceLink targetLink hverify hinstrSumBound idMatchesIndex exportArityFi
    externalNoMod valTypesBound
    (fun f _ found entry => Gvn.verified_entry_nodup (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify (hverify f found)) (hinstrSumBound f found)
      (by rw [List.head?_eq_getElem?]; exact entry))
    convBoxed

/-- TCO preserves the function and export headers used by the family. -/
private theorem tco_headers {p q : ssa.SsaProgram} {fi : Usize} {facts next : opt.facts.Facts}
    {count : U32} (run : opt.tco.tco p fi facts = ok (count, q, next))
    (verified : ∀ f, p.functions.val[fi.val]? = some f → ssa.verify.verify_code f = ok 0#u8)
    (fits : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max) :
    SameHeaders p q := by
  have blocks : ∀ (f : ssa.SsaFunction), p.functions.val[fi.val]? = some f → f.blocks.val.length ≤ U32.max := by
    intro f selected
    have bound := BeamcProofs.Ssa.verify_code_blocks_bound (verified f selected)
    scalar_tac
  rcases Opt.Extracted.TcoConcrete.tco_concrete_output blocks fits run with ⟨_, rfl, _⟩ | ⟨⟨edit⟩⟩
  · exact ⟨rfl, fun _ g row => ⟨g, row, rfl, rfl, rfl⟩⟩
  · rw [edit.qEq]
    exact .of_set edit.sourceFn edit.metaId edit.metaMod edit.metaParamTypes

/-- The six extracted production stages, with the function and export
headers preserved through TCO for a subsequent pass. -/
theorem full_six_family_extracted_pipeline
    {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ p₄ p₅ p₆ : BeamcCore.Opt.ssa.SsaProgram}
    {fx sroaFx sroaUpdated : BeamcCore.Opt.opt.facts.Facts}
    {hints : Slice BeamcCore.Opt.witness.EscapeWitness}
    {claims : Slice BeamcCore.Opt.witness.NoEscapeParam}
    {stats : BeamcCore.Opt.opt.escape.EscapeStats}
    {plans : Slice BeamcCore.Opt.witness.SroaReturnPlan}
    {visited marked : BeamcCore.Opt.opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {sroaCount : U32}
    {sinkIn sinkOut ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction}
    {sinkMoves mbCount : U32}
    {ext : Exports} {sinkIdx ruIdx mbIdx : Usize}
    {source mid₁ mid₂ mid₃ mid₄ target final : FullSsa.Program}
    (escapeRun : BeamcCore.Opt.opt.escape.apply p₀ fx hints claims = ok (stats, p₁))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₀ ext = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₁ ext = some mid₁)
    (sroaRun : BeamcCore.Opt.opt.sroa.sroa p₁ sroaFx plans visited wrappers =
      ok (sroaCount, p₂, sroaUpdated, marked, more))
    (sroaReady : Opt.Extracted.Sroa.PlanReady (Opt.Extracted.Sroa.PlanTargets plans) ext p₁)
    (sroaIds : Gvn.FunctionIds p₁) (sroaVerified : Opt.Extracted.Sroa.AllVerified p₁)
    (sroaRoom : ∀ {callers : Opt.Extracted.Sroa.Callers} {j : Usize} {t : BeamcCore.Opt.ssa.SsaProgram},
      Opt.Extracted.Sroa.PlanSequence plans callers p₁ j t →
      Opt.Extracted.Sroa.Room t.functions ∧ t.functions.val.length < 2 ^ 32)
    (lower₂ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₂ ext = some mid₂)
    (sinkRun : BeamcCore.Opt.opt.sink.sink_boxes sinkIn = ok (sinkMoves, sinkOut))
    (sinkOriginal : p₂.functions.val[sinkIdx.val]? = some sinkIn)
    (sinkReplace : p₃ = { p₂ with functions := p₂.functions.set sinkIdx sinkOut })
    (lower₃ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₃ ext = some mid₃)
    (sinkVerified : BeamcCore.Opt.ssa.verify.verify_code sinkIn = ok 0#u8)
    (sinkFits : Gvn.instructionCount sinkIn.blocks.val < 2 ^ 32)
    (sinkEdgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments sinkIn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (sinkReadable : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      Opt.Extracted.SinkLayout.BoxReadable runtime mid₂ sinkIn (Opt.Extracted.SinkLayout.historyBase sinkOriginal)
        (Opt.Extracted.SinkLayout.entryParams sinkIn) (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p₂))
    (ruRun : BeamcCore.Opt.opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (ruOriginal : p₃.functions.val[ruIdx.val]? = some ruIn)
    (ruReplace : p₄ = { p₃ with functions := p₃.functions.set ruIdx ruOut })
    (lower₄ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₄ ext = some mid₄)
    (ruVerified : BeamcCore.Opt.ssa.verify.verify_code ruIn = ok 0#u8)
    (ruIds : Gvn.FunctionIds p₃) (tables : ExportRowsArity p₃) (none_ : Opt.Extracted.Sroa.NoFunctionEntries ext)
    (ruMakeFuns : ∀ graph, BeamcCore.Opt.opt.cfg.all_succs ruIn = ok graph →
      ∀ idx n, (idx, n) ∈ ruIn.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns →
        (∃ b blk, ruIn.blocks.val[b]? = some blk ∧ Opt.Extracted.Reaches graph b ∧
          ∃ m, (idx, m) ∈ Opt.Extracted.TcoConcrete.blockMakeFuns blk) ∨
        ∃ (j : Nat) (g : BeamcCore.Opt.ssa.SsaFunction), j ≠ ruIdx.val ∧ p₃.functions.val[j]? = some g ∧
          ∃ m, (idx, m) ∈ g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns)
    (mbRun : BeamcCore.Opt.opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (mbOriginal : p₄.functions.val[mbIdx.val]? = some mbIn)
    (mbReplace : p₅ = { p₄ with functions := p₄.functions.set mbIdx mbOut })
    (lower₅ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₅ ext = some target)
    (mbVerified : BeamcCore.Opt.ssa.verify.verify_code mbIn = ok 0#u8)
    (mbFits : Gvn.instructionCount mbIn.blocks.val < 2 ^ 32)
    (mbEdgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments mbIn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    {tcoIdx : Usize} {tcoBefore tcoAfter : BeamcCore.Opt.opt.facts.Facts} {tcoCount : U32}
    (tcoRun : BeamcCore.Opt.opt.tco.tco p₅ tcoIdx tcoBefore = ok (tcoCount, p₆, tcoAfter))
    (lower₆ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₆ ext = some final)
    (tcoVerified : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (tcoFits : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (tcoValTypes : ∀ f eb, p₅.functions.val[tcoIdx.val]? = some f →
      f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max)
    (tcoBoxed : ∀ f, p₅.functions.val[tcoIdx.val]? = some f → f.conv = .Boxed)
    : ProductionPipeline contract source final ∧ SameHeaders p₃ p₆ := by
  have headers := (family_headers ruRun ruOriginal ruReplace mbRun mbOriginal mbReplace mbVerified mbFits).2
  have outside : ExternalOutside p₃ ext := .of_no_function_entries none_
  let tco : ProductionOptStage contract target final :=
    .ofNativeTcoVerifiedEntry tcoRun lower₅ lower₆ tcoVerified tcoFits (headers.ids ruIds)
      ((headers.exportRows tables).at tcoIdx) (fun _ row => (headers.external outside).at row)
      tcoValTypes tcoBoxed
  have family := full_family_extracted_pipeline (contract := contract) escapeRun
      lower₀ lower₁ sroaRun sroaReady sroaIds sroaVerified sroaRoom
      lower₂ sinkRun sinkOriginal sinkReplace lower₃
      sinkVerified sinkFits sinkEdgesFit sinkReadable ruRun ruOriginal ruReplace lower₄ ruVerified
      ruIds tables none_ ruMakeFuns mbRun mbOriginal mbReplace lower₅ mbVerified mbFits
      mbEdgesFit
  exact ⟨family.append (.cons tco (.nil final)), headers.trans (tco_headers tcoRun tcoVerified tcoValTypes)⟩

/-- End-to-end composition of the six zero-callback extracted
stages: the full family (`full_family_extracted_pipeline`) followed by the
verified `opt.tco.tco` stage (`ofNativeTcoVerifiedEntry`), into
`beam_bytes_after_production_pipeline_to_native`. -/
theorem beam_bytes_after_six_family_extracted_pipeline_to_native
    {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ p₄ p₅ p₆ : BeamcCore.Opt.ssa.SsaProgram}
    {fx sroaFx sroaUpdated : BeamcCore.Opt.opt.facts.Facts}
    {hints : Slice BeamcCore.Opt.witness.EscapeWitness}
    {claims : Slice BeamcCore.Opt.witness.NoEscapeParam}
    {stats : BeamcCore.Opt.opt.escape.EscapeStats}
    {plans : Slice BeamcCore.Opt.witness.SroaReturnPlan}
    {visited marked : BeamcCore.Opt.opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {sroaCount : U32}
    {sinkIn sinkOut ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction}
    {sinkMoves mbCount : U32}
    {ext : Exports} {sinkIdx ruIdx mbIdx : Usize}
    {source mid₁ mid₂ mid₃ mid₄ target final : FullSsa.Program}
    (escapeRun : BeamcCore.Opt.opt.escape.apply p₀ fx hints claims = ok (stats, p₁))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₀ ext = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₁ ext = some mid₁)
    (sroaRun : BeamcCore.Opt.opt.sroa.sroa p₁ sroaFx plans visited wrappers =
      ok (sroaCount, p₂, sroaUpdated, marked, more))
    (sroaReady : Opt.Extracted.Sroa.PlanReady (Opt.Extracted.Sroa.PlanTargets plans) ext p₁)
    (sroaIds : Gvn.FunctionIds p₁) (sroaVerified : Opt.Extracted.Sroa.AllVerified p₁)
    (sroaRoom : ∀ {callers : Opt.Extracted.Sroa.Callers} {j : Usize} {t : BeamcCore.Opt.ssa.SsaProgram},
      Opt.Extracted.Sroa.PlanSequence plans callers p₁ j t →
      Opt.Extracted.Sroa.Room t.functions ∧ t.functions.val.length < 2 ^ 32)
    (lower₂ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₂ ext = some mid₂)
    (sinkRun : BeamcCore.Opt.opt.sink.sink_boxes sinkIn = ok (sinkMoves, sinkOut))
    (sinkOriginal : p₂.functions.val[sinkIdx.val]? = some sinkIn)
    (sinkReplace : p₃ = { p₂ with functions := p₂.functions.set sinkIdx sinkOut })
    (lower₃ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₃ ext = some mid₃)
    (sinkVerified : BeamcCore.Opt.ssa.verify.verify_code sinkIn = ok 0#u8)
    (sinkFits : Gvn.instructionCount sinkIn.blocks.val < 2 ^ 32)
    (sinkEdgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments sinkIn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (sinkReadable : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      Opt.Extracted.SinkLayout.BoxReadable runtime mid₂ sinkIn (Opt.Extracted.SinkLayout.historyBase sinkOriginal)
        (Opt.Extracted.SinkLayout.entryParams sinkIn) (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p₂))
    (ruRun : BeamcCore.Opt.opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (ruOriginal : p₃.functions.val[ruIdx.val]? = some ruIn)
    (ruReplace : p₄ = { p₃ with functions := p₃.functions.set ruIdx ruOut })
    (lower₄ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₄ ext = some mid₄)
    (ruVerified : BeamcCore.Opt.ssa.verify.verify_code ruIn = ok 0#u8)
    (ruIds : Gvn.FunctionIds p₃) (tables : ExportRowsArity p₃) (none_ : Opt.Extracted.Sroa.NoFunctionEntries ext)
    (ruMakeFuns : ∀ graph, BeamcCore.Opt.opt.cfg.all_succs ruIn = ok graph →
      ∀ idx n, (idx, n) ∈ ruIn.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns →
        (∃ b blk, ruIn.blocks.val[b]? = some blk ∧ Opt.Extracted.Reaches graph b ∧
          ∃ m, (idx, m) ∈ Opt.Extracted.TcoConcrete.blockMakeFuns blk) ∨
        ∃ (j : Nat) (g : BeamcCore.Opt.ssa.SsaFunction), j ≠ ruIdx.val ∧ p₃.functions.val[j]? = some g ∧
          ∃ m, (idx, m) ∈ g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns)
    (mbRun : BeamcCore.Opt.opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (mbOriginal : p₄.functions.val[mbIdx.val]? = some mbIn)
    (mbReplace : p₅ = { p₄ with functions := p₄.functions.set mbIdx mbOut })
    (lower₅ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₅ ext = some target)
    (mbVerified : BeamcCore.Opt.ssa.verify.verify_code mbIn = ok 0#u8)
    (mbFits : Gvn.instructionCount mbIn.blocks.val < 2 ^ 32)
    (mbEdgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments mbIn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    {tcoIdx : Usize} {tcoBefore tcoAfter : BeamcCore.Opt.opt.facts.Facts} {tcoCount : U32}
    (tcoRun : BeamcCore.Opt.opt.tco.tco p₅ tcoIdx tcoBefore = ok (tcoCount, p₆, tcoAfter))
    (lower₆ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₆ ext = some final)
    (tcoVerified : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (tcoFits : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (tcoValTypes : ∀ f eb, p₅.functions.val[tcoIdx.val]? = some f →
      f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max)
    (tcoBoxed : ∀ f, p₅.functions.val[tcoIdx.val]? = some f → f.conv = .Boxed)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes final) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes final).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes final))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes final) = some targetEntry)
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
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes final)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
        Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  have ⟨family, _⟩ := full_six_family_extracted_pipeline (contract := contract)
      escapeRun lower₀ lower₁ sroaRun sroaReady sroaIds sroaVerified sroaRoom
      lower₂ sinkRun sinkOriginal sinkReplace lower₃ sinkVerified sinkFits sinkEdgesFit sinkReadable
      ruRun ruOriginal ruReplace lower₄ ruVerified ruIds tables none_ ruMakeFuns mbRun mbOriginal mbReplace
      lower₅ mbVerified mbFits mbEdgesFit tcoRun lower₆ tcoVerified tcoFits tcoValTypes tcoBoxed
  exact beam_bytes_after_production_pipeline_to_native family passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource selected call process linked valid entry initial

/-- The extracted seven-pass family refines BEAM byte traces to native ISA
traces. The BSM slot uses TCO's output facts and function index, in the order
used by production step six. -/
theorem beam_bytes_after_seven_family_extracted_pipeline_to_native
    {contract : ProgramPassContract}
    {p₀ p₁ p₂ p₃ p₄ p₅ p₆ : BeamcCore.Opt.ssa.SsaProgram}
    {fx sroaFx sroaUpdated : BeamcCore.Opt.opt.facts.Facts}
    {hints : Slice BeamcCore.Opt.witness.EscapeWitness}
    {claims : Slice BeamcCore.Opt.witness.NoEscapeParam}
    {stats : BeamcCore.Opt.opt.escape.EscapeStats}
    {plans : Slice BeamcCore.Opt.witness.SroaReturnPlan}
    {visited marked : BeamcCore.Opt.opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {sroaCount : U32}
    {sinkIn sinkOut ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction}
    {sinkMoves mbCount : U32}
    {ext : Exports} {sinkIdx ruIdx mbIdx : Usize}
    {source mid₁ mid₂ mid₃ mid₄ target afterTco final : FullSsa.Program}
    (escapeRun : BeamcCore.Opt.opt.escape.apply p₀ fx hints claims = ok (stats, p₁))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₀ ext = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₁ ext = some mid₁)
    (sroaRun : BeamcCore.Opt.opt.sroa.sroa p₁ sroaFx plans visited wrappers =
      ok (sroaCount, p₂, sroaUpdated, marked, more))
    (sroaReady : Opt.Extracted.Sroa.PlanReady (Opt.Extracted.Sroa.PlanTargets plans) ext p₁)
    (sroaIds : Gvn.FunctionIds p₁) (sroaVerified : Opt.Extracted.Sroa.AllVerified p₁)
    (sroaRoom : ∀ {callers : Opt.Extracted.Sroa.Callers} {j : Usize} {t : BeamcCore.Opt.ssa.SsaProgram},
      Opt.Extracted.Sroa.PlanSequence plans callers p₁ j t →
      Opt.Extracted.Sroa.Room t.functions ∧ t.functions.val.length < 2 ^ 32)
    (lower₂ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₂ ext = some mid₂)
    (sinkRun : BeamcCore.Opt.opt.sink.sink_boxes sinkIn = ok (sinkMoves, sinkOut))
    (sinkOriginal : p₂.functions.val[sinkIdx.val]? = some sinkIn)
    (sinkReplace : p₃ = { p₂ with functions := p₂.functions.set sinkIdx sinkOut })
    (lower₃ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₃ ext = some mid₃)
    (sinkVerified : BeamcCore.Opt.ssa.verify.verify_code sinkIn = ok 0#u8)
    (sinkFits : Gvn.instructionCount sinkIn.blocks.val < 2 ^ 32)
    (sinkEdgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments sinkIn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    (sinkReadable : ∀ {World : Type} (runtime : Runtime World), contract runtime →
      Opt.Extracted.SinkLayout.BoxReadable runtime mid₂ sinkIn (Opt.Extracted.SinkLayout.historyBase sinkOriginal)
        (Opt.Extracted.SinkLayout.entryParams sinkIn) (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p₂))
    (ruRun : BeamcCore.Opt.opt.rewrite.remove_unreachable ruIn = ok ruOut)
    (ruOriginal : p₃.functions.val[ruIdx.val]? = some ruIn)
    (ruReplace : p₄ = { p₃ with functions := p₃.functions.set ruIdx ruOut })
    (lower₄ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₄ ext = some mid₄)
    (ruVerified : BeamcCore.Opt.ssa.verify.verify_code ruIn = ok 0#u8)
    (ruIds : Gvn.FunctionIds p₃) (tables : ExportRowsArity p₃) (none_ : Opt.Extracted.Sroa.NoFunctionEntries ext)
    (ruMakeFuns : ∀ graph, BeamcCore.Opt.opt.cfg.all_succs ruIn = ok graph →
      ∀ idx n, (idx, n) ∈ ruIn.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns →
        (∃ b blk, ruIn.blocks.val[b]? = some blk ∧ Opt.Extracted.Reaches graph b ∧
          ∃ m, (idx, m) ∈ Opt.Extracted.TcoConcrete.blockMakeFuns blk) ∨
        ∃ (j : Nat) (g : BeamcCore.Opt.ssa.SsaFunction), j ≠ ruIdx.val ∧ p₃.functions.val[j]? = some g ∧
          ∃ m, (idx, m) ∈ g.blocks.val.flatMap Opt.Extracted.TcoConcrete.blockMakeFuns)
    (mbRun : BeamcCore.Opt.opt.rewrite.merge_blocks mbIn = ok (mbCount, mbOut))
    (mbOriginal : p₄.functions.val[mbIdx.val]? = some mbIn)
    (mbReplace : p₅ = { p₄ with functions := p₄.functions.set mbIdx mbOut })
    (lower₅ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₅ ext = some target)
    (mbVerified : BeamcCore.Opt.ssa.verify.verify_code mbIn = ok 0#u8)
    (mbFits : Gvn.instructionCount mbIn.blocks.val < 2 ^ 32)
    (mbEdgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments mbIn = ok graph →
      graph.slist.val.length < 2 ^ 32)
    {tcoIdx : Usize} {tcoBefore tcoAfter : BeamcCore.Opt.opt.facts.Facts} {tcoCount : U32}
    (tcoRun : BeamcCore.Opt.opt.tco.tco p₅ tcoIdx tcoBefore = ok (tcoCount, p₆, tcoAfter))
    (lower₆ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₆ ext = some afterTco)
    (tcoVerified : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (tcoFits : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (tcoValTypes : ∀ f eb, p₅.functions.val[tcoIdx.val]? = some f →
      f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max)
    (tcoBoxed : ∀ f, p₅.functions.val[tcoIdx.val]? = some f → f.conv = .Boxed)
    {bsmIn bsmOut : ssa.SsaFunction} {bsmCount : U32} {bsmAfter : opt.facts.Facts}
    (bsmSelected : p₆.functions.val[tcoIdx.val]? = some bsmIn)
    (bsmRun : BeamcCore.Opt.BsmExt.opt.bsm.hoist_starts bsmIn tcoAfter tcoIdx =
      ok (bsmCount, bsmOut, bsmAfter))
    (lower₇ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) (Opt.Extracted.Pipeline.replaceFunction p₆ tcoIdx bsmOut) ext =
      some final)
    (bsmVerified : ssa.verify.verify_code bsmIn = ok 0#u8)
    (bsmInstrsFit : (bsmIn.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (bsmUnique : Opt.Extracted.Bsm.SsaUniqueDef bsmIn)
    (bsmStartTypes : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
      (dsts args : alloc.vec.Vec ssa.ValId) (fail : ssa.BlockId) (res param : ssa.ValId),
      bsmIn.blocks.val[b]? = some blk →
      blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
      dsts.val[0]? = some res → args.val[0]? = some param →
      bsmIn.val_types.val[res.val]? = some .Term ∧ bsmIn.val_types.val[param.val]? = some .Term)
    (bsmNonDefsFit : ∀ (b : Nat) (blk : ssa.SsaBlock), bsmIn.blocks.val[b]? = some blk →
      (blk.instrs.val.filter (fun ins => (Opt.Extracted.Bsm.allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31)
    (bsmRoom : Opt.Extracted.Bsm.HoistRoom bsmOut)
    (passes : List ProgramPass) (link : Linkage) (bytes : Slice U8) (runtime : Runtime World)
    (validRuntime : contract runtime)
    (beamModule : beam.BeamModule) (decoded : beam.decode_module bytes = ok (.Ok beamModule))
    (supported : Representable link beamModule)
    (decodedSource : decodeToFullSsa link bytes = ok (.Ok (some source)))
    {isa : Mach.LTS} {abi : EventABI isa.St World} {reds : RedsBackend isa.St} {costs layout}
    (selected : TraceSelection isa abi runtime reds costs
      (Sim.SsaToMach.FullTrace.step runtime (optimizePrograms passes final) layout))
    (call : ExportedCall) (process : Process World)
    (linked : (optimizePrograms passes final).RuntimeLinked runtime)
    (valid : call.ValidFor (optimizePrograms passes final))
    {targetEntry : Point} (entry : call.entry (optimizePrograms passes final) = some targetEntry)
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
        Nonempty (PreemptionCertificate (reachableLocalStep runtime (optimizePrograms passes final)))) ∧
      (∀ R, (∀ pc cost, costs pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate (reds.machine costs) R →
        ∀ n before trace after, EventReductionRun reds costs n before trace after →
        Event.evYield ∉ trace → n ≤ redsNat (reds.counter before) * (R + 1) + R) := by
  have ⟨family, headers⟩ := full_six_family_extracted_pipeline (contract := contract)
      escapeRun lower₀ lower₁ sroaRun sroaReady sroaIds sroaVerified sroaRoom
      lower₂ sinkRun sinkOriginal sinkReplace lower₃ sinkVerified sinkFits sinkEdgesFit sinkReadable
      ruRun ruOriginal ruReplace lower₄ ruVerified ruIds tables none_ ruMakeFuns mbRun mbOriginal mbReplace
      lower₅ mbVerified mbFits mbEdgesFit tcoRun lower₆ tcoVerified tcoFits tcoValTypes tcoBoxed
  let bsm : ProductionOptStage contract afterTco final :=
    .ofBsmVerifiedStatic bsmSelected bsmRun lower₆ lower₇ bsmVerified bsmInstrsFit bsmUnique bsmStartTypes
      bsmNonDefsFit bsmRoom (headers.ids ruIds)
      (fun m n a id exported same => (headers.exportRows tables).at tcoIdx m n a id exported same _ bsmSelected)
      ((ExternalOutside.of_no_function_entries none_).at bsmSelected)
  exact beam_bytes_after_production_pipeline_to_native (family.append (.cons bsm (.nil final)))
    passes link bytes runtime validRuntime beamModule decoded supported decodedSource selected call process
    linked valid entry initial

end BeamcProofs.Opt.FullPassSound
