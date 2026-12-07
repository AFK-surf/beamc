import BeamcProofs.Opt.FullPassSound.All12.NativeExtractedPipelines
import BeamcProofs.Opt.Extracted.TcoDriver
/-
  The full family with `opt.tco.tco` as a sixth zero-callback stage.

  The verified TCO stage takes its entry-parameter distinctness from the SSA
  verifier, and the function table of its input keeps each function at its
  own id because `remove_unreachable` and `merge_blocks` keep the headers of
  the functions they replace.
-/

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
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
    (sourceLink : Opt.Extracted.CoreToFullSsa.program p external = some source)
    (targetLink : Opt.Extracted.CoreToFullSsa.program q external = some target)
    (hverify : ∀ f, p.functions.val[fi.val]? = some f → BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (hinstrSumBound : ∀ f, p.functions.val[fi.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (idMatchesIndex : Gvn.FunctionIds p)
    (exportArityFi : ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink p).exportId m n a = some id →
      id.val = fi.val → ∀ f, p.functions.val[fi.val]? = some f → a = f.param_types.val.length)
    (externalNoMod : ∀ f, p.functions.val[fi.val]? = some f →
      ∀ n a pc, external f.mod_atom.val n a = .function pc → False)
    (valTypesBound : ∀ f eb, p.functions.val[fi.val]? = some f →
      f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max)
    (convBoxed : ∀ f, p.functions.val[fi.val]? = some f → f.conv = .Boxed) :
    ProductionOptStage contract source target :=
  .ofNativeTcoVerified run sourceLink targetLink hverify hinstrSumBound idMatchesIndex exportArityFi
    externalNoMod valTypesBound
    (fun f _ found entry => Gvn.verified_entry_nodup (hverify f found) (hinstrSumBound f found)
      (by rw [List.head?_eq_getElem?]; exact entry))
    convBoxed

/-- End-to-end composition of the six zero-callback or closed extracted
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
    (sroaProg : BeamcCore.Opt.ssa.SsaProgram → FullSsa.Program)
    {sinkIn sinkOut ruIn ruOut mbIn mbOut : BeamcCore.Opt.ssa.SsaFunction}
    {sinkMoves mbCount : U32}
    (sinkProg : BeamcCore.Opt.ssa.SsaFunction → FullSsa.Program)
    {ext₀ ext₂ ext₃ : Exports} {ruIdx mbIdx : Usize}
    {source mid₁ mid₂ mid₃ mid₄ target final : FullSsa.Program}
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
    {tcoIdx : Usize} {tcoBefore tcoAfter : BeamcCore.Opt.opt.facts.Facts} {tcoCount : U32}
    (tcoRun : BeamcCore.Opt.opt.tco.tco p₅ tcoIdx tcoBefore = ok (tcoCount, p₆, tcoAfter))
    (lower₆ : Opt.Extracted.CoreToFullSsa.program p₆ ext₃ = some final)
    (tcoVerified : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (tcoFits : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (tcoExportArity : ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink p₅).exportId m n a = some id →
      id.val = tcoIdx.val → ∀ f, p₅.functions.val[tcoIdx.val]? = some f → a = f.param_types.val.length)
    (tcoExternal : ∀ f, p₅.functions.val[tcoIdx.val]? = some f →
      ∀ n a pc, ext₃ f.mod_atom.val n a = .function pc → False)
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
  have p₄Ids := remove_unreachable_ids ruRun ruOriginal ruReplace ruIds
  have p₅Ids : Gvn.FunctionIds p₅ := by
    rw [mbReplace]
    exact Gvn.FunctionIds.set p₄Ids mbOriginal
      (Opt.Extracted.MergeBlocksEntry.merge_blocks_keeps_id mbRun mbVerified mbFits)
  let tco : ProductionOptStage contract target final :=
    .ofNativeTcoVerifiedEntry tcoRun lower₅ lower₆ tcoVerified tcoFits p₅Ids tcoExportArity tcoExternal
      tcoValTypes tcoBoxed
  have family := full_family_extracted_pipeline (contract := contract) sroaProg sinkProg escapeRun lower₀ lower₁ hSroaP hSroaQ sroaRun
      lower₂ sroaAtoms sroaSigs sroaExports sroaLinks hSinkBefore hSinkAfter sinkRun lower₃
      sinkAtoms sinkSigs sinkExports sinkLinks ruRun ruOriginal ruReplace lower₄ ruVerified
      ruIds ruExternal ruMakeFuns mbRun mbOriginal mbReplace lower₅ mbEntries mbVerified mbFits
      mbEdgesFit mbExportArity mbExternal
  exact beam_bytes_after_production_pipeline_to_native
    (family.append (.cons tco (.nil final)))
    passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource selected call process linked valid entry initial

end BeamcProofs.Opt.FullPassSound
