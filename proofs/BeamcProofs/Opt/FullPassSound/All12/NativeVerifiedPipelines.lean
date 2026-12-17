import BeamcProofs.Opt.Extracted.TcoDriver
import BeamcProofs.Opt.Extracted.BsmVerifiedBounds
import BeamcProofs.Opt.FullPassSound.All12.NativeRefinement
/-
  End-to-end composition of the verifier-entry TCO and BSM production stages.

  Both constructors take their value-id bounds from `ssa.verify.verify_code`
  (`VerifyBounds.verify_code_value_bounds` / `verify_code_use_lists`). This
  theorem chains them through `beam_bytes_after_production_pipeline_to_native`.
-/

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState RedsBackend redsNat)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace selected_backend_trace)

/-- `opt.tco.tco` followed by `opt.bsm.hoist_starts`, each built from verifier
acceptance, refine to native ISA traces with the soft-realtime bound. -/
theorem beam_bytes_after_verified_tco_bsm_pipeline_to_native
    {contract : ProgramPassContract}
    {p₀ p₁ : BeamcCore.Opt.ssa.SsaProgram} {tcoIdx bsmIdx : Usize}
    {tcoBefore tcoAfter bsmFacts bsmNext : BeamcCore.Opt.opt.facts.Facts} {tcoCount bsmCount : U32}
    {bsmIn bsmOut : BeamcCore.Opt.ssa.SsaFunction}
    {ext : Exports} {source mid target : FullSsa.Program}
    (tcoRun : BeamcCore.Opt.opt.tco.tco p₀ tcoIdx tcoBefore = ok (tcoCount, p₁, tcoAfter))
    (lower₀ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₀ ext = some source)
    (lower₁ : Opt.Extracted.CoreToFullSsa.program (funIndex := none) p₁ ext = some mid)
    (tcoVerified : ∀ f, p₀.functions.val[tcoIdx.val]? = some f →
      BeamcCore.Opt.ssa.verify.verify_code f = ok 0#u8)
    (tcoInstrs : ∀ f, p₀.functions.val[tcoIdx.val]? = some f →
      (f.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (tcoIds : ∀ (i : Nat) (f : BeamcCore.Opt.ssa.SsaFunction),
      p₀.functions.val[i]? = some f → f.id.val = i)
    (tcoArity : ∀ m n a id, (Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p₀).exportId m n a = some id →
      id.val = tcoIdx.val → ∀ f, p₀.functions.val[tcoIdx.val]? = some f → a = f.param_types.val.length)
    (tcoExternal : ∀ f, p₀.functions.val[tcoIdx.val]? = some f →
      ∀ n a pc, ext f.mod_atom.val n a = .function pc → False)
    (tcoValTypes : ∀ f eb, p₀.functions.val[tcoIdx.val]? = some f →
      f.blocks.val[0]? = some eb → f.val_types.val.length + eb.params.val.length ≤ U32.max)
    (tcoEntryParams : ∀ f eb, p₀.functions.val[tcoIdx.val]? = some f →
      f.blocks.val[0]? = some eb → eb.params.val.Nodup)
    (tcoBoxed : ∀ f, p₀.functions.val[tcoIdx.val]? = some f → f.conv = .Boxed)
    (bsmSelected : p₁.functions.val[bsmIdx.val]? = some bsmIn)
    (bsmRun : BeamcCore.Opt.BsmExt.opt.bsm.hoist_starts bsmIn bsmFacts bsmIdx = ok (bsmCount, bsmOut, bsmNext))
    (lower₂ : Opt.Extracted.CoreToFullSsa.program (funIndex := none)
      (Opt.Extracted.Pipeline.replaceFunction p₁ bsmIdx bsmOut) ext = some target)
    (bsmVerified : BeamcCore.Opt.ssa.verify.verify_code bsmIn = ok 0#u8)
    (bsmValTypes : bsmIn.val_types.val.length < 2 ^ 31)
    (bsmInstrs : (bsmIn.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (bsmUnique : ∀ v b1 p1 b2 p2, Opt.Extracted.Bsm.SsaDefSiteAt bsmIn v b1 p1 →
      Opt.Extracted.Bsm.SsaDefSiteAt bsmIn v b2 p2 → b1 = b2 ∧ p1 = p2)
    (bsmTypes : ∀ (b : Nat) (blk : BeamcCore.Opt.ssa.SsaBlock) (row : Nat)
      (dsts args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (fail : BeamcCore.Opt.ssa.BlockId)
      (res param : BeamcCore.Opt.ssa.ValId),
      bsmIn.blocks.val[b]? = some blk →
      blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
      dsts.val[0]? = some res → args.val[0]? = some param →
      bsmIn.val_types.val[res.val]? = some .Term ∧ bsmIn.val_types.val[param.val]? = some .Term)
    (bsmRows : ∀ (b : Nat) (blk : BeamcCore.Opt.ssa.SsaBlock), bsmIn.blocks.val[b]? = some blk →
      (blk.instrs.val.filter (fun ins => (Opt.Extracted.Bsm.allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31)
    (bsmInitWf : Opt.Extracted.Bsm.HoistProgramInitWf p₁ bsmIdx bsmIn ext)
    (bsmWidth : ∀ {f g fx gx h} (edit : Opt.Extracted.Bsm.Hoist f g fx gx bsmIdx h),
      Opt.Extracted.Bsm.HoistChain bsmIn bsmIdx f → 0 < h.val →
      Opt.Extracted.Bsm.SoleUseAtStart f h edit.index edit.parameter →
      Opt.Extracted.Bsm.HasContextEdge f edit.position edit.marks edit.incoming →
      f.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (bsmBoundary : StageBoundary mid target)
    (bsmProjections : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → mid.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (_ : Process World) {t s : Point},
        call.ValidFor mid → call.entry target = some t → call.entry mid = some s →
        ∀ fn, Opt.Extracted.Bsm.HoistChain bsmIn bsmIdx fn →
          ∃ code pt, Opt.Extracted.CoreToFullSsa.program (funIndex := none)
              (Opt.Extracted.Pipeline.replaceFunction p₁ bsmIdx fn) ext = some code ∧
            call.entry code = some pt)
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
  let stage₁ : ProductionOptStage contract source mid :=
    .ofNativeTcoVerified tcoRun lower₀ lower₁ tcoVerified tcoInstrs tcoIds tcoArity tcoExternal
      tcoValTypes tcoEntryParams tcoBoxed
  let stage₂ : ProductionOptStage contract mid target :=
    .ofBsmVerifiedBounds bsmSelected bsmRun lower₁ lower₂ bsmVerified bsmValTypes bsmInstrs bsmUnique
      bsmTypes bsmRows bsmInitWf bsmWidth bsmBoundary bsmProjections
  let pipeline : ProductionPipeline contract source target :=
    .cons stage₁ (.cons stage₂ (.nil target))
  exact beam_bytes_after_production_pipeline_to_native pipeline passes link bytes runtime validRuntime
    beamModule decoded supported decodedSource selected call process linked valid entry initial

end BeamcProofs.Opt.FullPassSound
