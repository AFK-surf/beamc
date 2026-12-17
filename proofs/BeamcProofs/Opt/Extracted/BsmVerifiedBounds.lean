import BeamcProofs.Opt.FullPassSound.All12.ExtractedStages
import BeamcProofs.Opt.Extracted.BsmVerifiedInput

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted

/-- **Verified-entry BSM stage with verifier-derived value bounds.** Same as
`ofBsmVerified`, with `hdefsInBounds` and `huses` discharged from
`ssa.verify.verify_code before = ok 0#u8`. -/
theorem ProductionOptStage.ofBsmVerifiedBounds {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    {external : Exports} {source target : FullSsa.Program}
    (selected : p.functions.val[fi.val]? = some before)
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target)
    (hverify : ssa.verify.verify_code before = ok 0#u8)
    (hvalTypesBound : before.val_types.val.length < 2 ^ 31)
    (hinstrBound : (before.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (huniqueDef : ∀ v b1 p1 b2 p2,
      Bsm.SsaDefSiteAt before v b1 p1 → Bsm.SsaDefSiteAt before v b2 p2 → b1 = b2 ∧ p1 = p2)
    (hbsm : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
      (dsts args : alloc.vec.Vec ssa.ValId) (fail : ssa.BlockId) (res param : ssa.ValId),
      before.blocks.val[b]? = some blk →
      blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
      dsts.val[0]? = some res → args.val[0]? = some param →
      before.val_types.val[res.val]? = some .Term ∧ before.val_types.val[param.val]? = some .Term)
    (hnonDefInstrsBound : ∀ (b : Nat) (blk : ssa.SsaBlock), before.blocks.val[b]? = some blk →
      (blk.instrs.val.filter (fun ins => (Bsm.allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31)
    (hinitWf : Bsm.HoistProgramInitWf p fi before external)
    (hvtAll : ∀ {f g fx gx h} (edit : Bsm.Hoist f g fx gx fi h),
      Bsm.HoistChain before fi f → 0 < h.val →
      Bsm.SoleUseAtStart f h edit.index edit.parameter →
      Bsm.HasContextEdge f edit.position edit.marks edit.incoming →
      f.val_types.val.length + edit.incoming.val.length < 2 ^ 31)
    (boundary : StageBoundary source target)
    (projs : ∀ {World : Type} (runtime : Runtime World),
      contract runtime → source.RuntimeLinked runtime →
      ∀ (call : ExportedCall) (_ : Process World) {t s : Point},
        call.ValidFor source →
        call.entry target = some t → call.entry source = some s →
        ∀ fn, Bsm.HoistChain before fi fn →
          ∃ code pt, CoreToFullSsa.program (funIndex := none) (Pipeline.replaceFunction p fi fn) external = some code ∧
            call.entry code = some pt) :
    ProductionOptStage contract source target :=
  ProductionOptStage.ofBsmConcrete selected run sourceLink targetLink hinitWf
    (Bsm.verified_core_wf selected sourceLink hverify hvalTypesBound huniqueDef hbsm hnonDefInstrsBound)
    hvtAll (Bsm.HoistSsaAvailability.ofVerifyCode' hverify hinstrBound) boundary projs

end BeamcProofs.Opt.FullPassSound
