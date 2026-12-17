import BeamcProofs.Opt.Extracted.BsmHoistStage
import BeamcProofs.Opt.Extracted.BsmVerifiedInput

namespace BeamcProofs.Opt.FullPassSound

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted

/-- A production BSM hoist run is a stage under static verifier, table and
width premises. Intermediate lowerings, exported entries, trace refinement
and preemption are derived from the run. -/
theorem ProductionOptStage.ofBsmVerifiedStatic {contract : ProgramPassContract}
    {p : ssa.SsaProgram} {before after : ssa.SsaFunction}
    {facts next : opt.facts.Facts} {fi : Usize} {n : U32}
    {external : Exports} {source target : FullSsa.Program}
    (selected : p.functions.val[fi.val]? = some before)
    (run : BsmExt.opt.bsm.hoist_starts before facts fi = ok (n, after, next))
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (targetLink : CoreToFullSsa.program (funIndex := none) (Pipeline.replaceFunction p fi after) external = some target)
    (verified : ssa.verify.verify_code before = ok 0#u8)
    (instrsFit : (before.blocks.val.map (fun blk => blk.instrs.val.length)).sum < 2 ^ 32)
    (unique : Bsm.SsaUniqueDef before)
    (startTypes : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
      (dsts args : alloc.vec.Vec ssa.ValId) (fail : ssa.BlockId) (res param : ssa.ValId),
      before.blocks.val[b]? = some blk →
      blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
      dsts.val[0]? = some res → args.val[0]? = some param →
      before.val_types.val[res.val]? = some .Term ∧ before.val_types.val[param.val]? = some .Term)
    (nonDefsFit : ∀ (b : Nat) (blk : ssa.SsaBlock), before.blocks.val[b]? = some blk →
      (blk.instrs.val.filter (fun ins => (Bsm.allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31)
    (room : Bsm.HoistRoom after)
    (ids : ∀ (i : Nat) (g : ssa.SsaFunction), p.functions.val[i]? = some g → g.id.val = i)
    (arities : ∀ m n a id, (CoreToFullSsa.programLink (funIndex := none) p).exportId m n a = some id →
      id.val = fi.val → a = before.param_types.val.length)
    (outside : ∀ n a pc, external before.mod_atom.val n a = .function pc → False) :
    ProductionOptStage contract source target := by
  have chain := Bsm.HoistChain.of_run run
  have grows : before.val_types.val.length ≤ after.val_types.val.length := by
    clear run targetLink room
    induction chain with
    | refl => exact Nat.le_refl _
    | step _ _ edit _ _ prior =>
      exact prior.trans (Bsm.hoist_struct edit).2.2.2.2.2.2.2.1
  have fit : before.val_types.val.length < 2 ^ 31 := by
    unfold Bsm.HoistRoom at room
    omega
  have initial := Bsm.HoistProgramInitWf.ofVerifyCode verified ids arities
    (fun m n a pc _ exported same => outside n a pc (same ▸ exported))
  obtain ⟨_, _, code, lowered, stage⟩ := chain.lowering_and_stage (contract := contract) selected sourceLink
    initial (Bsm.verified_core_wf selected sourceLink verified fit unique startTypes nonDefsFit)
    (Bsm.HoistSsaAvailability.ofVerifyCode' verified instrsFit) room
  cases Option.some.inj (lowered.symm.trans targetLink)
  exact stage

end BeamcProofs.Opt.FullPassSound
