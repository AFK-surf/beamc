import BeamcProofs.Opt.Extracted.BsmFuncWfChain
import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts
import BeamcProofs.Opt.Extracted.VerifyValueBounds
/-
  The BSM input invariant with value-ID premises read off the SSA verifier.

  `hdefsInBounds` follows from `VerifyBounds.verify_code_value_bounds`. For
  `huses`, the verifier's own use lists are computed successfully and bounded
  (`VerifyBounds.verify_code_use_lists`); the optimizer's enumerators
  `opt.ir.instr_uses` / `opt.ir.term_uses` return the same vectors.
-/

namespace BeamcProofs.Opt.Extracted.Bsm

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted
open BeamcProofs.Ssa (bind_eq_ok deref_val)

private theorem optimizer_append {before args after : alloc.vec.Vec ssa.ValId}
    (verified : alloc.vec.Vec.extend_from_slice ssa.ValId.Insts.CoreCloneClone before args.deref = ok after) :
    opt.ir.push_all args.deref before = ok after := by
  have exact := VerifyBounds.extend_val _ _ verified
  have fits := after.slice.property
  change after.val.length ≤ Usize.max at fits
  rw [exact, List.length_append] at fits
  obtain ⟨result, run, contents⟩ := Dce.push_all_suffix args.deref before 0#usize
    (by simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, deref_val] using fits)
  have equal : result = after := by
    apply alloc.vec.Vec.ext
    simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, deref_val, exact] using contents
  simpa only [equal] using run

/-- The optimizer's terminator enumerator returns the verifier's vector on
every terminator except `Switch`, which `CoreToFullSsa.program` rejects. -/
private theorem optimizer_term_uses {term : ssa.SsaTerm} {values : alloc.vec.Vec ssa.ValId}
    (noSwitch : match term with | .Switch _ _ _ _ _ => False | _ => True)
    (verified : ssa.verify.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok values) :
    opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok values := by
  cases term
  case Switch => exact noSwitch.elim
  all_goals simp only [ssa.verify.term_uses, opt.ir.term_uses] at verified ⊢
  all_goals
    repeat' first
      | exact verified
      | exact optimizer_append verified
      | change Std.bind _ _ = _ at verified
        rw [bind_eq_ok] at verified
        obtain ⟨_, step, verified⟩ := verified
        first
          | rw [step, bind_ok]
          | rw [optimizer_append step, bind_ok]

/-- The BSM function invariant at a verified, reference-lowered entry. The
verifier's definition and use bounds also hold for the optimizer's use lists. -/
theorem verified_core_wf {p : ssa.SsaProgram} {fi : Usize} {before : ssa.SsaFunction}
    {external : Exports} {source : FullSsa.Program}
    (selected : p.functions.val[fi.val]? = some before)
    (sourceLink : CoreToFullSsa.program (funIndex := none) p external = some source)
    (hverify : ssa.verify.verify_code before = ok 0#u8)
    (hvalTypesBound : before.val_types.val.length < 2 ^ 31)
    (huniqueDef : SsaUniqueDef before)
    (hbsm : ∀ (b : Nat) (blk : ssa.SsaBlock) (row : Nat)
      (dsts args : alloc.vec.Vec ssa.ValId) (fail : ssa.BlockId) (res param : ssa.ValId),
      before.blocks.val[b]? = some blk →
      blk.instrs.val[row]? = some (.Prim dsts .BsStartMatch args (some fail)) →
      dsts.val[0]? = some res → args.val[0]? = some param →
      before.val_types.val[res.val]? = some .Term ∧ before.val_types.val[param.val]? = some .Term)
    (hnonDefInstrsBound : ∀ (b : Nat) (blk : ssa.SsaBlock), before.blocks.val[b]? = some blk →
      (blk.instrs.val.filter (fun ins => (allInstrDests ins).isEmpty)).length + 2 ≤ 2 ^ 31) :
    SsaFuncCoreWf before :=
  SsaFuncCoreWf.ofVerifyCodeAndProgram selected sourceLink hverify huniqueDef
    (fun v b pos ⟨blk, hblk, site⟩ => by
      obtain ⟨params, instrs, _⟩ :=
        VerifyBounds.verify_code_value_bounds hverify blk (List.mem_of_getElem? hblk)
      cases pos with
      | none => exact params v site
      | some row =>
        obtain ⟨ins, hins, hv⟩ := site
        exact (instrs ins (List.mem_of_getElem? hins)).1 v hv)
    hbsm
    (fun b blk hblk => by
      obtain ⟨instrs, uses, termRun, termBound⟩ :=
        VerifyBounds.verify_code_use_lists hverify blk (List.mem_of_getElem? hblk)
      have noSwitch := noSwitch_of_coreToFullSsa_program selected sourceLink b blk hblk
      refine ⟨fun ins hins => ?_, ⟨uses, optimizer_term_uses noSwitch termRun, termBound⟩⟩
      obtain ⟨found, instrRun, instrBound⟩ := instrs ins hins
      exact ⟨found, Dce.production_instruction_uses instrRun, instrBound⟩)
    hvalTypesBound hnonDefInstrsBound

end BeamcProofs.Opt.Extracted.Bsm
