import BeamcProofs.Top.TailSitesF0
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftHopF0Lowered
import BeamcProofs.Top.LiftHopF0ExportEntry

/-! **A closure tail site is followed by a `return`.** At a placement of a `call_fun` / `call_fun2`
the lifter treats as a tail call (`tail_after > 0`), the next bytecodes are `return` or
`deallocate N` `return` (`tail_after_admitted`), and the canonical source forwards a return from the
next PC (`forwardingReturn`: `.ret (.reg 0)`, or the inert `jump` of `deallocate` then `.ret`). So the closure tail fold (`foldInstruction`) applies at a
selected tail site. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift)

/-- **`TAIL-SITE-RETURNS`.** At a placement of a closure call the lifter tail-calls, the canonical
source forwards a return from the next PC (`forwardingReturn`): it fetches `.ret (.reg 0)` there, or
the inert `jump` of a `deallocate N` and then `.ret (.reg 0)`. -/
theorem tail_site_returns {World : Type} {runtime : Runtime World}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    {s t : Frame} (site : FramePlacement core s t)
    (plain : s.handlers = []) (uncaught : s.caught = none)
    {ins : beamc_core.beam.BeamInstr}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 75 ∨ ins.opcode.val = 178)
    {tail : Usize} (tailRun : FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail)
    (pos : 0#usize < tail) :
    LiftIndirect.forwardingReturn real.canonical { s.point with pc := s.point.pc + 1 } = true := by
  obtain ⟨allF0, ctxModule, offsetsEq, -, pieces, piecesRun, fetchEq⟩ := placement_module_source setting allowed site
  have empty : site.state.hstack.val = [] := by
    have act := site.handlers.1
    rw [uncaught, plain] at act
    simpa using (List.forall₂_nil_left_iff.mp act)
  have few : real.beam.modules.val.length ≤ 2 ^ 32 := by
    have fit := modules_fit real.projects
    rwa [LiftProgram.prepared_program (deferOnLoad := false) real.prepares] at fit
  have fiEx : ∃ ins, site.lifted.input.m.code.val[site.lifted.ready.fi.end.val]? = some ins ∧
      (ins.opcode = beamc_core.beam.opcodes.OP_LABEL ∨ ins.opcode = beamc_core.beam.opcodes.OP_INT_CODE_END) := by
    obtain ⟨info, prepared, origin⟩ := site.lifted.preparedRow
    obtain ⟨plan, prepareRun, mem, moduleAt, _⟩ := origin _ setting.prog
    obtain ⟨_, _, _, _, _, _, _, _, _, readyFi, _⟩ := LiftF0Split.prepared_frame prepared
    obtain ⟨found', foundAt, ending⟩ := LiftFuncRows.prepared_function_end prepareRun few mem moduleAt
    rw [readyFi]
    exact ⟨found', foundAt, ending⟩
  have op16 : ins.opcode = 75#u16 ∨ ins.opcode = 178#u16 := by
    rcases op with o | o
    · exact .inl (UScalar.eq_of_val_eq (by simpa using o))
    · exact .inr (UScalar.eq_of_val_eq (by simpa using o))
  have pos' : 0 < tail.val := by scalar_tac
  have returns := (tail_after_admitted site empty fiEx found op16 tailRun).mp pos'
  -- the source PC of bytecode index `j` is `j`
  have offsetsAt : ∀ j, j ≤ site.lifted.input.m.code.val.length → site.context.offsets[j]? = some j := by
    intro j hj
    rw [offsetsEq]
    simp only [Frontend.instructionOffsets, List.getElem?_toArray]
    rw [scanl_unit _ _ (fun ins member => width_f0 (allF0 ins member)) 0 j hj, Nat.zero_add]
  have bytecodeEq : site.bytecode.val = s.point.pc := by
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have sourcePc := site.sourcePc
    rw [offsetsAt _ (by omega)] at sourcePc
    exact Option.some.inj sourcePc
  have rel := List.mapM_eq_some_iff_forall₂.mp piecesRun
  have single : ∀ r ∈ pieces, r.length = 1 := by
    intro r member
    obtain ⟨⟨ins', idx⟩, inZip, run⟩ := exists_of_forall₂_mem rel member
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, low⟩ := run
    have insMember : ins' ∈ site.lifted.input.m.code.val := by
      rw [← ctxModule]
      exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp inZip)
    obtain ⟨x, rfl⟩ := lower_single_f0 (allF0 ins' insMember) low
    rfl
  -- the canonical source at the PC of bytecode index `k` is its reference lowering
  have canonAt : ∀ (k : Nat) (x : beamc_core.beam.BeamInstr), site.lifted.input.m.code.val[k]? = some x →
      x.opcode.val ∉ LiftAdmit.dataOpcodes → ∃ is, Frontend.lowerInstruction site.context k x = some is ∧
        ∀ r, is = [r] → ((∃ a, r = .ret a) ∨ ∃ p, r = .jump p) →
          real.canonical.fetch ⟨s.point.modAtom, k⟩ = some (.reference r) := by
    intro k x xAt notData
    have kIn : k < site.lifted.input.m.code.val.length := (List.getElem?_eq_some_iff.mp xAt).1
    have atZip : (site.context.module.code.val.zipIdx)[k]? = some (x, k) := by
      rw [List.getElem?_zipIdx, ctxModule, xAt]
      simp
    obtain ⟨row, rowAt, run⟩ := forall₂_getElem? rel atZip
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨pc', pcAt, low⟩ := run
    rw [offsetsAt _ (by omega)] at pcAt
    obtain rfl := Option.some.inj pcAt
    obtain ⟨is, ref, rowEq⟩ := f0_lowered_reference (allF0 x (List.mem_of_getElem? xAt)).opcode_mem notData low
    refine ⟨is, ref, fun r single1 notCall => ?_⟩
    subst single1
    subst rowEq
    have foldedAt : folded.fetch ⟨site.context.modAtom, k⟩ = some (.reference r) := by
      rw [fetchEq, flatten_single pieces single, rowAt]
      simp only [List.map_cons, List.map_nil, List.head?_cons, Option.map_some]
      rcases notCall with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;>
        simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords]
    have point : (⟨s.point.modAtom, k⟩ : Point) = ⟨site.context.modAtom, k⟩ := by
      rw [← site.sourceMod]
    rw [point]
    rw [setting.fold, RealLift.folded, folded_fetch_eq] at foldedAt
    obtain ⟨y, yAt, yFold⟩ := Option.map_eq_some_iff.mp foldedAt
    rw [yAt]
    congr 1
    unfold LiftIndirect.foldInstruction at yFold
    split at yFold
    · split at yFold
      · cases yFold
      · exact yFold
    · exact yFold
  obtain ⟨next, nextAt, ret | ⟨isDe, after, afterAt, isRet⟩⟩ := returns
  · have retOp : next.opcode.val = 19 := by
      rw [ret]; with_unfolding_all rfl
    obtain ⟨is, ref, canon⟩ := canonAt _ next nextAt (by simp [LiftAdmit.dataOpcodes, retOp])
    obtain ⟨_, rfl⟩ := lowered_return retOp ref
    have at1 := canon _ rfl (.inl ⟨_, rfl⟩)
    rw [← bytecodeEq]
    simp [LiftIndirect.forwardingReturn, at1]
  · have deOp : next.opcode.val = 12 ∨ next.opcode.val = 18 := by
      right; rw [isDe]; with_unfolding_all rfl
    obtain ⟨is, ref, canon⟩ := canonAt _ next nextAt
      (by rcases deOp with e | e <;> simp [LiftAdmit.dataOpcodes, e])
    obtain rfl := lowered_frame_inert deOp ref
    have at1 := canon _ rfl (.inr ⟨_, rfl⟩)
    have retOp : after.opcode.val = 19 := by
      rw [isRet]; with_unfolding_all rfl
    obtain ⟨is2, ref2, canon2⟩ := canonAt _ after afterAt (by simp [LiftAdmit.dataOpcodes, retOp])
    obtain ⟨_, rfl⟩ := lowered_return retOp ref2
    have at2 := canon2 _ rfl (.inl ⟨_, rfl⟩)
    rw [← bytecodeEq]
    simp only [LiftIndirect.forwardingReturn, at1]
    have : site.bytecode.val + 1 + 1 = site.bytecode.val + 2 := by omega
    simp [this, at2]

end BeamcProofs.Top.LiftHopGeneric
