import BeamcProofs.Top.TailSitesF0
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftHopF0Lowered
import BeamcProofs.Top.LiftHopF0ExportEntry

/-! **A closure tail site is followed by a `return`.** At a placement of a `call_fun` / `call_fun2`
the lifter treats as a tail call (`tail_after > 0`), the next bytecode is `return`
(`tail_after_admitted`; admitted code has no `deallocate`), and the canonical source fetches its
lowering `.ret (.reg 0)` at the next PC. So the closure tail fold (`foldInstruction`) applies at a
selected tail site. -/

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcCore.Lift.ssa.lift (FnLift)

/-- **`TAIL-SITE-RETURNS`.** -/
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
    real.canonical.fetch { s.point with pc := s.point.pc + 1 } = some (.reference (.ret (.reg 0))) := by
  obtain ⟨allF0, ctxModule, offsetsEq, -, pieces, piecesRun, fetchEq⟩ := placement_module_source setting allowed site
  -- the next bytecode is `return`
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
  obtain ⟨next, nextAt, isRet⟩ := (tail_after_admitted site empty allF0 fiEx found op16 tailRun).mp pos'
  -- the source PC of bytecode index `j` is `j`
  have offsetsAt : ∀ j, j ≤ site.lifted.input.m.code.val.length → site.context.offsets[j]? = some j := by
    intro j hj
    rw [offsetsEq]
    simp only [Frontend.instructionOffsets, List.getElem?_toArray]
    rw [scanl_unit _ _ (fun ins member => width_f0 (allF0 ins member)) 0 j hj, Nat.zero_add]
  have nextIn : site.bytecode.val + 1 < site.lifted.input.m.code.val.length :=
    (List.getElem?_eq_some_iff.mp nextAt).1
  have bytecodeEq : site.bytecode.val = s.point.pc := by
    have sourcePc := site.sourcePc
    rw [offsetsAt _ (by omega)] at sourcePc
    exact Option.some.inj sourcePc
  -- the folded source at the next PC fetches the lowered `return`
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
  have atZip : (site.context.module.code.val.zipIdx)[site.bytecode.val + 1]? =
      some (next, site.bytecode.val + 1) := by
    rw [List.getElem?_zipIdx, ctxModule, nextAt]
    simp
  obtain ⟨row, rowAt, run⟩ := forall₂_getElem? rel atZip
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨pc', pcAt, low⟩ := run
  rw [offsetsAt _ (by omega)] at pcAt
  obtain rfl := Option.some.inj pcAt
  have retOp : next.opcode.val = 19 := by
    rw [isRet]; with_unfolding_all rfl
  obtain ⟨is, ref, rowEq⟩ := f0_lowered_reference
    (List.mem_map.mpr ⟨_, LiftAdmit.mem_return, by simp [LiftAdmit.specReturn, retOp]⟩) low
  obtain ⟨_, rfl⟩ := lowered_return retOp ref
  subst rowEq
  have foldedAt : folded.fetch ⟨site.context.modAtom, site.bytecode.val + 1⟩ =
      some (.reference (.ret (.reg 0))) := by
    rw [fetchEq, flatten_single pieces single, rowAt]
    simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.resolveRecords]
  -- back to the canonical source
  have point : { s.point with pc := s.point.pc + 1 } = ⟨site.context.modAtom, site.bytecode.val + 1⟩ := by
    rw [bytecodeEq, ← site.sourceMod]
  rw [point]
  rw [setting.fold, RealLift.folded, folded_fetch_eq] at foldedAt
  obtain ⟨x, xAt, xFold⟩ := Option.map_eq_some_iff.mp foldedAt
  rw [xAt]
  congr 1
  unfold LiftIndirect.foldInstruction at xFold
  split at xFold
  · split at xFold <;> cases xFold
  · exact xFold

end BeamcProofs.Top.LiftHopGeneric
