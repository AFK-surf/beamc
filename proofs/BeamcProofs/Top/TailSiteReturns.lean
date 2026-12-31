import BeamcProofs.Top.TailSitesF0
import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Top.LiftHopF0Lowered
import BeamcProofs.Top.LiftHopF0ExportEntry
import BeamcProofs.Top.PlacementFacts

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
    (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : FramePlacement core s t)
    (plain : s.handlers = []) (uncaught : s.caught = none)
    {ins : beamc_core.beam.BeamInstr}
    (found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins)
    (op : ins.opcode.val = 75 ∨ ins.opcode.val = 178)
    {tail : Usize} (tailRun : FnLift.tail_after site.state site.lifted.input site.bytecode site.block = ok tail)
    (pos : 0#usize < tail) :
    LiftIndirect.forwardingReturn real.canonical { s.point with pc := s.point.pc + 1 } = true := by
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
  -- the call is one source PC wide
  obtain ⟨row, low, -, nextOffset, -⟩ := placed_row setting site found site.sourcePc
  have single : row.length = 1 := by
    rw [lowerSource_width low]
    rcases op with o | o <;> simp [Frontend.instructionWidth, o]
  rw [single] at nextOffset
  -- a bytecode that lowers to one `ret` or `jump` is that instruction in the canonical source
  have canonAt : ∀ (k pcK : Nat) (x : beamc_core.beam.BeamInstr),
      site.lifted.input.m.code.val[k]? = some x → site.context.offsets[k]? = some pcK →
      x.opcode.val ∈ LiftAdmit.admittedSpecs.map LiftAdmit.OpSpec.opcode → x.opcode.val ∉ LiftAdmit.dataOpcodes →
      ∃ is, Frontend.lowerInstruction site.context pcK x = some is ∧
        ∀ r, is = [r] → ((∃ a, r = .ret a) ∨ ∃ p, r = .jump p) →
          real.canonical.fetch ⟨s.point.modAtom, pcK⟩ = some (.reference r) ∧
            site.context.offsets[k + 1]? = some (pcK + 1) := by
    intro k pcK x xAt offset admitted notData
    obtain ⟨rowK, lowK, -, after, each⟩ := placed_row setting site xAt offset
    obtain ⟨is, ref, rowEq⟩ := f0_lowered_reference admitted notData lowK
    refine ⟨is, ref, fun r single1 notCall => ?_⟩
    subst single1
    subst rowEq
    refine ⟨?_, after⟩
    obtain ⟨instruction, foldedAt, image⟩ := each 0 (.reference r) rfl
    have plainImage : instruction = .reference r := by
      rw [image]
      rcases notCall with ⟨a, rfl⟩ | ⟨p, rfl⟩ <;>
        simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction, LiftSourceNames.resolveRecords]
    subst plainImage
    have point : (⟨s.point.modAtom, pcK⟩ : Point) = ⟨site.context.modAtom, pcK⟩ := by
      rw [← site.sourceMod]
    rw [point]
    rw [Nat.add_zero, setting.fold, RealLift.folded, folded_fetch_eq] at foldedAt
    obtain ⟨y, yAt, yFold⟩ := Option.map_eq_some_iff.mp foldedAt
    rw [yAt]
    congr 1
    unfold LiftIndirect.foldInstruction at yFold
    split at yFold
    · split at yFold
      · cases yFold
      · exact yFold
    · exact yFold
  have admits : ∀ {spec : LiftAdmit.OpSpec} {x : beamc_core.beam.BeamInstr}, spec ∈ LiftAdmit.admittedSpecs →
      x.opcode.val = spec.opcode → x.opcode.val ∈ LiftAdmit.admittedSpecs.map LiftAdmit.OpSpec.opcode :=
    fun member same => List.mem_map.mpr ⟨_, member, same.symm⟩
  obtain ⟨next, nextAt, ret | ⟨isDe, after, afterAt, isRet⟩⟩ := returns
  · have retOp : next.opcode.val = 19 := by
      rw [ret]; with_unfolding_all rfl
    obtain ⟨is, ref, canon⟩ := canonAt _ _ next nextAt nextOffset (admits LiftAdmit.mem_return retOp)
      (by simp [LiftAdmit.dataOpcodes, retOp])
    obtain ⟨_, rfl⟩ := lowered_return retOp ref
    have at1 := (canon _ rfl (.inl ⟨_, rfl⟩)).1
    simp [LiftIndirect.forwardingReturn, at1]
  · have deOp : next.opcode.val = 18 := by
      rw [isDe]; with_unfolding_all rfl
    obtain ⟨is, ref, canon⟩ := canonAt _ _ next nextAt nextOffset (admits LiftAdmit.mem_deallocate deOp)
      (by simp [LiftAdmit.dataOpcodes, deOp])
    obtain rfl := lowered_frame_inert (.inr deOp) ref
    obtain ⟨at1, afterOffset⟩ := canon _ rfl (.inr ⟨_, rfl⟩)
    have retOp : after.opcode.val = 19 := by
      rw [isRet]; with_unfolding_all rfl
    obtain ⟨is2, ref2, canon2⟩ := canonAt _ _ after afterAt afterOffset (admits LiftAdmit.mem_return retOp)
      (by simp [LiftAdmit.dataOpcodes, retOp])
    obtain ⟨_, rfl⟩ := lowered_return retOp ref2
    have at2 := (canon2 _ rfl (.inl ⟨_, rfl⟩)).1
    simp only [LiftIndirect.forwardingReturn, at1]
    simp [at2]

end BeamcProofs.Top.LiftHopGeneric
