import BeamcProofs.Opt.FullPassSound.Licm.RedirectedEdge
import BeamcProofs.Opt.FullPassSound.Licm.ReadyPhase

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (cast_usize)
open Spec FullMachine FullSsa Gvn Extracted
open Extracted.CoreToFullSsa (slot blockPc operand edge)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

theorem RoundActivation.selected_location {old : State World}
    (active : RoundActivation linked runtime old) (selected : active.start = selectedEntry linked)
    (rowsFit : round.source.blocks.val.length < 2 ^ 32) :
    ∃ point : SourcePoint round.source,
      point.pc linked.edit.referenceBase = old.frame.point.pc ∧
      Reaches round.graph.succs point.row.val := by
  obtain ⟨_, _, history⟩ := active.selected_run selected
  obtain ⟨_, path, _⟩ := history.functionRun.reaching
  exact ReferenceFunctionCode.projects_walk linked.original round.built rowsFit path

theorem ReferenceFunctionCode.actual_edge {program : Program} {f : ssa.SsaFunction} {base pc next : Nat}
    (code : ReferenceFunctionCode program f base) {body : Block} {writes : List Nat}
    (read : (program.blocks f.mod_atom.val)[pc]? = some body)
    (chosen : (next, writes) ∈ referenceSuccessors pc body) : code.cfg.edge pc next writes := by
  simp only [FunctionCfg.edge, ReferenceFunctionCode.cfg, FunctionCfg.ofProgram, read]
  cases body <;> exact chosen

theorem RoundActivation.retained_coordinate {old : State World}
    (active : RoundActivation linked runtime old) (selected : active.start = selectedEntry linked)
    (retained : ¬ AtMovedInstruction active) {row col : Nat}
    (pc : old.frame.point.pc = blockPc round.source linked.edit.referenceBase row + col) :
    candidateAt round.candidates.val row col = false := by
  cases moved : candidateAt round.candidates.val row col
  · rfl
  · obtain ⟨position, member, matchAt⟩ := List.any_eq_true.mp moved
    obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp member
    have atPair := Bool.and_eq_true_iff.mp matchAt
    exact False.elim (retained ⟨selected, index, position, atIndex,
      by rw [pc, beq_iff_eq.mp atPair.1, beq_iff_eq.mp atPair.2]⟩)

/-- The chosen arm uses its exact reference edge on both sides. Outside
entries to a new preheader take the actual quiet suffix, and all other
ordinary arms preserve the original register binders. -/
theorem RoundActivation.take_selected_edge {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)}
    (active : RoundActivation linked runtime old)
    (selected : active.start = selectedEntry linked)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (ordinary : ¬ AtReusedJump active)
    (reached : ProgramReachable runtime target new)
    (empty : old.frame.handlers = []) (localPoint : ssaLocalPoint source old = true)
    (trace : Trace) (process : Process World)
    {before : SourcePoint round.source} {dest : U32} {ids : List ssa.ValId} {src dst : Edge}
    (atBefore : before.pc linked.edit.referenceBase = old.frame.point.pc)
    (retained : candidateAt round.candidates.val before.row.val before.column = false)
    (transfers : CoreEdge before.block dest)
    (sourceEdge : edge round.source linked.edit.referenceBase linked.original.entry.params.val dest ids = some src)
    (targetEdge : edge round.result linked.edit.referenceBase linked.original.entry.params.val
      (round.redirectFrom rows.outside.val before.row.val dest) ids = some dst)
    (reads : ∀ arg ∈ ids.map (operand linked.original.entry.params.val),
      arg.read new.frame.regs = arg.read old.frame.regs)
    (cfg : linked.original.cfg.edge old.frame.point.pc src.target (src.arguments.map Prod.fst))
    (stepSource : FullSsa.step runtime source old = (execEdge runtime {old with process} src).prepend trace)
    (stepTarget : FullSsa.step runtime target (withBudget new old.process.reds) =
      (execEdge runtime {new with process} dst).prepend trace) :
    RoundStep insertion runtime old new := by
  obtain ⟨_, _, history⟩ := active.selected_run selected
  have inModule : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
  obtain ⟨witness, witnessPc, seen⟩ := active.selected_location selected conditions.rowsFit
  have path : Reaches round.graph.succs before.row.val :=
    (SourcePoint.pc_injective (witnessPc.trans atBefore.symm)) ▸ seen
  obtain ⟨original, atOriginal, width, sourceShape⟩ := reference_edge_exists sourceEdge
  let after : SourcePoint round.source := ⟨dest, original, atOriginal, 0, Nat.zero_le _⟩
  have afterPc : after.pc linked.edit.referenceBase = src.target := by rw [sourceShape]; simp [after, SourcePoint.pc]
  obtain ⟨actual, actualPc, transfer⟩ := ReferenceFunctionCode.source_transfer linked.original before (atBefore.symm ▸ cfg)
  have exactAfter := SourcePoint.pc_injective (actualPc.trans afterPc.symm)
  subst actual
  let params := original.params.val.map (slot linked.original.entry.params.val)
  let args := ids.map (operand linked.original.entry.params.val)
  have widthAt : params.length = args.length := by simpa only [params, args, List.length_map] using width
  have slots : src.arguments.map Prod.fst = params := by
    rw [sourceShape]
    change (params.zip args).map Prod.fst = params
    exact List.map_fst_zip widthAt.le
  rw [slots] at cfg transfer
  by_cases redirect : round.preheader.val = round.source.blocks.val.length ∧
      bmem round.body before.row.val = false ∧ bmem round.body dest.val = true
  · have header := round.crosses_header conditions.rowsFit conditions.orderFits before.atRow
      (List.getElem?_eq_some_iff.mp atOriginal).1 transfers path redirect.2.1 redirect.2.2
    obtain ⟨details⟩ := insertion.appended_reference rows conditions.instructionsFit conditions.rowsFit redirect.1
    have sameHeader : original = details.prepared.originalHeader := by
      have atHeader := atOriginal
      rw [header] at atHeader
      exact Option.some.inj (atHeader.symm.trans details.prepared.headerAt)
    have appended : (UScalar.cast .U32 round.preheader).val = round.preheader.val := by
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt (redirect.1 ▸ conditions.rowsFit)]
    have atNew : round.result.blocks.val[(UScalar.cast .U32 round.preheader).val]? = some details.finalRow := by
      rw [appended]
      exact details.atRow
    have targetWidth : details.finalRow.params.val.length = ids.length := by
      rwa [details.binders, details.prepared.slots.width, ← sameHeader]
    have targetShape := reference_edge_at (base := linked.edit.referenceBase)
      (entry := linked.original.entry.params.val) atNew targetWidth
    rw [rows.redirected_destination conditions.rowsFit conditions.orderFits atOriginal path transfers,
      ite_eq_left redirect] at targetEdge
    have targetExact := Option.some.inj (targetEdge.symm.trans targetShape)
    rw [sourceShape] at stepSource
    rw [targetExact] at stepTarget
    simp only [details.binders, appended, ← details.begin] at stepTarget
    have headAddress : src.target = blockPc round.source linked.edit.referenceBase round.header.val := by
      rw [sourceShape, header]
    rw [headAddress] at cfg
    simp only [params, sameHeader] at cfg transfer
    apply details.take_redirected_edge rows conditions active selected callers same reached empty localPoint trace process args
      (before := before) (after := after) (by simpa only [args, List.length_map, ← sameHeader] using width) reads
    · simpa only [header, sameHeader] using stepSource
    · exact stepTarget
    · exact atBefore
    · exact afterPc.trans headAddress
    · exact header
    · rfl
    · exact retained
    · exact cfg
    · exact transfer
  · obtain ⟨arguments, destination⟩ :=
      rows.normal_edge conditions.rowsFit conditions.orderFits path transfers sourceEdge targetEdge redirect
    have carries : bmem round.body after.row.val = true → bmem round.body before.row.val = true := by
      intro inside
      cases outside : bmem round.body before.row.val
      · have header := round.crosses_header conditions.rowsFit conditions.orderFits before.atRow
          (List.getElem?_eq_some_iff.mp atOriginal).1 transfers path outside inside
        have appended : round.preheader.val ≠ round.source.blocks.val.length :=
          fun yes => redirect ⟨yes, outside, inside⟩
        obtain ⟨_, _, kept | created⟩ := round.prepared_shape (reference_term_supported linked.original)
        · obtain ⟨reuse⟩ := round.reused_details (reference_term_supported linked.original) (kept.1 ▸ kept.2)
          obtain ⟨row, _, column⟩ := reuse.crossing_is_jump conditions.rowsFit conditions.orderFits
            transfer path header outside inside
          apply False.elim (ordinary ⟨selected, reuse, ?_⟩)
          rw [← atBefore, SourcePoint.pc, row, column]
        · obtain ⟨created⟩ := created
          exact False.elim (appended created.preheaderIndex)
      · rfl
    have sourceArgs : src.arguments = params.zip args := by rw [sourceShape]
    have targetShown : dst = ⟨roundLayout linked.edit round.candidates.val old.currentModule src.target,
        params.zip args⟩ := by
      cases dst
      simp only [Edge.mk.injEq]
      exact ⟨inModule.symm ▸ destination, arguments.trans sourceArgs⟩
    apply active.take_ordinary_edge conditions callers same facts empty localPoint trace process src.target
      params args widthAt reads
    · simpa only [← sourceArgs] using stepSource
    · rwa [targetShown] at stepTarget
    · intro _
      exact ⟨before, after, atBefore, afterPc, cfg, transfer, retained, carries⟩

end BeamcProofs.Opt.FullPassSound.Licm
