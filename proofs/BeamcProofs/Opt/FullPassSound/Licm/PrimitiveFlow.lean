import BeamcProofs.Opt.FullPassSound.Licm.InstructionFlow

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (edgeOf)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc instr edge slot operand)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

/-- Raw primitive results either match immediately, write paired results
at the next instruction, or take the actual compiled failure edge. -/
theorem RoundActivation.take_primitive {insertion : LinkedInsertion linked}
    (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)} {body : PrimBlock}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (valid : NoReferenceHandlers old) (move : Nat → Nat)
    (atSource : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.prim body))
    (atTarget : (target.blocks new.currentModule)[new.frame.point.pc]? =
      some (.prim { body with failBlock := body.failBlock.map move }))
    (adjacent : roundLayout linked.edit round.candidates.val old.currentModule (old.frame.point.pc + 1) =
      new.frame.point.pc + 1)
    (reads : ∀ arg ∈ body.args, arg.read new.frame.regs = arg.read old.frame.regs)
    (coordinates : LinearCoordinates active body.replacements)
    (takeFailure : ∀ (pc : Nat), body.failBlock = some pc → ∀ (trace : Trace) (process : Process World),
      FullSsa.step runtime source old = (execEdge runtime {old with process} ⟨pc, []⟩).prepend trace →
      FullSsa.step runtime target (withBudget new old.process.reds) =
        (execEdge runtime {new with process} ⟨move pc, []⟩).prepend trace →
      RoundStep insertion runtime old new) :
    RoundStep insertion runtime old new := by
  let sampled := withBudget new old.process.reds
  have localPoint : ssaLocalPoint source old = true := by simp [ssaLocalPoint, atSource, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  have paired := match_primitive runtime old sampled body move same.moduleAtom same.process valid
    (same.empty_handlers valid) reads
  have sourceStep : FullSsa.step runtime source old = execPrim runtime old body := by
    rw [FullSsa.step, atSource]
    rfl
  have targetStep : FullSsa.step runtime target sampled =
      execPrim runtime sampled {body with failBlock := body.failBlock.map move} := by
    have placed : (target.blocks sampled.currentModule)[sampled.frame.point.pc]? =
      some (.prim {body with failBlock := body.failBlock.map move}) := atTarget
    rw [FullSsa.step, placed]
    rfl
  generalize execPrim runtime old body = left at sourceStep paired
  generalize execPrim runtime sampled {body with failBlock := body.failBlock.map move} = right at targetStep paired
  cases paired with
  | stuck => exact RoundStep.stuck_of_sample sourceStep targetStep
  | done trace outcome =>
    exact RoundStep.of_matched (by rw [sourceStep, show FullSsa.step runtime target (withBudget new old.process.reds) = _ from targetStep]; exact .done _ _)
  | normal process trace writesSource writesTarget =>
    obtain ⟨updated, writes, regs⟩ := same.frame.registers.bindResults writesSource
    have equals := Option.some.inj (writes.symm.trans writesTarget)
    subst updated
    exact active.take_linear conditions callers same facts valid.1 localPoint adjacent process trace
      (.bindResults writesSource) (.bindResults writesTarget) regs sourceStep targetStep coordinates
  | side process trace failure =>
    exact takeFailure _ failure trace process sourceStep targetStep

theorem lowered_primitive_failure {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {link : Extracted.CoreToFullSsa.Link} {opcode : ssa.SsaInstr} {body : PrimBlock} {pc : Nat}
    (decoded : instr f base entry opcode link = some (.prim body))
    (failure : body.failBlock = some pc) :
    ∃ (dest : U32) (row : ssa.SsaBlock), edgeOf opcode = some dest ∧
      f.blocks.val[dest.val]? = some row ∧ row.params.val = [] ∧ pc = blockPc f base dest.val := by
  have side : (pc, []) ∈ referenceSuccessors pc (.prim body) := by
    simp [referenceSuccessors, primitiveSuccessors, failure]
  rcases lowered_instruction_transfer decoded side with ⟨impossible, _⟩ | ⟨dest, opcodeSide, _, address, _, _⟩
  · omega
  · obtain ⟨_, continuation⟩ := successful_instruction_continuation decoded
    rw [opcodeSide] at continuation
    obtain ⟨row, found, empty, _⟩ := reference_continuation_exists continuation
    exact ⟨dest, row, opcodeSide, found, empty, address⟩

theorem RoundActivation.primitive_step {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)} {body : PrimBlock}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (retained : ¬ AtMovedInstruction active) (ordinary : ¬ AtReusedJump active)
    (oldReached : ProgramReachable runtime source old) (newReached : ProgramReachable runtime target new)
    (atSource : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.prim body)) :
    RoundStep insertion runtime old new := by
  have valid := empty_reference_handlers linked.lowerSource oldReached
  have localPoint : ssaLocalPoint source old = true := by simp [ssaLocalPoint, atSource, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  have success : (old.frame.point.pc + 1, body.replacements) ∈ referenceSuccessors old.frame.point.pc (.prim body) :=
    List.mem_cons_self
  by_cases selected : active.start = selectedEntry linked
  · obtain ⟨before, opcode, pcAt, atOp, lowered, kept, code, next, reads⟩ :=
      active.selected_instruction rows conditions selected retained same facts atSource (fun _ eq => Block.noConfusion eq)
    let move := continuationPc round.result linked.edit.referenceBase
      (round.redirectFrom rows.outside.val before.row.val) opcode
    have compiled : (target.blocks new.currentModule)[new.frame.point.pc]? =
        some (.prim {body with failBlock := body.failBlock.map move}) := by
      simpa only [rewriteInstructionExits, rewriteBlock, List.map_id] using code
    have readArgs : ∀ arg ∈ body.args, arg.read new.frame.regs = arg.read old.frame.regs := reads
    obtain ⟨_, _, history⟩ := active.selected_run selected
    have inModule : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
    have atOriginal : (source.blocks round.source.mod_atom.val)[old.frame.point.pc]? = some (.prim body) := by
      rwa [← inModule]
    apply active.take_primitive conditions callers same facts valid move atSource compiled next readArgs
      (active.linear_coordinates atOp pcAt kept (ReferenceFunctionCode.actual_edge linked.original atOriginal success))
    intro failurePc fails trace process sourceStep targetStep
    obtain ⟨dest, row, opcodeSide, atDest, params, address⟩ := lowered_primitive_failure lowered fails
    let dst := round.redirectFrom rows.outside.val before.row.val dest
    have coreEdge : CoreEdge before.block dest := .inl ⟨opcode, List.mem_of_getElem? atOp, opcodeSide⟩
    obtain ⟨actual, atActual, arity⟩ := rows.arity before.row.val dest row atDest
    have targetEmpty : actual.params.val = [] := List.length_eq_zero_iff.mp (by rw [arity, params]; rfl)
    have left := reference_edge_at (base := linked.edit.referenceBase)
      (entry := linked.original.entry.params.val) (args := []) atDest (by rw [params])
    have right := reference_edge_at (base := linked.edit.referenceBase)
      (entry := linked.original.entry.params.val) (args := []) atActual (by rw [targetEmpty])
    let leftEdge : Edge := ⟨blockPc round.source linked.edit.referenceBase dest.val, []⟩
    let rightEdge : Edge := ⟨blockPc round.result linked.edit.referenceBase dst.val, []⟩
    have leftLowered : edge round.source linked.edit.referenceBase linked.original.entry.params.val dest [] =
        some leftEdge := by simpa only [leftEdge, List.map_nil, List.zip_nil_right] using left
    have rightLowered : edge round.result linked.edit.referenceBase linked.original.entry.params.val dst [] =
        some rightEdge := by simpa only [rightEdge, List.map_nil, List.zip_nil_right] using right
    have targetAddress : move failurePc = rightEdge.target := by simp only [move, continuationPc, opcodeSide, rightEdge, dst]
    have transferred : linked.original.cfg.edge old.frame.point.pc leftEdge.target
        (leftEdge.arguments.map Prod.fst) := by
      apply ReferenceFunctionCode.actual_edge linked.original atOriginal
      simp [leftEdge, ← address, referenceSuccessors, primitiveSuccessors, fails]
    apply active.take_selected_edge rows conditions selected callers same facts ordinary newReached valid.1 localPoint
      trace process pcAt kept coreEdge leftLowered rightLowered (by simp) transferred
    · rwa [address] at sourceStep
    · rwa [targetAddress] at targetStep
  · let move := roundLayout linked.edit round.candidates.val old.currentModule
    have code := active.unchanged_instruction conditions same selected atSource
    have compiled : (target.blocks new.currentModule)[new.frame.point.pc]? =
        some (.prim {body with failBlock := body.failBlock.map move}) := by
      simpa only [move, rewriteBlock, List.map_id] using code
    apply active.take_primitive conditions callers same facts valid move atSource compiled
      (active.unchanged_linear_address same selected atSource success)
      (fun arg _ => active.unchanged_read same selected arg) (fun equal => (selected equal).elim)
    intro failurePc _ trace process sourceStep targetStep
    exact active.take_ordinary_edge conditions callers same facts valid.1 localPoint trace process failurePc [] []
      rfl (by simp) sourceStep targetStep (fun equal => (selected equal).elim)

theorem RoundActivation.reductions_step {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)} {cost : Nat}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (retained : ¬ AtMovedInstruction active)
    (oldReached : ProgramReachable runtime source old)
    (atSource : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control (.checkReductions cost))) :
    RoundStep insertion runtime old new := by
  have valid := (empty_reference_handlers linked.lowerSource oldReached).1
  have success : (old.frame.point.pc + 1, []) ∈
      referenceSuccessors old.frame.point.pc (.control (.checkReductions cost)) := List.mem_cons_self
  by_cases selected : active.start = selectedEntry linked
  · have excludes : ∀ t, (.control (.checkReductions cost) : Block) = .control t → ¬ TerminatorCode t := by
      intro t equal
      cases equal
      exact id
    obtain ⟨before, opcode, pcAt, atOp, _, kept, code, next, _⟩ :=
      active.selected_instruction rows conditions selected retained same facts atSource excludes
    obtain ⟨_, _, history⟩ := active.selected_run selected
    have inModule : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
    have atOriginal : (source.blocks round.source.mod_atom.val)[old.frame.point.pc]? =
        some (.control (.checkReductions cost)) := by rwa [← inModule]
    exact active.take_reductions conditions callers same facts valid atSource code next
      (active.linear_coordinates atOp pcAt kept (ReferenceFunctionCode.actual_edge linked.original atOriginal success))
  · exact active.take_reductions conditions callers same facts valid atSource
      (active.unchanged_instruction conditions same selected atSource)
      (active.unchanged_linear_address same selected atSource success)
      (fun equal => (selected equal).elim)

end BeamcProofs.Opt.FullPassSound.Licm
