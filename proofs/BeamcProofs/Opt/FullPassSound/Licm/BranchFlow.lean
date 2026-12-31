import BeamcProofs.Opt.FullPassSound.Licm.InstructionFlow

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (termTargets)
open Spec FullMachine FullSsa Gvn
open Extracted.CoreToFullSsa (blockPc operand slot edge term)

variable {p q : ssa.SsaProgram} {fi : Usize} {fx fx' : opt.facts.Facts}
  {round : HoistRound fi p q fx fx'} {source target : Program} {external : Exports}
  {linked : LinkedHoistRound round source target external} {runtime : Runtime World}

private theorem lowered_arm {α β : Type} {lookup : Option α} {cont : α → Option β} {result : β}
    (ready : (do let x ← lookup; cont x : Option β) = some result) :
    ∃ x, lookup = some x ∧ cont x = some result := by
  cases lookup with
  | none => cases ready
  | some x => exact ⟨x, rfl, ready⟩

/-- A decoded conditional is either an SSA jump or an SSA branch. Each
selected edge is independently lowered using the production destination. -/
theorem lowered_conditional_pair {f g : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {resolve resolve' : ssa.FuncId → Option Nat}
    {link link' : Extracted.CoreToFullSsa.Link} {original : ssa.SsaTerm}
    {move : U32 → U32} {cond : Operand} {yes no : Edge} {actual : Term}
    (sourceTerm : term f base entry resolve original link = some (.condBr cond yes no))
    (targetTerm : term g base entry resolve' (mapNormalExits move original) link' = some actual) :
    ∃ yes' no', actual = .condBr cond yes' no' ∧
      ∀ pick : Bool, ∃ (dest : U32) (args : List ssa.ValId),
        dest ∈ termTargets original ∧
        edge f base entry dest args = some (if pick then yes else no) ∧
        edge g base entry (move dest) args = some (if pick then yes' else no') := by
  have chosen : (yes.target, yes.arguments.map Prod.fst) ∈
      controlSuccessors base [] (.condBr cond yes no) := List.mem_cons_self
  obtain ⟨dest, member, _⟩ := lowered_terminator_transfer sourceTerm chosen
  cases original
  case Jump dst args =>
    obtain ⟨arm, left, old⟩ := lowered_arm sourceTerm
    obtain ⟨arm', right, new⟩ := lowered_arm targetTerm
    have known := Option.some.inj old
    cases known
    refine ⟨arm', arm', (Option.some.inj new).symm, ?_⟩
    intro pick
    cases pick <;> exact ⟨dst, args.val, by simp [termTargets], left, right⟩
  case Branch test y ys n ns =>
    obtain ⟨thenArm, thenSource, followed⟩ := lowered_arm sourceTerm
    obtain ⟨elseArm, elseSource, old⟩ := lowered_arm followed
    obtain ⟨thenArm', thenTarget, followed'⟩ := lowered_arm targetTerm
    obtain ⟨elseArm', elseTarget, new⟩ := lowered_arm followed'
    have known := Option.some.inj old
    cases known
    refine ⟨thenArm', elseArm', (Option.some.inj new).symm, ?_⟩
    intro pick
    cases pick
    · exact ⟨n, ns.val, by simp [termTargets], elseSource, elseTarget⟩
    · exact ⟨y, ys.val, by simp [termTargets], thenSource, thenTarget⟩
  case Switch => cases sourceTerm
  all_goals exact (List.not_mem_nil member).elim

private theorem conditional_step {insertion : LinkedInsertion linked}
    {old new : State World} {cond : Operand} {yes no yes' no' : Edge}
    (atSource : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control (.condBr cond yes no)))
    (atTarget : (target.blocks new.currentModule)[new.frame.point.pc]? = some (.control (.condBr cond yes' no')))
    (condition : cond.read new.frame.regs = cond.read old.frame.regs)
    (arm : ∀ pick : Bool,
      FullSsa.step runtime source old = execEdge runtime old (if pick then yes else no) →
      FullSsa.step runtime target (withBudget new old.process.reds) =
        execEdge runtime (withBudget new old.process.reds) (if pick then yes' else no') →
      RoundStep insertion runtime old new) :
    RoundStep insertion runtime old new := by
  have oldStep : FullSsa.step runtime source old = execTerm runtime source old (.condBr cond yes no) := by
    rw [FullSsa.step, atSource]
    rfl
  let sampled := withBudget new old.process.reds
  have tgt : (target.blocks sampled.currentModule)[sampled.frame.point.pc]? = some (.control (.condBr cond yes' no')) :=
    atTarget
  have targetStep : FullSsa.step runtime target sampled = execTerm runtime target sampled (.condBr cond yes' no') := by
    rw [FullSsa.step, tgt]
    rfl
  have tested : cond.read sampled.frame.regs = cond.read old.frame.regs := condition
  simp only [execTerm, tested] at oldStep targetStep
  cases value : cond.read old.frame.regs with
  | none =>
    simp only [value] at oldStep targetStep
    exact RoundStep.stuck_of_sample oldStep targetStep
  | some actual =>
    simp only [value] at oldStep targetStep
    cases actual <;> try exact RoundStep.stuck_of_sample oldStep targetStep
    exact arm _ oldStep targetStep

private theorem prepend_empty (step : TracedStep (State World)) : step.prepend [] = step := by
  cases step <;> rfl

private theorem zip_projections {α β : Type} (args : List (α × β)) :
    (args.map Prod.fst).zip (args.map Prod.snd) = args := by
  induction args with
  | nil => rfl
  | cons h t ih => cases h; simp [ih]

open Lean Elab Tactic in
local elab "rewriteConditional" " at " h:ident : tactic => do
  let parent := `BeamcProofs.Opt.FullPassSound
  let moduleName := parent.append `Layout
  let control := mkIdent (Lean.mkPrivateNameCore moduleName (parent.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore moduleName (parent.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, $control:ident, $edge:ident, id_eq] at $h:ident))

private theorem identity_arguments (args : List (Nat × Operand)) :
    args.map (fun (dst, value) => (dst, value)) = args := by
  induction args with
  | nil => rfl
  | cons h t ih => cases h; simp [ih]

theorem RoundActivation.branch_step {insertion : LinkedInsertion linked}
    (rows : LinkedRetainedRows linked) (conditions : RoundConditions insertion runtime)
    {old new : State World} {masks : List (Nat → Bool)} {cond : Operand} {yes no : Edge}
    (active : RoundActivation linked runtime old)
    (callers : RoundCallers insertion runtime masks old.stack new.stack)
    (same : StateAgreement (roundLayout linked.edit round.candidates.val) (insertion.maskAt active.start)
      masks old (withBudget new old.process.reds))
    (facts : active.registers insertion new.frame.regs)
    (retained : ¬ AtMovedInstruction active) (ordinary : ¬ AtReusedJump active)
    (oldReached : ProgramReachable runtime source old) (newReached : ProgramReachable runtime target new)
    (atSource : (source.blocks old.currentModule)[old.frame.point.pc]? = some (.control (.condBr cond yes no))) :
    RoundStep insertion runtime old new := by
  have valid := (empty_reference_handlers linked.lowerSource oldReached).1
  have localPoint : ssaLocalPoint source old = true := by simp [ssaLocalPoint, atSource, ssaLocalBlock, Spec.FullSsa.Block.isLocal]
  have sampleControl : withBudget new old.process.reds = {new with process := old.process} := by
    have processAt := same.process
    cases new
    exact congrArg (fun p => State.mk _ _ p) processAt
  by_cases selected : active.start = selectedEntry linked
  · obtain ⟨_, _, history⟩ := active.selected_run selected
    have moduleAt : old.currentModule = round.source.mod_atom.val := history.functionRun.inModule
    have moduleTarget : new.currentModule = round.result.mod_atom.val :=
      same.moduleAtom.trans (moduleAt.trans (congrArg UScalar.val linked.linkCode.moduleAtom).symm)
    have targetPc : new.frame.point.pc = roundLayout linked.edit round.candidates.val old.currentModule old.frame.point.pc :=
      congrArg Point.pc same.point
    obtain ⟨actual, sourceFound, place⟩ := linked.original.instruction_location
      (history.functionRun.inFunction linked.original.closed)
    have sourceAt : (source.blocks round.source.mod_atom.val)[old.frame.point.pc]? = some (.control (.condBr cond yes no)) :=
      by rwa [← moduleAt]
    have sameCode := Option.some.inj (sourceFound.symm.trans sourceAt)
    subst actual
    cases place with
    | instruction _ _ _ _ _ _ _ _ lowered => exact False.elim (lowered_instruction_shape lowered)
    | terminator row b parsed found address lowered =>
      have bound := (List.getElem?_eq_some_iff.mp found).1
      have isOrdinary : row ≠ round.preheader.val := by
        intro equal
        subst row
        obtain ⟨reused⟩ := round.reused_details (reference_term_supported linked.original) bound
        have actualBlock := Option.some.inj (found.symm.trans reused.atBlock)
        exact ordinary ⟨selected, reused, by simpa only [actualBlock] using address⟩
      have rowFits := bound.trans conditions.rowsFit
      let rowIndex : U32 := UScalar.ofNatCore (row % 2 ^ UScalarTy.U32.numBits) (Nat.mod_lt _ (by positivity))
      have exactRow : rowIndex.val = row := by
        simp only [rowIndex, UScalar.ofNatCore_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt rowFits]
      let before : SourcePoint round.source :=
        ⟨rowIndex, b, exactRow.symm ▸ found, b.instrs.val.length, Nat.le_refl _⟩
      have current : before.pc linked.edit.referenceBase = old.frame.point.pc := by
        simpa only [SourcePoint.pc, before, exactRow] using address.symm
      have keeps := active.retained_coordinate selected retained address
      obtain ⟨original, compiled, result, atResult, _, output, decoded, translated⟩ := rows.terminator found
      rw [linked.originalResolve] at lowered
      have sameTerm := Option.some.inj (decoded.symm.trans lowered)
      subst original
      obtain ⟨yes', no', exactOutput, arms⟩ := lowered_conditional_pair decoded translated
      have atTarget : (target.blocks new.currentModule)[new.frame.point.pc]? = some (.control (.condBr cond yes' no')) := by
        rw [moduleTarget, targetPc, moduleAt, address,
          rows.terminator_address conditions.instructionsFit conditions.rowsFit found atResult isOrdinary]
        simpa only [exactOutput] using output
      have operandReads : ∀ arg ∈ controlOperands (.condBr cond yes no),
          arg.read new.frame.regs = arg.read old.frame.regs := by
        intro arg operandMember
        have pending := (facts selected).pending
        rw [address] at pending
        rw [← linked.originalResolve] at lowered
        exact pending.terminator_read conditions.checked conditions.instructionsFit conditions.segmentsFit found lowered operandMember
      apply conditional_step atSource atTarget (operandReads cond (by simp [controlOperands]))
      intro pick sourceStep targetStep
      obtain ⟨dest, ids, arm, sourceEdge, targetEdge⟩ := arms pick
      let src := if pick then yes else no
      let dst := if pick then yes' else no'
      have cfg : linked.original.cfg.edge old.frame.point.pc src.target (src.arguments.map Prod.fst) := by
        apply ReferenceFunctionCode.actual_edge linked.original sourceAt
        cases pick <;> simp [src, referenceSuccessors, controlSuccessors]
      have readArgs : ∀ arg ∈ ids.map (operand linked.original.entry.params.val),
          arg.read new.frame.regs = arg.read old.frame.regs := by
        obtain ⟨_, _, arity, armShape⟩ := reference_edge_exists sourceEdge
        intro arg member
        apply operandReads
        have zipRight : src.arguments.map Prod.snd = ids.map (operand linked.original.entry.params.val) := by
          change src = _ at armShape
          rw [armShape]
          exact List.map_snd_zip (by simpa only [List.length_map] using arity.symm.le)
        have picked : src ∈ [yes, no] := by cases pick <;> simp [src]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨src, picked, zipRight.symm ▸ member⟩)
      apply active.take_selected_edge rows conditions selected callers same facts ordinary newReached valid localPoint []
        old.process current (by simpa only [before, exactRow] using keeps) (.inr arm)
        sourceEdge (by simpa only [before, exactRow] using targetEdge) readArgs cfg
      · simpa only [prepend_empty] using sourceStep
      · simpa only [prepend_empty] using targetStep.trans (congrArg (fun state => execEdge runtime state dst) sampleControl)
  · let move := roundLayout linked.edit round.candidates.val old.currentModule
    let relocate (arm : Edge) : Edge := ⟨move arm.target, arm.arguments⟩
    have compiled := active.unchanged_instruction conditions same selected atSource
    rewriteConditional at compiled
    simp only [identity_arguments] at compiled
    have targetAt : (target.blocks new.currentModule)[new.frame.point.pc]? =
        some (.control (.condBr cond (relocate yes) (relocate no))) := compiled
    apply conditional_step atSource targetAt (active.unchanged_read same selected cond)
    intro pick sourceStep targetStep
    let arm := if pick then yes else no
    let params := arm.arguments.map Prod.fst
    let args := arm.arguments.map Prod.snd
    have width : params.length = args.length := by simp [params, args]
    have bindings : params.zip args = arm.arguments := zip_projections _
    have newArm : (if pick then relocate yes else relocate no) = ⟨move arm.target, params.zip args⟩ := by
      rw [bindings]
      cases pick <;> rfl
    apply active.take_ordinary_edge conditions callers same facts valid localPoint [] old.process arm.target params args
      width (fun arg _ => active.unchanged_read same selected arg)
    · simpa only [bindings, prepend_empty] using sourceStep
    · rw [newArm] at targetStep
      simpa only [prepend_empty] using targetStep.trans (congrArg (fun state => execEdge runtime state _) sampleControl)
    · exact fun equal => (selected equal).elim

end BeamcProofs.Opt.FullPassSound.Licm
