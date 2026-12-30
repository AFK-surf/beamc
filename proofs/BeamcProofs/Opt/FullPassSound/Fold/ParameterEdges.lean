import BeamcProofs.Opt.FullPassSound.Fold.ParameterOrigin
import BeamcProofs.Opt.FullPassSound.Fold.ExecutablePath
import BeamcProofs.Opt.FullPassSound.Dce.Liveness
import BeamcProofs.Opt.FullPassSound.Licm.Forwarding

namespace BeamcProofs.Opt.FullPassSound.Fold

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (termTargets)
open Spec FullMachine FullSsa Extracted Gvn
open CoreToFullSsa (blockPc edge operand slot)
open Licm (SourcePoint reference_edge_exists)

variable {program : Program} {f : ssa.SsaFunction} {base : Nat}
  {code : ReferenceFunctionCode program f base} {runtime : Runtime World}
  {before after : State World} {row : U32} {block : ssa.SsaBlock} {writes : List Nat}

private theorem selected_edge_operand {args : List ssa.ValId} {selected : Edge}
    {id : ssa.ValId} (lowered : edge f base code.entry.params.val row args = some selected)
    (member : id ∈ args) :
    operand code.entry.params.val id ∈ selected.arguments.map Prod.snd := by
  obtain ⟨target, _, width, layout⟩ := reference_edge_exists lowered
  rw [layout]
  change _ ∈ ((target.params.val.map (slot code.entry.params.val)).zip
    (args.map (operand code.entry.params.val))).map Prod.snd
  rw [List.map_snd_zip (by simpa only [List.length_map] using width.symm.le)]
  exact List.mem_map_of_mem member

/-- The reference execution determines the exact CoreSSA arm, including
when the two arms share a destination but carry different arguments. -/
private theorem selected_parameter_edge (origin : SourcePoint f)
    (inModule : before.currentModule = f.mod_atom.val)
    (pc : before.frame.point.pc = blockPc f base origin.row.val + origin.block.instrs.val.length)
    (onTarget : f.blocks.val[row.val]? = some block)
    (arrival : after.frame.point.pc = blockPc f base row.val)
    (normal : row ∈ termTargets origin.block.term)
    (takes : ReferenceTransfer runtime program before after writes) :
    ∃ arm arguments selected trace term,
      (arm, row, arguments) ∈ Dce.referenceArms origin.block.term ∧
      CoreToFullSsa.edge f base code.entry.params.val row arguments.val = some selected ∧
      execEdge runtime before selected = .next trace after ∧
      CoreToFullSsa.term f base code.entry.params.val code.resolve origin.block.term code.link = some term ∧
      (∀ id ∈ arguments.val, operand code.entry.params.val id ∈ controlOperands term) ∧
      (∀ {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId},
        origin.block.term = .Branch cond yes ys no ns →
        ∃ value : Bool, arm = (if value then opt.ir.ARM_THEN else opt.ir.ARM_ELSE) ∧
          (operand code.entry.params.val cond).read before.frame.regs = some (.bool value)) := by
  obtain ⟨term, placed, translated⟩ := code.terminator_at origin.atRow
  have atBlock : (program.blocks before.currentModule)[before.frame.point.pc]? = some (.control term) := by
    rw [inModule, pc]
    exact placed
  cases source : origin.block.term
  case Jump dest arguments =>
    have same : row = dest := by simpa [source, termTargets] using normal
    subst dest
    have derived := translated
    simp only [source, CoreToFullSsa.term] at translated
    obtain ⟨selected, lowered, chosen⟩ := Option.bind_eq_some_iff.mp translated
    cases Option.some.inj chosen
    obtain ⟨trace, _, actual⟩ := takes.localStepAt atBlock rfl
    have full := (scopedStep_next.mp actual).1
    rw [FullSsa.step, atBlock] at full
    refine ⟨opt.ir.ARM_JUMP, arguments, selected, trace, _, by simp [Dce.referenceArms], lowered, full,
      (by simpa only [source] using derived), ?_, fun different => by cases different⟩
    intro id member
    have selectedRead := selected_edge_operand lowered member
    simp [controlOperands, selectedRead]
  case Branch cond yes ys no ns =>
    have derived := translated
    rw [source] at translated
    obtain ⟨left, right, leftCode, rightCode, form⟩ := lower_reference_branch translated
    subst term
    obtain ⟨trace, _, actual⟩ := takes.localStepAt atBlock rfl
    have ran := (scopedStep_next.mp actual).1
    rw [FullSsa.step, atBlock] at ran
    change execTerm runtime program before
      (.condBr (operand code.entry.params.val cond) left right) = .next trace after at ran
    obtain ⟨value, read⟩ : ∃ value : Bool,
        (operand code.entry.params.val cond).read before.frame.regs = some (.bool value) := by
      cases tested : (operand code.entry.params.val cond).read before.frame.regs with
      | none => simp [execTerm, tested] at ran
      | some observed =>
        cases observed <;> try (simp [execTerm, tested] at ran; done)
        exact ⟨_, rfl⟩
    let destination : U32 := if value then yes else no
    let arguments := if value then ys else ns
    let arm : U32 := if value then opt.ir.ARM_THEN else opt.ir.ARM_ELSE
    let selected := if value then left else right
    have lowered : CoreToFullSsa.edge f base code.entry.params.val destination arguments.val = some selected := by
      cases value <;> first | exact leftCode | exact rightCode
    have taken : execEdge runtime before selected = .next trace after := by
      simpa only [execTerm, read, selected] using ran
    obtain ⟨target, atDest, _, compiledEdge⟩ := reference_edge_exists lowered
    have lands := exec_edge_lands taken
    have equal : SourcePoint.pc base ⟨row, block, onTarget, 0, Nat.zero_le _⟩ =
        SourcePoint.pc base ⟨destination, target, atDest, 0, Nat.zero_le _⟩ := by
      simp only [SourcePoint.pc, Nat.add_zero]
      rw [← arrival, lands, compiledEdge]
    have same : row = destination := congrArg SourcePoint.row (SourcePoint.pc_injective equal)
    refine ⟨arm, arguments, selected, trace, _, ?_, same.symm ▸ lowered, taken, (by simpa only [source] using derived), ?_, ?_⟩
    · rw [same]
      cases value <;> simp [Dce.referenceArms, destination, arguments, arm]
    · intro id member
      cases value
      · have selectedRead := selected_edge_operand rightCode member
        simp [controlOperands, selectedRead]
      · have selectedRead := selected_edge_operand leftCode member
        simp [controlOperands, selectedRead]
    · intro c y n yargs nargs original
      cases original
      exact ⟨value, rfl, read⟩
  case Switch => rw [source] at translated; cases translated
  all_goals simp [source, termTargets] at normal

theorem argument_read_at {α β : Type} {evaluate : α → Option β} {inputs : List α} {values : List β}
    {col : Nat} {input : α} {value : β}
    (reads : inputs.mapM evaluate = some values) (atInput : inputs[col]? = some input)
    (atValue : values[col]? = some value) :
    evaluate input = some value := by
  induction inputs generalizing values col with
  | nil => simp at atInput
  | cons first rest ih =>
    simp only [List.mapM_cons] at reads
    cases firstRead : evaluate first with
    | none => simp [firstRead] at reads
    | some firstValue =>
      cases laterRead : rest.mapM evaluate with
      | none => simp [firstRead, laterRead] at reads
      | some later =>
        have same : firstValue :: later = values := by simpa [firstRead, laterRead] using reads
        subst values
        cases col with
        | zero =>
          cases Option.some.inj atInput
          cases Option.some.inj atValue
          exact firstRead
        | succ n => exact ih laterRead atInput atValue

private theorem parameter_read_at {before after : RegFile} {slots : List Nat} {values : List FullVal}
    {column dest : Nat} {result : FullVal}
    (writes : before.writeMany slots values = some after)
    (distinct : slots.Nodup) (located : slots[column]? = some dest) (atValue : values[column]? = some result) :
    after dest = some result := by
  induction slots generalizing before values column with
  | nil => simp at located
  | cons first rest ih =>
    cases values with
    | nil => simp at atValue
    | cons value others =>
      change (before.write first value).writeMany rest others = some after at writes
      cases column with
      | zero =>
        have sameDest : first = dest := Option.some.inj located
        have sameValue : value = result := Option.some.inj atValue
        subst dest result
        rw [(RegisterEffect.writeMany writes).unchanged first (List.nodup_cons.mp distinct).1]
        simp [RegFile.write]
      | succ n => exact ih writes (List.nodup_cons.mp distinct).2 located atValue

/-- An actual parameter write copies the same argument chosen by the
production arm-indexed lookup. The old register file supplies all inputs
before any destination register is written. -/
theorem reference_parameter_input {origin : SourcePoint f}
    {k : Usize} {param : ssa.ValId} {value : FullVal}
    (verified : ssa.verify.verify_code f = ok 0#u8)
    (codeFit : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ g, ssa.verify.build_segments f = ok g → g.slist.val.length < 2 ^ 32)
    (inModule : before.currentModule = f.mod_atom.val)
    (pc : before.frame.point.pc = blockPc f base origin.row.val + origin.block.instrs.val.length)
    (atRow : f.blocks.val[row.val]? = some block)
    (arrival : after.frame.point.pc = blockPc f base row.val)
    (normal : row ∈ termTargets origin.block.term)
    (takes : ReferenceTransfer runtime program before after writes)
    (atParam : block.params.val[k.val]? = some param)
    (stored : after.frame.regs (slot code.entry.params.val param) = some value) :
    ∃ arm arguments input,
      (arm, row, arguments) ∈ Dce.referenceArms origin.block.term ∧
      opt.rewrite.edge_arg f origin.row arm k = ok (some input) ∧
      arguments.val[k.val]? = some input ∧
      (operand code.entry.params.val input).read before.frame.regs = some value ∧
      ReferenceValueInScope code input before.frame.point.pc ∧
      (∀ {cond yes no : U32} {ys ns : alloc.vec.Vec ssa.ValId},
        origin.block.term = .Branch cond yes ys no ns →
        ∃ taken : Bool, arm = (if taken then opt.ir.ARM_THEN else opt.ir.ARM_ELSE) ∧
          (operand code.entry.params.val cond).read before.frame.regs = some (.bool taken)) := by
  obtain ⟨arm, arguments, selected, trace, term, listed, translated, executed, compiled, used, taken⟩ :=
    selected_parameter_edge origin inModule pc atRow arrival normal takes
  obtain ⟨destination, atDest, width, layout⟩ := reference_edge_exists translated
  cases Option.some.inj (atDest.symm.trans atRow)
  rw [layout] at executed
  have sameWidth : (block.params.val.map (slot code.entry.params.val)).length =
      (arguments.val.map (operand code.entry.params.val)).length := by
    simpa only [List.length_map] using width
  rcases Licm.corresponding_branch runtime (old := before) (new := before)
      (sourcePc := blockPc f base row.val) (targetPc := blockPc f base row.val)
      sameWidth sameWidth (fun _ _ => rfl) with ⟨_, stuck, _⟩ |
    ⟨values, trace', _, stepped, _, written, _, read, _, assigned, _, goes, _, _, _, frame, _⟩
  · rw [stuck] at executed
    cases executed
  · have sameStep := (TracedStep.next.inj (executed.symm.trans goes)).2
    have widthValues := (List.mapM_eq_some_iff_forall₂.mp read).length_eq
    rw [List.length_map] at widthValues
    have inside := (List.getElem?_eq_some_iff.mp atParam).1
    have inArgs : k.val < arguments.val.length := width ▸ inside
    have inValues : k.val < values.length := widthValues ▸ inArgs
    let input := arguments.val[k.val]
    let readValue := values[k.val]
    have atInput : arguments.val[k.val]? = some input := List.getElem?_eq_getElem inArgs
    have atValue : values[k.val]? = some readValue := List.getElem?_eq_getElem inValues
    have argument : (arguments.val.map (operand code.entry.params.val))[k.val]? =
        some (operand code.entry.params.val input) := by
      rw [List.getElem?_map, atInput, Option.map_some]
    have addressed : (block.params.val.map (slot code.entry.params.val))[k.val]? =
        some (slot code.entry.params.val param) := by
      rw [List.getElem?_map, atParam, Option.map_some]
    have unique := verified_unique_destinations (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit
    have noDuplicate := (List.nodup_flatMap.mp unique).1 _ (List.mem_of_getElem? atRow)
    have params : block.params.val.Nodup := (List.nodup_append.mp noDuplicate).1
    have noOverlap := params.map (CoreToFullSsa.slot_injective code.entry.params.val)
    have result := parameter_read_at assigned noOverlap addressed atValue
    have sameRegs : after.frame.regs = written := by rw [sameStep, frame]; rfl
    rw [sameRegs] at stored
    have sameValue := Option.some.inj (result.symm.trans stored)
    have scope := code.terminator_reads_scope (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify verified) codeFit edgesFit origin.atRow compiled
      (used input (List.mem_of_getElem? atInput))
    rw [← pc] at scope
    exact ⟨arm, arguments, input, listed, Dce.edge_arg_at origin.atRow listed atInput,
      atInput, sameValue ▸ argument_read_at read argument atValue, scope, taken⟩

end BeamcProofs.Opt.FullPassSound.Fold
