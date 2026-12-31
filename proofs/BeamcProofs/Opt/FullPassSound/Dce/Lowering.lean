import BeamcProofs.Opt.FullPassSound.Dce.Bindings
import BeamcProofs.Opt.FullPassSound.Dce.ModuleLayout
import BeamcProofs.Opt.FullPassSound.Gvn.LoweringSubstitution

namespace BeamcProofs.Opt.FullPassSound.Dce

open Aeneas Aeneas.Std
open BeamcCore.Opt
open BeamcProofs.Ssa (edgeOf termTargets)
open Spec FullMachine FullSsa
open Extracted.CoreToFullSsa (Link blockPc edge operand)
open Gvn (ReferenceLinkRelocation referenceContinuation successful_instruction_continuation)

local elab "referenceLowering%" helper:ident : term => do
  let mod := `BeamcProofs.Opt.Extracted.CoreToFullSsa
  Lean.mkConstWithLevelParams (Lean.mkPrivateNameCore mod (mod.append helper.getId))

/-- The original empty failure rows stay empty after parameter compaction. -/
private theorem relocated_continuation {source target : ssa.SsaFunction}
    (selection : Selection source target) (layout : Nat → Nat)
    {base relocated : Nat} {destination : Option ssa.BlockId} {existing : Option Nat}
    (old : referenceContinuation source base destination = some existing)
    (position : ∀ row < source.blocks.val.length,
      blockPc target relocated row = layout (blockPc source base row)) :
    referenceContinuation target relocated destination = some (existing.map layout) := by
  cases destination with
  | none =>
    have none := Option.some.inj old
    subst existing
    rfl
  | some dest =>
    unfold referenceContinuation at old ⊢
    change (do
      let row ← source.blocks.val[dest.val]?
      if row.params.val.isEmpty then some (some (blockPc source base dest.val)) else none) =
        some existing at old
    cases before : source.blocks.val[dest.val]? with
    | none => rw [before] at old; cases old
    | some row =>
      rw [before] at old
      change (if row.params.val.isEmpty then _ else _) = _ at old
      split at old
      · rename_i hasNoParams
        have empty : row.params.val = [] := List.isEmpty_iff.mp hasNoParams
        obtain ⟨next, nextAt, _, params⟩ := selection.row before
        have stillEmpty : next.params.val = [] := by rw [params, empty]; simp
        have found := Option.some.inj old
        subst existing
        change (do
          let row ← target.blocks.val[dest.val]?
          if row.params.val.isEmpty then some (some (blockPc target relocated dest.val)) else none) = _
        rw [nextAt]
        change (if next.params.val.isEmpty then _ else _) = _
        simp only [stillEmpty, List.isEmpty_nil, ite_true, Option.map_some,
          position dest.val (List.getElem?_eq_some_iff.mp before).1]
      · cases old

theorem DceExecution.linkRelocation {input optimized : ssa.SsaProgram} {index : Usize}
    (run : DceExecution input optimized index) (preserves : checkClosureDeclarations input optimized = true) :
    ReferenceLinkRelocation run.edit.pcLayout run.original run.updated
      (Extracted.CoreToFullSsa.programLink (funIndex := none) input) (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized) := by
  refine ⟨run.edit.header.modAtom, run.edit.linked_callee, run.edit.linked_export_ids, ?_,
    run.edit.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  · rw [run.linked_closures preserves]
    exact run.edit.pcLayout.closure_signatures _

theorem DceExecution.retained_lowering {input optimized : ssa.SsaProgram} {index : Usize}
    (run : DceExecution input optimized index) (preserves : checkClosureDeclarations input optimized = true)
    {entry : List ssa.ValId} {instruction : ssa.SsaInstr} {block : Block}
    (lowered : Extracted.CoreToFullSsa.instr run.original run.edit.referenceBase entry instruction
      (Extracted.CoreToFullSsa.programLink (funIndex := none) input) = some block) :
    Extracted.CoreToFullSsa.instr run.updated run.edit.referenceBase entry instruction
      (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized) =
      some (rewriteBlock (run.edit.pcLayout run.original.mod_atom.val) id block) := by
  obtain ⟨exit, found⟩ := successful_instruction_continuation lowered
  have stays := relocated_continuation run.selection (run.edit.pcLayout run.original.mod_atom.val) found
    (FunctionPlacement.block_location (.selected (run := run.edit.replacement)))
  have translated := (run.linkRelocation preserves).instruction entry instruction
    (by rw [run.selection.header]) (by
    rw [found, Option.map_some]
    exact stays)
  simpa only [lowered, Option.map_some] using translated

/-- Compaction rewrites the address and the parameter bindings of a normal edge. -/
def filterEdge (layout : Nat → Nat) (live : Nat → Bool) (before : Edge) : Edge :=
  ⟨layout before.target, before.arguments.filter (fun pair => live pair.1)⟩

/-- DCE changes normal branch bindings and relocates every retained control point. -/
def filterBlock (layout : Nat → Nat) (live : Nat → Bool) (before : Block) : Block :=
  match before with
  | .control (.condBr cond yes no) => .control (.condBr cond (filterEdge layout live yes) (filterEdge layout live no))
  | other => rewriteBlock layout id other

private theorem lower_arm {input optimized : ssa.SsaProgram} {index : Usize}
    (run : DceExecution input optimized index)
    (fit : run.original.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ run.original.blocks.val, noSwitch block.term)
    {row : Nat} {source target : ssa.SsaBlock}
    (atSource : run.original.blocks.val[row]? = some source)
    (atTarget : run.updated.blocks.val[row]? = some target)
    {arm : U32} {dest : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (listed : (arm, dest, args) ∈ referenceArms source.term)
    {entry : List ssa.ValId} {old : Edge} {rewritten : List ssa.ValId}
    (lowered : edge run.original run.edit.referenceBase entry dest args.val = some old)
    (selected : armArguments target.term arm = some rewritten) :
    edge run.updated run.edit.referenceBase entry dest rewritten =
      some (filterEdge (run.edit.pcLayout run.original.mod_atom.val) (liveSlot run.selection.live entry) old) := by
  cases found : run.original.blocks.val[dest.val]? with
  | none =>
    simp only [edge, found] at lowered
    cases lowered
  | some rowBlock =>
    let query : NormalArm run.original := ⟨row, source, atSource, arm, dest, args,
      listed, rowBlock, found⟩
    have targetArgs : argumentsAt run.updated.blocks query.pred query.arm = some rewritten := by
      simpa only [argumentsAt, query, atTarget, Option.bind_some] using selected
    have step := lower_filtered_edge run.selection fit supported query
      (relocated := run.edit.referenceBase) lowered targetArgs
    have place := FunctionPlacement.block_location (.selected (run := run.edit.replacement)) dest.val
      (List.getElem?_eq_some_iff.mp found).1
    have sourcePc : old.target = blockPc run.original run.edit.referenceBase dest.val := by
      simp only [edge, found] at lowered
      change (if rowBlock.params.val.length = args.val.length then some _ else none) = _ at lowered
      split at lowered
      · exact congrArg Edge.target (Option.some.inj lowered).symm
      · cases lowered
    have moved : blockPc run.updated run.edit.referenceBase dest.val =
        run.edit.pcLayout run.original.mod_atom.val
          (blockPc run.original run.edit.referenceBase dest.val) := place
    rw [filterEdge, sourcePc, ← moved]
    exact step

private theorem unchanged_nonbranch {before after : ssa.SsaTerm}
    (shape : termShape after = termShape before) (exits : termTargets before = []) :
    after = before := by
  cases before <;> cases after <;> simp [termTargets, termShape] at exits shape ⊢ <;>
    exact shape

def loweredExit (layout : Nat → Nat) (live : Nat → Bool)
    (term : ssa.SsaTerm) (block : Term) : Block :=
  if termTargets term = [] then rewriteBlock layout id (.control block)
  else filterBlock layout live (.control block)

theorem normal_jump_lowering {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {dest : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    {link : Link} {old : Term}
    (lowered : Extracted.CoreToFullSsa.term f base entry (fun _ => none) (.Jump dest args) link = some old) :
    ∃ jump, edge f base entry dest args.val = some jump ∧
      old = .condBr (.constant (.bool true)) jump jump := by
  cases read : edge f base entry dest args.val with
  | none => simp [Extracted.CoreToFullSsa.term, read] at lowered
  | some jump =>
    refine ⟨jump, rfl, ?_⟩
    simpa [Extracted.CoreToFullSsa.term, read] using lowered.symm

theorem normal_branch_lowering {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {cond : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : alloc.vec.Vec ssa.ValId} {link : Link} {old : Term}
    (lowered : Extracted.CoreToFullSsa.term f base entry (fun _ => none) (.Branch cond yes ys no ns) link =
      some old) :
    ∃ trueEdge falseEdge, edge f base entry yes ys.val = some trueEdge ∧
      edge f base entry no ns.val = some falseEdge ∧
      old = .condBr (operand entry cond) trueEdge falseEdge := by
  cases first : edge f base entry yes ys.val with
  | none => simp [Extracted.CoreToFullSsa.term, first] at lowered
  | some trueEdge =>
    cases second : edge f base entry no ns.val with
    | none => simp [Extracted.CoreToFullSsa.term, first, second] at lowered
    | some falseEdge =>
      refine ⟨trueEdge, falseEdge, rfl, rfl, ?_⟩
      simpa [Extracted.CoreToFullSsa.term, first, second] using lowered.symm

theorem DceExecution.terminator_lowering {input optimized : ssa.SsaProgram} {index : Usize}
    (run : DceExecution input optimized index) (preserves : checkClosureDeclarations input optimized = true)
    (fit : run.original.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ run.original.blocks.val, noSwitch block.term)
    {row : Nat} {source target : ssa.SsaBlock} {entry : List ssa.ValId} {old : Term}
    (atSource : run.original.blocks.val[row]? = some source)
    (atTarget : run.updated.blocks.val[row]? = some target)
    (lowered : Extracted.CoreToFullSsa.term run.original run.edit.referenceBase entry (fun _ => none)
      source.term (Extracted.CoreToFullSsa.programLink (funIndex := none) input) = some old) :
    (Extracted.CoreToFullSsa.term run.updated run.edit.referenceBase entry (fun _ => none)
      target.term (Extracted.CoreToFullSsa.programLink (funIndex := none) optimized)).map Block.control =
      some (loweredExit (run.edit.pcLayout run.original.mod_atom.val)
        (liveSlot run.selection.live entry) source.term old) := by
  have rows := (parameter_sweep run.selection fit supported).1
  have shape : termShape target.term = termShape source.term := by
    have terms := congrArg (fun terms : List ssa.SsaTerm => terms[row]?) rows
    simpa only [shapes, List.getElem?_map, atSource, atTarget, Option.map_some, Function.comp_apply,
      Option.some.injEq] using terms
  by_cases exits : termTargets source.term = []
  · rw [unchanged_nonbranch shape exits, (run.linkRelocation preserves).exit _ _ exits, lowered]
    simp only [Option.map_some, loweredExit, ite_eq_left exits]
  · cases sourceTerm : source.term with
    | Jump dest args =>
      rw [sourceTerm] at lowered shape
      obtain ⟨jump, sourceEdge, rfl⟩ := normal_jump_lowering lowered
      cases targetTerm : target.term <;> simp [targetTerm, termShape] at shape
      case Jump destination newArgs =>
        subst destination
        have targetEdge := lower_arm run fit supported atSource atTarget
          (arm := opt.ir.ARM_JUMP) (dest := dest) (args := args)
          (by simp [sourceTerm, referenceArms]) sourceEdge
          (rewritten := newArgs.val) (by simp [targetTerm, armArguments])
        simp [Extracted.CoreToFullSsa.term, loweredExit, termTargets,
          targetEdge, filterBlock]
    | Branch cond yes ys no ns =>
      rw [sourceTerm] at lowered shape
      obtain ⟨trueEdge, falseEdge, choseTrue, choseFalse, rfl⟩ := normal_branch_lowering lowered
      cases targetTerm : target.term <;> simp [targetTerm, termShape] at shape
      case Branch condition thenTarget thenArgs elseTarget elseArgs =>
        obtain ⟨condEq, yesEq, noEq⟩ := shape
        subst condition thenTarget elseTarget
        have thenEdge := lower_arm run fit supported atSource atTarget
          (arm := opt.ir.ARM_THEN) (dest := yes) (args := ys)
          (by simp [sourceTerm, referenceArms]) choseTrue
          (rewritten := thenArgs.val) (by simp [targetTerm, armArguments])
        have distinct : opt.ir.ARM_ELSE ≠ opt.ir.ARM_THEN := by simp [opt.ir.ARM_ELSE, opt.ir.ARM_THEN, ssa.TERM_ARM_ELSE, ssa.TERM_ARM_THEN]
        have elseEdge := lower_arm run fit supported atSource atTarget
          (arm := opt.ir.ARM_ELSE) (dest := no) (args := ns)
          (by simp [sourceTerm, referenceArms]) choseFalse
          (rewritten := elseArgs.val) (by simp [targetTerm, armArguments, distinct])
        simp [Extracted.CoreToFullSsa.term, loweredExit, termTargets,
          thenEdge, elseEdge, filterBlock]
    | Switch _ _ _ _ _ =>
      have noSwitch := supported source (List.mem_of_getElem? atSource)
      rw [sourceTerm] at noSwitch
      exact noSwitch.elim
    | _ => simp [sourceTerm, termTargets] at exits

end BeamcProofs.Opt.FullPassSound.Dce
