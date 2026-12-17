import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.Extracted.MergeBlocksAbsorbed
import BeamcProofs.Opt.Extracted.MergeBlocksLive
import BeamcProofs.Opt.FullPassSound.Dce.EdgeExecution
/-
  The code of `f_A` at each PC of `f`.

  Every instruction and every terminator of `f_A` lowers to the lowered code
  of `f` with its operands resolved. The one exception is the `Jump` into an
  absorbed row: it keeps its target and drops every argument, which only
  writes parameters of that row.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot operand)
open BeamcProofs.Ssa (bind_eq_ok)

/-- The slots of absorbed parameters, which `f_A` never writes. -/
def absorbedSlot (f : ssa.SsaFunction) (chains : Nat → List Nat) (entry : List ssa.ValId) (s : Nat) : Prop :=
  ∃ p, AbsorbedParam f chains p ∧ slot entry p = s

open Classical in
noncomputable def absorbedMask (f : ssa.SsaFunction) (chains : Nat → List Nat) (entry : List ssa.ValId)
    (s : Nat) : Bool :=
  decide (absorbedSlot f chains entry s)

/-- The terminator ends in the `Jump` into an absorbed row. -/
def jumpsAbsorbed (chains : Nat → List Nat) : ssa.SsaTerm → Bool
  | .Jump target _ => absorbed chains target.val
  | _ => false

section Code

variable {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction} {chains : Nat → List Nat}
  {resolved : Slice ssa.ValId} {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
  {sourceAt : input.functions.val[fi.val]? = some f} {sameHeader : fs = { f with blocks := fs.blocks }}
  {rewritten : RewrittenBlocks resolved f.blocks fs.blocks} {source target : Program}

local notation "mergeEdit" => absorbedEdit (chains := chains) sourceAt sameHeader rewritten

/-- An instruction of `f_A` is the lowered instruction of `f` with its
operands resolved. -/
theorem absorbed_code_instruction (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?)
    (code : ReferenceEditCode mergeEdit source target)
    {row column : Nat} {blk : ssa.SsaBlock} {i : ssa.SsaInstr} {body : Block}
    (atRow : f.blocks.val[row]? = some blk) (atInstr : blk.instrs.val[column]? = some i)
    (lowered : CoreToFullSsa.instr f (mergeEdit).referenceBase code.original.entry.params.val i
      code.original.link = some body) :
    (target.blocks f.mod_atom.val)[(mergeEdit).pcLayout f.mod_atom.val
        (blockPc f (mergeEdit).referenceBase row + column)]? =
      some (rewriteBlock ((mergeEdit).pcLayout f.mod_atom.val)
        (rewriteReferenceOperand code.original.entry.params.val resolved) body) := by
  obtain ⟨out, _, same, atA⟩ := absorbed_row (chains := chains) rewritten atRow
  have outInstr : (dropBlock chains row out).instrs.val[column]? = some (substInstr resolved i) := by
    simp only [dropBlock, RewrittenInstructions.map_eq same.code, List.getElem?_map, atInstr, Option.map_some]
  obtain ⟨actual, read, compiled⟩ := code.updated.instruction_at atA outInstr
  rw [code.entryParams, code.updatedLink] at compiled
  rw [code.originalLink] at lowered
  have moved := absorbed_link_relocation (chains := chains) sourceAt sameHeader rewritten
  have identity : (mergeEdit).pcLayout f.mod_atom.val = id := funext (FunctionEdit.pcLayout_all mergeEdit rfl _)
  have types : (absorbedFunction chains fs).val_types = f.val_types := by
    change fs.val_types = f.val_types
    rw [sameHeader]
  have relocated := absorbed_instruction_lowering held counted rewritten types moved identity atRow atInstr
    (substInstr_spec resolved i) (mergeEdit).referenceBase code.original.entry.params.val
  rw [lower_instruction_substitution (substInstr_spec resolved i) typed, lowered, Option.map_some,
    Option.map_some] at relocated
  have correct := Option.some.inj (compiled.symm.trans relocated)
  rw [rewriteBlock_comp] at correct
  have shaped : actual = rewriteBlock ((mergeEdit).pcLayout f.mod_atom.val)
      (rewriteReferenceOperand code.original.entry.params.val resolved) body := correct
  have place : (mergeEdit).pcLayout f.mod_atom.val (blockPc f (mergeEdit).referenceBase row + column) =
      blockPc (absorbedFunction chains fs) (mergeEdit).referenceBase row + column := by
    rw [identity, absorbed_blockPc rewritten]
    rfl
  rw [place, ← shaped]
  have moduleAt : (absorbedFunction chains fs).mod_atom = f.mod_atom := (mergeEdit).header.modAtom
  rw [← moduleAt]
  exact read

/-- The terminator of `f_A` is the lowered terminator of `f` with its
operands resolved, except that the `Jump` into an absorbed row drops all its
arguments. -/
theorem absorbed_code_terminator (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds)
    (code : ReferenceEditCode mergeEdit source target)
    {row : Nat} {blk : ssa.SsaBlock} {old : Term} (atRow : f.blocks.val[row]? = some blk)
    (lowered : CoreToFullSsa.term f (mergeEdit).referenceBase code.original.entry.params.val code.original.resolve
      blk.term code.original.link = some old) :
    (target.blocks f.mod_atom.val)[(mergeEdit).pcLayout f.mod_atom.val
        (blockPc f (mergeEdit).referenceBase row + blk.instrs.val.length)]? =
      some (if jumpsAbsorbed chains blk.term then
          Dce.filterBlock ((mergeEdit).pcLayout f.mod_atom.val)
            (fun s => !absorbedMask f chains code.original.entry.params.val s) (.control old)
        else rewriteBlock ((mergeEdit).pcLayout f.mod_atom.val)
          (rewriteReferenceOperand code.original.entry.params.val resolved) (.control old)) := by
  let entry := code.original.entry.params.val
  let base := (mergeEdit).referenceBase
  obtain ⟨out, _, same, atA⟩ := absorbed_row (chains := chains) rewritten atRow
  obtain ⟨actual, read, compiled⟩ := code.updated.terminator_at atA
  rw [code.entryParams, code.updatedLink, code.updatedResolve] at compiled
  rw [code.originalLink, code.originalResolve] at lowered
  have moved := absorbed_link_relocation (chains := chains) sourceAt sameHeader rewritten
  have identity : (mergeEdit).pcLayout f.mod_atom.val = id := funext (FunctionEdit.pcLayout_all mergeEdit rfl _)
  have widthSame : (dropBlock chains row out).instrs.val.length = blk.instrs.val.length := same.code.1
  have place : (mergeEdit).pcLayout f.mod_atom.val (blockPc f base row + blk.instrs.val.length) =
      blockPc (absorbedFunction chains fs) base row + (dropBlock chains row out).instrs.val.length := by
    rw [identity, absorbed_blockPc rewritten, widthSame]
    rfl
  have moduleAt : (absorbedFunction chains fs).mod_atom = f.mod_atom := (mergeEdit).header.modAtom
  have read' : (target.blocks (absorbedFunction chains fs).mod_atom.val)[blockPc (absorbedFunction chains fs)
      base row + (dropBlock chains row out).instrs.val.length]? = some (Block.control actual) := read
  rw [place, ← moduleAt, read']
  congr 1
  have substituted := lower_terminator_substitution (f := f) (base := base) (entry := entry)
    (localEntry := fun _ => none) (link := CoreToFullSsa.programLink (funIndex := none) input) same.term
  rw [lowered] at substituted
  obtain ⟨mid, midLowered⟩ : ∃ mid, CoreToFullSsa.term f base entry (fun _ => none) out.term
      (CoreToFullSsa.programLink (funIndex := none) input) = some mid := by
    cases h : CoreToFullSsa.term f base entry (fun _ => none) out.term (CoreToFullSsa.programLink (funIndex := none) input) with
    | none => rw [h] at substituted; cases substituted
    | some mid => exact ⟨mid, rfl⟩
  simp only [midLowered, Option.map_some, Option.some.injEq] at substituted
  have edges (d : ssa.BlockId) (keep : d.val < f.blocks.val.length → absorbed chains d.val = false)
      (args : List ssa.ValId) :
      CoreToFullSsa.edge (absorbedFunction chains fs) base entry d args = CoreToFullSsa.edge f base entry d args :=
    edge_congr (absorbed_params rewritten keep) (absorbed_blockPc rewritten base d.val)
  change CoreToFullSsa.term (absorbedFunction chains fs) base entry (fun _ => none)
    (dropTerm chains out.term) (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs)) = some actual
    at compiled
  have kept (d : ssa.BlockId) (notJump : ∀ target args, blk.term = .Jump target args → target.val ≠ d.val)
      (arm : d.val ∈ MergeBlocksPreds.armTargets blk.term) :
      d.val < f.blocks.val.length → absorbed chains d.val = false := by
    intro inside
    cases gone : absorbed chains d.val
    · rfl
    obtain ⟨target', args', jump, named⟩ := held.arm_absorbed counted atRow arm inside gone
    exact (notJump target' args' jump named).elim
  have sameTerm := same.term
  have layoutId : (mergeEdit).pcLayout (absorbedFunction chains fs).mod_atom.val = id :=
    funext (FunctionEdit.pcLayout_all mergeEdit rfl _)
  cases hT : blk.term with
  | Jump d args =>
    rw [hT] at sameTerm lowered
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at sameTerm
    obtain ⟨args', _, sameTerm⟩ := (bind_eq_ok _ _ _).mp sameTerm
    have outIs : out.term = .Jump d { slice := args' } := (Result.ok_injective sameTerm).symm
    obtain ⟨e, eLowered, rfl⟩ := Dce.normal_jump_lowering lowered
    rw [outIs] at compiled midLowered
    by_cases gone : absorbed chains d.val = true
    · have dInside : d.val < f.blocks.val.length := by
        by_contra outside
        have missing : f.blocks.val[d.val]? = none := List.getElem?_eq_none (Nat.le_of_not_lt outside)
        simp [CoreToFullSsa.edge, missing] at eLowered
      obtain ⟨blkD, atD⟩ : ∃ blkD, f.blocks.val[d.val]? = some blkD := ⟨_, List.getElem?_eq_getElem dInside⟩
      obtain ⟨outD, _, sameD, atAD⟩ := absorbed_row (chains := chains) rewritten atD
      simp only [dropTerm, gone, ite_true, CoreToFullSsa.term, CoreToFullSsa.edge, atAD, dropBlock] at compiled
      simp at compiled
      subst compiled
      simp only [jumpsAbsorbed, gone, ite_true, Dce.filterBlock, Dce.filterEdge]
      have eIs : e = ⟨blockPc f base d.val, (blkD.params.val.zip args.val).map
          (fun (dst, arg) => (slot entry dst, operand entry arg))⟩ := by
        simp only [CoreToFullSsa.edge, atD, Option.bind_eq_bind, Option.bind_some] at eLowered
        split at eLowered
        · exact (Option.some.inj eLowered).symm
        · cases eLowered
      subst eIs
      have empty : chains d.val = [] := List.isEmpty_iff.mp gone
      have dropped : List.filter (fun pair => !absorbedMask f chains entry pair.1)
          ((blkD.params.val.zip args.val).map (fun (dst, arg) => (slot entry dst, operand entry arg))) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro pair member
        obtain ⟨⟨p, x⟩, inZip, rfl⟩ := List.mem_map.mp member
        obtain ⟨k, atK, _⟩ := zip_member inZip
        have masked : absorbedMask f chains entry (slot entry p) = true := by
          unfold absorbedMask
          simp only [decide_eq_true_eq]
          exact ⟨p, ⟨d.val, k, blkD, empty, dInside, atD, atK⟩, rfl⟩
        simp [masked]
      rw [dropped, layoutId, absorbed_blockPc rewritten]
      rfl
    · have keep : d.val < f.blocks.val.length → absorbed chains d.val = false := fun _ => by simpa using gone
      have flat : dropTerm chains (.Jump d { slice := args' }) = .Jump d { slice := args' } := by
        simp [dropTerm, gone]
      rw [flat] at compiled
      have sameCode : CoreToFullSsa.term (absorbedFunction chains fs) base entry (fun _ => none)
          (.Jump d { slice := args' }) (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs)) =
          CoreToFullSsa.term f base entry (fun _ => none) (.Jump d { slice := args' })
            (CoreToFullSsa.programLink (funIndex := none) input) := by
        simp only [CoreToFullSsa.term, edges d keep]
      rw [sameCode, midLowered] at compiled
      cases Option.some.inj compiled
      have notAbsorbed : jumpsAbsorbed chains (.Jump d args) = false := by simpa [jumpsAbsorbed] using gone
      rw [notAbsorbed, if_neg (by simp), substituted, layoutId]
  | Branch cond yes ys no ns =>
    rw [hT] at sameTerm lowered
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at sameTerm
    obtain ⟨cond', _, sameTerm⟩ := (bind_eq_ok _ _ _).mp sameTerm
    obtain ⟨ys', _, sameTerm⟩ := (bind_eq_ok _ _ _).mp sameTerm
    obtain ⟨ns', _, sameTerm⟩ := (bind_eq_ok _ _ _).mp sameTerm
    have outIs := (Result.ok_injective sameTerm).symm
    rw [outIs] at compiled midLowered
    have notJump : ∀ target args, blk.term = .Jump target args → False := by
      intro target args jump; rw [hT] at jump; cases jump
    have keepYes := kept yes (fun t a j => (notJump t a j).elim)
      (by rw [hT, MergeBlocksPreds.armTargets_branch]; simp)
    have keepNo := kept no (fun t a j => (notJump t a j).elim)
      (by rw [hT, MergeBlocksPreds.armTargets_branch]; simp)
    have sameCode : CoreToFullSsa.term (absorbedFunction chains fs) base entry (fun _ => none)
        (dropTerm chains (.Branch cond' yes { slice := ys' } no { slice := ns' }))
          (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs)) =
        CoreToFullSsa.term f base entry (fun _ => none) (.Branch cond' yes { slice := ys' } no { slice := ns' })
          (CoreToFullSsa.programLink (funIndex := none) input) := by
      simp only [dropTerm, CoreToFullSsa.term, edges yes keepYes, edges no keepNo]
    rw [sameCode, midLowered] at compiled
    cases Option.some.inj compiled
    rw [show jumpsAbsorbed chains (.Branch cond yes ys no ns) = false from rfl, if_neg (by simp),
      substituted, layoutId]
  | Switch => rw [hT] at lowered; simp [CoreToFullSsa.term] at lowered
  | Raise => rw [hT] at lowered; simp [CoreToFullSsa.term] at lowered
  | _ =>
    rw [hT] at sameTerm
    have noEdges : BeamcProofs.Ssa.termTargets out.term = [] := by
      rw [termTargets_substitution sameTerm (by intros; simp)]
      rfl
    have flat : dropTerm chains out.term = out.term := by
      cases h : out.term <;> first | rfl | simp [h, BeamcProofs.Ssa.termTargets] at noEdges
    rw [flat] at compiled
    have relocated := moved.exit (base := base) (relocated := base) entry out.term noEdges
    simp only [compiled, midLowered, Option.map_some, Option.some.injEq] at relocated
    simp only [jumpsAbsorbed, Bool.false_eq_true, ite_false]
    rw [← moduleAt] at relocated
    rw [relocated, substituted, rewriteBlock_comp]
    rfl

end Code

/-! ### Reads of the resolved operands -/

section Reads

variable {World : Type} {program : Program} {f : ssa.SsaFunction} {base : Nat} {chains : Nat → List Nat}
  {resolved : Slice ssa.ValId}

theorem absorbedMask_false {entry : List ssa.ValId} {w : ssa.ValId} (kept : ¬ AbsorbedParam f chains w) :
    absorbedMask f chains entry (slot entry w) = false := by
  unfold absorbedMask
  simp only [decide_eq_false_iff_not]
  rintro ⟨p, moved, same⟩
  exact kept (CoreToFullSsa.slot_injective entry same ▸ moved)

/-- A resolved operand in reachable scope reads, from registers that agree
off the absorbed parameters, what the original operand reads. -/
theorem resolved_read (code : ReferenceFunctionCode program f base) {runtime : Runtime World}
    (aliases : ScopedAliases code runtime resolved)
    (live : ∀ v, ReachableScope code v → ∀ w, opt.ir.r v resolved = ok w → ¬ AbsorbedParam f chains w)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (reached : ReferenceRun code.cfg runtime program process args callers state)
    {compared : RegFile} (agree : RegistersAgree (absorbedMask f chains code.entry.params.val) state.frame.regs compared)
    {id : ssa.ValId} (scope : ReferenceValueInScope code id state.frame.point.pc) :
    (rewriteReferenceOperand code.entry.params.val resolved (operand code.entry.params.val id)).read compared =
      (operand code.entry.params.val id).read state.frame.regs := by
  obtain ⟨w, rewrite⟩ := RewriteSubst.r_total id resolved
  have walk : Relation.ReflTransGen (CfgSuccessor code.cfg) base state.frame.point.pc :=
    walk_of_run reached.functionRun
  have kept := live id ⟨_, walk, scope⟩ w rewrite
  rw [← aliases.rewrite_reference_read reached scope, production_reference_operand rewrite]
  apply Eq.symm
  apply agree.read
  intro s member
  simp only [operand, operandSlots, List.mem_singleton] at member
  subst member
  exact absorbedMask_false kept

/-- Every read of a lowered instruction of `f` agrees after resolution. -/
theorem resolved_instruction_reads (code : ReferenceFunctionCode program f base) {runtime : Runtime World}
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (aliases : ScopedAliases code runtime resolved)
    (live : ∀ v, ReachableScope code v → ∀ w, opt.ir.r v resolved = ok w → ¬ AbsorbedParam f chains w)
    {row column : Nat} {block : ssa.SsaBlock} {instruction : ssa.SsaInstr} {actual : Block}
    (rowAt : f.blocks.val[row]? = some block) (columnAt : block.instrs.val[column]? = some instruction)
    (lowered : CoreToFullSsa.instr f base code.entry.params.val instruction code.link = some actual)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (reached : ReferenceRun code.cfg runtime program process args callers state)
    (located : state.frame.point.pc = blockPc f base row + column)
    {compared : RegFile} (agree : RegistersAgree (absorbedMask f chains code.entry.params.val) state.frame.regs compared)
    {arg : Operand} (member : arg ∈ Compaction.blockOperands actual) :
    (rewriteReferenceOperand code.entry.params.val resolved arg).read compared = arg.read state.frame.regs := by
  have slots (index : Nat) (found : index ∈ (Compaction.blockOperands actual).flatMap operandSlots) :
      ∃ id : ssa.ValId, index = slot code.entry.params.val id := by
    rw [lowered_instruction_read_slots lowered] at found
    obtain ⟨id, _, equal⟩ := List.mem_map.mp found
    exact ⟨id, equal.symm⟩
  rcases operand_of_slot member slots with ⟨id, rfl⟩ | rfl | ⟨v, rfl⟩
  · have scope := code.instruction_reads_scope accepted fits edgesFit rowAt columnAt lowered member
    exact resolved_read code aliases live reached agree (located.symm ▸ scope)
  · rfl
  · rfl

/-- Every read of a lowered terminator of `f` agrees after resolution. -/
theorem resolved_terminator_reads (code : ReferenceFunctionCode program f base) {runtime : Runtime World}
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (aliases : ScopedAliases code runtime resolved)
    (live : ∀ v, ReachableScope code v → ∀ w, opt.ir.r v resolved = ok w → ¬ AbsorbedParam f chains w)
    {row : Nat} {block : ssa.SsaBlock} {actual : Term} (rowAt : f.blocks.val[row]? = some block)
    (lowered : CoreToFullSsa.term f base code.entry.params.val code.resolve block.term code.link = some actual)
    {process : Process World} {args : List FullVal} {callers : List Continuation} {state : State World}
    (reached : ReferenceRun code.cfg runtime program process args callers state)
    (located : state.frame.point.pc = blockPc f base row + block.instrs.val.length)
    {compared : RegFile} (agree : RegistersAgree (absorbedMask f chains code.entry.params.val) state.frame.regs compared)
    {arg : Operand} (member : arg ∈ controlOperands actual) :
    (rewriteReferenceOperand code.entry.params.val resolved arg).read compared = arg.read state.frame.regs := by
  have slots (index : Nat) (found : index ∈ (controlOperands actual).flatMap operandSlots) :
      ∃ id : ssa.ValId, index = slot code.entry.params.val id := by
    obtain ⟨id, _, equal⟩ := List.mem_map.mp (lowered_terminator_read_slots lowered found)
    exact ⟨id, equal.symm⟩
  rcases operand_of_slot member slots with ⟨id, rfl⟩ | rfl | ⟨v, rfl⟩
  · have scope := code.terminator_reads_scope accepted fits edgesFit rowAt lowered member
    exact resolved_read code aliases live reached agree (located.symm ▸ scope)
  · rfl
  · rfl

end Reads

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
