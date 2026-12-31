import BeamcProofs.Opt.Extracted.MergeBlocksMotion
import BeamcProofs.Opt.Extracted.CoreToFullSsaCaptureKeys
/-
  The output of a merge lowers wherever `f_A` lowers, block by block.

  Replacing `f_A` by the merge output keeps every function entry: both fill
  the same number of PCs. So the linker tables relate by the identity, and
  each lowered output block is the lowered `f_A` block it came from, with
  failure continuations and terminator edges moved by `motionPc`.
-/

namespace BeamcProofs.Opt.Extracted.MergeBlocksEntry

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open MergeBlocksPreds
open BeamcProofs.Ssa (bind_eq_ok edgeOf)
open BeamcProofs.Opt.Extracted.TcoConcrete (instrMakeFun blockMakeFuns)

open Lean Elab Tactic in
local elab "unfold_rewrite_control" : tactic => do
  let mod := `BeamcProofs.Opt.FullPassSound.Layout
  let ns := `BeamcProofs.Opt.FullPassSound
  let control := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteControl))
  let edge := mkIdent (Lean.mkPrivateNameCore mod (ns.append `rewriteEdge))
  evalTactic (← `(tactic| simp only [rewriteBlock, $control:ident, $edge:ident, id_eq, List.map_id]))

theorem rewriteBlock_identity (block : Block) : rewriteBlock id id block = block := by
  have edgeIdentity (edge : Edge) :
      (⟨edge.target, edge.arguments.map fun (slot, value) => (slot, value)⟩ : Edge) = edge := by
    cases edge
    simp [show (fun pair : Nat × Operand => (pair.1, pair.2)) = id from funext fun p => by cases p; rfl]
  cases block
  · rename_i body
    cases body
    simp [rewriteBlock]
  · rename_i term
    cases term <;> unfold_rewrite_control
    rw [edgeIdentity, edgeIdentity]
  · rename_i body
    exact rewriteBlock_id_id (.ext body)

theorem mapInstructionExits_identity (instruction : ssa.SsaInstr) :
    mapInstructionExits id instruction = instruction := by
  cases instruction <;> simp [mapInstructionExits]

section Lowering

variable {f fs out : ssa.SsaFunction} {preds : alloc.vec.Vec U32} {rows : alloc.vec.Vec ssa.SsaBlock}
  {chains : Nat → List Nat} {resolved : Slice ssa.ValId}

local notation "fA" => absorbedFunction chains fs

/-- A lowered output instruction is the lowered `f_A` instruction with its
failure continuation moved. Calls keep their entries. -/
theorem motion_instruction_lowering (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (spliced : Spliced fs preds out.blocks chains)
    (types : out.val_types = (fA).val_types) {link newLink : CoreToFullSsa.Link}
    (moved : ReferenceLinkRelocation (fun _ => id) fA out link newLink)
    {x k : Nat} {blk : ssa.SsaBlock} {i new : ssa.SsaInstr}
    (atX : f.blocks.val[x]? = some blk) (atI : blk.instrs.val[k]? = some i)
    (rewrite : opt.ir.instr_subst_uses i resolved = ok new) (base : Nat) (entry : List ssa.ValId) :
    CoreToFullSsa.instr out base entry new newLink =
      (CoreToFullSsa.instr fA base entry new link).map
        (rewriteInstructionExits id (motionPc fA out chains base)) := by
  have sameExit : referenceContinuation out base ((edgeOf new).map id) =
      (referenceContinuation fA base (edgeOf new)).map (Option.map (motionPc fA out chains base)) := by
    rw [Option.map_id, edgeOf_substitution rewrite]
    cases exit : edgeOf i with
    | none => rfl
    | some e =>
      apply motion_continuation spliced base
      intro inside
      rw [absorbed_length, rewritten.1] at inside
      have kept := held.exit_kept counted atX (c := e.val) (by
        refine List.mem_filterMap.mpr ⟨i, List.mem_of_getElem? atI, ?_⟩
        rw [← edgeOf_sideExit, exit]
        rfl) inside
      intro gone
      simp [absorbed, gone] at kept
  have lowered := moved.instructionWithExits (base := base) (relocated := base) entry new id
    (motionPc fA out chains base) (fun id _ => by rw [types]) sameExit
  rwa [mapInstructionExits_identity] at lowered

/-- A terminator without edges lowers to the same code. -/
theorem motion_exit_terminator {link newLink : CoreToFullSsa.Link}
    (moved : ReferenceLinkRelocation (fun _ => id) fA out link newLink)
    (base : Nat) (entry : List ssa.ValId) (term : ssa.SsaTerm)
    (noEdges : BeamcProofs.Ssa.termTargets term = []) :
    CoreToFullSsa.term out base entry (fun _ => none) term newLink =
      CoreToFullSsa.term fA base entry (fun _ => none) term link := by
  have relocated := moved.exit (base := base) (relocated := base) entry term noEdges
  cases left : CoreToFullSsa.term out base entry (fun _ => none) term newLink <;>
    cases right : CoreToFullSsa.term fA base entry (fun _ => none) term link <;>
    simp only [left, right, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      rewriteBlock_identity, Block.control.injEq] at relocated ⊢
  exact relocated

/-- Output terminators move their edges and keep everything else. -/
def motionTermFor (pc : Nat → Nat) (term : ssa.SsaTerm) : Term → Term :=
  if BeamcProofs.Ssa.termTargets term = [] then id else moveTerm pc

/-- The terminator of an output row lowers as the terminator of the last
block of its chain in `f_A`, with its edges moved. -/
theorem motion_last_terminator (held : Spliced f preds rows chains)
    (counted : opt.rewrite.pred_counts f = ok preds)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (spliced : Spliced fs preds out.blocks chains)
    {link newLink : CoreToFullSsa.Link} (moved : ReferenceLinkRelocation (fun _ => id) fA out link newLink)
    {r : Nat} {row : ssa.SsaBlock} (atRow : out.blocks.val[r]? = some row) (live : chains r ≠ []) :
    ∃ (last : Nat) (blkA : ssa.SsaBlock), (chains r).getLast? = some last ∧
      (fA).blocks.val[last]? = some blkA ∧ ∀ base entry,
        CoreToFullSsa.term out base entry (fun _ => none) row.term newLink =
          (CoreToFullSsa.term fA base entry (fun _ => none) blkA.term link).map
            (motionTermFor (motionPc fA out chains base) row.term) := by
  rcases spliced.shape r row atRow with ⟨empty, _⟩ | ⟨rest, last, lastBlk, _, chain, lastOf, atLast, term, _⟩
  · exact (live empty).elim
  have atA : (fA).blocks.val[last]? = some (dropBlock chains last lastBlk) := by
    change (dropBlocks chains fs.blocks).val[last]? = _
    rw [dropBlocks_at, atLast, Option.map_some]
  obtain ⟨original, sourceAt, same⟩ : ∃ original, f.blocks.val[last]? = some original ∧
      RewrittenBlock resolved original lastBlk := by
    have lastInside := (List.getElem?_eq_some_iff.mp atLast).1
    rw [rewritten.1] at lastInside
    obtain ⟨original, sourceAt⟩ : ∃ original, f.blocks.val[last]? = some original :=
      ⟨_, List.getElem?_eq_getElem lastInside⟩
    obtain ⟨out', outAt, same⟩ := rewritten.2 last original sourceAt
    cases Option.some.inj (outAt.symm.trans atLast)
    exact ⟨original, sourceAt, same⟩
  have lenA : (fA).blocks.val.length = f.blocks.val.length := by rw [absorbed_length, rewritten.1]
  refine ⟨last, _, chain ▸ lastOf, atA, fun base entry => ?_⟩
  rw [term]
  simp only [dropBlock]
  have substituted := same.term
  cases hT : lastBlk.term with
  | Jump d args =>
    simp only [dropTerm]
    split
    · rename_i gone
      have outside : (fA).blocks.val.length ≤ d.val := by
        by_contra inside
        have inside := Nat.lt_of_not_le inside
        rw [lenA] at inside
        rw [hT] at substituted
        obtain ⟨_, jump⟩ := jump_of_term_subst substituted
        exact held.last_jump_kept counted (chain ▸ lastOf) sourceAt jump inside
          (List.isEmpty_iff.mp (by simpa [absorbed] using gone))
      have outsideOut : out.blocks.val.length ≤ d.val := by
        rw [spliced.length, ← absorbed_length (chains := chains)]; exact outside
      rw [term_jump_outside outsideOut, term_jump_outside outside]
      rfl
    · rename_i kept
      rw [motion_jump_lowering spliced base entry _ link newLink args
        (fun _ gone => kept (by simp [absorbed, gone]))]
      simp [motionTermFor, BeamcProofs.Ssa.termTargets]
  | Branch cond yes ys no ns =>
    simp only [dropTerm]
    rw [hT] at substituted
    obtain ⟨_, _, _, branch⟩ := branch_of_term_subst substituted
    have kept := held.branch_kept counted sourceAt branch
    rw [motion_branch_lowering spliced base entry _ link newLink
      (fun d member inside => kept d member (lenA ▸ inside))]
    simp [motionTermFor, BeamcProofs.Ssa.termTargets]
  | Switch => simp [dropTerm, CoreToFullSsa.term]
  | Raise => simp [dropTerm, CoreToFullSsa.term]
  | _ =>
    simp only [dropTerm]
    rw [motion_exit_terminator moved base entry _ rfl]
    simp [motionTermFor, BeamcProofs.Ssa.termTargets]

end Lowering

/-! ### Replacing `f_A` by the output -/

section Replacement

variable {input : ssa.SsaProgram} {fi : Usize} {f fs out : ssa.SsaFunction} {chains : Nat → List Nat}

/-- The program with `f` replaced by the merge output. -/
abbrev mergedProgram (input : ssa.SsaProgram) (fi : Usize) (out : ssa.SsaFunction) : ssa.SsaProgram :=
  { input with functions := input.functions.set fi out }

/-- The function replacement `f_A → output`. -/
def motionReplacement (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks }) :
    FunctionReplacement (absorbedProgram input fi chains fs) (mergedProgram input fi out) fi where
  original := absorbedFunction chains fs
  updated := out
  sourceAt := by
    have inside := (List.getElem?_eq_some_iff.mp sourceAt).1
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
  output := by
    change { input with functions := input.functions.set fi out } =
      { input with functions := (input.functions.set fi (absorbedFunction chains fs)).set fi out }
    congr 1
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.set_val_eq, List.set_set]
  header := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [outHeader, sameHeader]; rfl)

/-- Every function keeps its entry: the output fills as many PCs as `f_A`. -/
theorem motion_relocates {preds : alloc.vec.Vec U32} (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) :
    (motionReplacement (chains := chains) sourceAt sameHeader outHeader).RelocatesEntries (fun _ => id) := by
  intro source target paired
  cases paired with
  | otherModule => rfl
  | before => rfl
  | selected => rfl
  | @after g base _ later =>
    have same := motion_end spliced (motionReplacement (chains := chains) sourceAt sameHeader outHeader).referenceBase
    change blockPc (absorbedFunction chains fs) _ (absorbedFunction chains fs).blocks.val.length ≤ base at later
    show blockPc out _ out.blocks.val.length +
      (base - blockPc (absorbedFunction chains fs) _ (absorbedFunction chains fs).blocks.val.length) = base
    rw [same]
    omega

/-- The output holds the instructions of `f_A`, regrouped. -/
theorem motion_instr_member {preds : alloc.vec.Vec U32} (spliced : Spliced fs preds out.blocks chains)
    (x : ssa.SsaInstr) :
    (∃ row ∈ out.blocks.val, x ∈ row.instrs.val) ↔
      ∃ blk ∈ (absorbedFunction chains fs).blocks.val, x ∈ blk.instrs.val := by
  constructor
  · rintro ⟨row, rowMem, xMem⟩
    obtain ⟨r, atRow⟩ := List.getElem?_of_mem rowMem
    rw [motion_instrs spliced atRow, List.mem_flatMap] at xMem
    obtain ⟨c, _, xMem⟩ := xMem
    unfold sourceInstrs at xMem
    cases atC : (absorbedFunction chains fs).blocks.val[c]? with
    | none => rw [atC] at xMem; cases xMem
    | some blk =>
      rw [atC] at xMem
      exact ⟨blk, List.mem_of_getElem? atC, xMem⟩
  · rintro ⟨blk, blkMem, xMem⟩
    obtain ⟨c, atC⟩ := List.getElem?_of_mem blkMem
    have inside := (List.getElem?_eq_some_iff.mp atC).1
    rw [absorbed_length] at inside
    obtain ⟨r, member⟩ := spliced.cover c inside
    have rInside := (spliced.inside r c member).1
    rw [← spliced.length] at rInside
    obtain ⟨row, atRow⟩ : ∃ row, out.blocks.val[r]? = some row := ⟨_, List.getElem?_eq_getElem rInside⟩
    refine ⟨row, List.mem_of_getElem? atRow, ?_⟩
    rw [motion_instrs spliced atRow, List.mem_flatMap]
    exact ⟨c, member, by simpa [sourceInstrs, atC] using xMem⟩

theorem motion_makeFuns {preds : alloc.vec.Vec U32} (spliced : Spliced fs preds out.blocks chains) (k v : Nat) :
    (k, v) ∈ out.blocks.val.flatMap blockMakeFuns ↔
      (k, v) ∈ (absorbedFunction chains fs).blocks.val.flatMap blockMakeFuns := by
  simp only [List.mem_flatMap, blockMakeFuns, List.mem_filterMap]
  constructor
  · rintro ⟨row, rowMem, x, xMem, made⟩
    obtain ⟨blk, blkMem, xMem'⟩ := (motion_instr_member spliced x).mp ⟨row, rowMem, xMem⟩
    exact ⟨blk, blkMem, x, xMem', made⟩
  · rintro ⟨blk, blkMem, x, xMem, made⟩
    obtain ⟨row, rowMem, xMem'⟩ := (motion_instr_member spliced x).mpr ⟨blk, blkMem, xMem⟩
    exact ⟨row, rowMem, x, xMem', made⟩

theorem motion_closures {preds : alloc.vec.Vec U32} (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) {external : Exports} {sourceA : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some sourceA) :
    (CoreToFullSsa.programLink (funIndex := none) (mergedProgram input fi out)).funs =
      PcLayout.closures (fun _ => id) (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs)).funs := by
  let run := motionReplacement (chains := chains) sourceAt sameHeader outHeader
  apply reference_closures_of_preserved_counts (fun _ => id) (fun _ _ found => run.paired_functions found)
    (fun _ absent => run.no_function_lookup absent)
    (run.linked_entry (motion_relocates sourceAt sameHeader outHeader spliced))
  intro index _ _ _ _
  exact CoreToFullSsa.captureCounts_set_lookup_eq_of_keys run.sourceAt run.output lowered
    (fun k v member => (motion_makeFuns spliced k v).mp member)
    (fun k v member => .inl ⟨v, (motion_makeFuns spliced k v).mpr member⟩) index

/-- The linker tables of `f_A` and of the output relate by the identity. -/
theorem motion_link_relocation {preds : alloc.vec.Vec U32} (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks }) (outHeader : out = { f with blocks := out.blocks })
    (spliced : Spliced fs preds out.blocks chains) {external : Exports} {sourceA : Program}
    (lowered : CoreToFullSsa.program (funIndex := none) (absorbedProgram input fi chains fs) external = some sourceA) :
    ReferenceLinkRelocation (fun _ => id) (absorbedFunction chains fs) out
      (CoreToFullSsa.programLink (funIndex := none) (absorbedProgram input fi chains fs))
      (CoreToFullSsa.programLink (funIndex := none) (mergedProgram input fi out)) := by
  let run := motionReplacement (chains := chains) sourceAt sameHeader outHeader
  have relocates := motion_relocates sourceAt sameHeader outHeader spliced
  refine ⟨run.header.modAtom, run.linked_callee relocates, run.linked_export_ids, ?_, run.linked_literals, by first | rfl | (exact moved.funIndex) | (exact relocation.funIndex)⟩
  rw [motion_closures sourceAt sameHeader outHeader spliced lowered]
  exact PcLayout.closure_signatures _ _

theorem identity_exports (external : Exports) : PcLayout.exports (fun _ => id) external = external := by
  funext m n a
  unfold PcLayout.exports
  cases external m n a <;> rfl

end Replacement

end BeamcProofs.Opt.Extracted.MergeBlocksEntry
