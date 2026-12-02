import BeamcProofs.Opt.FullPassSound.Licm.ControlGraph
import BeamcProofs.Opt.FullPassSound.Licm.FunctionShape
import BeamcProofs.Opt.FullPassSound.Licm.PreheaderSlots
import BeamcProofs.Opt.FullPassSound.Licm.Retarget

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (cast_usize vidx_ok)

theorem outside_predecessor_bounded {f : ssa.SsaFunction} {graph : opt.cfg.Cfg}
    (built : opt.cfg.build f = ok graph) {header : Usize} {members : opt.util.BitSet}
    {outside : alloc.vec.Vec U32}
    (scanned : opt.licm.preheader_loop0 header members graph (alloc.vec.Vec.new _) 0#usize =
      ok outside) {pred : U32} (included : pred ∈ outside.val) :
    pred.val < f.blocks.val.length := by
  have listed := ((production_preheader_predecessors scanned pred).mp included).1
  obtain ⟨idx, bounded, selected, _⟩ := (production_predecessors built _ _).mp listed
  have lengths := (Gvn.production_block_successors (Gvn.production_cfg_arrays built).1).1
  rw [lengths] at bounded
  rw [selected, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
  exact (Nat.mod_le _ _).trans_lt bounded

private abbrev Blocks := alloc.vec.Vec ssa.SsaBlock

/-- Retargeting preserves the size of the block arena. -/
private theorem retargeted_block_count {header ph : Usize} {outside : alloc.vec.Vec U32}
    {before after : Blocks} (supported : ∀ row ∈ before.val, ReferenceTerm row.term)
    (run : opt.licm.preheader_loop2 header outside 0#usize before ph = ok after) :
    after.val.length = before.val.length := by
  have atIndex := preheader_retargets_outside supported run
  apply Nat.le_antisymm
  · by_contra! tooLong
    have found := List.getElem?_eq_getElem tooLong
    have unchanged := atIndex before.val.length
    simp only [List.getElem?_eq_none (Nat.le_refl before.val.length)] at unchanged
    rw [found] at unchanged
    cases unchanged
  · by_contra! tooShort
    have found := List.getElem?_eq_getElem tooShort
    have absent : after.val[after.val.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
    have observed := atIndex after.val.length
    rw [found] at observed
    change (if outside.val.any (fun b => b.val == after.val.length) then _ else _) at observed
    split at observed
    · obtain ⟨_, existsHere, _⟩ := observed
      rw [absent] at existsHere
      cases existsHere
    · rw [absent] at observed
      cases observed

/-- The production append and retarget passes leave precisely the old
rows and one additional preheader. The old rows listed by the scan use
the same parameters and instruction order with the header edge replaced. -/
structure PreparedAppend (f prepared : ssa.SsaFunction) (header ph : Usize)
    (outside : List U32) where
  fresh : alloc.vec.Vec ssa.ValId
  originalHeader : ssa.SsaBlock
  headerAt : f.blocks.val[header.val]? = some originalHeader
  preheaderIndex : ph.val = f.blocks.val.length
  blocks : prepared.blocks.val.length = f.blocks.val.length + 1
  newRow : prepared.blocks.val[ph.val]? = some (emptyPreheader ph header fresh)
  slots : FreshParameterSlots f prepared originalHeader.params fresh
  rows : ∀ i row, f.blocks.val[i]? = some row →
    if outside.any (fun pred => pred.val == i) then
      ∃ new, prepared.blocks.val[i]? = some new ∧
        RetargetedRow (UScalar.cast .U32 header) (UScalar.cast .U32 ph) row new
    else prepared.blocks.val[i]? = some row

theorem AppendedPreheader.production_shape {input output : ssa.SsaProgram}
    {fi header ph : Usize} {fx fx' : opt.facts.Facts} {outside : alloc.vec.Vec U32}
    {prepared : ssa.SsaFunction} (created : AppendedPreheader input output fi header ph fx fx' outside)
    (read : output.functions.val[fi.val]? = some prepared)
    (oldTerms : ∀ row ∈ created.source.blocks.val, ReferenceTerm row.term)
    (oldPreds : ∀ pred ∈ outside.val, pred.val < created.source.blocks.val.length) :
    Nonempty (PreparedAppend created.source prepared header ph outside.val) := by
  have oldBlocks := created.allocated_blocks
  have appended : created.withPreheader.val = created.source.blocks.val ++
      [emptyPreheader ph header created.fresh] := by
    rw [created.appended, oldBlocks]
  have phIndex : ph.val = created.source.blocks.val.length := by
    calc
      ph.val = created.updated.blocks.len.val := congrArg UScalar.val created.preheaderIndex
      _ = created.source.blocks.val.length := by rw [alloc.vec.Vec.len_val, oldBlocks]
  have supported : ∀ row ∈ created.withPreheader.val, ReferenceTerm row.term := by
    intro row member
    rw [appended, List.mem_append, List.mem_singleton] at member
    rcases member with before | rfl
    · exact oldTerms row before
    · trivial
  have preservedSize := retargeted_block_count supported created.retarget
  have retargeted := preheader_retargets_outside supported created.retarget
  obtain ⟨hBound, atHeader⟩ := vidx_ok _ _ _ created.headerRead
  obtain ⟨fBound, atFunction⟩ := vidx_ok _ _ _ created.sourceRead
  have located : input.functions.val[fi.val]? = some created.source :=
    List.getElem?_eq_some_iff.mpr ⟨fBound, atFunction.symm⟩
  have slots := preheader_fresh_parameter_slots located created.allocated created.updatedAt
  have outputFn := Option.some.inj (read.symm.trans created.row_after_allocation)
  subst prepared
  refine ⟨⟨created.fresh, created.originalHeader, List.getElem?_eq_some_iff.mpr ⟨hBound, atHeader.symm⟩,
    phIndex, ?_, ?_, ⟨slots.width, slots.typeCount, slots.oldTypes, slots.slotIds⟩, ?_⟩⟩
  · change created.retargeted.val.length = _
    rw [preservedSize, appended, List.length_append, List.length_singleton]
  · have atNew : created.withPreheader.val[ph.val]? =
        some (emptyPreheader ph header created.fresh) := by
      rw [appended, phIndex, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have untouched : outside.val.any (fun pred => pred.val == ph.val) = false := by
      apply Bool.eq_false_iff.mpr
      intro selected
      obtain ⟨pred, member, matchesAt⟩ := List.any_eq_true.mp selected
      have bounded := oldPreds pred member
      rw [beq_iff_eq.mp matchesAt, phIndex] at bounded
      exact Nat.lt_irrefl _ bounded
    have createdAt := retargeted ph.val
    rw [atNew] at createdAt
    change (if outside.val.any (fun pred => pred.val == ph.val) then _ else _) at createdAt
    simpa only [untouched, Bool.false_eq_true, ite_false] using createdAt
  · intro i row known
    have atOld : created.withPreheader.val[i]? = some row := by
      rw [appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp known).1, known]
    have back := retargeted i
    rw [atOld] at back
    exact back

theorem PreparedAppend.loop_rows_unchanged {f prepared : ssa.SsaFunction} {header ph : Usize}
    {outside : List U32} {body : opt.util.BitSet}
    (shape : PreparedAppend f prepared header ph outside)
    (outsideRows : ∀ pred ∈ outside, bmem body pred.val = false)
    {row : ssa.SsaBlock} {i : Nat} (read : f.blocks.val[i]? = some row)
    (inLoop : bmem body i = true) : prepared.blocks.val[i]? = some row := by
  have unaffected : outside.any (fun pred => pred.val == i) = false := by
    apply Bool.eq_false_iff.mpr
    intro selected
    obtain ⟨pred, member, matchesAt⟩ := List.any_eq_true.mp selected
    have notInLoop := outsideRows pred member
    rw [beq_iff_eq.mp matchesAt, inLoop] at notInLoop
    cases notInLoop
  have record := shape.rows i row read
  simpa only [unaffected, Bool.false_eq_true, ite_false] using record

/-- The old function rows remain the source of all selected instructions
even when production allocates an additional preheader. -/
theorem HoistRound.prepared_shape {fi : Usize} {input output : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi input output fx fx')
    (oldTerms : ∀ row ∈ round.source.blocks.val, ReferenceTerm row.term) :
    ∃ outside : alloc.vec.Vec U32,
      opt.licm.preheader_loop0 round.header round.body round.graph (alloc.vec.Vec.new _)
        0#usize = ok outside ∧
      (round.original = round.source ∧ round.preheader.val < round.original.blocks.val.length ∨
        Nonempty (PreparedAppend round.source round.original round.header round.preheader outside.val)) := by
  obtain ⟨outside, scanned, prepared⟩ := round.preheader_origin
  refine ⟨outside, scanned, ?_⟩
  cases prepared with
  | reuse predecessor block f singleton listed phValue function read direct unchanged sameFacts =>
    obtain ⟨_, selected⟩ := vidx_ok _ _ _ round.sourceRead
    have atSource := List.getElem?_eq_some_iff.mpr ⟨_, selected.symm⟩
    have selectedFn : f = round.source := Result.ok_injective (function.symm.trans round.sourceRead)
    subst f
    have same := round.functionAt
    rw [unchanged, atSource] at same
    have isSource := (Option.some.inj same).symm
    exact .inl ⟨isSource, isSource.symm ▸ (vidx_ok _ _ _ read).1⟩
  | append evidence =>
    obtain ⟨created⟩ := evidence
    have isSource : created.source = round.source :=
      Result.ok_injective (created.sourceRead.symm.trans round.sourceRead)
    refine .inr ?_
    rw [← isSource]
    exact created.production_shape round.functionAt
      (fun row member => oldTerms row (isSource ▸ member))
      (fun pred member => isSource.symm ▸ outside_predecessor_bounded round.built scanned member)

end BeamcProofs.Opt.FullPassSound.Licm
