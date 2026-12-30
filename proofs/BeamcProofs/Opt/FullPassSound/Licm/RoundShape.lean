import BeamcProofs.Opt.FullPassSound.Licm.Candidates
import BeamcProofs.Opt.FullPassSound.Licm.PreparedShape
import BeamcProofs.Opt.FullPassSound.Licm.MotionShape

namespace BeamcProofs.Opt.FullPassSound.Licm

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (cast_usize)

theorem CandidatesInOrder.member {p : ssa.SsaProgram} {fi : Usize} {fx : opt.facts.Facts}
    {f : ssa.SsaFunction} {body : opt.util.BitSet} {defs : alloc.vec.Vec opt.cfg.DefSite}
    {positions : List (U32 × U32)} (ordered : CandidatesInOrder p fi fx f body defs positions)
    {pos : U32 × U32} (included : pos ∈ positions) :
    ∃ prior, HoistCandidate p fi fx f body defs prior pos := by
  induction ordered with
  | nil => simp at included
  | append earlier valid ih =>
    simp only [List.mem_append, List.mem_singleton] at included
    rcases included with found | rfl
    · exact ih found
    · exact ⟨_, valid⟩

/-- Retargeting leaves instruction coordinates inside the natural loop untouched. -/
theorem PreparedAppend.instruction_in_loop {source target : ssa.SsaFunction} {header ph : Usize}
    {outside : List U32} {body : opt.util.BitSet}
    (shape : PreparedAppend source target header ph outside)
    (outsideRows : ∀ pred ∈ outside, bmem body pred.val = false)
    {pos : U32 × U32} {instruction : ssa.SsaInstr}
    (original : instructionAt source pos = some instruction)
    (inLoop : bmem body pos.1.val = true) :
    instructionAt target pos = some instruction := by
  unfold instructionAt at original ⊢
  cases found : source.blocks.val[pos.1.val]? with
  | none => rw [found] at original; cases original
  | some row =>
    rw [shape.loop_rows_unchanged outsideRows found inLoop]
    simpa only [found] using original

theorem PreparedAppend.columns_fit {source target : ssa.SsaFunction} {header ph : Usize}
    {outside : List U32} (shape : PreparedAppend source target header ph outside)
    (fits : ∀ block ∈ source.blocks.val, block.instrs.val.length ≤ 2 ^ 32) :
    ∀ row ∈ target.blocks.val, row.instrs.val.length ≤ 2 ^ 32 := by
  intro row included
  obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem included
  have found := List.getElem?_eq_getElem bound
  by_cases old : i < source.blocks.val.length
  · let sourceRow := source.blocks.val[i]
    have read : source.blocks.val[i]? = some sourceRow := List.getElem?_eq_getElem old
    have known := shape.rows i sourceRow read
    have width := fits sourceRow (List.mem_of_getElem? read)
    split at known
    · obtain ⟨changed, atChanged, description⟩ := known
      have actual := Option.some.inj (found.symm.trans atChanged)
      rw [actual, description.instructions, List.length_map]
      exact width
    · have original := Option.some.inj (found.symm.trans known)
      rw [original]
      exact width
  · have atPh : i = ph.val := by
      rw [shape.blocks] at bound
      rw [shape.preheaderIndex]
      omega
    have same := Option.some.inj (found.symm.trans (atPh.symm ▸ shape.newRow))
    rw [same]
    simp [emptyPreheader]

private theorem mapM_congr_member {f g : α → Option β} {items : List α}
    (agree : ∀ x ∈ items, f x = g x) : items.mapM f = items.mapM g := by
  induction items with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.mapM_cons, agree head List.mem_cons_self,
      ih (fun x found => agree x (List.mem_cons_of_mem _ found))]

/-- A round's emitted insertion list consists of its selected instructions
in the original code, even when production first allocates a new block. -/
theorem HoistRound.motion_shape {fi : Usize} {input output : ssa.SsaProgram} {fx fx' : opt.facts.Facts}
    (round : HoistRound fi input output fx fx')
    (supported : ∀ block ∈ round.source.blocks.val, ReferenceTerm block.term)
    (rowBound : round.source.blocks.val.length < 2 ^ 32)
    (columnsFit : ∀ row ∈ round.source.blocks.val, row.instrs.val.length ≤ 2 ^ 32) :
    ∃ shape : MotionShape round.original round.result round.candidates round.preheader,
      round.candidates.val.mapM (instructionAt round.source) = some shape.inserted ∧
      ∀ pos ∈ round.candidates.val, instructionAt round.original pos = instructionAt round.source pos := by
  obtain ⟨outside, scanned, unchanged | preparedWitness⟩ := round.prepared_shape supported
  · obtain ⟨defs, _, distinct, ordered⟩ := round.candidate_order columnsFit
    have inside pos (member : pos ∈ round.candidates.val) : bmem round.body pos.1.val = true := by
      obtain ⟨_, _, _, inside, _⟩ := ordered.member member
      exact inside
    obtain ⟨same, atPh⟩ := unchanged
    obtain ⟨motion⟩ := production_motion_shape
      (show round.original.blocks.val.length ≤ 2 ^ 32 by rw [same]; exact rowBound.le)
      (fun row member => columnsFit row (same ▸ member)) distinct inside atPh round.move
    exact ⟨motion, by simpa only [same] using motion.fromSource,
      fun pos _ => congrArg (fun f => instructionAt f pos) same⟩
  · obtain ⟨prepared⟩ := preparedWitness
    obtain ⟨defs, _, distinct, ordered⟩ := round.candidate_order columnsFit
    have outsideRows : ∀ pred ∈ outside.val, bmem round.body pred.val = false := by
      intro pred listed
      have fromScan := ((production_preheader_predecessors scanned pred).mp listed).2.1
      simpa only [contains_eq, cast_usize, Result.ok.injEq] using fromScan
    have selected (pos : U32 × U32) (member : pos ∈ round.candidates.val) :
        instructionAt round.original pos = instructionAt round.source pos := by
      obtain ⟨_, instruction, lookup, inLoop, _⟩ := ordered.member member
      rw [lookup]
      exact prepared.instruction_in_loop outsideRows lookup inLoop
    have inBody pos (member : pos ∈ round.candidates.val) : bmem round.body pos.1.val = true := by
      obtain ⟨_, _, _, inLoop, _⟩ := ordered.member member
      exact inLoop
    have rowFits : round.original.blocks.val.length ≤ 2 ^ 32 := by
      rw [prepared.blocks]
      omega
    have inside : round.preheader.val < round.original.blocks.val.length := by
      rw [prepared.preheaderIndex, prepared.blocks]
      omega
    obtain ⟨motion⟩ := production_motion_shape rowFits (prepared.columns_fit columnsFit)
      distinct inBody inside round.move
    refine ⟨motion, ?_, selected⟩
    rw [← motion.fromSource]
    exact mapM_congr_member (fun pos found => (selected pos found).symm)

end BeamcProofs.Opt.FullPassSound.Licm
