import BeamcProofs.Opt.Extracted.SroaPhisSplice
import BeamcProofs.Opt.Extracted.UnboxSimulation

namespace BeamcProofs.Opt.Extracted.SroaPhis

open BeamcProofs.Spec FullMachine FullSsa
open InstDceFull (writeArguments)

theorem splice_length {l : List α} {k : Nat} {fields : List α} (inside : k < l.length) :
    (spliceList l k fields).length = l.length - 1 + fields.length := by
  simp only [spliceList, List.length_append, List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt inside)]
  omega

/-- A paired splice preserves the pairs at unaffected positions and
binds the replacement parameter vector to the ordered tuple operands. -/
theorem zip_splice {params fresh : List α} {args fields : List β} {k : Nat}
    (old : params.length = args.length) (new : fresh.length = fields.length) :
    (spliceList params k fresh).zip (spliceList args k fields) =
      spliceList (params.zip args) k (fresh.zip fields) := by
  have prefixWidth : (params.take k).length = (args.take k).length := by simp [old]
  have extended : (params.take k ++ fresh).length = (args.take k ++ fields).length := by
    simp [prefixWidth, new]
  simp only [spliceList]
  rw [List.zip_append extended, List.zip_append prefixWidth]
  simp only [List.zip, ← List.take_zipWith, ← List.drop_zipWith]

/-- A projected destination uses exactly the specified SSA argument and
parameter pairs, including when source and target have different PCs. -/
theorem edge_arguments (f : BeamcCore.Opt.ssa.SsaFunction) (base : Nat)
    (entry : List BeamcCore.Opt.ssa.ValId) (dest : BeamcCore.Opt.ssa.BlockId)
    (args : List BeamcCore.Opt.ssa.ValId) {row : BeamcCore.Opt.ssa.SsaBlock} {edge : Edge}
    (rowAt : f.blocks.val[dest.val]? = some row)
    (run : CoreToFullSsa.edge f base entry dest args = some edge) :
    edge.arguments = (row.params.val.zip args).map
      (fun (dst, src) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry src)) := by
  simp only [CoreToFullSsa.edge, rowAt] at run
  change (if row.params.val.length = args.length then
    some ⟨CoreToFullSsa.blockPc f base dest.val, (row.params.val.zip args).map
      (fun (dst, src) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry src))⟩
    else none) = some edge at run
  split at run
  · cases Option.some.inj run
    rfl
  · cases run

/-- The programs can choose different register numbers for their
unaffected parameters. Their bound values stay in their original order. -/
structure SplitBinding (old new : List (Nat × FullVal)) (k : Nat) (elements : List FullVal) where
  tupleSlot : Nat
  tupleBinding : old[k]? = some (tupleSlot, .tuple elements)
  scalarSlots : List Nat
  scalarWidth : scalarSlots.length = elements.length
  before : (new.take k).map Prod.snd = (old.take k).map Prod.snd
  after : (new.drop (k + scalarSlots.length)).map Prod.snd = (old.drop (k + 1)).map Prod.snd
  layout : new = new.take k ++ scalarSlots.zip elements ++ new.drop (k + scalarSlots.length)
  distinct : (new.map Prod.fst).Nodup

private theorem write_not_present {pairs : List (Nat × FullVal)} (regs : RegFile) (slot : Nat)
    (absent : slot ∉ pairs.map Prod.fst) : (writeArguments regs pairs) slot = regs slot := by
  induction pairs generalizing regs with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨dst, value⟩
    have ne : dst ≠ slot := fun eq => absent (by simp [eq])
    have gone : slot ∉ tail.map Prod.fst := fun h => absent (by simp [h])
    change (writeArguments (regs.write dst value) tail) slot = _
    rw [ih _ gone]
    simp [RegFile.write, ne]

theorem write_bound_slot {pairs : List (Nat × FullVal)} (regs : RegFile)
    (distinct : (pairs.map Prod.fst).Nodup) {slot : Nat} {value : FullVal} (member : (slot, value) ∈ pairs) :
    (writeArguments regs pairs) slot = some value := by
  induction pairs generalizing regs with
  | nil => cases member
  | cons pair tail ih =>
    rcases pair with ⟨dst, stored⟩
    obtain ⟨head, tailUnique⟩ := List.nodup_cons.mp distinct
    change (writeArguments (regs.write dst stored) tail) slot = _
    rcases List.mem_cons.mp member with same | later
    · cases same
      rw [write_not_present _ _ head]
      simp [RegFile.write]
    · exact ih _ tailUnique later

theorem SplitBinding.scalar_read {old new : List (Nat × FullVal)} {k : Nat} {elements : List FullVal}
    (split : SplitBinding old new k elements) (regs : RegFile) {index slot : Nat} {value : FullVal}
    (slotAt : split.scalarSlots[index]? = some slot) (valueAt : elements[index]? = some value) :
    (writeArguments regs new) slot = some value := by
  apply write_bound_slot regs split.distinct
  obtain ⟨a, p⟩ := List.getElem?_eq_some_iff.mp slotAt
  obtain ⟨b, v⟩ := List.getElem?_eq_some_iff.mp valueAt
  have bound : index < (split.scalarSlots.zip elements).length := by simp [a, b]
  have pair : (split.scalarSlots.zip elements)[index]? = some (slot, value) := by
    rw [List.getElem?_eq_getElem bound, List.getElem_zip, p, v]
  have inScalars := List.mem_of_getElem? pair
  rw [split.layout]
  simp [inScalars]

end BeamcProofs.Opt.Extracted.SroaPhis
