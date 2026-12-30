import BeamcCore.Abi.Types
import BeamcProofs.Abi.BinarySearch

namespace BeamcProofs.Abi

open Aeneas Aeneas.Std
open beamc_core.abi (PclnEntry)

/-- A PclnTableEntry after interpreting its native fields. The reserved
field is ignored by the runtime. Rows are indexed in their original order. -/
abbrev PclnTable := _root_.Array PclnEntry

def pclnKey (r : PclnEntry) : Nat := r.pc_offset.val

/-- CodeTables::line_index selects the last row with offset at most the PC. -/
def lookupPcln (rows : PclnTable) (pc : Nat) : Option Nat :=
  predecessor pclnKey rows pc

theorem lookupPcln_exact {rows : PclnTable} {pc i : Nat} (sorted : KeysOrdered pclnKey rows) :
    lookupPcln rows pc = some i ↔
      i < rows.size ∧ keyAt pclnKey rows i ≤ pc ∧
        ∀ j, i < j → j < rows.size → pc < keyAt pclnKey rows j :=
  predecessor_eq_some_iff sorted

/-- Last valid frame reached by the runtime's bounded inline walk. A negative
parent or a missing row ends the walk and keeps its last valid frame. -/
def outermostPcln (rows : PclnTable) : Nat → Nat → Option PclnEntry
  | 0, _ => none
  | fuel + 1, i => do
    let row ← rows[i]?
    if row.inline_parent.val < 0 then some row
    else (outermostPcln rows fuel row.inline_parent.val.toNat).orElse (fun _ => some row)

/-- program::module_at for the registered AOT text segment. Symbolization
uses the last byte of the instruction that saved the return address and
returns the module atom ID before runtime tagging. -/
def moduleAtPc (rows : PclnTable) (base textSize savedPc : Nat) : Option Nat := do
  let callByte := savedPc - 1
  if savedPc = 0 ∨ callByte < base ∨ base + textSize ≤ callByte then none
  else
    let i ← lookupPcln rows (callByte - base)
    let origin ← outermostPcln rows 32 i
    some origin.mod_atom.val

/-- A well-formed inline chain names its outer frame within the symbolizer's
32-frame limit. The PC search selects the innermost row. -/
inductive PclnOrigin (rows : PclnTable) : Nat → Nat → Nat → Prop where
  | root {fuel i row} :
      rows[i]? = some row → row.inline_parent.val < 0 →
      PclnOrigin rows (fuel + 1) i row.mod_atom.val
  | inlineFrame {fuel i row origin} :
      rows[i]? = some row → 0 ≤ row.inline_parent.val →
      PclnOrigin rows fuel row.inline_parent.val.toNat origin →
      PclnOrigin rows (fuel + 1) i origin

theorem PclnOrigin.outermost {rows : PclnTable} {fuel i origin : Nat}
    (h : PclnOrigin rows fuel i origin) :
    (outermostPcln rows fuel i).map (·.mod_atom.val) = some origin := by
  induction h with
  | root hr hp => simp [outermostPcln, hr, hp]
  | inlineFrame hr hp _ ih =>
    obtain ⟨last, found, owner⟩ := Option.map_eq_some_iff.mp ih
    simp [outermostPcln, hr, Int.not_lt.mpr hp, found, owner]

/-- The function contributes a row at its entry. Every row in its extent,
including duplicate-PC rows, attributes to the same outer module. -/
structure PclnCovers (rows : PclnTable) (start stop owner : Nat) : Prop where
  entry : ∃ i, i < rows.size ∧ keyAt pclnKey rows i = start
  origin : ∀ i, i < rows.size → start ≤ keyAt pclnKey rows i → keyAt pclnKey rows i < stop →
    PclnOrigin rows 32 i owner

/-- A return address may be immediately past the function. At a boundary
shared by adjacent functions it belongs to the function ending there. -/
theorem moduleAtPc_of_return {rows : PclnTable} {base textSize start stop savedPc owner : Nat}
    (sorted : KeysOrdered pclnKey rows) (covers : PclnCovers rows start stop owner)
    (endInText : stop ≤ textSize) (afterStart : base + start < savedPc)
    (beforeEnd : savedPc ≤ base + stop) : moduleAtPc rows base textSize savedPc = some owner := by
  let off := savedPc - 1 - base
  obtain ⟨entry, hentry, key⟩ := covers.entry
  have fits : start ≤ off ∧ off < stop := by dsimp [off]; omega
  obtain ⟨_, _, offAfter⟩ := partitionLE_correct (pc := off) sorted
  have beforeCut : entry < partitionLE pclnKey rows off := by
    by_contra h
    have := offAfter entry (by omega) hentry
    omega
  have found : ∃ i, lookupPcln rows off = some i := by
    unfold lookupPcln predecessor
    cases h : partitionLE pclnKey rows off with
    | zero => omega
    | succ i => exact ⟨i, rfl⟩
  obtain ⟨i, hit⟩ := found
  obtain ⟨hi, keyLe, later⟩ := (lookupPcln_exact sorted).mp hit
  have entryLe : entry ≤ i := by
    by_contra h
    have := later entry (by omega) hentry
    omega
  have first := sorted entry i entryLe hi
  have ownerEq := (covers.origin i hi (by omega) (by omega)).outermost
  have inText : ¬ (savedPc = 0 ∨ savedPc - 1 < base ∨ base + textSize ≤ savedPc - 1) := by omega
  unfold moduleAtPc
  change (if _ then none else _) = _
  rw [ite_eq_right inText]
  change (lookupPcln rows off >>= _) = _
  obtain ⟨row, found, moduleEq⟩ := Option.map_eq_some_iff.mp ownerEq
  rw [hit]
  change (outermostPcln rows 32 i).bind (fun row => some row.mod_atom.val) = some owner
  rw [found]
  exact congrArg some moduleEq

/-- A call's target relocation leaves its return PC in the caller's extent.
The instruction width is five for a near x86 CALL and four for AArch64 BL. -/
theorem moduleAtPc_of_call {rows : PclnTable} {base textSize start stop site width owner : Nat}
    (sorted : KeysOrdered pclnKey rows) (covers : PclnCovers rows start stop owner)
    (endInText : stop ≤ textSize) (inside : start ≤ site)
    (widthPositive : 0 < width) (callFits : site + width ≤ stop) :
    moduleAtPc rows base textSize (base + site + width) = some owner :=
  moduleAtPc_of_return sorted covers endInText (by omega) (by omega)

section InlineExample

attribute [local cbv_eval] partitionFrom.eq_1
attribute [local cbv_opaque] partitionFrom

private def inlinedRows : PclnTable :=
  #[⟨0#u32, 7#u32, 11#u32, 0#u16, 0#u32, (-1)#i32⟩,
    ⟨4#u32, 8#u32, 12#u32, 0#u16, 1#u32, 0#i32⟩,
    ⟨4#u32, 9#u32, 13#u32, 0#u16, 2#u32, 0#i32⟩,
    ⟨8#u32, 10#u32, 14#u32, 0#u16, 0#u32, (-1)#i32⟩]

/-- Equal-PC rows retain their order. The boundary PC follows the last
of those rows to its outer frame. The next instruction belongs to module 10. -/
theorem pcln_inline_boundary :
    lookupPcln inlinedRows 4 = some 2 ∧
    moduleAtPc inlinedRows 100 12 108 = some 7 ∧
    moduleAtPc inlinedRows 100 12 109 = some 10 := by
  cbv

end InlineExample

end BeamcProofs.Abi
