import BeamcProofs.Abi
import BeamcProofs.Abi.BinarySearch
import BeamcProofs.BitDecode
import BeamcProofs.Sim.SsaToMach.GC

namespace BeamcProofs.Abi

open Aeneas Aeneas.Std
open beamc_core.abi (StackMapEntry StackMapRoot)
open Spec.Mach (Loc PhysMach CopyingGC)
open Sim.SsaToMach

/-- The meaningful fields of the 16-byte static StackMap row. -/
structure StackMapTableEntry where
  pcOffset : U32
  frameSize : U16
  rootCount : U16
  firstRoot : U32

/-- The four-byte static root record. Its last two bytes form a signed i16. -/
structure StackMapTableRoot where
  locKind : U8
  rootKind : U8
  regOrSlot : I16

/-- Read one little-endian u32 root record using the field widths in
abi_names/tables.rs. The upper half is kept as a signed scalar. -/
def unpackStackMapRoot (word : BitVec 32) : StackMapTableRoot :=
  ⟨⟨word.extractLsb' 0 8⟩, ⟨word.extractLsb' 8 8⟩, ⟨word.extractLsb' 16 16⟩⟩

theorem stackMapRoot_word_roundtrip (loc kind : U8) (slot : I16) :
    unpackStackMapRoot (slot.bv ++ kind.bv ++ loc.bv) = ⟨loc, kind, slot⟩ := by
  cases loc
  cases kind
  cases slot
  unfold unpackStackMapRoot
  congr 2 <;> bitblast

/-- Matches FrameRoots::Static, including the runtime's discriminant defaults. -/
def decodeStackMapRoot (r : StackMapTableRoot) : StackMapRoot :=
  ⟨if r.locKind.val = 0 then .PhysReg else .StackSlot,
   if r.rootKind.val = 1 then .RawHeapPtr
   else if r.rootKind.val = 2 then .BinaryMatchBase else .TaggedTerm,
   r.regOrSlot⟩

def stackMapKey (r : StackMapTableEntry) : Nat := r.pcOffset.val

def StackMapKeysStrict (rows : Array StackMapTableEntry) : Prop :=
  ∀ i j, i < j → j < rows.size → keyAt stackMapKey rows i < keyAt stackMapKey rows j

theorem StackMapKeysStrict.ordered {rows : Array StackMapTableEntry}
    (strict : StackMapKeysStrict rows) : KeysOrdered stackMapKey rows := by
  intro i j hij hj
  rcases Nat.eq_or_lt_of_le hij with rfl | less
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (strict i j less hj)

/-- A borrowed range in the original root array. Reading a view only reads
and decodes the requested element; it does not copy the payload. -/
structure RootView (roots : Array StackMapTableRoot) where
  first : Nat
  count : U16
  bound : first + count.val ≤ roots.size

def RootView.get {roots : Array StackMapTableRoot} (view : RootView roots)
    (i : Fin view.count.val) : StackMapRoot :=
  decodeStackMapRoot (roots[view.first + i.val]'(by have := view.bound; have := i.isLt; omega))

/-- Materialize the semantic list required by the existing GC specification. -/
def RootView.decoded {roots : Array StackMapTableRoot} (view : RootView roots) :
    List StackMapRoot := List.ofFn view.get

theorem RootView.decoded_length {roots : Array StackMapTableRoot} (view : RootView roots) :
    view.decoded.length = view.count.val := by simp [RootView.decoded]

theorem RootView.decoded_at {roots : Array StackMapTableRoot} (view : RootView roots)
    (i : Fin view.count.val) :
    view.decoded[i.val]? = some (decodeStackMapRoot
      (roots[view.first + i.val]'(by have := view.bound; have := i.isLt; omega))) := by
  simp [RootView.decoded, RootView.get, i.isLt]

structure StackMapFrame (roots : Array StackMapTableRoot) where
  row : StackMapTableEntry
  view : RootView roots

/-- On strictly increasing keys, the predecessor followed by an equality
check has the same hit and miss semantics as binary_search_by_key. -/
def lookupStackMap (rows : Array StackMapTableEntry) (roots : Array StackMapTableRoot)
    (pc : Nat) : Option (StackMapFrame roots) := do
  let i ← predecessor stackMapKey rows pc
  let row ← rows[i]?
  if row.pcOffset.val = pc then
    if bound : row.firstRoot.val + row.rootCount.val ≤ roots.size then
      some ⟨row, ⟨row.firstRoot.val, row.rootCount, bound⟩⟩
    else none
  else none

theorem lookupStackMap_hit {rows : Array StackMapTableEntry} {roots : Array StackMapTableRoot}
    (strict : StackMapKeysStrict rows) {i : Nat} (hi : i < rows.size)
    (bound : rows[i].firstRoot.val + rows[i].rootCount.val ≤ roots.size) :
    lookupStackMap rows roots rows[i].pcOffset.val =
      some ⟨rows[i], ⟨rows[i].firstRoot.val, rows[i].rootCount, bound⟩⟩ := by
  have pred := (predecessor_eq_some_iff (pc := rows[i].pcOffset.val) strict.ordered).mpr
    ⟨hi, by simp [keyAt_row hi, stackMapKey],
      fun j hij hj => by simpa [keyAt_row hi, stackMapKey] using strict i j hij hj⟩
  simp [lookupStackMap, pred, hi, bound]

theorem lookupStackMap_unique {rows : Array StackMapTableEntry}
    (strict : StackMapKeysStrict rows) {i j : Nat} (hi : i < rows.size) (hj : j < rows.size)
    (same : rows[i].pcOffset = rows[j].pcOffset) : i = j := by
  have keys : keyAt stackMapKey rows i = keyAt stackMapKey rows j := by
    rw [keyAt_row hi, keyAt_row hj]
    simp [stackMapKey, same]
  by_contra different
  rcases Nat.lt_or_gt_of_ne different with less | greater
  · exact (Nat.ne_of_lt (strict i j less hj)) keys
  · exact (Nat.ne_of_gt (strict j i greater hi)) keys

theorem lookupStackMap_none_of_missing {rows : Array StackMapTableEntry}
    {roots : Array StackMapTableRoot} {pc : Nat}
    (missing : ∀ (i : Nat) (hi : i < rows.size), rows[i].pcOffset.val ≠ pc) :
    lookupStackMap rows roots pc = none := by
  cases h : predecessor stackMapKey rows pc with
  | none => simp [lookupStackMap, h]
  | some i =>
    by_cases hi : i < rows.size
    · simp [lookupStackMap, h, hi, missing i hi]
    · simp [lookupStackMap, h, hi]

/-- Relates the encoded root intervals to the emitter's consecutive first
counters and the root payload size recorded in the table header. -/
structure StackMapRootLayout (rows : Array StackMapTableEntry)
    (roots : Array StackMapTableRoot) : Prop where
  ranges : rows.toList.map (fun r => (r.firstRoot.val, r.rootCount.val)) =
    tableRanges 0 (rows.toList.map (·.rootCount.val))
  payload : roots.size = (rows.toList.map (·.rootCount.val)).sum

theorem StackMapRootLayout.bound {rows : Array StackMapTableEntry}
    {roots : Array StackMapTableRoot} (layout : StackMapRootLayout rows roots)
    {i : Nat} (hi : i < rows.size) :
    rows[i].firstRoot.val + rows[i].rootCount.val ≤ roots.size := by
  obtain ⟨bounded, _⟩ := table_ranges_bounds 0 (rows.toList.map (·.rootCount.val))
  have member : (rows[i].firstRoot.val, rows[i].rootCount.val) ∈
      rows.toList.map (fun r => (r.firstRoot.val, r.rootCount.val)) := by
    apply List.mem_map_of_mem
    exact List.getElem_mem (l := rows.toList) (n := i) (by simpa using hi)
  rw [layout.ranges] at member
  simpa [layout.payload] using (bounded _ member).2

theorem StackMapRootLayout.nonoverlap {rows : Array StackMapTableEntry}
    {roots : Array StackMapTableRoot} (layout : StackMapRootLayout rows roots) :
    (rows.toList.map (fun r => (r.firstRoot.val, r.rootCount.val))).Pairwise
      (fun a b => a.1 + a.2 ≤ b.1) := by
  rw [layout.ranges]
  exact (table_ranges_bounds 0 (rows.toList.map (·.rootCount.val))).2

private theorem consecutive_root_ranges_cover {first index : Nat} {counts : List Nat}
    (inside : first ≤ index ∧ index < first + counts.sum) :
    ∃ row ∈ tableRanges first counts, row.1 ≤ index ∧ index < row.1 + row.2 := by
  induction counts generalizing first with
  | nil => simp only [List.sum_nil, Nat.add_zero] at inside; omega
  | cons count counts ih =>
    by_cases before : index < first + count
    · exact ⟨(first, count), by simp [tableRanges], inside.1, before⟩
    · have sub : first + count ≤ index ∧ index < first + count + counts.sum := by
        simp only [List.sum_cons] at inside
        omega
      obtain ⟨row, member, bounds⟩ := ih sub
      exact ⟨row, List.mem_cons_of_mem _ member, bounds⟩

theorem StackMapRootLayout.covers {rows : Array StackMapTableEntry}
    {roots : Array StackMapTableRoot} (layout : StackMapRootLayout rows roots)
    {index : Nat} (inside : index < roots.size) :
    ∃ row ∈ rows.toList, row.firstRoot.val ≤ index ∧
      index < row.firstRoot.val + row.rootCount.val := by
  obtain ⟨range, inRanges, bounds⟩ := consecutive_root_ranges_cover
    (first := 0) (counts := rows.toList.map (·.rootCount.val)) (by simpa [layout.payload] using inside)
  rw [← layout.ranges] at inRanges
  obtain ⟨row, inRows, eq⟩ := List.mem_map.mp inRanges
  subst range
  exact ⟨row, inRows, bounds⟩

def StackMapFrame.decode {roots : Array StackMapTableRoot}
    (frame : StackMapFrame roots) : StackMapEntry :=
  ⟨frame.row.pcOffset, frame.row.frameSize, alloc.vec.Vec.from frame.view.decoded (by
    rw [frame.view.decoded_length]
    scalar_tac)⟩

/-- Lookup for every active or suspended frame from its own return address. -/
def lookupStackFrames (rows : Array StackMapTableEntry) (roots : Array StackMapTableRoot)
    (returnOffsets : List Nat) : Option (List StackMapEntry) :=
  returnOffsets.mapM fun pc => (lookupStackMap rows roots pc).map StackMapFrame.decode

/-- A copying collection over the rows the static table yields for every stopped frame
(each looked up from its own return address) preserves the representation of every live
tagged root, given that those rows cover the roots. -/
theorem gc_preserves_full_native_stackmaps {W : Type} {p : BeamcCore.Opt.ssa.SsaProgram} {rep : Spec.FullVal → Spec.Val}
    {place : Nat → Nat → Option Loc} {address : Nat → Loc → Loc} {sm : Spec.Mach.StackMap}
    {s : Spec.FullMachine.State W} {phys phys' : PhysMach} {rows roots returnOffsets frames}
    (h : SafepointRelFull p rep place address s phys)
    (lookup : lookupStackFrames rows roots returnOffsets = some frames)
    (hmap : sm phys.pc = (lookupStackFrames rows roots returnOffsets).map (frameRoots address))
    (covers : CoversFull p s place frames)
    (hg : CopyingGC sm phys phys') : SafepointRelFull p rep place address s phys' :=
  gc_preserves_full h (by simpa only [lookup, Option.map_some] using hmap) covers hg

end BeamcProofs.Abi
