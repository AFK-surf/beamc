import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.FullPassSound.Gvn.Intervals
import BeamcProofs.Opt.FullPassSound.Gvn.Production
import BeamcProofs.Opt.FullPassSound.Gvn.Segments

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize edgeOf push_ok sidx_ok termTargets vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- The marks for the active successor row agree with its contents.
Unvisited entries carry the sentinel or a prior stamp. -/
structure DedupRow (state : opt.cfg.Dedup) (row : List Std.U32) : Prop where
  stampValid : state.stamp ≠ opt.cfg.NONE
  stampBound : ∀ mark ∈ state.mark.val, mark = opt.cfg.NONE ∨ mark.val ≤ state.stamp.val
  represented : ∀ node : Std.U32, state.mark.val[node.val]? = some state.stamp ↔ node ∈ row
  nodup : row.Nodup

/-- A real deduplicating push either leaves the output alone or appends
the current target and marks its corresponding slot. -/
private theorem production_dedup_push_shape {input output : opt.cfg.Dedup}
    {edges targets : alloc.vec.Vec Std.U32} {node : Std.U32}
    (run : input.push edges node = ok (output, targets)) :
    ∃ mark, input.mark.val[node.val]? = some mark ∧
      if mark = input.stamp
      then output = input ∧ targets = edges
      else output = { input with mark := input.mark.set (UScalar.cast .Usize node) input.stamp } ∧
        targets.val = edges.val ++ [node] := by
  simp only [opt.cfg.Dedup.push, lift, bind_ok, bind_eq_ok] at run
  obtain ⟨mark, read, run⟩ := run
  obtain ⟨inside, value⟩ := vidx_ok _ _ _ read
  have lookup : input.mark.val[node.val]? = some mark := by
    rw [← cast_usize node, List.getElem?_eq_getElem inside, ← value]
  refine ⟨mark, lookup, ?_⟩
  by_cases same : mark = input.stamp
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false] at run
    cases Result.ok_injective run
    simp [same]
  · have different : (mark != input.stamp) = true := by
      simpa using (fun equal => same (UScalar.eq_of_val_eq equal) : mark.val ≠ input.stamp.val)
    simp only [different, ite_true, bind_eq_ok] at run
    obtain ⟨⟨previous, store⟩, place, run⟩ := run
    change Std.bind (edges.push node) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨pushed, append, run⟩ := run
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ place
    cases Result.ok_injective run
    simp only [same, ite_false, true_and]
    exact push_ok _ _ _ append

/-- The CSR row after the real push contains precisely its previous successors
and the new target. Every earlier row remains a prefix of the buffer. -/
theorem production_dedup_push {input output : opt.cfg.Dedup}
    {edges targets : alloc.vec.Vec Std.U32} {node : Std.U32} {earlier row : List Std.U32}
    (valid : DedupRow input row)
    (before : edges.val = earlier ++ row)
    (run : input.push edges node = ok (output, targets)) :
    ∃ newRow, targets.val = earlier ++ newRow ∧ DedupRow output newRow ∧
      ∀ target, target ∈ newRow ↔ target = node ∨ target ∈ row := by
  obtain ⟨mark, lookup, result⟩ := production_dedup_push_shape run
  by_cases same : mark = input.stamp
  · have member := (valid.represented node).mp (same ▸ lookup)
    simp only [same, ite_true] at result
    obtain ⟨rfl, rfl⟩ := result
    refine ⟨row, before, valid, ?_⟩
    intro target
    exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ member) id⟩
  · rw [ite_eq_right same] at result
    obtain ⟨rfl, appended⟩ := result
    have fresh : node ∉ row := fun member => same (Option.some.inj
      (lookup.symm.trans ((valid.represented node).mpr member)))
    refine ⟨row ++ [node], by simpa [before, List.append_assoc] using appended,
      ⟨valid.stampValid, ?_, ?_, List.nodup_append.mpr ⟨valid.nodup, List.nodup_singleton _,
        fun a ha b hb => by
          rw [List.mem_singleton] at hb
          subst hb
          exact fun e => fresh (e ▸ ha)⟩⟩, ?_⟩
    · intro mark present
      change mark ∈ (input.mark.set (UScalar.cast .Usize node) input.stamp).val at present
      rw [alloc.vec.Vec.set_val_eq] at present
      obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp present
      rw [cast_usize] at atIndex
      by_cases here : index = node.val
      · subst index
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp lookup).1] at atIndex
        exact .inr (le_of_eq (congrArg UScalar.val (Option.some.inj atIndex).symm))
      · rw [List.getElem?_set_ne (Ne.symm here)] at atIndex
        exact valid.stampBound mark (List.mem_of_getElem? atIndex)
    · intro target
      change (input.mark.set (UScalar.cast .Usize node) input.stamp).val[target.val]? =
        some input.stamp ↔ target ∈ row ++ [node]
      rw [alloc.vec.Vec.set_val_eq, cast_usize]
      by_cases atTarget : target = node
      · subst target
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp lookup).1]
        simp
      · have notSame : node.val ≠ target.val := fun h => atTarget (UScalar.eq_of_val_eq h.symm)
        rw [List.getElem?_set_ne notSame, valid.represented]
        simp [atTarget]
    · intro target
      rw [List.mem_append, List.mem_singleton, or_comm]

private theorem zeroStamp_valid : (0#u32 : Std.U32) ≠ opt.cfg.NONE := by
  unfold opt.cfg.NONE core.num.U32.MAX
  decide

private theorem empty_dedup_row {state : opt.cfg.Dedup} (valid : state.stamp ≠ opt.cfg.NONE)
    (filled : ∀ mark ∈ state.mark.val, mark = opt.cfg.NONE) : DedupRow state [] := by
  refine ⟨valid, fun mark inMarks => .inl (filled mark inMarks), ?_, List.nodup_nil⟩
  intro node
  constructor
  · intro marked
    exact (valid (filled _ (List.mem_of_getElem? marked))).elim
  · simp

/-- The producer starts with an empty row and a fresh stamp. -/
theorem production_dedup_new {capacity : Std.Usize} {state : opt.cfg.Dedup}
    (run : opt.cfg.Dedup.new capacity = ok state) : DedupRow state [] := by
  rw [opt.cfg.Dedup.new, bind_eq_ok] at run
  obtain ⟨marks, resized, run⟩ := run
  cases Result.ok_injective run
  refine empty_dedup_row zeroStamp_valid ?_
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32
    (alloc.vec.Vec.new Std.U32) capacity opt.cfg.NONE rfl
  rw [resized] at spec
  have contents := (WP.spec_ok marks).mp spec
  intro mark present
  change mark ∈ marks.val at present
  rw [contents] at present
  simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val,
    List.resize] at present
  exact present.2

private theorem reset_marks {marks cleared : alloc.vec.Vec Std.U32}
    (run : opt.cfg.Dedup.next_list_loop marks 0#usize = ok cleared) :
    ∀ mark ∈ cleared.val, mark = opt.cfg.NONE := by
  unfold opt.cfg.Dedup.next_list_loop at run
  refine Extracted.loop_partial _
    (fun (current, next) => ∀ index < next.val, ∀ mark,
      current.val[index]? = some mark → mark = opt.cfg.NONE)
    (fun output => ∀ mark ∈ output.val, mark = opt.cfg.NONE) ?_ _ ?_ _ run
  · rintro ⟨current, cursor⟩ prior
    constructor
    · intro output leaves
      simp only [opt.cfg.Dedup.next_list_loop.body] at leaves
      split at leaves
      · simp [bind_eq_ok] at leaves
      · rename_i outside
        cases Result.ok_injective leaves
        intro mark present
        obtain ⟨index, atIndex⟩ := List.mem_iff_getElem?.mp present
        have inside := (List.getElem?_eq_some_iff.mp atIndex).1
        have finished : current.val.length ≤ cursor.val := Nat.le_of_not_gt (by simpa using outside)
        exact prior index (by omega) mark atIndex
    · rintro ⟨new, later⟩ advance
      simp only [opt.cfg.Dedup.next_list_loop.body] at advance
      split at advance
      · rw [bind_eq_ok] at advance
        obtain ⟨⟨previous, put⟩, atCursor, advance⟩ := advance
        obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ atCursor
        change Std.bind (cursor + 1#usize) _ = _ at advance
        rw [bind_eq_ok] at advance
        obtain ⟨next, nextOK, advance⟩ := advance
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective advance))
        have nextAt := add1_ok _ _ nextOK
        intro index before mark present
        change (current.set cursor opt.cfg.NONE).val[index]? = some mark at present
        rw [alloc.vec.Vec.set_val_eq] at present
        by_cases same : index = cursor.val
        · subst index
          rw [List.getElem?_set_self inside] at present
          exact (Option.some.inj present).symm
        · rw [List.getElem?_set_ne (Ne.symm same)] at present
          exact prior index (by change index < next.val at before; omega) mark present
      · simp at advance
  · intro index before
    change index < (0#usize : Std.Usize).val at before
    simp at before

/-- Advancing the producer's stamp empties the row, including on the
sentinel rollover that clears the backing marks. -/
theorem production_dedup_next {input output : opt.cfg.Dedup} {row : List Std.U32}
    (valid : DedupRow input row) (run : input.next_list = ok output) :
    DedupRow output [] := by
  rw [opt.cfg.Dedup.next_list, bind_eq_ok] at run
  obtain ⟨next, advanced, run⟩ := run
  by_cases rollover : next = opt.cfg.NONE
  · rw [ite_eq_left rollover, bind_eq_ok] at run
    obtain ⟨cleared, reset, run⟩ := run
    cases Result.ok_injective run
    exact empty_dedup_row zeroStamp_valid (reset_marks reset)
  · rw [ite_eq_right rollover] at run
    cases Result.ok_injective run
    have arithmetic := UScalar.add_equiv input.stamp (1#u32)
    rw [advanced] at arithmetic
    simp at arithmetic
    have increased : next.val = input.stamp.val + 1 := by simpa using arithmetic.2.1
    refine ⟨rollover, ?_, ?_, List.nodup_nil⟩
    · intro mark present
      change mark = opt.cfg.NONE ∨ mark.val ≤ next.val
      exact (valid.stampBound mark present).imp_right (by omega)
    · intro node
      constructor
      · intro marked
        change input.mark.val[node.val]? = some next at marked
        rcases valid.stampBound next (List.mem_of_getElem? marked) with sentinel | old
        · exact (rollover sentinel).elim
        · omega
      · simp

def succTargetSegment (starts : Slice Std.U32) (blocks : Std.U32)
    (target : ssa.BlockId) (segment : Std.U32) : Prop :=
  target < blocks ∧ starts.val[target.val]? = some segment

/-- The edge buffer produced by `ssa.verify.build_segments` fits in `u32`. -/
def SegmentEdgesFit (f : ssa.SsaFunction) (_graph : opt.cfg.SegCfg) : Prop :=
  ∀ (g : ssa.verify.SegGraph), ssa.verify.build_segments f = ok g →
    g.slist.val.length < 2 ^ 32

def succSplitDestination (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row pc : Nat) (failure : ssa.BlockId) (segment : Std.U32) : Prop :=
  (∃ start base rel source : Std.U32,
    starts.val[row]? = some start ∧ offsets.val[row]? = some base ∧
    tags.val[base.val + pc]? = some rel ∧
    source.val = start.val + rel.val ∧ segment.val = source.val + 1) ∨
  succTargetSegment starts.slice blocks failure segment

def succFailureRows (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row : Nat) (pc : Nat) : List ssa.SsaInstr → List (Std.U32 → Prop)
  | [] => []
  | instruction :: rest =>
    let remaining := succFailureRows starts offsets tags blocks row (pc + 1) rest
    match edgeOf instruction with
    | none => remaining
    | some target => succSplitDestination starts offsets tags blocks row pc target :: remaining

def succRowRecords (actual : List Std.U32) (expected : Std.U32 → Prop) : Prop :=
  actual.Nodup ∧ ∀ segment, segment ∈ actual ↔ expected segment

def succTerminatorRow (starts : Slice Std.U32) (blocks : Std.U32)
    (term : ssa.SsaTerm) (segment : Std.U32) : Prop :=
  ∃ target ∈ termTargets term, succTargetSegment starts blocks target segment

def succFunctionRows (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row : Nat) : List ssa.SsaBlock → List (Std.U32 → Prop)
  | [] => []
  | block :: rest =>
    succFailureRows starts offsets tags blocks row 0 block.instrs.val ++
      succTerminatorRow starts.slice blocks block.term :: succFunctionRows starts offsets tags blocks (row + 1) rest

private def csrRowStarts (offset : Nat) : List (List Std.U32) → List Nat
  | [] => []
  | row :: rest => offset % 2 ^ 32 :: csrRowStarts (offset + row.length) rest

private theorem csrRowStarts_append (base : Nat) (a b : List (List Std.U32)) :
    csrRowStarts base (a ++ b) =
      csrRowStarts base a ++ csrRowStarts (base + a.flatten.length) b := by
  induction a generalizing base with
  | nil => simp [csrRowStarts]
  | cons row rest ih => simp [csrRowStarts, ih, Nat.add_assoc]

private def csrRowEnds (offset : Nat) : List (List Std.U32) → List Nat
  | [] => []
  | row :: rest =>
    (offset + row.length) % 2 ^ 32 :: csrRowEnds (offset + row.length) rest

private theorem csrRowEnds_snoc (offset : Nat) (rows : List (List Std.U32)) (last : List Std.U32) :
    csrRowEnds offset (rows ++ [last]) =
      csrRowEnds offset rows ++ [(offset + rows.flatten.length + last.length) % 2 ^ 32] := by
  induction rows generalizing offset with
  | nil => simp [csrRowEnds]
  | cons row rest ih => simp [csrRowEnds, ih, Nat.add_assoc]

private theorem starts_with_final_row (base : Nat) (split : List (List Std.U32))
    (last : List Std.U32) :
    csrRowStarts base (split ++ [last]) = base % 2 ^ 32 :: csrRowEnds base split := by
  induction split generalizing base with
  | nil => rfl
  | cons row rest ih => simp [csrRowStarts, csrRowEnds, ih]

private theorem csrRowStarts_size (offset : Nat) (rows : List (List Std.U32)) :
    (csrRowStarts offset rows).length = rows.length := by
  induction rows generalizing offset with
  | nil => rfl
  | cons row rest ih => simp [csrRowStarts, ih]

private theorem succFailureRows_size (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row pc : Nat) (instructions : List ssa.SsaInstr) :
    (succFailureRows starts offsets tags blocks row pc instructions).length = sideExitCount instructions := by
  induction instructions generalizing pc with
  | nil => rfl
  | cons instruction rest ih =>
    cases exit : edgeOf instruction <;> simp [succFailureRows, sideExitCount, exit, ih]

private theorem succFunctionRows_size (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row : Nat) (source : List ssa.SsaBlock) :
    (succFunctionRows starts offsets tags blocks row source).length = segmentCount source := by
  induction source generalizing row with
  | nil => rfl
  | cons block rest ih =>
    simp only [succFunctionRows, List.length_append, List.length_cons, succFailureRows_size, ih,
      segmentCount, List.map_cons, List.sum_cons]
    omega

/-- An edge in the source segment layout, including terminators and both
outcomes of side-exiting instructions. -/
def SegmentSuccessor (f : ssa.SsaFunction) (graph : opt.cfg.SegCfg)
    (source target : Std.U32) : Prop :=
  ∃ row : Std.U32 → Prop,
    (succFunctionRows graph.seg_start graph.ibase graph.seg
      (UScalar.cast .U32 f.blocks.len) 0 f.blocks.val)[source.val]? = some row ∧ row target

/-- Every path through the source segment layout from entry to the use
visits the definition segment. -/
def SegmentDominates (f : ssa.SsaFunction) (graph : opt.cfg.SegCfg)
    (definition use : Std.U32) : Prop :=
  definition = 0#u32 ∨
    ¬Relation.ReflTransGen
      (fun source target => SegmentSuccessor f graph source target ∧ target ≠ definition)
      0#u32 use

private theorem segmentDominates_of_csr {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {starts edges : Slice Std.U32} {definition use : Std.U32}
    (layout : ∀ source target, CsrSuccessor starts edges source target ↔ SegmentSuccessor f graph source target)
    (dominates : CsrDominates starts edges definition use) :
    SegmentDominates f graph definition use := by
  rcases dominates with entry | every
  · exact Or.inl entry
  · refine Or.inr (fun avoided => every ?_)
    clear every
    induction avoided with
    | refl => exact .refl
    | tail _ step prior => exact prior.tail ⟨(layout _ _).mpr step.1, step.2⟩

private theorem dominator_scalar_lookup
    {table : alloc.vec.Vec Std.U32} {node label : Std.U32}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      table (UScalar.cast .Usize node) = ok label) :
    table.val[node.val]? = some label := by
  obtain ⟨inside, found⟩ := vidx_ok _ _ _ read
  rw [← cast_usize node, List.getElem?_eq_getElem inside, ← found]

private theorem add_u32_val {a b c : Std.U32} (run : a + b = ok c) : c.val = a.val + b.val := by
  have fact := UScalar.add_equiv a b
  rw [run] at fact
  simp at fact
  exact fact.2.1

/-- Membership specification for a single verifier CSR row (duplicates allowed). -/
private def RawRowRecords (actual : List Std.U32) (expected : Std.U32 → Prop) : Prop :=
  ∀ segment, segment ∈ actual ↔ expected segment

private theorem rawRowRecords_snoc {previous : List (List Std.U32)} {expected : List (Std.U32 → Prop)}
    {current : List Std.U32} {spec : Std.U32 → Prop}
    (rows : List.Forall₂ RawRowRecords previous expected) (last : RawRowRecords current spec) :
    List.Forall₂ RawRowRecords (previous ++ [current]) (expected ++ [spec]) := by
  induction rows with
  | nil => exact .cons last .nil
  | cons first _ ih => exact .cons first ih

private theorem rawRowRecords_append
    {left right : List (List Std.U32)} {leftSpec rightSpec : List (Std.U32 → Prop)}
    (first : List.Forall₂ RawRowRecords left leftSpec)
    (second : List.Forall₂ RawRowRecords right rightSpec) :
    List.Forall₂ RawRowRecords (left ++ right) (leftSpec ++ rightSpec) := by
  induction first with
  | nil => exact second
  | cons row _ ih => exact .cons row ih

private theorem rawRowRecord_at {rows : List (List Std.U32)} {specs : List (Std.U32 → Prop)}
    (records : List.Forall₂ RawRowRecords rows specs) (index : Nat) {row : List Std.U32}
    (read : rows[index]? = some row) :
    ∃ spec, specs[index]? = some spec ∧ RawRowRecords row spec := by
  induction records generalizing index with
  | nil => simp at read
  | cons rec rest ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at read
      subst row
      exact ⟨_, rfl, rec⟩
    | succ index => exact ih index read

private theorem scalar_at_mapped {values : List Std.U32} {index expected : Nat}
    (read : (values.map UScalar.val)[index]? = some expected) :
    ∃ found : Std.U32, values[index]? = some found ∧ found.val = expected := by
  rw [List.getElem?_map] at read
  cases original : values[index]? with
  | none => simp [original] at read
  | some value =>
    rw [original, Option.map_some] at read
    exact ⟨value, rfl, Option.some.inj read⟩

private theorem csr_row_members {starts edges : alloc.vec.Vec Std.U32}
    {rows : List (List Std.U32)} {source target : Std.U32} {row : List Std.U32}
    (edgesAreRows : edges.val = rows.flatten)
    (positions : starts.val.map UScalar.val = csrRowStarts 0 rows ++ [edges.val.length % 2 ^ 32])
    (fits : edges.val.length < 2 ^ 32)
    (selected : rows[source.val]? = some row) :
    CsrSuccessor starts.deref edges.deref source target ↔ target ∈ row := by
  obtain ⟨inside, atRow⟩ := List.getElem?_eq_some_iff.mp selected
  let earlier := rows.take source.val
  let later := rows.drop (source.val + 1)
  have decomposition : earlier ++ row :: later = rows := by
    have join := List.take_append_drop source.val rows
    rw [List.drop_eq_getElem_cons inside, atRow] at join
    exact join
  have rowNumber : earlier.length = source.val := by
    simp [earlier, Nat.min_eq_left (Nat.le_of_lt inside)]
  have data : edges.val = earlier.flatten ++ (row ++ later.flatten) := by
    rw [edgesAreRows, ← decomposition, List.flatten_append, List.flatten_cons]
  have dataSize : edges.val.length = earlier.flatten.length + row.length + later.flatten.length := by
    rw [data]
    simp [Nat.add_assoc]
  have numeric : starts.val.map UScalar.val = csrRowStarts 0 (rows ++ [[]]) := by
    rw [positions, csrRowStarts_append, ← edgesAreRows]
    simp [csrRowStarts]
  have splitPositions : starts.val.map UScalar.val = csrRowStarts 0 earlier ++
      csrRowStarts earlier.flatten.length (row :: (later ++ [[]])) := by
    rw [numeric, ← decomposition, List.append_assoc, List.cons_append, csrRowStarts_append]
    simp
  have leftRead : (starts.val.map UScalar.val)[source.val]? = some earlier.flatten.length := by
    rw [splitPositions, List.getElem?_append_right (by simp [csrRowStarts_size, rowNumber])]
    rw [csrRowStarts_size, rowNumber, Nat.sub_self]
    change some (earlier.flatten.length % 2 ^ 32) = some earlier.flatten.length
    rw [Nat.mod_eq_of_lt (by omega : earlier.flatten.length < 2 ^ 32)]
  have rightRead : (starts.val.map UScalar.val)[source.val + 1]? =
      some (earlier.flatten.length + row.length) := by
    rw [splitPositions, List.getElem?_append_right (by simp [csrRowStarts_size, rowNumber])]
    have next : source.val + 1 - source.val = 1 := by omega
    have noWrap : earlier.flatten.length + row.length < 2 ^ 32 := by omega
    rw [csrRowStarts_size, rowNumber, next]
    cases later <;>
      change some ((earlier.flatten.length + row.length) % 2 ^ 32) =
        some (earlier.flatten.length + row.length) <;>
      rw [Nat.mod_eq_of_lt noWrap]
  obtain ⟨first, startsAt, startVal⟩ := scalar_at_mapped leftRead
  obtain ⟨last, endsAt, endVal⟩ := scalar_at_mapped rightRead
  have readSlot {index : Nat} (lo : first.val ≤ index) (hi : index < last.val) :
      edges.val[index]? = row[index - first.val]? := by
    rw [data, List.getElem?_append_right (by omega : earlier.flatten.length ≤ index),
      List.getElem?_append_left (by omega : index - earlier.flatten.length < row.length), startVal]
  constructor
  · rintro ⟨lo, hi, index, loAt, hiAt, lower, upper, found⟩
    have loEq := Option.some.inj (loAt.symm.trans (by simpa [alloc.vec.Vec.val] using startsAt))
    have hiEq := Option.some.inj (hiAt.symm.trans (by simpa [alloc.vec.Vec.val] using endsAt))
    rw [loEq] at lower
    rw [hiEq] at upper
    have fromBuffer : edges.val[index]? = some target := by simpa [alloc.vec.Vec.val] using found
    rw [readSlot lower upper] at fromBuffer
    exact List.mem_of_getElem? fromBuffer
  · intro member
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp member
    have valid := (List.getElem?_eq_some_iff.mp found).1
    have upper : first.val + index < last.val := by omega
    refine ⟨first, last, first.val + index, ?_, ?_, by omega, upper, ?_⟩
    · simpa [alloc.vec.Vec.val] using startsAt
    · simpa [alloc.vec.Vec.val] using endsAt
    · simpa [alloc.vec.Vec.val] using
        (readSlot (show first.val ≤ first.val + index by omega) upper).trans (by simpa using found)

private theorem verify_term_succs_spec {term : ssa.SsaTerm}
    {out : alloc.vec.Vec (ssa.BlockId × Std.Usize)}
    (run : ssa.verify.term_succs term (alloc.vec.Vec.new (ssa.BlockId × Std.Usize)) = ok out) :
    ∀ t : ssa.BlockId, (∃ k, (t, k) ∈ out.val) ↔ t ∈ termTargets term := by
  intro t
  cases term <;> simp only [ssa.verify.term_succs, termTargets] at run ⊢
  all_goals
    try
      cases Result.ok_injective run
      simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
  case Jump tgt =>
    rw [push_ok _ _ _ run]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val]
  case Branch c th el =>
    simp only [bind_eq_ok] at run
    obtain ⟨v1, p1, p2⟩ := run
    rw [push_ok _ _ _ p2, push_ok _ _ _ p1]
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val,
      List.nil_append, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩
  case Switch v _kind cases defTgt _defArgs =>
    simp only [bind_eq_ok] at run
    obtain ⟨v1, hloop, pdef⟩ := run
    rw [push_ok _ _ _ pdef]
    have hloopSpec : ∀ (acc : alloc.vec.Vec (ssa.BlockId × Std.Usize)) (start : Std.Usize)
        (res : alloc.vec.Vec (ssa.BlockId × Std.Usize)),
        ssa.verify.term_succs_loop cases acc start = ok res →
        ∀ t', (∃ k, (t', k) ∈ res.val) ↔ (∃ k, (t', k) ∈ acc.val) ∨
          ∃ c ∈ cases.val.drop start.val, c.target = t' := by
      intro acc start res hr
      unfold ssa.verify.term_succs_loop at hr
      refine Extracted.loop_partial _
        (fun (a, i) => ∀ t', ((∃ k, (t', k) ∈ a.val) ∨ ∃ c ∈ cases.val.drop i.val, c.target = t') ↔
          ((∃ k, (t', k) ∈ acc.val) ∨ ∃ c ∈ cases.val.drop start.val, c.target = t'))
        (fun a => ∀ t', (∃ k, (t', k) ∈ a.val) ↔
          ((∃ k, (t', k) ∈ acc.val) ∨ ∃ c ∈ cases.val.drop start.val, c.target = t'))
        ?_ _ (fun _ => Iff.rfl) _ hr
      rintro ⟨a, i⟩ hi
      constructor
      · intro out done
        simp only [ssa.verify.term_succs_loop.body] at done
        split at done
        · simp [bind_eq_ok, lift, bind_ok] at done
        · rename_i hge
          cases ControlFlow.done.inj (Result.ok_injective done)
          have hfin : cases.val.length ≤ i.val := Nat.le_of_not_gt (by simpa using hge)
          intro t'
          simpa [List.drop_eq_nil_of_le hfin] using hi t'
      · rintro ⟨a', i'⟩ step
        simp only [ssa.verify.term_succs_loop.body] at step
        split at step
        · rename_i hlt
          simp only [bind_eq_ok, lift, bind_ok] at step
          obtain ⟨sc, scRead, a1, p1, i1, i1Ok, step⟩ := step
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
          obtain ⟨hIn, hAt⟩ := vidx_ok _ _ _ scRead
          intro t'
          rw [← hi t', push_ok _ _ _ p1, add1_ok _ _ i1Ok, List.drop_eq_getElem_cons hIn, ← hAt]
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro (⟨k, hk | hk⟩ | ⟨c, hc, hct⟩)
            · exact Or.inl ⟨k, hk⟩
            · exact Or.inr ⟨sc, Or.inl rfl, (Prod.mk.inj (hk.resolve_right (by simp))).1.symm⟩
            · exact Or.inr ⟨c, Or.inr hc, hct⟩
          · rintro (⟨k, hk⟩ | ⟨c, rfl | hc, hct⟩)
            · exact Or.inl ⟨k, Or.inl hk⟩
            · exact Or.inl ⟨c.args.len, Or.inr (by simp [hct])⟩
            · exact Or.inr ⟨c, hc, hct⟩
        · simp at step
    have hres := hloopSpec _ _ _ hloop t
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val,
      List.not_mem_nil, exists_false, false_or, UScalar.ofNatCore_val_eq, List.drop_zero] at hres
    simp only [List.mem_append, List.mem_singleton, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨k, hk | ⟨rfl, rfl⟩⟩
      · exact Or.inl ((hres).mp ⟨k, hk⟩)
      · exact Or.inr rfl
    · rintro (hc | rfl)
      · obtain ⟨k, hk⟩ := (hres).mpr hc
        exact ⟨k, Or.inl hk⟩
      · exact ⟨_, Or.inr ⟨rfl, rfl⟩⟩

private theorem build_segments_loop2_loop1_spec {nb : Std.Usize} {base : alloc.vec.Vec Std.U32}
    {ts : alloc.vec.Vec (ssa.BlockId × Std.Usize)}
    {slist slistOut : alloc.vec.Vec Std.U32} {start : Std.Usize}
    (nbFit : nb.val < 2 ^ 32)
    (run : ssa.verify.build_segments_loop2_loop1 nb base slist start ts = ok slistOut) :
    ∃ added : List Std.U32, slistOut.val = slist.val ++ added ∧
      ∀ seg : Std.U32, seg ∈ added ↔
        ∃ p ∈ ts.val.drop start.val,
          p.1 < UScalar.cast .U32 nb ∧ base.val[p.1.val]? = some seg := by
  unfold ssa.verify.build_segments_loop2_loop1 at run
  refine Extracted.loop_partial _
    (fun (cur, k) => ∃ added, cur.val = slist.val ++ added ∧
      ∀ seg, (seg ∈ added ∨ ∃ p ∈ ts.val.drop k.val,
        p.1 < UScalar.cast .U32 nb ∧ base.val[p.1.val]? = some seg) ↔
        ∃ p ∈ ts.val.drop start.val,
          p.1 < UScalar.cast .U32 nb ∧ base.val[p.1.val]? = some seg)
    (fun cur => ∃ added, cur.val = slist.val ++ added ∧
      ∀ seg, seg ∈ added ↔
        ∃ p ∈ ts.val.drop start.val,
          p.1 < UScalar.cast .U32 nb ∧ base.val[p.1.val]? = some seg)
    ?_ _ ⟨[], by simp, fun _ => by simp⟩ _ run
  rintro ⟨cur, k⟩ ⟨added, hcur, hmem⟩
  constructor
  · intro out done
    simp only [ssa.verify.build_segments_loop2_loop1.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i hge
      cases ControlFlow.done.inj (Result.ok_injective done)
      have hfin : ts.val.length ≤ k.val := Nat.le_of_not_gt (by simpa using hge)
      exact ⟨added, hcur, fun seg => by simpa [List.drop_eq_nil_of_le hfin] using hmem seg⟩
  · rintro ⟨cur', k'⟩ step
    simp only [ssa.verify.build_segments_loop2_loop1.body] at step
    split at step
    · rename_i hlt
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨⟨bi, idx⟩, pRead, step⟩ := step
      obtain ⟨cur1, hpush, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hIn, hAt⟩ := vidx_ok _ _ _ pRead
      have hstepMem : ∃ extra, cur1.val = cur.val ++ extra ∧
          ∀ seg, seg ∈ extra ↔ bi < UScalar.cast .U32 nb ∧ base.val[bi.val]? = some seg := by
        split at hpush
        · rename_i hbiLt
          rw [bind_eq_ok] at hpush
          obtain ⟨seg0, segRead, pushOk⟩ := hpush
          obtain ⟨hsegIn, hsegAt⟩ := vidx_ok _ _ _ segRead
          have hsegLookup : base.val[bi.val]? = some seg0 := by
            rw [← cast_usize bi, List.getElem?_eq_getElem hsegIn, ← hsegAt]
          have hbiLt' : bi < UScalar.cast .U32 nb := by
            show bi.val < (UScalar.cast .U32 nb).val
            rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
            have : bi.val < nb.val := by simpa [cast_usize] using hbiLt
            omega
          refine ⟨[seg0], push_ok _ _ _ pushOk, fun seg => ?_⟩
          simp [hsegLookup, hbiLt', eq_comm]
        · rename_i hbiGe
          cases Result.ok_injective hpush
          have hnot : ¬ bi < UScalar.cast .U32 nb := by
            intro h
            have hlt' : bi.val < (UScalar.cast .U32 nb).val := h
            rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq] at hlt'
            have : ¬ bi.val < nb.val := by simpa [cast_usize] using hbiGe
            omega
          exact ⟨[], by simp, fun _ => by simp [hnot]⟩
      obtain ⟨extra, hcur1, hextra⟩ := hstepMem
      refine ⟨added ++ extra, by rw [hcur1, hcur, List.append_assoc], fun seg => ?_⟩
      rw [← hmem seg, add1_ok _ _ hk1, List.drop_eq_getElem_cons hIn, ← hAt]
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · obtain ⟨h1, h2⟩ := (hextra seg).mp h
          exact Or.inr ⟨(bi, idx), Or.inl rfl, h1, h2⟩
        · obtain ⟨p, hp, hrest⟩ := h
          exact Or.inr ⟨p, Or.inr hp, hrest⟩
      · rintro (h | ⟨p, rfl | hmem', h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ((hextra seg).mpr ⟨h1, h2⟩))
        · exact Or.inr ⟨p, hmem', h1, h2⟩
    · simp at step

private theorem build_segments_loop2_loop0_spec {nb b : Std.Usize}
    {base ibase segs : alloc.vec.Vec Std.U32} {blk : ssa.SsaBlock}
    {sstart slist sstartOut slistOut : alloc.vec.Vec Std.U32}
    {segInit : Std.U32} {pcInit : Std.Usize} {term : ssa.SsaTerm}
    (nbFit : nb.val < 2 ^ 32)
    (hbaseAt : ∃ b0 : Std.U32, base.val[b.val]? = some b0)
    (hsegLookup : ∀ pc : Nat, pc < blk.instrs.val.length →
      ∃ ib0 rel : Std.U32, ibase.val[b.val]? = some ib0 ∧
        segs.val[ib0.val + pc]? = some rel ∧
        rel.val = sideExitCount (blk.instrs.val.take pc))
    (hinitSeg : segInit.val = sideExitCount (blk.instrs.val.take pcInit.val))
    (run : ssa.verify.build_segments_loop2_loop0 nb base b sstart slist blk segInit pcInit =
      ok (sstartOut, slistOut, term)) :
    ∃ completed, slistOut.val = slist.val ++ completed.flatten ∧
      sstartOut.val.map UScalar.val =
        sstart.val.map UScalar.val ++ csrRowEnds slist.val.length completed ∧
      List.Forall₂ RawRowRecords completed
        (succFailureRows base ibase segs (UScalar.cast .U32 nb) b.val pcInit.val
          (blk.instrs.val.drop pcInit.val)) ∧
      term = blk.term := by
  let pending (cursor : Nat) :=
    succFailureRows base ibase segs (UScalar.cast .U32 nb) b.val cursor (blk.instrs.val.drop cursor)
  unfold ssa.verify.build_segments_loop2_loop0 at run
  refine Extracted.loop_partial _
    (fun (ss, sl, s, k) => ∃ completed expected,
      sl.val = slist.val ++ completed.flatten ∧
      ss.val.map UScalar.val = sstart.val.map UScalar.val ++ csrRowEnds slist.val.length completed ∧
      List.Forall₂ RawRowRecords completed expected ∧
      expected ++ pending k.val = pending pcInit.val ∧
      s.val = sideExitCount (blk.instrs.val.take k.val))
    (fun (ss, sl, t) => ∃ completed,
      sl.val = slist.val ++ completed.flatten ∧
      ss.val.map UScalar.val = sstart.val.map UScalar.val ++ csrRowEnds slist.val.length completed ∧
      List.Forall₂ RawRowRecords completed (pending pcInit.val) ∧
      t = blk.term)
    ?_ _ ⟨[], [], by simp, by simp [csrRowEnds], .nil, rfl, hinitSeg⟩ _ run
  rintro ⟨ss, sl, s, k⟩ ⟨completed, expected, hsl, hss, hrec, hrem, hsVal⟩
  constructor
  · rintro ⟨aSs, aSl, aT⟩ done
    simp only [ssa.verify.build_segments_loop2_loop0.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i hge
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      have hfin : blk.instrs.val.length ≤ k.val := Nat.le_of_not_gt (by simpa using hge)
      have hall : expected = pending pcInit.val := by
        simpa [pending, List.drop_eq_nil_of_le hfin, succFailureRows] using hrem
      exact ⟨completed, hsl, hss, hall ▸ hrec, rfl⟩
  · rintro ⟨ss', sl', s', k'⟩ step
    simp only [ssa.verify.build_segments_loop2_loop0.body] at step
    split at step
    · rename_i hlt
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨si, siRead, o, oRun, ⟨ss1, sl1, s1⟩, hbranch, step⟩ := step
      obtain ⟨k1, hk1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hIn, hAt⟩ := vidx_ok _ _ _ siRead
      have hnextK := add1_ok _ _ hk1
      have hside : edgeOf si = o := by
        rw [BeamcProofs.Ssa.instr_edge_eq] at oRun
        exact Result.ok_injective oRun
      have htakeSucc : blk.instrs.val.take (k.val + 1) = blk.instrs.val.take k.val ++ [si] := by
        rw [List.take_succ_eq_append_getElem hIn, hAt]
      have hunroll : pending k.val =
          match edgeOf si with
          | none => pending (k.val + 1)
          | some target =>
            succSplitDestination base ibase segs (UScalar.cast .U32 nb) b.val k.val target ::
              pending (k.val + 1) := by
        simp only [pending, List.drop_eq_getElem_cons hIn, ← hAt, succFailureRows]
      cases o with
      | none =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbranch)
        refine ⟨completed, expected, hsl, hss, hrec, ?_, ?_⟩
        · rw [hnextK]; rw [hunroll, hside] at hrem; exact hrem
        · rw [hnextK, htakeSucc, sideExitCount, List.filter_append]
          simp [← hside, hsVal, sideExitCount]
      | some tgt =>
        obtain ⟨b0, bRead, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
        obtain ⟨src, srcAdd, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
        obtain ⟨sl2, hfailPush, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
        obtain ⟨cont, contAdd, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
        obtain ⟨sl3, hcontPush, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
        obtain ⟨s2, s2Add, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
        obtain ⟨ss2, hssPush, hbrEq⟩ := (bind_eq_ok _ _ _).mp hbranch
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hbrEq)
        have hb0At : base.val[b.val]? = some b0 := by
          obtain ⟨hbi, hbv⟩ := vidx_ok _ _ _ bRead
          rw [List.getElem?_eq_getElem hbi, ← hbv]
        obtain ⟨ib0, rel, hibAt, hrelAt, hrelVal⟩ := hsegLookup k.val hIn
        have hsrcVal : src.val = b0.val + rel.val := by
          rw [add_u32_val srcAdd, hsVal, hrelVal]
        have hcontVal : cont.val = src.val + 1 := add_u32_val contAdd
        have hfailMem : ∃ failList, sl2.val = sl.val ++ failList ∧
            ∀ seg, seg ∈ failList ↔
              succTargetSegment base.slice (UScalar.cast .U32 nb) tgt seg := by
          split at hfailPush
          · rename_i htLt
            rw [bind_eq_ok] at hfailPush
            obtain ⟨tSeg, tRead, tPush⟩ := hfailPush
            obtain ⟨hti, htv⟩ := vidx_ok _ _ _ tRead
            have htLookup : base.slice.val[tgt.val]? = some tSeg := by
              change base.val[tgt.val]? = some tSeg
              rw [← cast_usize tgt, List.getElem?_eq_getElem hti, ← htv]
            have htLt' : tgt < UScalar.cast .U32 nb := by
              show tgt.val < (UScalar.cast .U32 nb).val
              rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
              have : tgt.val < nb.val := by simpa [cast_usize] using htLt
              omega
            refine ⟨[tSeg], push_ok _ _ _ tPush, fun seg => ?_⟩
            simp [succTargetSegment, htLookup, htLt', eq_comm]
          · rename_i htGe
            cases Result.ok_injective hfailPush
            have hnot : ¬ tgt < UScalar.cast .U32 nb := by
              intro h
              have hlt' : tgt.val < (UScalar.cast .U32 nb).val := h
              rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq] at hlt'
              have : ¬ tgt.val < nb.val := by simpa [cast_usize] using htGe
              omega
            exact ⟨[], by simp, fun _ => by simp [succTargetSegment, hnot]⟩
        obtain ⟨failList, hsl2, hfailSpec⟩ := hfailMem
        let row := failList ++ [cont]
        have hrowSpec : RawRowRecords row
            (succSplitDestination base ibase segs (UScalar.cast .U32 nb) b.val k.val tgt) := by
          intro seg
          rw [List.mem_append, List.mem_singleton, hfailSpec, succSplitDestination, or_comm]
          refine or_congr ?_ Iff.rfl
          constructor
          · rintro rfl
            exact ⟨b0, ib0, rel, src, hb0At, hibAt, hrelAt, hsrcVal, hcontVal⟩
          · rintro ⟨b0', ib0', rel', src', hb', hib', hr', hs', hc'⟩
            cases Option.some.inj (hb0At.symm.trans hb')
            cases Option.some.inj (hibAt.symm.trans hib')
            cases Option.some.inj (hrelAt.symm.trans hr')
            exact UScalar.eq_of_val_eq (hc'.trans (by omega))
        refine ⟨completed ++ [row], expected ++ [_], ?_, ?_,
          rawRowRecords_snoc hrec hrowSpec, ?_, ?_⟩
        · rw [push_ok _ _ _ hcontPush, hsl2, hsl]
          simp [row, List.append_assoc]
        · rw [push_ok _ _ _ hssPush, List.map_append, List.map_singleton, hss, csrRowEnds_snoc,
            List.append_assoc]
          have hlen : sl'.val.length = slist.val.length + completed.flatten.length + row.length := by
            rw [push_ok _ _ _ hcontPush, hsl2, hsl]
            simp [row, List.append_assoc, Nat.add_assoc]
          simp [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, alloc.vec.Vec.len_val, hlen,
            List.append_assoc, Nat.add_assoc]
        · rw [hnextK, List.append_assoc, List.singleton_append]
          rw [hunroll, hside] at hrem; exact hrem
        · rw [hnextK, htakeSucc, sideExitCount, List.filter_append]
          simp [hside, hsVal, add_u32_val s2Add, sideExitCount, Nat.add_assoc, Nat.add_comm]
    · simp at step

private theorem build_segments_loop2_spec {v : alloc.vec.Vec ssa.SsaBlock}
    {nb start : Std.Usize} {base ibase segs sstart slist sstartOut slistOut : alloc.vec.Vec Std.U32}
    (nbEq : nb = v.len) (nbFit : nb.val < 2 ^ 32)
    (hbaseAt : ∀ b : Nat, b < v.val.length → ∃ b0 : Std.U32, base.val[b]? = some b0)
    (hsegLookup : ∀ b : Nat, (hb : b < v.val.length) →
      ∀ pc : Nat, pc < (v.val[b]'hb).instrs.val.length →
        ∃ ib0 rel : Std.U32, ibase.val[b]? = some ib0 ∧
          segs.val[ib0.val + pc]? = some rel ∧
          rel.val = sideExitCount ((v.val[b]'hb).instrs.val.take pc))
    (run : ssa.verify.build_segments_loop2 v nb base start sstart slist =
      ok (sstartOut, slistOut)) :
    ∃ completed, slistOut.val = slist.val ++ completed.flatten ∧
      sstartOut.val.map UScalar.val =
        sstart.val.map UScalar.val ++ csrRowStarts slist.val.length completed ∧
      List.Forall₂ RawRowRecords completed
        (succFunctionRows base ibase segs (UScalar.cast .U32 nb) start.val (v.val.drop start.val)) := by
  let pending (cursor : Nat) :=
    succFunctionRows base ibase segs (UScalar.cast .U32 nb) cursor (v.val.drop cursor)
  unfold ssa.verify.build_segments_loop2 at run
  refine Extracted.loop_partial _
    (fun (cursor, ss, sl) => ∃ completed expected,
      sl.val = slist.val ++ completed.flatten ∧
      ss.val.map UScalar.val = sstart.val.map UScalar.val ++ csrRowStarts slist.val.length completed ∧
      List.Forall₂ RawRowRecords completed expected ∧
      expected ++ pending cursor.val = pending start.val)
    (fun (ss, sl) => ∃ completed,
      sl.val = slist.val ++ completed.flatten ∧
      ss.val.map UScalar.val = sstart.val.map UScalar.val ++ csrRowStarts slist.val.length completed ∧
      List.Forall₂ RawRowRecords completed (pending start.val))
    ?_ _ ⟨[], [], by simp, by simp [csrRowStarts], .nil, rfl⟩ _ run
  rintro ⟨cursor, ss, sl⟩ ⟨completed, expected, hsl, hss, hrec, hrem⟩
  constructor
  · rintro ⟨aSs, aSl⟩ done
    simp only [ssa.verify.build_segments_loop2.body] at done
    split at done
    · simp [bind_eq_ok, lift, bind_ok] at done
    · rename_i hge
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
      have hfin : v.val.length ≤ cursor.val := by
        rw [nbEq] at hge
        exact Nat.le_of_not_gt (by simpa using hge)
      have hall : expected = pending start.val := by
        simpa [pending, List.drop_eq_nil_of_le hfin, succFunctionRows] using hrem
      exact ⟨completed, hsl, hss, hall ▸ hrec⟩
  · rintro ⟨cursor', ss', sl'⟩ step
    simp only [ssa.verify.build_segments_loop2.body] at step
    split at step
    · rename_i hlt
      simp only [bind_eq_ok, lift, bind_ok] at step
      obtain ⟨blk, blkRead, ss1, hssOpen, ⟨ss2, sl1, st⟩, hloop0, step⟩ := step
      obtain ⟨ts, hts, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨sl2, hloop1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨cur1, hcur1, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      obtain ⟨hIn, hAt⟩ := vidx_ok _ _ _ blkRead
      have hsegCur : ∀ pc : Nat, pc < blk.instrs.val.length →
          ∃ ib0 rel : Std.U32, ibase.val[cursor.val]? = some ib0 ∧
            segs.val[ib0.val + pc]? = some rel ∧
            rel.val = sideExitCount (blk.instrs.val.take pc) := by
        rw [hAt]; exact hsegLookup cursor.val hIn
      obtain ⟨splitRows, hsl1, hss2, hsplitRec, rfl⟩ :=
        build_segments_loop2_loop0_spec nbFit (hbaseAt cursor.val hIn) hsegCur rfl hloop0
      obtain ⟨last, hsl2, hlastMem⟩ := build_segments_loop2_loop1_spec nbFit hloop1
      have htermSpec := verify_term_succs_spec hts
      have hlastRec : RawRowRecords last (succTerminatorRow base.slice (UScalar.cast .U32 nb) blk.term) := by
        intro seg
        rw [hlastMem seg, succTerminatorRow]
        simp only [UScalar.ofNatCore_val_eq, List.drop_zero, succTargetSegment]
        constructor
        · rintro ⟨⟨t, k⟩, hmem, hltT, hbAt⟩
          exact ⟨t, (htermSpec t).mp ⟨k, hmem⟩, hltT, by simpa [alloc.vec.Vec.val] using hbAt⟩
        · rintro ⟨t, hmem, hltT, hbAt⟩
          obtain ⟨k, hk⟩ := (htermSpec t).mpr hmem
          exact ⟨(t, k), hk, hltT, by simpa [alloc.vec.Vec.val] using hbAt⟩
      let specs := succFailureRows base ibase segs (UScalar.cast .U32 nb) cursor.val 0 blk.instrs.val ++
        [succTerminatorRow base.slice (UScalar.cast .U32 nb) blk.term]
      have hseen : List.Forall₂ RawRowRecords (splitRows ++ [last]) specs :=
        rawRowRecords_snoc (by simpa only [UScalar.ofNatCore_val_eq, List.drop_zero] using hsplitRec) hlastRec
      refine ⟨completed ++ (splitRows ++ [last]), expected ++ specs, ?_, ?_,
        rawRowRecords_append hrec hseen, ?_⟩
      · rw [hsl2, hsl1, hsl]; simp [List.append_assoc]
      · have hsize : sl.val.length = slist.val.length + completed.flatten.length := by
          simpa only [List.length_append] using congrArg List.length hsl
        rw [hss2, push_ok _ _ _ hssOpen, List.map_append, List.map_singleton,
          csrRowStarts_append, starts_with_final_row, hss]
        simp [UScalar.cast_val_eq, hsize, List.append_assoc]
      · rw [add1_ok _ _ hcur1, List.append_assoc]
        have hatBlk : pending cursor.val = specs ++ pending (cursor.val + 1) := by
          simp [pending, List.drop_eq_getElem_cons hIn, ← hAt, succFunctionRows, specs]
        rw [hatBlk] at hrem; exact hrem
    · simp at step

private theorem build_segments_loop1_lookup {blocks : alloc.vec.Vec ssa.SsaBlock}
    {nb : Std.Usize} {base0 ibase0 seg0 base1 ibase1 seg1 : alloc.vec.Vec Std.U32}
    {total : Std.U32}
    (run : ssa.verify.build_segments_loop1 blocks nb base0 ibase0 0#usize seg0 0#u32 =
      ok (base1, ibase1, seg1, total))
    (hbase0Empty : base0.val = [])
    (hibase0Empty : ibase0.val = [])
    (hseg0Empty : seg0.val = [])
    (hnbEq : nb = blocks.len)
    (hsegFit : instructionCount blocks.val < 2 ^ 32) :
    base1.val.length = blocks.val.length ∧
    ibase1.val.length = blocks.val.length ∧
    total.val = segmentCount blocks.val ∧
    (∀ b : Nat, b < blocks.val.length → ∃ b0 : Std.U32, base1.val[b]? = some b0) ∧
    (∀ b : Nat, (hb : b < blocks.val.length) →
      ∀ pc : Nat, pc < (blocks.val[b]'hb).instrs.val.length →
        ∃ ib0 rel : Std.U32, ibase1.val[b]? = some ib0 ∧
          seg1.val[ib0.val + pc]? = some rel ∧
          rel.val = sideExitCount ((blocks.val[b]'hb).instrs.val.take pc)) := by
  have hsegNumsLen : ∀ (n : Nat) (l : List ssa.SsaInstr),
      (segmentNumbers n l).length = l.length := by
    intro n l; induction l generalizing n with
    | nil => rfl
    | cons _ _ ih => simp [segmentNumbers, ih]
  have hsegNumsAt : ∀ (n : Nat) (l : List ssa.SsaInstr) (k : Nat),
      k < l.length → (segmentNumbers n l)[k]? = some (n + sideExitCount (l.take k)) := by
    intro n l k hk; induction l generalizing n k with
    | nil => simp at hk
    | cons hd tl ih =>
      cases k with
      | zero => simp [segmentNumbers, sideExitCount]
      | succ k =>
        simp only [segmentNumbers, List.getElem?_cons_succ, List.take_succ_cons,
          sideExitCount, List.filter_cons]
        rw [ih (n + (edgeOf hd).isSome.toNat) k (by simpa using hk)]
        cases edgeOf hd <;> simp [sideExitCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  let inv (b ib sg : alloc.vec.Vec Std.U32) (cur : Std.Usize) (s : Std.U32) :=
    cur.val ≤ blocks.val.length ∧
    b.val.length = cur.val ∧ ib.val.length = cur.val ∧
    sg.val.length = instructionCount (blocks.val.take cur.val) ∧
    s.val = segmentCount (blocks.val.take cur.val) ∧
    (∀ i : Nat, i < cur.val → ∀ pc : Nat,
      (hi : i < blocks.val.length) → pc < (blocks.val[i]'hi).instrs.val.length →
        ∃ ib0 rel : Std.U32, ib.val[i]? = some ib0 ∧
          sg.val[ib0.val + pc]? = some rel ∧
          rel.val = sideExitCount ((blocks.val[i]'hi).instrs.val.take pc))
  have initInv : inv base0 ibase0 seg0 0#usize 0#u32 := by
    refine ⟨Nat.zero_le _, by simp [hbase0Empty], by simp [hibase0Empty], ?_, ?_, fun i hi => by simp at hi⟩
    · simp [hseg0Empty, instructionCount]
    · simp [segmentCount]
  unfold ssa.verify.build_segments_loop1 at run
  have hdone := Extracted.loop_partial _
    (fun (b, ib, cur, sg, s) => inv b ib sg cur s)
    (fun (b, ib, sg, s) => inv b ib sg blocks.len s)
    ?_ _ initInv _ run
  · have htake : blocks.val.take blocks.val.length = blocks.val := List.take_length
    refine ⟨hdone.2.1, hdone.2.2.1, by simpa [htake] using hdone.2.2.2.2.1, ?_,
      fun i hi pc hpc => hdone.2.2.2.2.2 i hi pc hi hpc⟩
    intro b hb
    have hbLt : b < base1.val.length := by
      have hlen : blocks.len.val = blocks.val.length := by simp [alloc.vec.Vec.len_val]
      omega
    exact ⟨base1.val[b]'hbLt, List.getElem?_eq_getElem hbLt⟩
  · rintro ⟨b, ib, cur, sg, s⟩ ⟨hcurLe, hbL, hibL, hsgL, hsTot, hsg⟩
    constructor
    · rintro ⟨b', ib', sg', s'⟩ done
      simp only [ssa.verify.build_segments_loop1.body] at done
      split at done
      · simp [bind_eq_ok, lift, bind_ok] at done
      · rename_i hge
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective done))
        have hcurEq : cur = blocks.len := by
          apply UScalar.eq_of_val_eq
          rw [hnbEq] at hge
          have : blocks.val.length ≤ cur.val := Nat.le_of_not_gt (by simpa using hge)
          change cur.val = blocks.val.length
          omega
        subst hcurEq
        exact ⟨hcurLe, hbL, hibL, hsgL, hsTot, hsg⟩
    · rintro ⟨b', ib', cur', sg', s'⟩ step
      simp only [ssa.verify.build_segments_loop1.body] at step
      split at step
      · rename_i hlt
        simp only [bind_eq_ok, lift, bind_ok] at step
        obtain ⟨b1, hbPush, ib1, hibPush, ⟨sg1, s1⟩, hinner, step⟩ := step
        obtain ⟨i2, hi2, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨tot1, htot1, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨cur1, hcur1, step⟩ := (bind_eq_ok _ _ _).mp step
        have hstepEq := ControlFlow.cont.inj (Result.ok_injective step)
        simp only [Prod.mk.injEq] at hstepEq
        obtain ⟨hb', hib', hcur', hsg', hs'⟩ := hstepEq
        subst b' ib' cur' sg' s'
        have hcurLt : cur.val < blocks.val.length := by rw [hnbEq] at hlt; exact hlt
        have hb1V := push_ok _ _ _ hbPush
        have hib1V := push_ok _ _ _ hibPush
        have hcur1V := add1_ok _ _ hcur1
        have hblkRead : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock)
            blocks cur = ok (blocks.val[cur.val]'hcurLt) := by
          obtain ⟨got, hr, hm⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).mp
            (alloc.vec.Vec.index_usize_spec blocks cur hcurLt)
          rw [alloc.vec.Vec.index_slice_index, hr, hm]
        obtain ⟨hmap, hs1V⟩ := production_block_segments hblkRead hinner
        obtain ⟨added, hsgPref⟩ := production_block_segments_prefix hblkRead hinner
        have htakeSucc : blocks.val.take (cur.val + 1) =
            blocks.val.take cur.val ++ [blocks.val[cur.val]'hcurLt] :=
          List.take_succ_eq_append_getElem hcurLt
        have hsgMapLen : sg1.val.length = sg.val.length + (blocks.val[cur.val]'hcurLt).instrs.val.length := by
          have := congrArg List.length hmap
          simp only [List.length_map, List.length_append, UScalar.ofNatCore_val_eq,
            List.drop_zero, hsegNumsLen] at this
          exact this
        have hsgMono : sg.val.length ≤ instructionCount blocks.val := by
          have h := hsgL
          have hle : instructionCount (blocks.val.take cur.val) ≤ instructionCount blocks.val := by
            simp only [instructionCount]
            have hsum := congrArg (List.map (fun bk : ssa.SsaBlock => bk.instrs.val.length))
              (List.take_append_drop cur.val blocks.val)
            have hsum' := congrArg List.sum hsum
            simp only [List.map_append, List.sum_append] at hsum'
            omega
          omega
        have hsgLt : sg.val.length < 2 ^ 32 := lt_of_le_of_lt hsgMono hsegFit
        have hcastSg : (UScalar.cast .U32 sg.len : Std.U32).val = sg.val.length := by
          rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
          exact Nat.mod_eq_of_lt hsgLt
        refine ⟨by rw [hcur1V]; omega,
          by rw [hb1V, List.length_append, List.length_singleton, hbL, hcur1V],
          by rw [hib1V, List.length_append, List.length_singleton, hibL, hcur1V],
          ?_, ?_, ?_⟩
        · rw [hcur1V, htakeSucc, hsgMapLen, hsgL]
          simp only [instructionCount, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
        · rw [hcur1V, htakeSucc, add_u32_val htot1, add_u32_val hi2, hsTot, hs1V]
          simp only [segmentCount, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, UScalar.ofNatCore_val_eq, Nat.add_assoc]
          simp only [UScalar.ofNatCore_val_eq, List.drop_zero]
          omega
        · intro i hi pc hbi hpc
          by_cases hcur : i = cur.val
          · subst i
            have hibAt : ib1.val[cur.val]? = some (UScalar.cast .U32 sg.len) := by
              rw [hib1V, List.getElem?_append_right (by omega), hibL, Nat.sub_self]; rfl
            let rel := sg1.val[sg.val.length + pc]'(by omega)
            refine ⟨UScalar.cast .U32 sg.len, rel, hibAt, ?_, ?_⟩
            · rw [hcastSg]; exact List.getElem?_eq_getElem (by omega)
            · have hm := congrArg (fun l => l[sg.val.length + pc]?) hmap
              simp only [List.getElem?_map, UScalar.ofNatCore_val_eq, List.drop_zero] at hm
              rw [List.getElem?_append_right (by simp : (sg.val.map UScalar.val).length ≤ sg.val.length + pc),
                List.length_map, Nat.add_sub_cancel_left, hsegNumsAt 0 _ pc hpc] at hm
              have hsg1At : sg1.val[sg.val.length + pc]? = some rel := List.getElem?_eq_getElem (by omega)
              rw [hsg1At] at hm
              simpa using hm
          · have hiLt : i < cur.val := by omega
            obtain ⟨ib0, rel, hib0, hrel0, hval0⟩ := hsg i hiLt pc hbi hpc
            refine ⟨ib0, rel, ?_, ?_, hval0⟩
            · rw [hib1V, List.getElem?_append_left (by omega)]; exact hib0
            · have hrelIn : ib0.val + pc < sg.val.length := (List.getElem?_eq_some_iff.mp hrel0).1
              rw [hsgPref, List.getElem?_append_left hrelIn]; exact hrel0
      · simp at step

private theorem production_segment_csr_bounded_aux {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) (bound : SegmentEdgesFit f graph)
    (nonempty : 0 < f.blocks.val.length)
    (hsegFit : instructionCount f.blocks.val < 2 ^ 32) :
    ∃ (g : ssa.verify.SegGraph) (count : Std.Usize) (idom rpoIdx : alloc.vec.Vec Std.U32),
      ssa.verify.build_segments f = ok g ∧
      count = UScalar.cast .Usize graph.total ∧
      ssa.verify.SegGraph.nodes g = ok count ∧
      ssa.verify.dominators g = ok (idom, rpoIdx) ∧
      ssa.verify.dom_intervals idom.deref = ok (graph.dom_pre, graph.dom_last) ∧
      PredecessorsTranspose g count.val ∧
      g.sstart.val.length = graph.total.val + 1 ∧
      (∀ source target,
        CsrSuccessor g.sstart.deref g.slist.deref source target ↔ SegmentSuccessor f graph source target) ∧
      (∀ definition use,
        graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true →
        CsrDominates g.sstart.deref g.slist.deref definition use) := by
  unfold opt.cfg.build_seg at built
  rw [bind_eq_ok] at built
  obtain ⟨isEmpty, hEmpty, built⟩ := built
  have hnotEmpty : isEmpty = false := by
    unfold alloc.vec.Vec.is_empty at hEmpty
    cases isEmpty with
    | false => rfl
    | true =>
      have : f.blocks.val.length = 0 := by
        have := Result.ok_injective hEmpty
        simpa [alloc.vec.Vec.len_val] using this
      omega
  rw [hnotEmpty] at built
  simp only [Bool.false_eq_true, ite_false] at built
  rw [bind_eq_ok] at built; obtain ⟨g, hbuildG, built⟩ := built
  rw [bind_eq_ok] at built; obtain ⟨⟨idom, rpoIdx⟩, hdom, built⟩ := built
  change Std.bind (ssa.verify.dom_intervals idom.deref) _ = _ at built
  rw [bind_eq_ok] at built; obtain ⟨⟨dp, dl⟩, hint, built⟩ := built
  change Std.bind (ssa.verify.SegGraph.nodes g) _ = _ at built
  rw [bind_eq_ok] at built; obtain ⟨count, hnodes, hres⟩ := built
  simp only [lift, bind_ok] at hres
  cases Result.ok_injective hres
  have hslistLt : g.slist.val.length < 2 ^ 32 := bound g hbuildG
  have hbuildG' := hbuildG
  unfold ssa.verify.build_segments at hbuildG'
  simp only [bind_eq_ok, lift, bind_ok] at hbuildG'
  obtain ⟨_, _, _, _, ⟨base1, ibase1, seg1, total1⟩, hloop1, hbuildG'⟩ := hbuildG'
  change Std.bind (alloc.vec.Vec.push ibase1 (UScalar.cast .U32 seg1.len)) _ = _ at hbuildG'
  simp only [bind_eq_ok] at hbuildG'
  obtain ⟨ibase2, hib2Push, _, _, ⟨sstart1, slist⟩, hloop2, hbuildG'⟩ := hbuildG'
  change Std.bind (alloc.vec.Vec.push sstart1 (UScalar.cast .U32 slist.len)) _ = _ at hbuildG'
  simp only [bind_eq_ok] at hbuildG'
  obtain ⟨sstart2, hssPush, sz1, hsz1, pstart0, hp0,
    pstart1, hloop3, pstart2, hloop4, fill0, hfill0, plist0, _, plist1, hloop5, hgeq⟩ := hbuildG'
  cases Result.ok_injective hgeq
  have hnbFit : (f.blocks.len : Std.Usize).val < 2 ^ 32 := by
    have h1 : f.blocks.val.length ≤ segmentCount f.blocks.val := by
      have : ∀ l : List ssa.SsaBlock, l.length ≤ segmentCount l := by
        intro l; induction l with
        | nil => simp [segmentCount]
        | cons _ _ ih => simp [segmentCount] at ih ⊢; omega
      exact this f.blocks.val
    have h2 : total1.val < 2 ^ 32 := total1.bv.isLt
    have hblen : f.blocks.len.val = f.blocks.val.length := by simp [alloc.vec.Vec.len_val]
    obtain ⟨_, _, htot1, _, _⟩ := build_segments_loop1_lookup hloop1
      (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity]) rfl hsegFit
    omega
  obtain ⟨hbaseLen, hibaseLen, htot1Val, hbaseAt, hsegLookup⟩ :=
    build_segments_loop1_lookup hloop1
      (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity]) rfl hsegFit
  have hsegLookup2 : ∀ b : Nat, (hb : b < f.blocks.val.length) →
      ∀ pc : Nat, pc < (f.blocks.val[b]'hb).instrs.val.length →
        ∃ ib0 rel : Std.U32, ibase2.val[b]? = some ib0 ∧
          seg1.val[ib0.val + pc]? = some rel ∧
          rel.val = sideExitCount ((f.blocks.val[b]'hb).instrs.val.take pc) := by
    intro b hb pc hpc
    obtain ⟨ib0, rel, hib0, hrel, hval⟩ := hsegLookup b hb pc hpc
    refine ⟨ib0, rel, ?_, hrel, hval⟩
    rw [push_ok _ _ _ hib2Push, List.getElem?_append_left (by omega)]
    exact hib0
  obtain ⟨completed, hslVal, hss1Map, hrowsRec⟩ :=
    build_segments_loop2_spec rfl hnbFit hbaseAt hsegLookup2 hloop2
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from, Slice.from_val,
    List.nil_append, List.map_nil, alloc.vec.Vec.with_capacity, List.drop_zero,
    UScalar.ofNatCore_val_eq] at hslVal hss1Map hrowsRec
  change slist.val = [] ++ completed.flatten at hslVal
  rw [List.nil_append] at hslVal
  change sstart1.val.map UScalar.val = [] ++ csrRowStarts 0 completed at hss1Map
  rw [List.nil_append] at hss1Map
  have hcompLenTotal : completed.length = total1.val := by
    have h1 := List.Forall₂.length_eq hrowsRec
    rw [succFunctionRows_size, ← htot1Val] at h1
    exact h1
  have hss2Val : sstart2.val = sstart1.val ++ [UScalar.cast .U32 slist.len] :=
    push_ok _ _ _ hssPush
  have hss2Map : sstart2.val.map UScalar.val =
      csrRowStarts 0 completed ++ [slist.val.length % 2 ^ 32] := by
    rw [hss2Val, List.map_append, List.map_singleton]
    have hs1 : sstart1.val.map UScalar.val = csrRowStarts 0 completed := hss1Map
    rw [hs1]
    simp [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, alloc.vec.Vec.len_val]
  have hsstartLenTotal : sstart2.val.length = total1.val + 1 := by
    have h1 := congrArg List.length hss2Map
    simp only [List.length_map, List.length_append, List.length_singleton, csrRowStarts_size] at h1
    omega
  have hnodesVal : count = UScalar.cast .Usize total1 := by
    unfold ssa.verify.SegGraph.nodes at hnodes
    have hsub := UScalar.sub_equiv sstart2.len 1#usize
    rw [hnodes] at hsub
    simp at hsub
    apply UScalar.eq_of_val_eq
    have : sstart2.val.length = count.val + 1 := hsub.2.1
    rw [cast_usize]
    omega
  have hcountLt : count.val < 2 ^ 32 := by rw [hnodesVal, cast_usize]; exact total1.bv.isLt
  have hcountEq : count = UScalar.cast .Usize (UScalar.cast .U32 count) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq,
      Nat.mod_eq_of_lt hcountLt, Nat.mod_eq_of_lt (by have := count.bv.isLt; exact this)]
  have hcompLen : completed.length = count.val := by
    rw [hcompLenTotal, hnodesVal, cast_usize]
  have hsstartLen : sstart2.val.length = count.val + 1 := by
    rw [hsstartLenTotal, hnodesVal, cast_usize]
  have hsstart0 : sstart2.val[0]? = some 0#u32 := by
    have hmap0 : (sstart2.val.map UScalar.val)[0]? = some 0 := by
      rw [hss2Map]
      cases completed with
      | nil => simp [csrRowStarts, hslVal]
      | cons hd tl => simp [csrRowStarts]
    obtain ⟨v, hvAt, hvVal⟩ := scalar_at_mapped hmap0
    rw [hvAt]; exact congrArg some (UScalar.eq_of_val_eq hvVal)
  have hsstartEnd : sstart2.val[count.val]? = some (UScalar.cast .U32 slist.len) := by
    have hlen1 : sstart1.val.length = count.val := by
      have := congrArg List.length hss1Map
      simp only [List.length_map, csrRowStarts_size] at this
      omega
    rw [hss2Val, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]; rfl
  have hrowStartAt : ∀ v : Nat, v ≤ completed.length →
      (sstart2.val.map UScalar.val)[v]? = some ((completed.take v).flatten.length) := by
    intro v hv
    have hsumLt : (completed.take v).flatten.length < 2 ^ 32 := by
      have : (completed.take v).flatten.length ≤ completed.flatten.length := by
        have h := congrArg (fun l : List (List Std.U32) => l.flatten.length)
          (List.take_append_drop v completed)
        simp only [List.flatten_append, List.length_append] at h
        omega
      dsimp only at hslistLt
      rw [← hslVal] at this; omega
    have hsplit : csrRowStarts 0 completed ++ [slist.val.length % 2 ^ 32] =
        csrRowStarts 0 (completed.take v) ++
          csrRowStarts (completed.take v).flatten.length (completed.drop v ++ [[]]) := by
      rw [← List.take_append_drop v completed, csrRowStarts_append, List.append_assoc,
        csrRowStarts_append]
      simp [hslVal, csrRowStarts, Nat.add_assoc]
    rw [hss2Map, hsplit, List.getElem?_append_right (by simp [csrRowStarts_size])]
    rw [csrRowStarts_size, List.length_take_of_le hv, Nat.sub_self]
    cases completed.drop v <;>
      change some ((completed.take v).flatten.length % 2 ^ 32) = some ((completed.take v).flatten.length) <;>
      rw [Nat.mod_eq_of_lt hsumLt]
  have hsstartMono : ∀ v < count.val, ∀ a b : Std.U32,
      sstart2.val[v]? = some a → sstart2.val[v + 1]? = some b → a.val ≤ b.val := by
    intro v hv a b ha hb
    have hma := congrArg (Option.map UScalar.val) ha
    have hmb := congrArg (Option.map UScalar.val) hb
    rw [← List.getElem?_map, hrowStartAt v (by omega)] at hma
    rw [← List.getElem?_map, hrowStartAt (v + 1) (by omega)] at hmb
    have haVal : a.val = (completed.take v).flatten.length := Option.some.inj hma.symm
    have hbVal : b.val = (completed.take (v + 1)).flatten.length := Option.some.inj hmb.symm
    rw [haVal, hbVal, List.take_succ_eq_append_getElem (by omega : v < completed.length),
      List.flatten_append, List.length_append]
    omega
  have hp0Val : pstart0.val = List.replicate (count.val + 1) 0#u32 := by
    have hspec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) sz1 0#u32 rfl
    rw [hp0] at hspec
    have hsz1V : sz1.val = count.val + 1 := by
      have := add1_ok _ _ hsz1
      rw [← hnodesVal] at this
      exact this
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize,
      hsz1V] using (WP.spec_ok pstart0).mp hspec
  have hfill0Val : fill0.val = List.replicate count.val 0#u32 := by
    have hspec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32)
      (UScalar.cast .Usize total1) 0#u32 rfl
    rw [hfill0] at hspec
    simpa [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.resize,
      ← hnodesVal] using (WP.spec_ok fill0).mp hspec
  have hloop4' : ssa.verify.build_segments_loop4 count pstart1 0#usize = ok pstart2 := by
    rwa [hnodesVal]
  have hloop5' : ssa.verify.build_segments_loop5 count sstart2 slist pstart2 0#usize fill0 plist0 = ok plist1 := by
    rwa [hnodesVal]
  have htrans : PredecessorsTranspose
      { base := base1, ibase := ibase2, seg := seg1, sstart := sstart2, slist,
        pstart := pstart2, plist := plist1 } count.val :=
    production_predecessors_transpose hcountLt hsstartLen hsstart0 hsstartEnd hslistLt
      hsstartMono hp0Val hfill0Val hloop3 hloop4' hloop5'
  have hlayout : ∀ source target,
      CsrSuccessor sstart2.deref slist.deref source target ↔
        SegmentSuccessor f
          { seg_start := base1, ibase := ibase2, seg := seg1, total := UScalar.cast .U32 count,
            dom_pre := dp, dom_last := dl } source target := by
    intro source target
    by_cases hsrc : source.val < completed.length
    · let row := completed[source.val]'hsrc
      have hrowAt : completed[source.val]? = some row := List.getElem?_eq_getElem hsrc
      obtain ⟨spec, hspecAt, hrec⟩ := rawRowRecord_at hrowsRec source.val hrowAt
      have hcsr := csr_row_members (target := target) hslVal hss2Map hslistLt hrowAt
      rw [hcsr, hrec target]
      constructor
      · intro h; exact ⟨spec, by simpa [alloc.vec.Vec.val] using hspecAt, h⟩
      · rintro ⟨spec', hspecAt', h'⟩
        have : spec' = spec := Option.some.inj (hspecAt'.symm.trans (by simpa [alloc.vec.Vec.val] using hspecAt))
        exact this ▸ h'
    · constructor
      · rintro ⟨lo, hi, idx, loAt, hiAt, hlo, hhi, _⟩
        have hlen := (List.getElem?_eq_some_iff.mp hiAt).1
        rw [BeamcProofs.Ssa.deref_val] at hlen
        omega
      · rintro ⟨spec, hspecAt, _⟩
        have hlen : source.val < (succFunctionRows base1 ibase2 seg1 (UScalar.cast .U32 f.blocks.len) 0 f.blocks.val).length :=
          (List.getElem?_eq_some_iff.mp hspecAt).1
        rw [← List.Forall₂.length_eq hrowsRec] at hlen
        omega
  refine ⟨_, count, idom, rpoIdx, hbuildG, hcountEq, hnodes, hdom, hint, htrans,
    by
      rw [hsstartLen]
      change count.val + 1 = (UScalar.cast .U32 count).val + 1
      rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt hcountLt], hlayout, ?_⟩
  intro definition use checked
  unfold opt.cfg.SegCfg.dominates at checked
  simp only [bind_eq_ok, lift, bind_ok] at checked
  obtain ⟨first, firstRead, checked⟩ := checked
  by_cases hfk : first = opt.cfg.NONE
  · simp [hfk] at checked
  · simp only [hfk, ite_false, bind_eq_ok] at checked
    obtain ⟨current, curRead, checked⟩ := checked
    by_cases hck : current = opt.cfg.NONE
    · simp [hck] at checked
    · simp only [hck, ite_false] at checked
      by_cases hle : first ≤ current
      · simp only [hle, ite_true, bind_eq_ok] at checked
        obtain ⟨finish, finRead, checked⟩ := checked
        have hhi : current ≤ finish := by simpa using Result.ok_injective checked
        obtain ⟨dc⟩ := production_dominator_computation hnodes hdom hint
        have hfits : count.val ≤ opt.cfg.NONE.val := by
          have : count.val < 2 ^ 32 := hcountLt
          have hmax : opt.cfg.NONE.val = 4294967295 := by simp [opt.cfg.NONE, U32.rMax]
          omega
        exact dc.interval_dominates htrans hfits
          (dominator_scalar_lookup firstRead) hfk
          (dominator_scalar_lookup curRead) hck
          (dominator_scalar_lookup finRead) hle hhi
      · simp [hle] at checked

/-- A positive dominance test in the actual segmentation proves path
dominance in the very graph the extracted algorithm constructed. -/
theorem production_segment_csr_bounded {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) (bound : SegmentEdgesFit f graph)
    (nonempty : 0 < f.blocks.val.length)
    (hsegFit : instructionCount f.blocks.val < 2 ^ 32) :
    ∃ (g : ssa.verify.SegGraph) (count : Std.Usize) (idom rpoIdx : alloc.vec.Vec Std.U32),
      ssa.verify.build_segments f = ok g ∧
      count = UScalar.cast .Usize graph.total ∧
      ssa.verify.SegGraph.nodes g = ok count ∧
      ssa.verify.dominators g = ok (idom, rpoIdx) ∧
      ssa.verify.dom_intervals idom.deref = ok (graph.dom_pre, graph.dom_last) ∧
      PredecessorsTranspose g count.val ∧
      g.sstart.val.length = graph.total.val + 1 ∧
      (∀ source target,
        CsrSuccessor g.sstart.deref g.slist.deref source target ↔ SegmentSuccessor f graph source target) ∧
      (∀ definition use,
        graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true →
        CsrDominates g.sstart.deref g.slist.deref definition use) :=
  production_segment_csr_bounded_aux built bound nonempty hsegFit

private theorem nonempty_of_dominates {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) {definition use : Std.U32}
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true) :
    0 < f.blocks.val.length := by
  by_contra h
  have hzero : f.blocks.val.length = 0 := by omega
  unfold opt.cfg.build_seg at built
  rw [bind_eq_ok] at built
  obtain ⟨isEmpty, hEmpty, built⟩ := built
  have hisEmpty : isEmpty = true := by
    unfold alloc.vec.Vec.is_empty at hEmpty
    cases isEmpty with
    | true => rfl
    | false =>
      have : f.blocks.val.length ≠ 0 := by
        have := Result.ok_injective hEmpty
        simpa [alloc.vec.Vec.len_val] using this
      omega
  rw [hisEmpty] at built
  simp only [ite_true] at built
  cases Result.ok_injective built
  unfold opt.cfg.SegCfg.dominates at checked
  simp only [bind_eq_ok, lift, bind_ok] at checked
  obtain ⟨_, firstRead, _⟩ := checked
  have := (vidx_ok _ _ _ firstRead).1
  simp [alloc.vec.Vec.new, alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val] at this

theorem production_checked_dominates {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (bound : SegmentEdgesFit f graph) {definition use : Std.U32}
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true) :
    ∃ (g : ssa.verify.SegGraph) (count : Std.Usize) (idom rpoIdx : alloc.vec.Vec Std.U32),
      ssa.verify.build_segments f = ok g ∧
      ssa.verify.SegGraph.nodes g = ok count ∧
      ssa.verify.dominators g = ok (idom, rpoIdx) ∧
      ssa.verify.dom_intervals idom.deref = ok (graph.dom_pre, graph.dom_last) ∧
      CsrDominates g.sstart.deref g.slist.deref definition use := by
  obtain ⟨g, count, idom, rpoIdx, hbuildG, _, hnodes, hdom, hint, _, _, _, doms⟩ :=
    production_segment_csr_bounded built bound (nonempty_of_dominates built checked) fits
  exact ⟨g, count, idom, rpoIdx, hbuildG, hnodes, hdom, hint, doms _ _ checked⟩

theorem production_checked_source_dominates_bounded {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    (built : opt.cfg.build_seg f = ok graph) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : SegmentEdgesFit f graph) {definition use : Std.U32}
    (checked : graph.dominates (UScalar.cast .Usize definition) (UScalar.cast .Usize use) = ok true) :
    SegmentDominates f graph definition use := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, layout, dominates⟩ :=
    production_segment_csr_bounded built edgesFit (nonempty_of_dominates built checked) fits
  exact segmentDominates_of_csr layout (dominates _ _ checked)

private theorem succFunctionRows_append (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row : Nat) (earlier later : List ssa.SsaBlock) :
    succFunctionRows starts offsets tags blocks row (earlier ++ later) =
      succFunctionRows starts offsets tags blocks row earlier ++
        succFunctionRows starts offsets tags blocks (row + earlier.length) later := by
  induction earlier generalizing row with
  | nil => simp [succFunctionRows]
  | cons block rest ih =>
    have next : row + 1 + rest.length = row + (block :: rest).length := by
      simp only [List.length_cons]
      omega
    simp only [List.cons_append, succFunctionRows, ih, next, List.append_assoc]

private theorem succFailureRows_append (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (row pc : Nat) (earlier later : List ssa.SsaInstr) :
    succFailureRows starts offsets tags blocks row pc (earlier ++ later) =
      succFailureRows starts offsets tags blocks row pc earlier ++
        succFailureRows starts offsets tags blocks row (pc + earlier.length) later := by
  induction earlier generalizing pc with
  | nil => simp [succFailureRows]
  | cons instruction rest ih =>
    have next : pc + 1 + rest.length = pc + (instruction :: rest).length := by
      simp only [List.length_cons]
      omega
    cases side : edgeOf instruction <;>
      simp only [List.cons_append, succFailureRows, side, ih, next]

private theorem succFunctionRows_at_block (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (earlier later : List ssa.SsaBlock) (block : ssa.SsaBlock)
    (withinBlock : Nat) :
    (succFunctionRows starts offsets tags blocks 0 (earlier ++ block :: later))[
        segmentCount earlier + withinBlock]? =
      (succFailureRows starts offsets tags blocks earlier.length 0 block.instrs.val ++
        succTerminatorRow starts.slice blocks block.term ::
          succFunctionRows starts offsets tags blocks (earlier.length + 1) later)[withinBlock]? := by
  rw [succFunctionRows_append, List.getElem?_append_right (by rw [succFunctionRows_size]; omega),
    succFunctionRows_size]
  simp [succFunctionRows]

private theorem failureRow_at_instruction (starts offsets tags : alloc.vec.Vec Std.U32)
    (blocks : Std.U32) (block pc : Nat) (earlier later : List ssa.SsaInstr)
    {instruction : ssa.SsaInstr} {target : ssa.BlockId} (side : edgeOf instruction = some target) :
    (succFailureRows starts offsets tags blocks block pc (earlier ++ instruction :: later))[
        sideExitCount earlier]? =
      some (succSplitDestination starts offsets tags blocks block (pc + earlier.length) target) := by
  rw [succFailureRows_append, List.getElem?_append_right (by rw [succFailureRows_size]), succFailureRows_size]
  simp [succFailureRows, side]

private theorem side_exit_successor_row {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {priorBlocks followingBlocks : List ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {before after : List ssa.SsaInstr} {failure : ssa.BlockId}
    (blocks : f.blocks.val = priorBlocks ++ block :: followingBlocks)
    (atInstruction : block.instrs.val = before ++ instruction :: after)
    (side : edgeOf instruction = some failure)
    {source target : Std.U32}
    (atSource : source.val = segmentCount priorBlocks + sideExitCount before)
    (spec : succSplitDestination graph.seg_start graph.ibase graph.seg
      (UScalar.cast .U32 f.blocks.len) priorBlocks.length before.length failure target) :
    SegmentSuccessor f graph source target := by
  refine ⟨_, ?_, spec⟩
  rw [blocks, atSource, succFunctionRows_at_block, atInstruction]
  have known := failureRow_at_instruction graph.seg_start graph.ibase graph.seg
    (UScalar.cast .U32 f.blocks.len) priorBlocks.length 0 before after side
  have valid := (List.getElem?_eq_some_iff.mp known).1
  rw [List.getElem?_append_left valid]
  simpa only [Nat.zero_add] using known

/-- A successful side-exiting instruction advances to the next segment. -/
theorem source_success_segment_edge {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {priorBlocks followingBlocks : List ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {before after : List ssa.SsaInstr} {failure : ssa.BlockId}
    (blocks : f.blocks.val = priorBlocks ++ block :: followingBlocks)
    (atInstruction : block.instrs.val = before ++ instruction :: after)
    (side : edgeOf instruction = some failure)
    {source target start base rel : Std.U32}
    (atSource : source.val = segmentCount priorBlocks + sideExitCount before)
    (blockStart : graph.seg_start.val[priorBlocks.length]? = some start)
    (blockBase : graph.ibase.val[priorBlocks.length]? = some base)
    (atRel : graph.seg.val[base.val + before.length]? = some rel)
    (sumEq : source.val = start.val + rel.val)
    (advance : target.val = source.val + 1) : SegmentSuccessor f graph source target :=
  side_exit_successor_row blocks atInstruction side atSource
    (Or.inl ⟨start, base, rel, source, blockStart, blockBase, atRel, sumEq, advance⟩)

/-- The failure outcome enters the first segment of its target block. -/
theorem source_failure_segment_edge {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {priorBlocks followingBlocks : List ssa.SsaBlock}
    {instruction : ssa.SsaInstr} {before after : List ssa.SsaInstr} {failure : ssa.BlockId}
    (blocks : f.blocks.val = priorBlocks ++ block :: followingBlocks)
    (atInstruction : block.instrs.val = before ++ instruction :: after)
    (side : edgeOf instruction = some failure)
    {source target : Std.U32}
    (atSource : source.val = segmentCount priorBlocks + sideExitCount before)
    (valid : failure < UScalar.cast .U32 f.blocks.len)
    (atTarget : graph.seg_start.val[failure.val]? = some target) : SegmentSuccessor f graph source target :=
  side_exit_successor_row blocks atInstruction side atSource
    (Or.inr ⟨valid, by simpa [alloc.vec.Vec.val] using atTarget⟩)

/-- The final segment contains each terminator successor. -/
theorem source_terminator_segment_edge {f : ssa.SsaFunction} {graph : opt.cfg.SegCfg}
    {block : ssa.SsaBlock} {priorBlocks followingBlocks : List ssa.SsaBlock}
    (blocks : f.blocks.val = priorBlocks ++ block :: followingBlocks)
    {source target : Std.U32} {destination : ssa.BlockId}
    (atSource : source.val = segmentCount priorBlocks + sideExitCount block.instrs.val)
    (listed : destination ∈ termTargets block.term)
    (valid : destination < UScalar.cast .U32 f.blocks.len)
    (atTarget : graph.seg_start.val[destination.val]? = some target) :
    SegmentSuccessor f graph source target := by
  refine ⟨succTerminatorRow graph.seg_start.slice (UScalar.cast .U32 f.blocks.len) block.term, ?_, ?_⟩
  · rw [blocks, atSource, succFunctionRows_at_block,
      List.getElem?_append_right (by rw [succFailureRows_size]), succFailureRows_size, Nat.sub_self]
    rfl
  · exact ⟨destination, listed, valid, by simpa [alloc.vec.Vec.val] using atTarget⟩

end BeamcProofs.Opt.FullPassSound.Gvn
