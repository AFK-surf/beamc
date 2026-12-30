import BeamcProofs.Opt.Extracted.FactCallGraph
import BeamcProofs.Opt.Extracted.FactWorklist
import BeamcProofs.Opt.Nothrow.Csr

namespace BeamcProofs.Opt.Extracted.FactReverseCalls

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.NothrowProofs (R R_mono R_add_le dv dv_eq dv_set cast_val)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open LocalInductive (slice_read)

abbrev CallRow := List (U32 × U32)

/-- Each caller contributes once to a callee's row, even with repeated sites. -/
def mentions (sites : CallRow) (callee : Nat) : Bool :=
  sites.any fun site => site.2.val == callee

def rowSites (rows : List opt.facts.FunctionCalls) (i : Nat) : CallRow :=
  ((rows[i]?.map (·.calls.val)).getD [])

def callerCount (rows : List opt.facts.FunctionCalls) (endIndex callee : Nat) : Nat :=
  R (fun i => if mentions (rowSites rows i) callee then 1 else 0) endIndex

def rowStart (rows : List opt.facts.FunctionCalls) (count callee : Nat) : Nat :=
  R (callerCount rows count) callee

private theorem mentions_next {sites : CallRow} {cursor : Nat} {site : U32 × U32}
    (found : sites[cursor]? = some site) (callee : Nat) :
    mentions (sites.take (cursor + 1)) callee =
      (mentions (sites.take cursor) callee || (site.2.val == callee)) := by
  rw [List.take_add_one, found]
  simp [mentions, List.any_append]

private theorem add_u32_value {a b result : U32} (ran : a + b = ok result) :
    result.val = a.val + b.val := by
  have spec := UScalar.add_equiv a b
  rw [ran] at spec
  simp at spec
  exact spec.2.1

private theorem caller_tag_val {fi : Usize} {tag : U32}
    (fits : fi.val ≤ UScalar.max .U32)
    (tagged : (UScalar.cast .U32 fi) + 1#u32 = ok tag) :
    tag.val = fi.val + 1 := by
  have added := add_u32_value tagged
  rw [cast_val .U32 fi fits] at added
  simpa using added

private def Seen (sites : CallRow) (fi cursor nf : Nat) (last : alloc.vec.Vec U32) : Prop :=
  last.val.length = nf ∧ ∀ g, g < nf → dv last g ≤ fi + 1 ∧
    (dv last g = fi + 1 ↔ mentions (sites.take cursor) g = true)

private theorem seen_end_row {sites : CallRow} {fi nf : Nat} {last : alloc.vec.Vec U32}
    (seen : Seen sites fi sites.length nf last) (nextSites : CallRow) :
    Seen nextSites (fi + 1) 0 nf last := by
  refine ⟨seen.1, fun g inside => ?_⟩
  have lastSeen := (seen.2 g inside).1
  exact ⟨by omega, by simp [mentions]; omega⟩

private def Counts (rows : List opt.facts.FunctionCalls) (fi cursor nf : Nat)
    (count : alloc.vec.Vec U32) : Prop :=
  count.val.length = nf + 1 ∧ dv count 0 = 0 ∧
    ∀ g, g < nf → dv count (g + 1) = callerCount rows fi g +
      if mentions ((rowSites rows fi).take cursor) g then 1 else 0

private theorem counts_end_row {rows : List opt.facts.FunctionCalls} {fi nf : Nat}
    {count : alloc.vec.Vec U32} (counts : Counts rows fi (rowSites rows fi).length nf count) :
    Counts rows (fi + 1) 0 nf count := by
  refine ⟨counts.1, counts.2.1, fun g inside => ?_⟩
  have counted := counts.2.2 g inside
  rw [List.take_length] at counted
  simpa [callerCount, R, mentions] using counted

private theorem seen_no_change {sites : CallRow} {fi cursor nf : Nat} {last : alloc.vec.Vec U32}
    {site : U32 × U32} (seen : Seen sites fi cursor nf last) (found : sites[cursor]? = some site)
    (skip : site.2.val < nf → dv last site.2.val = fi + 1) :
    Seen sites fi (cursor + 1) nf last := by
  refine ⟨seen.1, fun g inside => ⟨(seen.2 g inside).1, ?_⟩⟩
  rw [mentions_next found]
  by_cases same : site.2.val = g
  · subst g
    simp [skip inside]
  · simpa [same] using (seen.2 g inside).2

private theorem count_no_change {rows : List opt.facts.FunctionCalls} {fi cursor nf : Nat}
    {count last : alloc.vec.Vec U32} {site : U32 × U32}
    (counts : Counts rows fi cursor nf count)
    (seen : Seen (rowSites rows fi) fi cursor nf last)
    (found : (rowSites rows fi)[cursor]? = some site)
    (skip : site.2.val < nf → dv last site.2.val = fi + 1) :
    Counts rows fi (cursor + 1) nf count := by
  refine ⟨counts.1, counts.2.1, fun g inside => ?_⟩
  rw [counts.2.2 g inside, mentions_next found]
  by_cases same : site.2.val = g
  · subst g
    have already := (seen.2 _ inside).2.mp (skip inside)
    simp [already]
  · simp [same]

private theorem seen_changed {sites : CallRow} {fi cursor nf : Nat} {last : alloc.vec.Vec U32}
    {site : U32 × U32} {target : Usize} {tag : U32}
    (seen : Seen sites fi cursor nf last) (found : sites[cursor]? = some site)
    (index : target.val = site.2.val) (within : target.val < nf) (tagged : tag.val = fi + 1) :
    Seen sites fi (cursor + 1) nf (alloc.vec.Vec.set last target tag) := by
  refine ⟨by simp [alloc.vec.Vec.set_val_eq, seen.1], fun g bound => ?_⟩
  rw [dv_set, mentions_next found]
  by_cases same : g = target.val
  · subst g
    simp [tagged, ← index, show target.val < last.val.length by simpa [seen.1] using within]
  · have separate : site.2.val ≠ g := by rw [← index]; exact Ne.symm same
    simpa [same, separate] using seen.2 g bound

private theorem count_changed {rows : List opt.facts.FunctionCalls} {fi cursor nf : Nat}
    {count last : alloc.vec.Vec U32} {site : U32 × U32} {target counter : Usize}
    {sum : U32} (counts : Counts rows fi cursor nf count)
    (seen : Seen (rowSites rows fi) fi cursor nf last)
    (found : (rowSites rows fi)[cursor]? = some site)
    (index : target.val = site.2.val) (within : target.val < nf)
    (counterAt : counter.val = target.val + 1)
    (fresh : dv last target.val ≠ fi + 1) (increased : sum.val = dv count counter.val + 1) :
    Counts rows fi (cursor + 1) nf (alloc.vec.Vec.set count counter sum) := by
  have inside : counter.val < count.val.length := by rw [counterAt, counts.1]; omega
  have noZero : counter.val ≠ 0 := by omega
  refine ⟨by simp [alloc.vec.Vec.set_val_eq, counts.1], ?_, fun g bound => ?_⟩
  · rw [dv_set]
    simpa [Ne.symm noZero] using counts.2.1
  · rw [dv_set, mentions_next found]
    by_cases same : g = target.val
    · subst g
      have unseen : mentions ((rowSites rows fi).take cursor) target.val = false :=
        Bool.eq_false_iff.mpr (fun yes => fresh ((seen.2 _ within).2.mpr yes))
      rw [counterAt] at inside increased
      simp [counterAt, inside, increased, counts.2.2 _ within, unseen, ← index]
    · have separate : site.2.val ≠ g := by rw [← index]; exact Ne.symm same
      have otherCounter : g + 1 ≠ counter.val := by omega
      simpa [otherCounter, separate] using counts.2.2 g bound

private theorem count_caller {rows : List opt.facts.FunctionCalls} {fi nf : Usize}
    {sites : alloc.vec.Vec (U32 × U32)} {count last countNext lastNext : alloc.vec.Vec U32}
    (row : sites.val = rowSites rows fi.val) (fits : fi.val ≤ UScalar.max .U32)
    (counts : Counts rows fi.val 0 nf.val count) (seen : Seen sites.val fi.val 0 nf.val last)
    (ran : opt.facts.Callers.from_calls_loop0_loop0 nf count last fi sites 0#usize =
      ok (countNext, lastNext)) :
    Counts rows (fi.val + 1) 0 nf.val countNext ∧
      Seen (rowSites rows (fi.val + 1)) (fi.val + 1) 0 nf.val lastNext := by
  unfold opt.facts.Callers.from_calls_loop0_loop0 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize =>
      Counts rows fi.val state.2.2.val nf.val state.1 ∧ Seen sites.val fi.val state.2.2.val nf.val state.2.1)
    (fun result => Counts rows (fi.val + 1) 0 nf.val result.1 ∧
      Seen (rowSites rows (fi.val + 1)) (fi.val + 1) 0 nf.val result.2)
    ?_ _ ⟨by simpa using counts, by simpa using seen⟩ _ ran
  rintro ⟨current, stamps, cursor⟩ ⟨counted, visited⟩
  change Counts rows fi.val cursor.val nf.val current at counted
  change Seen sites.val fi.val cursor.val nf.val stamps at visited
  constructor
  · intro result stopped
    simp only [opt.facts.Callers.from_calls_loop0_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i complete
      cases Result.ok_injective stopped
      have endReached : sites.val.length ≤ cursor.val := by simpa using complete
      have rowsReached : (rowSites rows fi.val).length ≤ cursor.val := by rwa [← row]
      refine ⟨counts_end_row ?_, seen_end_row (sites := sites.val) ?_ _⟩
      · simpa [Counts, List.take_of_length_le rowsReached] using counted
      · simpa [Seen, List.take_of_length_le endReached] using visited
  · rintro ⟨countedNext, stampsNext, next⟩ advanced
    simp only [opt.facts.Callers.from_calls_loop0_loop0.body] at advanced
    split at advanced
    · obtain ⟨⟨block, id⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨⟨_, _⟩, update, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have nextVal := add1_ok _ _ moved
      change Counts rows fi.val next.val nf.val countedNext ∧ Seen sites.val fi.val next.val nf.val stampsNext
      rw [nextVal]
      obtain ⟨inside, atCursor⟩ := vidx_ok _ _ _ read
      have found : sites.val[cursor.val]? = some (block, id) :=
        List.getElem?_eq_some_iff.mpr ⟨inside, atCursor.symm⟩
      have inRow : (rowSites rows fi.val)[cursor.val]? = some (block, id) := row ▸ found
      have visitedRow : Seen (rowSites rows fi.val) fi.val cursor.val nf.val stamps := row ▸ visited
      split at update
      · rename_i calleeInRange
        have inRange : (UScalar.cast .Usize id).val < nf.val := by simpa using calleeInRange
        obtain ⟨old, marked, update⟩ := (bind_eq_ok _ _ _).mp update
        obtain ⟨tag, tagged, update⟩ := (bind_eq_ok _ _ _).mp update
        have markVal := caller_tag_val fits tagged
        obtain ⟨insideLast, markAt⟩ := vidx_ok _ _ _ marked
        have previous : dv stamps (UScalar.cast .Usize id).val = old.val := by
          rw [dv_eq _ _ insideLast, ← markAt]
        split at update
        · rename_i fresh
          have unmarked : dv stamps (UScalar.cast .Usize id).val ≠ fi.val + 1 := by
            rw [previous, ← markVal]
            exact fun same => (show old ≠ tag by simpa using fresh) (UScalar.eq_of_val_eq same)
          obtain ⟨nextTag, taggedAgain, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨⟨_, _⟩, editLast, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨counter, indexNext, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨⟨oldCount, _⟩, editCount, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨incremented, increased, update⟩ := (bind_eq_ok _ _ _).mp update
          cases Result.ok_injective update
          obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ editLast
          obtain ⟨insideCount, oldAt, rfl⟩ := vidx_mut_ok _ _ _ _ editCount
          have newCountVal := add_u32_value increased
          have countVal : dv current counter.val = oldCount.val := by
            rw [dv_eq _ _ insideCount, ← oldAt]
          exact ⟨count_changed counted visitedRow inRow (cast_usize id) inRange
            (add1_ok _ _ indexNext) unmarked (by simpa [countVal] using newCountVal),
            seen_changed visited found (cast_usize id) inRange (caller_tag_val fits taggedAgain)⟩
        · rename_i duplicate
          cases Result.ok_injective update
          have equal : old = tag := UScalar.eq_of_val_eq (by simpa using duplicate)
          have skip : id.val < nf.val → dv stamps id.val = fi.val + 1 := fun _ => by
            simpa only [cast_usize, equal, markVal] using previous
          exact ⟨count_no_change counted visitedRow inRow skip, seen_no_change visited found skip⟩
      · rename_i external
        cases Result.ok_injective update
        have skip : id.val < nf.val → dv stamps id.val = fi.val + 1 := fun inside =>
          False.elim (external (by simpa using inside))
        exact ⟨count_no_change counted visitedRow inRow skip, seen_no_change visited found skip⟩
    · cases Result.ok_injective advanced

private theorem count_rows {rows : Slice opt.facts.FunctionCalls} {nf : Usize}
    {counts last countsNext lastNext : alloc.vec.Vec U32}
    (fits : nf.val ≤ UScalar.max .U32)
    (initialCounts : Counts rows.val 0 0 nf.val counts)
    (initialSeen : Seen (rowSites rows.val 0) 0 0 nf.val last)
    (ran : opt.facts.Callers.from_calls_loop0 nf rows counts last 0#usize = ok (countsNext, lastNext)) :
    lastNext.val.length = nf.val ∧ countsNext.val.length = nf.val + 1 ∧ dv countsNext 0 = 0 ∧
      ∀ g, g < nf.val → dv countsNext (g + 1) = callerCount rows.val nf.val g := by
  unfold opt.facts.Callers.from_calls_loop0 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize =>
      state.2.2.val ≤ nf.val ∧ Counts rows.val state.2.2.val 0 nf.val state.1 ∧
        Seen (rowSites rows.val state.2.2.val) state.2.2.val 0 nf.val state.2.1)
    (fun result => result.2.val.length = nf.val ∧ result.1.val.length = nf.val + 1 ∧ dv result.1 0 = 0 ∧
      ∀ g, g < nf.val → dv result.1 (g + 1) = callerCount rows.val nf.val g)
    ?_ _ ⟨by simp, by simpa using initialCounts, by simpa using initialSeen⟩ _ ran
  rintro ⟨current, stamps, fi⟩ ⟨bounded, counted, visited⟩
  change fi.val ≤ nf.val at bounded
  change Counts rows.val fi.val 0 nf.val current at counted
  constructor
  · intro result stopped
    simp only [opt.facts.Callers.from_calls_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have enough : nf.val ≤ fi.val := by simpa using outside
      have same := Nat.le_antisymm bounded enough
      exact ⟨visited.1, counted.1, counted.2.1, fun g inside => by
        simpa only [same, List.take_zero, mentions, List.any_nil, Bool.false_eq_true, ite_false, Nat.add_zero] using
          counted.2.2 g inside⟩
  · rintro ⟨countedNext, stampsNext, next⟩ advanced
    simp only [opt.facts.Callers.from_calls_loop0.body] at advanced
    split at advanced
    · rename_i inside
      obtain ⟨row, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, countedRow, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have progress := add1_ok _ _ moved
      have beforeEnd : fi.val < nf.val := by simpa using inside
      have rowEq : row.calls.val = rowSites rows.val fi.val := by
        simp [rowSites, slice_read read]
      have initialSeen : Seen row.calls.val fi.val 0 nf.val stamps := by
        simpa only [rowEq] using visited
      obtain ⟨nextCount, nextStamps⟩ := count_caller rowEq (by omega) counted initialSeen countedRow
      exact ⟨show next.val ≤ nf.val by omega, by simpa only [progress] using nextCount,
        by simpa only [progress] using nextStamps⟩
    · cases Result.ok_injective advanced

private theorem prefix_rows {rows : List opt.facts.FunctionCalls} {nf : Usize}
    {counts starts : alloc.vec.Vec U32}
    (size : counts.val.length = nf.val + 1) (zero : dv counts 0 = 0)
    (counted : ∀ g, g < nf.val → dv counts (g + 1) = callerCount rows nf.val g)
    (ran : opt.facts.Callers.from_calls_loop1 nf counts 0#usize = ok starts) :
    starts.val.length = nf.val + 1 ∧ ∀ g, g ≤ nf.val → dv starts g = rowStart rows nf.val g := by
  unfold opt.facts.Callers.from_calls_loop1 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec U32 × Usize =>
      state.1.val.length = nf.val + 1 ∧ state.2.val ≤ nf.val ∧
        (∀ g, g ≤ state.2.val → dv state.1 g = rowStart rows nf.val g) ∧
        ∀ g, state.2.val < g → dv state.1 g = dv counts g)
    (fun result => result.val.length = nf.val + 1 ∧ ∀ g, g ≤ nf.val → dv result g = rowStart rows nf.val g)
    ?_ _ ?_ _ ran
  · rintro ⟨current, cursor⟩ ⟨sameSize, cursorGood, computed, untouched⟩
    change cursor.val ≤ nf.val at cursorGood
    constructor
    · intro result stopped
      simp only [opt.facts.Callers.from_calls_loop1.body] at stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · rename_i outside
        cases Result.ok_injective stopped
        have enough : nf.val ≤ cursor.val := by simpa using outside
        exact ⟨sameSize, fun g inside => computed g (show g ≤ cursor.val by omega)⟩
    · rintro ⟨updated, next⟩ advanced
      simp only [opt.facts.Callers.from_calls_loop1.body] at advanced
      split at advanced
      · rename_i inside
        obtain ⟨start, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨degree, _⟩, edit, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨sum, added, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        obtain ⟨atCursor, startAt⟩ := vidx_ok _ _ _ read
        obtain ⟨atNext, degreeAt, rfl⟩ := vidx_mut_ok _ _ _ _ edit
        have nextVal := add1_ok _ _ moved
        have beforeEnd : cursor.val < nf.val := by simpa using inside
        have startVal : start.val = rowStart rows nf.val cursor.val := by
          rw [startAt, ← dv_eq _ _ atCursor]
          exact computed _ (by simp)
        have degreeVal : degree.val = callerCount rows nf.val cursor.val := by
          rw [degreeAt, ← dv_eq _ _ atNext, untouched _ (show cursor.val < next.val by omega), nextVal]
          exact counted _ beforeEnd
        have sumVal := add_u32_value added
        refine ⟨by simp [alloc.vec.Vec.set_val_eq, sameSize], show next.val ≤ nf.val by omega, ?_, ?_⟩
        · intro g processed
          change g ≤ next.val at processed
          rw [dv_set]
          by_cases same : g = next.val
          · subst g
            simp only [atNext, true_and, ite_true]
            have adjacent : rowStart rows nf.val (cursor.val + 1) =
                rowStart rows nf.val cursor.val + callerCount rows nf.val cursor.val := rfl
            rw [sumVal, startVal, degreeVal, nextVal, adjacent]
            omega
          · simpa [same] using computed g (show g ≤ cursor.val by omega)
        · intro g unprocessed
          change next.val < g at unprocessed
          rw [dv_set]
          have separate : g ≠ next.val := by omega
          simpa [separate] using untouched g (show cursor.val < g by omega)
      · cases Result.ok_injective advanced
  · refine ⟨size, by simp, ?_, fun _ _ => rfl⟩
    intro g first
    have gzero : g = 0 := by simpa using first
    simpa [gzero, rowStart, R] using zero

private theorem reset_callers {nf : Usize} {starts oldLast oldFill last fill : alloc.vec.Vec U32}
    (lastSize : oldLast.val.length = nf.val) (fillSize : oldFill.val.length = nf.val)
    (ran : opt.facts.Callers.from_calls_loop2 nf starts oldLast 0#usize oldFill = ok (last, fill)) :
    last.val.length = nf.val ∧ fill.val.length = nf.val ∧
      ∀ g, g < nf.val → dv last g = 0 ∧ dv fill g = dv starts g := by
  unfold opt.facts.Callers.from_calls_loop2 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec U32 × Usize × alloc.vec.Vec U32 =>
      state.1.val.length = nf.val ∧ state.2.2.val.length = nf.val ∧
        ∀ g, g < state.2.1.val → dv state.1 g = 0 ∧ dv state.2.2 g = dv starts g)
    (fun result => result.1.val.length = nf.val ∧ result.2.val.length = nf.val ∧
      ∀ g, g < nf.val → dv result.1 g = 0 ∧ dv result.2 g = dv starts g)
    ?_ _ ⟨lastSize, fillSize, by intro g inside; simp at inside⟩ _ ran
  rintro ⟨stamps, cursor, current⟩ ⟨stampSize, currentSize, seen⟩
  constructor
  · intro result stopped
    simp only [opt.facts.Callers.from_calls_loop2.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have enough : nf.val ≤ cursor.val := by simpa using outside
      exact ⟨stampSize, currentSize, fun g inside => seen g (show g < cursor.val by omega)⟩
  · rintro ⟨stampsNext, next, currentNext⟩ advanced
    simp only [opt.facts.Callers.from_calls_loop2.body] at advanced
    split at advanced
    · obtain ⟨start, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, editFill, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, editLast, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨fillAt, _, rfl⟩ := vidx_mut_ok _ _ _ _ editFill
      obtain ⟨lastAt, _, rfl⟩ := vidx_mut_ok _ _ _ _ editLast
      obtain ⟨startInRange, startAt⟩ := vidx_ok _ _ _ read
      have startVal : start.val = dv starts cursor.val := by rw [dv_eq _ _ startInRange, ← startAt]
      have nextVal := add1_ok _ _ moved
      refine ⟨by simp [alloc.vec.Vec.set_val_eq, stampSize], by simp [alloc.vec.Vec.set_val_eq, currentSize],
        fun g processed => ?_⟩
      change g < next.val at processed
      rw [dv_set, dv_set]
      by_cases same : g = cursor.val
      · subst g
        simp [lastAt, fillAt, startVal]
      · simpa [same] using seen g (show g < cursor.val by omega)
    · cases Result.ok_injective advanced

private def ProcessedCall (rows : List opt.facts.FunctionCalls) (fi cursor caller callee : Nat) : Prop :=
  (caller < fi ∧ mentions (rowSites rows caller) callee = true) ∨
  (caller = fi ∧ mentions ((rowSites rows fi).take cursor) callee = true)

private def Filled (rows : List opt.facts.FunctionCalls) (nf fi cursor : Nat)
    (list fill : alloc.vec.Vec U32) : Prop :=
  (∀ g, g < nf → dv fill g = rowStart rows nf g + callerCount rows fi g +
    if mentions ((rowSites rows fi).take cursor) g then 1 else 0) ∧
  ∀ (caller : Usize) g, g < nf → ProcessedCall rows fi cursor caller.val g →
    ∃ pos : Usize, rowStart rows nf g ≤ pos.val ∧ pos.val < dv fill g ∧
      list.val[pos.val]? = some (UScalar.cast .U32 caller)

private theorem mention_full {sites : CallRow} {k g : Nat}
    (seen : mentions (sites.take k) g = true) : mentions sites g = true := by
  unfold mentions at *
  obtain ⟨site, found, same⟩ := List.any_eq_true.mp seen
  exact List.any_eq_true.mpr ⟨site, List.mem_of_mem_take found, same⟩

private theorem fill_within_row {rows : List opt.facts.FunctionCalls} {nf fi cursor g : Nat}
    {list fill : alloc.vec.Vec U32} (filled : Filled rows nf fi cursor list fill)
    (inside : g < nf) (current : fi < nf) :
    rowStart rows nf g ≤ dv fill g ∧ dv fill g ≤ rowStart rows nf (g + 1) := by
  rw [filled.1 g inside]
  have complete : callerCount rows (fi + 1) g ≤ callerCount rows nf g :=
    R_mono _ (by omega)
  have prefixContribution : (if mentions ((rowSites rows fi).take cursor) g then 1 else 0) ≤
      (if mentions (rowSites rows fi) g then 1 else 0) := by
    split
    · rename_i seen
      simp [mention_full seen]
    · omega
  have nextCount : callerCount rows (fi + 1) g =
      callerCount rows fi g + (if mentions (rowSites rows fi) g then 1 else 0) := rfl
  have nextStart : rowStart rows nf (g + 1) = rowStart rows nf g + callerCount rows nf g := rfl
  rw [nextCount] at complete
  rw [nextStart]
  omega

private theorem processed_next {rows : List opt.facts.FunctionCalls} {fi cursor caller g : Nat}
    {site : U32 × U32} (found : (rowSites rows fi)[cursor]? = some site)
    (call : ProcessedCall rows fi (cursor + 1) caller g) :
    ProcessedCall rows fi cursor caller g ∨ (caller = fi ∧ site.2.val = g) := by
  rcases call with previous | ⟨same, mentioned⟩
  · exact .inl (.inl previous)
  · rw [mentions_next found, Bool.or_eq_true, beq_iff_eq] at mentioned
    exact mentioned.elim (fun old => .inl (.inr ⟨same, old⟩)) (fun now => .inr ⟨same, now⟩)

private theorem fill_unchanged {rows : List opt.facts.FunctionCalls} {fi cursor nf : Nat}
    {last list fill : alloc.vec.Vec U32} {site : U32 × U32}
    (filled : Filled rows nf fi cursor list fill) (seen : Seen (rowSites rows fi) fi cursor nf last)
    (found : (rowSites rows fi)[cursor]? = some site)
    (skip : site.2.val < nf → dv last site.2.val = fi + 1) :
    Filled rows nf fi (cursor + 1) list fill := by
  refine ⟨fun g inside => ?_, fun caller g inside call => ?_⟩
  · rw [filled.1 g inside, mentions_next found]
    by_cases same : site.2.val = g
    · subst g
      have already := (seen.2 _ inside).2.mp (skip inside)
      simp [already]
    · simp [same]
  · rcases processed_next found call with previous | ⟨same, target⟩
    · exact filled.2 caller g inside previous
    · subst g
      exact filled.2 caller _ inside (.inr ⟨same, (seen.2 _ inside).2.mp (skip inside)⟩)

private theorem fill_written {rows : List opt.facts.FunctionCalls} {fi target location : Usize}
    {cursor nf : Nat} {last list fill : alloc.vec.Vec U32} {site : U32 × U32}
    {incremented : U32}
    (filled : Filled rows nf fi.val cursor list fill)
    (seen : Seen (rowSites rows fi.val) fi.val cursor nf last)
    (found : (rowSites rows fi.val)[cursor]? = some site)
    (within : target.val < nf) (atCaller : fi.val < nf) (index : target.val = site.2.val)
    (fresh : dv last target.val ≠ fi.val + 1)
    (fillInRange : target.val < fill.val.length) (listInRange : location.val < list.val.length)
    (placed : location.val = dv fill target.val) (progress : incremented.val = location.val + 1) :
    Filled rows nf fi.val (cursor + 1) (alloc.vec.Vec.set list location (UScalar.cast .U32 fi))
      (alloc.vec.Vec.set fill target incremented) := by
  have targetBound := fill_within_row filled within atCaller
  refine ⟨fun g inside => ?_, fun caller g inside call => ?_⟩
  · rw [dv_set, mentions_next found]
    by_cases same : g = target.val
    · subst g
      have unseen : mentions ((rowSites rows fi.val).take cursor) target.val = false :=
        Bool.eq_false_iff.mpr (fun yes => fresh ((seen.2 _ within).2.mpr yes))
      simp [fillInRange, progress, placed, filled.1 _ within, unseen, ← index]
    · have separate : site.2.val ≠ g := by rw [← index]; exact Ne.symm same
      simpa [same, separate] using filled.1 g inside
  · rcases processed_next found call with previous | ⟨current, targetEq⟩
    · obtain ⟨pos, left, right, stored⟩ := filled.2 caller g inside previous
      have different : location.val ≠ pos.val := by
        by_cases same : g = target.val
        · subst g
          omega
        · have inRow := fill_within_row filled inside atCaller
          rcases Nat.lt_or_gt_of_ne same with before | after
          · have bound : rowStart rows nf (g + 1) ≤ rowStart rows nf target.val := R_mono _ (by omega)
            omega
          · have bound : rowStart rows nf (target.val + 1) ≤ rowStart rows nf g := R_mono _ (by omega)
            have strict : dv fill target.val < rowStart rows nf (target.val + 1) := by
              have unseen : mentions ((rowSites rows fi.val).take cursor) target.val = false :=
                Bool.eq_false_iff.mpr (fun yes => fresh ((seen.2 _ within).2.mpr yes))
              have thisCaller : mentions (rowSites rows fi.val) target.val = true := by
                apply mention_full (k := cursor + 1)
                simp [mentions_next found, ← index]
              have enough : callerCount rows (fi.val + 1) target.val ≤ callerCount rows nf target.val :=
                R_mono _ (by omega)
              have nextCount : callerCount rows (fi.val + 1) target.val =
                  callerCount rows fi.val target.val + (if mentions (rowSites rows fi.val) target.val then 1 else 0) := rfl
              have nextStart : rowStart rows nf (target.val + 1) =
                  rowStart rows nf target.val + callerCount rows nf target.val := rfl
              rw [nextCount, thisCaller] at enough
              simp only [ite_true] at enough
              rw [nextStart, filled.1 _ within]
              simp only [unseen, Bool.false_eq_true, ite_false, Nat.add_zero]
              omega
            omega
      refine ⟨pos, left, ?_, ?_⟩
      · rw [dv_set]
        by_cases same : g = target.val
        · subst g
          simp only [fillInRange, true_and, ite_true, progress]
          omega
        · simpa [same] using right
      · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne different]
        exact stored
    · have same : caller = fi := UScalar.eq_of_val_eq current
      subst caller
      have eq : g = target.val := targetEq.symm.trans index.symm
      refine ⟨location, ?_, ?_, ?_⟩
      · rw [eq, placed]
        exact targetBound.1
      · rw [eq, dv_set]
        simp [fillInRange, progress]
      · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self listInRange]


private theorem fill_end_row {rows : List opt.facts.FunctionCalls} {nf fi : Nat}
    {list fill : alloc.vec.Vec U32}
    (filled : Filled rows nf fi (rowSites rows fi).length list fill) :
    Filled rows nf (fi + 1) 0 list fill := by
  refine ⟨fun g inside => ?_, fun caller g inside call => ?_⟩
  · have counted := filled.1 g inside
    rw [List.take_length] at counted
    have nextCount : callerCount rows (fi + 1) g =
        callerCount rows fi g + (if mentions (rowSites rows fi) g then 1 else 0) := rfl
    simpa only [nextCount, List.take_zero, mentions, List.any_nil, Bool.false_eq_true,
      ite_false, Nat.add_zero, Nat.add_assoc] using counted
  · rcases call with ⟨earlier, site⟩ | ⟨_, impossible⟩
    · by_cases prior : caller.val < fi
      · exact filled.2 caller g inside (.inl ⟨prior, site⟩)
      · have same : caller.val = fi := by omega
        exact filled.2 caller g inside (.inr ⟨same, by simpa only [List.take_length, same] using site⟩)
    · simp [mentions] at impossible

private theorem fill_caller {rows : List opt.facts.FunctionCalls} {fi nf : Usize}
    {sites : alloc.vec.Vec (U32 × U32)} {last list fill lastNext listNext fillNext : alloc.vec.Vec U32}
    (row : sites.val = rowSites rows fi.val) (fits : fi.val ≤ UScalar.max .U32)
    (atCaller : fi.val < nf.val) (filled : Filled rows nf.val fi.val 0 list fill) (seen : Seen sites.val fi.val 0 nf.val last)
    (ran : opt.facts.Callers.from_calls_loop3_loop0 nf last fi list fill sites 0#usize =
      ok (lastNext, listNext, fillNext)) :
    Filled rows nf.val (fi.val + 1) 0 listNext fillNext ∧
      Seen (rowSites rows (fi.val + 1)) (fi.val + 1) 0 nf.val lastNext := by
  unfold opt.facts.Callers.from_calls_loop3_loop0 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Usize =>
      Filled rows nf.val fi.val state.2.2.2.val state.2.1 state.2.2.1 ∧
        Seen sites.val fi.val state.2.2.2.val nf.val state.1)
    (fun result => Filled rows nf.val (fi.val + 1) 0 result.2.1 result.2.2 ∧
      Seen (rowSites rows (fi.val + 1)) (fi.val + 1) 0 nf.val result.1)
    ?_ _ ⟨by simpa using filled, by simpa using seen⟩ _ ran
  rintro ⟨stamps, currentList, currentFill, cursor⟩ ⟨indexed, visited⟩
  change Filled rows nf.val fi.val cursor.val currentList currentFill at indexed
  change Seen sites.val fi.val cursor.val nf.val stamps at visited
  constructor
  · intro result stopped
    simp only [opt.facts.Callers.from_calls_loop3_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i complete
      cases Result.ok_injective stopped
      have endReached : sites.val.length ≤ cursor.val := by simpa using complete
      have rowsReached : (rowSites rows fi.val).length ≤ cursor.val := by rwa [← row]
      refine ⟨fill_end_row ?_, seen_end_row (sites := sites.val) ?_ _⟩
      · simpa [Filled, ProcessedCall, List.take_of_length_le rowsReached] using indexed
      · simpa [Seen, List.take_of_length_le endReached] using visited
  · rintro ⟨stampsNext, listNext, fillNext, next⟩ advanced
    simp only [opt.facts.Callers.from_calls_loop3_loop0.body] at advanced
    split at advanced
    · obtain ⟨⟨block, id⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨⟨_, _, _⟩, update, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have nextVal := add1_ok _ _ moved
      change Filled rows nf.val fi.val next.val listNext fillNext ∧ Seen sites.val fi.val next.val nf.val stampsNext
      rw [nextVal]
      obtain ⟨inside, atCursor⟩ := vidx_ok _ _ _ read
      have found : sites.val[cursor.val]? = some (block, id) :=
        List.getElem?_eq_some_iff.mpr ⟨inside, atCursor.symm⟩
      have inRow : (rowSites rows fi.val)[cursor.val]? = some (block, id) := row ▸ found
      have visitedRow : Seen (rowSites rows fi.val) fi.val cursor.val nf.val stamps := row ▸ visited
      split at update
      · rename_i calleeInRange
        have inRange : (UScalar.cast .Usize id).val < nf.val := by simpa using calleeInRange
        obtain ⟨old, marked, update⟩ := (bind_eq_ok _ _ _).mp update
        obtain ⟨tag, tagged, update⟩ := (bind_eq_ok _ _ _).mp update
        have markVal := caller_tag_val fits tagged
        obtain ⟨insideLast, markAt⟩ := vidx_ok _ _ _ marked
        have previous : dv stamps (UScalar.cast .Usize id).val = old.val := by
          rw [dv_eq _ _ insideLast, ← markAt]
        split at update
        · rename_i fresh
          have unmarked : dv stamps (UScalar.cast .Usize id).val ≠ fi.val + 1 := by
            rw [previous, ← markVal]
            exact fun same => (show old ≠ tag by simpa using fresh) (UScalar.eq_of_val_eq same)
          obtain ⟨nextTag, taggedAgain, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨⟨_, _⟩, editLast, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨position, readFill, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨⟨_, _⟩, editList, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨⟨oldFill, _⟩, editFill, update⟩ := (bind_eq_ok _ _ _).mp update
          obtain ⟨incremented, increased, update⟩ := (bind_eq_ok _ _ _).mp update
          cases Result.ok_injective update
          obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ editLast
          obtain ⟨listInRange, _, rfl⟩ := vidx_mut_ok _ _ _ _ editList
          obtain ⟨fillInRange, oldAt, rfl⟩ := vidx_mut_ok _ _ _ _ editFill
          obtain ⟨_, positionAt⟩ := vidx_ok _ _ _ readFill
          have assigned : position.val = dv currentFill (UScalar.cast .Usize id).val := by
            rw [dv_eq _ _ fillInRange, ← positionAt]
          have same : oldFill.val = position.val := by rw [oldAt, positionAt]
          have advancedFill := add_u32_value increased
          have placed : (UScalar.cast .Usize position).val = dv currentFill (UScalar.cast .Usize id).val := by
            rwa [cast_usize]
          exact ⟨fill_written indexed visitedRow inRow inRange atCaller (cast_usize id)
            unmarked fillInRange listInRange placed (by simpa [same, cast_usize] using advancedFill),
            seen_changed visited found (cast_usize id) inRange (caller_tag_val fits taggedAgain)⟩
        · rename_i duplicate
          cases Result.ok_injective update
          have equal : old = tag := UScalar.eq_of_val_eq (by simpa using duplicate)
          have skip : id.val < nf.val → dv stamps id.val = fi.val + 1 := fun _ => by
            simpa only [cast_usize, equal, markVal] using previous
          exact ⟨fill_unchanged indexed visitedRow inRow skip, seen_no_change visited found skip⟩
      · rename_i external
        cases Result.ok_injective update
        have skip : id.val < nf.val → dv stamps id.val = fi.val + 1 := fun inside =>
          False.elim (external (by simpa using inside))
        exact ⟨fill_unchanged indexed visitedRow inRow skip, seen_no_change visited found skip⟩
    · cases Result.ok_injective advanced

private theorem fill_rows {rows : Slice opt.facts.FunctionCalls} {nf : Usize}
    {last list fill final : alloc.vec.Vec U32}
    (fits : nf.val ≤ UScalar.max .U32)
    (initialFill : Filled rows.val nf.val 0 0 list fill)
    (initialSeen : Seen (rowSites rows.val 0) 0 0 nf.val last)
    (ran : opt.facts.Callers.from_calls_loop3 nf rows last 0#usize list fill = ok final) :
    ∀ (caller : Usize) g, g < nf.val → caller.val < nf.val →
      mentions (rowSites rows.val caller.val) g = true →
      ∃ pos : Usize, rowStart rows.val nf.val g ≤ pos.val ∧
        pos.val < rowStart rows.val nf.val (g + 1) ∧
        final.val[pos.val]? = some (UScalar.cast .U32 caller) := by
  unfold opt.facts.Callers.from_calls_loop3 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32 =>
      state.2.1.val ≤ nf.val ∧
        Filled rows.val nf.val state.2.1.val 0 state.2.2.1 state.2.2.2 ∧
        Seen (rowSites rows.val state.2.1.val) state.2.1.val 0 nf.val state.1)
    (fun result => ∀ (caller : Usize) g, g < nf.val → caller.val < nf.val →
      mentions (rowSites rows.val caller.val) g = true →
      ∃ pos : Usize, rowStart rows.val nf.val g ≤ pos.val ∧
        pos.val < rowStart rows.val nf.val (g + 1) ∧
        result.val[pos.val]? = some (UScalar.cast .U32 caller))
    ?_ _ ⟨by simp, by simpa using initialFill, by simpa using initialSeen⟩ _ ran
  rintro ⟨stamps, fi, currentList, currentFill⟩ ⟨bounded, indexed, visited⟩
  change fi.val ≤ nf.val at bounded
  change Filled rows.val nf.val fi.val 0 currentList currentFill at indexed
  constructor
  · intro result stopped caller g inside callerInRange call
    simp only [opt.facts.Callers.from_calls_loop3.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have enough : nf.val ≤ fi.val := by simpa using outside
      have same := Nat.le_antisymm bounded enough
      obtain ⟨pos, lower, upper, stored⟩ := indexed.2 caller g inside (.inl ⟨by omega, call⟩)
      have complete := indexed.1 g inside
      have nextStart : rowStart rows.val nf.val (g + 1) =
          rowStart rows.val nf.val g + callerCount rows.val nf.val g := rfl
      rw [nextStart]
      simp only [same, List.take_zero, mentions, List.any_nil, Bool.false_eq_true, ite_false,
        Nat.add_zero] at complete
      exact ⟨pos, lower, complete ▸ upper, stored⟩
  · rintro ⟨stampsNext, next, listNext, fillNext⟩ advanced
    simp only [opt.facts.Callers.from_calls_loop3.body] at advanced
    split at advanced
    · rename_i inside
      obtain ⟨row, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _, _⟩, filledRow, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have progress := add1_ok _ _ moved
      have beforeEnd : fi.val < nf.val := by simpa using inside
      have rowEq : row.calls.val = rowSites rows.val fi.val := by simp [rowSites, slice_read read]
      have rowSeen : Seen row.calls.val fi.val 0 nf.val stamps := by
        simpa only [rowEq] using visited
      obtain ⟨nextFill, nextStamps⟩ :=
        fill_caller rowEq (by omega) beforeEnd indexed rowSeen filledRow
      exact ⟨show next.val ≤ nf.val by omega, by simpa only [progress] using nextFill,
        by simpa only [progress] using nextStamps⟩
    · cases Result.ok_injective advanced

private theorem resize_zeros {n : Usize} {v : alloc.vec.Vec U32}
    (ran : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new U32) n 0#u32 = ok v) :
    v.val.length = n.val ∧ ∀ g, g < n.val → dv v g = 0 := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new U32) n 0#u32 rfl
  rw [ran] at spec
  have content : v.val = List.replicate n.val (0#u32) := by
    simpa [List.resize] using (WP.spec_ok v).mp spec
  refine ⟨by simp [content], fun g inside => ?_⟩
  have existsZero : v.val[g]? = some (0#u32) := by simp [content, inside]
  have inRange : g < v.val.length := by simpa [content] using inside
  rw [List.getElem?_eq_getElem inRange] at existsZero
  rw [dv_eq _ _ inRange, Option.some.inj existsZero]
  simp

/-- Every in-program direct call appears in the actual reverse table read by the
production downgrade loop. -/
theorem from_calls_covers {nf : Usize} {rows : Slice opt.facts.FunctionCalls}
    {table : opt.facts.Callers} (fits : nf.val ≤ UScalar.max .U32)
    (ran : opt.facts.Callers.from_calls nf rows = ok table) {caller callee : U32}
    (callerInRange : caller.val < nf.val) (calleeInRange : callee.val < nf.val)
    (call : mentions (rowSites rows.val caller.val) callee.val = true) :
    FactWorklist.ReverseCaller table callee caller := by
  unfold opt.facts.Callers.from_calls at ran
  obtain ⟨countSize, grew, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨count, countCreated, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨last, lastCreated, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨counts, stamps⟩, counted, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨starts, prefixed, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  simp only [lift, bind_ok] at ran
  obtain ⟨list, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨beforeFill, fillCreated, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨resetLast, fill⟩, reset, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨final, filled, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  have grewBy := add1_ok _ _ grew
  obtain ⟨countLen, countZero⟩ := resize_zeros countCreated
  obtain ⟨lastLen, lastZero⟩ := resize_zeros lastCreated
  have initialCount : Counts rows.val 0 0 nf.val count := by
    refine ⟨countLen.trans grewBy, countZero 0 (by omega), fun g bound => ?_⟩
    simpa [callerCount, R, mentions] using countZero (g + 1) (by omega)
  have initialSeen : Seen (rowSites rows.val 0) 0 0 nf.val last := by
    refine ⟨lastLen, fun g bound => ?_⟩
    simp [lastZero g bound, mentions]
  obtain ⟨stampsLen, countedLen, countedZero, countExact⟩ := count_rows fits initialCount initialSeen counted
  obtain ⟨startLen, startExact⟩ := prefix_rows (rows := rows.val) countedLen countedZero countExact prefixed
  obtain ⟨resetLen, _, resetExact⟩ :=
    reset_callers stampsLen (resize_zeros fillCreated).1 reset
  have startSeen : Seen (rowSites rows.val 0) 0 0 nf.val resetLast := by
    refine ⟨resetLen, fun g bound => ?_⟩
    simp [(resetExact g bound).1, mentions]
  have initialFill : Filled rows.val nf.val 0 0 list fill := by
    refine ⟨fun g bound => ?_, fun called g bound site => ?_⟩
    · simpa [callerCount, R, mentions] using (resetExact g bound).2.trans (startExact g (by omega))
    · simp [ProcessedCall, mentions] at site
  have callerCast := cast_usize caller
  obtain ⟨pos, lower, upper, stored⟩ := fill_rows fits initialFill startSeen filled
    (UScalar.cast .Usize caller) callee.val calleeInRange (by simpa using callerInRange)
    (by simpa only [callerCast] using call)
  have lowerBound : callee.val < starts.val.length := by omega
  have upperBound : callee.val + 1 < starts.val.length := by omega
  refine ⟨starts.val[callee.val], starts.val[callee.val + 1], pos,
    List.getElem?_eq_getElem lowerBound, List.getElem?_eq_getElem upperBound, ?_, ?_, ?_⟩
  · simpa only [← dv_eq _ _ lowerBound, startExact callee.val (by omega)] using lower
  · simpa only [← dv_eq _ _ upperBound, startExact (callee.val + 1) (by omega)] using upper
  · have same : UScalar.cast .U32 (UScalar.cast .Usize caller) = caller :=
      UScalar.eq_of_val_eq (by rw [cast_val .U32 _ (by rw [callerCast]; omega), callerCast])
    simpa only [same] using stored


/-- The table constructed for the production checker captures every actual
direct call in an in-program function. -/
theorem call_info_covers {p : ssa.SsaProgram} {info : opt.facts.CallInfo}
    (fits : p.functions.val.length ≤ UScalar.max .U32)
    (rows : ∀ (i : Usize), i.val < p.functions.val.length → FactCallGraph.ExactCallRow p info.calls i)
    (built : opt.facts.Callers.from_calls (alloc.vec.Vec.len p.functions)
      (alloc.vec.Vec.deref info.calls) = ok info.callers)
    {caller callee : U32} {f : ssa.SsaFunction}
    (found : p.functions.val[caller.val]? = some f) (calleeInRange : callee.val < p.functions.val.length)
    {b : Nat} (inside : b < f.blocks.val.length) (call : FactDependencies.DirectCallee f.blocks.val[b] callee) :
    FactWorklist.ReverseCaller info.callers callee caller := by
  have callerInRange := (List.getElem?_eq_some_iff.mp found).1
  have blockFits : b < 2 ^ UScalarTy.Usize.numBits := by
    have max : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
    have valid : b < Usize.max := inside.trans_le f.blocks.slice.property
    rw [max] at valid
    omega
  let bi : Usize := UScalar.ofNatCore b blockFits
  have blockValue : bi.val = b := UScalar.ofNatCore_val_eq blockFits
  obtain ⟨row, rowFound, collected⟩ := rows (UScalar.cast .Usize caller) (by simpa using callerInRange)
  have covers := (FactCallGraph.function_calls_cover (by simpa only [cast_usize] using found) collected).2
    bi f.blocks.val[b] (by rw [blockValue, List.getElem?_eq_getElem inside]) callee call
  apply from_calls_covers (by simpa using fits) built (by simpa using callerInRange)
    (by simpa using calleeInRange)
  have rowFound' : info.calls.val[caller.val]? = some row := by simpa only [cast_usize] using rowFound
  simpa [rowSites, BeamcProofs.Ssa.deref_val, rowFound', mentions] using
    (List.any_eq_true.mpr ⟨(UScalar.cast .U32 bi, callee), covers, beq_self_eq_true _⟩ :
      mentions row.calls.val callee.val = true)

end BeamcProofs.Opt.Extracted.FactReverseCalls
