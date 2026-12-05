import BeamcProofs.Sim.SsaToMach.MachLowerMoveReaders

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveCounts

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open MachLowerMoveReaders

private abbrev Counters := alloc.vec.Vec U32
private abbrev Flags := alloc.vec.Vec Bool

def losesReader (dsts : List mach.MLoc) (finished : List Bool) (source : mach.MLoc)
    (removed j : Nat) : Prop :=
  j ≠ removed ∧ finished[j]? = some false ∧ dsts[j]? = some source

private theorem slice_value {α : Type} {xs : Slice α} {j : Usize} {x : α}
    (run : Slice.index_usize xs j = ok x) : xs.val[j.val]? = some x := by
  obtain ⟨range, selected⟩ := sidx_ok _ _ _ run
  rw [List.getElem?_eq_getElem range, ← selected]

private theorem decrement_value {x y : U32} (run : x - 1#u32 = ok y) :
    y.val = x.val - 1 := by
  have arithmetic := UScalar.sub_equiv x 1#u32
  rw [run] at arithmetic
  simp at arithmetic
  omega

/-- The common counter update in the ready sweep and cycle redirection. -/
private def dropReader (dsts : Slice mach.MLoc) (finished : Flags)
    (source : Result mach.MLoc) (removed current : Usize) (counts : Counters) : Result Counters := do
  if current != removed then
    let done ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) finished current
    if done then ok counts
    else
      let dst ← Slice.index_usize dsts current
      let src ← source
      let equal ← mach.MLoc.Insts.CoreCmpPartialEqMLoc.eq dst src
      if equal then
        let prior ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) counts current
        if prior > 0#u32 then
          let (old, write) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32)
            counts current
          let next ← old - 1#u32
          ok (write next)
        else ok counts
      else ok counts
  else ok counts

private theorem dropReader_spec {dsts : Slice mach.MLoc} {finished : Flags}
    {source : Result mach.MLoc} {src : mach.MLoc} (sourceRun : source = ok src)
    {removed pos : Usize} {counts out : Counters}
    (run : dropReader dsts finished source removed pos counts = ok out) :
    (∀ i ≠ pos.val, out.val[i]? = counts.val[i]?) ∧
      (∀ c, counts.val[pos.val]? = some c →
        ∃ next, out.val[pos.val]? = some next ∧
          next.val = c.val - (open Classical in
            if losesReader dsts.val finished.val src removed.val pos.val then 1 else 0)) := by
  classical
  have noop (unchanged : out = counts)
      (doesNotLose : ¬ losesReader dsts.val finished.val src removed.val pos.val ∨
        ∀ c, counts.val[pos.val]? = some c → c.val = 0) :
      (∀ i ≠ pos.val, out.val[i]? = counts.val[i]?) ∧
        (∀ c, counts.val[pos.val]? = some c →
          ∃ next, out.val[pos.val]? = some next ∧
            next.val = c.val - (if losesReader dsts.val finished.val src removed.val pos.val then 1 else 0)) := by
    subst out
    refine ⟨fun _ _ => rfl, ?_⟩
    intro c indexed
    refine ⟨c, indexed, ?_⟩
    rcases doesNotLose with different | zero
    · simp [different]
    · simp [zero c indexed]
  simp only [dropReader, sourceRun] at run
  split at run
  · rename_i different
    have ne : pos.val ≠ removed.val := by simpa using different
    obtain ⟨active, readFlag, result⟩ := (bind_eq_ok _ _ _).mp run
    have flagged := vec_index_value readFlag
    cases active with
    | true =>
      exact noop (Result.ok_injective result).symm (.inl (by simp [losesReader, flagged]))
    | false =>
      simp only [Bool.false_eq_true, ite_false] at result
      obtain ⟨dst, readDst, tested⟩ := (bind_eq_ok _ _ _).mp result
      simp only [bind_ok] at tested
      obtain ⟨equal, compared, changed⟩ := (bind_eq_ok _ _ _).mp tested
      have located := slice_value readDst
      cases equal with
      | false =>
        have mismatch : dst ≠ src := by
          intro equal
          cases (mloc_eq_true compared).mpr equal
        exact noop (Result.ok_injective changed).symm (.inl (by simp [losesReader, located, mismatch]))
      | true =>
        have same := (mloc_eq_true compared).mp rfl
        have loses : losesReader dsts.val finished.val src removed.val pos.val :=
          ⟨ne, flagged, located.trans (congrArg some same)⟩
        simp only [ite_true] at changed
        obtain ⟨prior, readCount, positive⟩ := (bind_eq_ok _ _ _).mp changed
        have counted := vec_index_value readCount
        split at positive
        · obtain ⟨⟨old, write⟩, edited, changed⟩ := (bind_eq_ok _ _ _).mp positive
          obtain ⟨next, decremented, finish⟩ := (bind_eq_ok _ _ _).mp changed
          obtain ⟨inside, oldAt, rfl⟩ := vidx_mut_ok _ _ old write edited
          obtain rfl := Result.ok_injective finish
          have sameOld : old = prior := by
            rw [List.getElem?_eq_getElem inside, ← oldAt] at counted
            exact Option.some.inj counted
          refine ⟨?_, ?_⟩
          · intro i different
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set, ite_eq_right (Ne.symm different)]
          · intro c indexed
            have equal : prior = c := Option.some.inj (counted.symm.trans indexed)
            refine ⟨next, ?_, ?_⟩
            · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
            · simpa only [ite_eq_left loses, sameOld, equal] using decrement_value decremented
        · rename_i nonpositive
          apply noop (Result.ok_injective positive).symm (.inr ?_)
          intro c atC
          have same : prior = c := Option.some.inj (counted.symm.trans atC)
          have zero : prior.val = 0 := by scalar_tac
          simpa only [same] using zero
  · rename_i same
    have eq : pos.val = removed.val := by simpa using same
    exact noop (Result.ok_injective run).symm (.inl (by simp [losesReader, eq]))

private theorem no_temp_increment {dsts : Slice mach.MLoc} {finished : Flags}
    {temp : U8} (outside : mach.MLoc.Reg temp ∉ dsts.val)
    {pos removed : Usize} {counts out : Counters}
    (run : (do
      if pos != removed then
        let done ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) finished pos
        if done then ok counts
        else
          let dst ← Slice.index_usize dsts pos
          let equal ← mach.MLoc.Insts.CoreCmpPartialEqMLoc.eq dst (.Reg temp)
          if equal then
            let (old, write) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32)
              counts pos
            let next ← old + 1#u32
            ok (write next)
          else ok counts
      else ok counts) = ok out) :
    out = counts := by
  split at run
  · obtain ⟨done, _, checked⟩ := (bind_eq_ok _ _ _).mp run
    cases done
    · simp only [Bool.false_eq_true, ite_false] at checked
      obtain ⟨dst, indexed, tested⟩ := (bind_eq_ok _ _ _).mp checked
      obtain ⟨equal, compared, result⟩ := (bind_eq_ok _ _ _).mp tested
      cases equal
      · exact (Result.ok_injective result).symm
      · have same := (mloc_eq_true compared).mp rfl
        exact (outside (same ▸ List.mem_of_getElem? (slice_value indexed))).elim
    · exact (Result.ok_injective checked).symm
  · exact (Result.ok_injective run).symm


private def DropAt (dsts : Slice mach.MLoc) (finished : Flags) (src : mach.MLoc)
    (removed : Usize) (pos : Nat) (before after : Counters) : Prop :=
  (∀ i ≠ pos, after.val[i]? = before.val[i]?) ∧
    (∀ c, before.val[pos]? = some c →
      ∃ next, after.val[pos]? = some next ∧
        next.val = c.val - (open Classical in
          if losesReader dsts.val finished.val src removed.val pos then 1 else 0))

private def DropPrefix (dsts : Slice mach.MLoc) (finished : Flags) (src : mach.MLoc)
    (removed : Usize) (k : Nat) (before after : Counters) : Prop :=
  (∀ i ≥ k, after.val[i]? = before.val[i]?) ∧
    (∀ i < k, ∀ c, before.val[i]? = some c →
      ∃ next, after.val[i]? = some next ∧
        next.val = c.val - (open Classical in
          if losesReader dsts.val finished.val src removed.val i then 1 else 0))

private theorem iterate_drop {dsts : Slice mach.MLoc} {finished : Flags} {src : mach.MLoc}
    {removed n : Usize} {body : Counters × Usize → Result (ControlFlow (Counters × Usize) Counters)}
    {start finish : Counters} (checked :
      ∀ counts pos result, body (counts, pos) = ok result →
        match result with
        | .cont (next, pos') =>
          pos.val < n.val ∧ pos'.val = pos.val + 1 ∧ DropAt dsts finished src removed pos.val counts next
        | .done out => n.val ≤ pos.val ∧ out = counts)
    (run : loop body (start, 0#usize) = ok finish) :
    DropPrefix dsts finished src removed n.val start finish := by
  refine loop_success _
    (fun (counts, pos) => pos.val ≤ n.val ∧ DropPrefix dsts finished src removed pos.val start counts)
    (fun out => DropPrefix dsts finished src removed n.val start out) ?_ ?_ _ _ ?_ run
  · rintro ⟨counts, pos⟩ ⟨next, pos'⟩ ⟨_, before⟩ step
    obtain ⟨inRange, increment, localEffect⟩ := checked counts pos (.cont (next, pos')) step
    change pos'.val ≤ n.val ∧ DropPrefix dsts finished src removed pos'.val start next
    refine ⟨by omega, ?_, ?_⟩
    · intro i larger
      exact (localEffect.1 i (by omega)).trans (before.1 i (by omega))
    · intro i smaller c located
      by_cases same : i = pos.val
      · subst i
        exact localEffect.2 c ((before.1 _ (Nat.le_refl _)).trans located)
      · obtain ⟨out, good, value⟩ := before.2 i (by omega) c located
        exact ⟨out, (localEffect.1 i same).trans good, value⟩
  · rintro ⟨counts, pos⟩ out ⟨bound, before⟩ step
    obtain ⟨outside, rfl⟩ := checked counts pos (.done out) step
    have full : pos.val = n.val := by omega
    simpa only [full] using before
  · exact ⟨by scalar_tac, fun _ _ => rfl, by simp⟩

private theorem ready_drops {dsts : Slice mach.MLoc} {finished : Flags}
    {srcs : alloc.vec.Vec mach.MLoc} {src : mach.MLoc} {removed n : Usize}
    (source : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) srcs removed = ok src)
    {start finish : Counters}
    (run : mach.parallel_move_into_loop4_loop0_loop0_loop0 dsts n srcs finished start removed
      0#usize = ok finish) :
    DropPrefix dsts finished src removed n.val start finish := by
  unfold mach.parallel_move_into_loop4_loop0_loop0_loop0 at run
  apply iterate_drop _ run
  intro counts pos result step
  simp only [mach.parallel_move_into_loop4_loop0_loop0_loop0.body] at step
  split at step
  · rename_i inRange
    obtain ⟨next, changed, advancing⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨pos', advance, finish⟩ := (bind_eq_ok _ _ _).mp advancing
    cases Result.ok_injective finish
    exact ⟨by scalar_tac, add1_ok _ _ advance, dropReader_spec source changed⟩
  · rename_i outside
    cases Result.ok_injective step
    exact ⟨by scalar_tac, rfl⟩

private theorem redirect_drops {dsts : Slice mach.MLoc} {finished : Flags}
    {victim : mach.MLoc} {temp : U8} (scratch : mach.MLoc.Reg temp ∉ dsts.val)
    {removed n : Usize} {start finish : Counters}
    (run : mach.parallel_move_into_loop4_loop2_loop0 dsts n finished temp start victim removed
      0#usize = ok finish) :
    DropPrefix dsts finished victim removed n.val start finish := by
  unfold mach.parallel_move_into_loop4_loop2_loop0 at run
  apply iterate_drop _ run
  intro counts pos result step
  simp only [mach.parallel_move_into_loop4_loop2_loop0.body] at step
  split at step
  · rename_i inRange
    obtain ⟨lowered, changed, continued⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨same, kept, advancing⟩ := (bind_eq_ok _ _ _).mp continued
    obtain ⟨pos', advance, finish⟩ := (bind_eq_ok _ _ _).mp advancing
    cases Result.ok_injective finish
    have reduced : dropReader dsts finished (ok victim) removed pos counts = ok same := by
      rw [no_temp_increment scratch kept]
      simpa only [dropReader, bind_ok] using changed
    exact ⟨by scalar_tac, add1_ok _ _ advance, dropReader_spec rfl reduced⟩
  · rename_i outside
    cases Result.ok_injective step
    exact ⟨by scalar_tac, rfl⟩

private theorem drop_counts {srcs dsts : List mach.MLoc} {oldDone newDone : List Bool}
    {src : mach.MLoc} {removed n : Usize} {before after : Counters}
    (updates : ∀ j dst, dsts[j]? = some dst →
      (readers srcs oldDone dst j n.val).erase removed.val =
        readers srcs newDone dst j n.val)
    (doneFlags : ∀ j, newDone[j]? = some false → j ≠ removed.val ∧ oldDone[j]? = some false)
    (active : oldDone[removed.val]? = some false) (source : srcs[removed.val]? = some src)
    (within : removed.val < n.val)
    (valid : CountsOK srcs dsts oldDone n.val before.val)
    {locations : Slice mach.MLoc} {flags : Flags} (locationsEq : locations.val = dsts)
    (flagsEq : flags.val = newDone)
    (changes : DropPrefix locations flags src removed n.val before after) :
    CountsOK srcs dsts newDone n.val after.val := by
  intro j inside pending dst located
  obtain ⟨distinct, wasActive⟩ := doneFlags j pending
  obtain ⟨count, counted, card⟩ := valid j inside wasActive dst located
  obtain ⟨next, repaired, delta⟩ := changes.2 j inside count counted
  refine ⟨next, repaired, ?_⟩
  rw [← updates j dst located, delta, card, locationsEq, flagsEq]
  by_cases same : dst = src
  · subst dst
    have read : removed.val ∈ readers srcs oldDone src j n.val :=
      mem_readers.mpr ⟨within, Ne.symm distinct, active, source⟩
    rw [Finset.card_erase_of_mem read, ite_eq_left ⟨distinct, pending, located⟩]
  · have noRead : removed.val ∉ readers srcs oldDone dst j n.val := by
      intro member
      exact same (Option.some.inj ((mem_readers.mp member).2.2.2.symm.trans source))
    have unchanged : ¬ losesReader dsts newDone src removed.val j := by
      intro evidence
      exact same (Option.some.inj (located.symm.trans evidence.2.2))
    rw [Finset.erase_eq_of_notMem noRead, ite_eq_right unchanged, Nat.sub_zero]

/-- The ready sweep marks a copy complete, then decrements each still-active
counter whose destination was read by that copy. -/
theorem ready_counts {dsts : Slice mach.MLoc} {srcs : alloc.vec.Vec mach.MLoc}
    {oldDone : Flags} {removed n : Usize} {src : mach.MLoc}
    {start finish : Counters} (inRange : removed.val < n.val)
    (atDone : removed.val < oldDone.val.length)
    (active : oldDone.val[removed.val]? = some false)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) srcs removed = ok src)
    (valid : CountsOK srcs.val dsts.val oldDone.val n.val start.val)
    (run : mach.parallel_move_into_loop4_loop0_loop0_loop0 dsts n srcs
      (oldDone.set removed true) start removed 0#usize = ok finish) :
    CountsOK srcs.val dsts.val (oldDone.set removed true).val n.val finish.val := by
  apply drop_counts (src := src) (oldDone := oldDone.val) _ _ active (vec_index_value read)
    inRange valid rfl rfl (ready_drops read run)
  · intro j dst _
    rw [alloc.vec.Vec.set_val_eq, readers_after_done atDone]
  · intro j pending
    rw [alloc.vec.Vec.set_val_eq] at pending
    by_cases same : j = removed.val
    · subst j
      simp [List.getElem?_set_self atDone] at pending
    · exact ⟨same, by simpa [same, Ne.symm same] using pending⟩

/-- Redirecting one pending read from a victim to S1 only removes that
reader from the destination counters, since S1 is reserved. -/
theorem redirect_counts {dsts : Slice mach.MLoc} {srcs : alloc.vec.Vec mach.MLoc}
    {finished : Flags} {removed n : Usize} {victim : mach.MLoc} {temp : U8}
    {start finish : Counters}
    (scratch : mach.MLoc.Reg temp ∉ dsts.val)
    (inRange : removed.val < n.val) (sourceRange : removed.val < srcs.val.length)
    (active : finished.val[removed.val]? = some false)
    (source : srcs.val[removed.val]? = some victim)
    (valid : CountsOK srcs.val dsts.val finished.val n.val start.val)
    (run : mach.parallel_move_into_loop4_loop2_loop0 dsts n finished temp start victim removed
      0#usize = ok finish) :
    CountsOK (srcs.set removed (.Reg temp)).val dsts.val finished.val n.val finish.val := by
  intro j inside pending dst located
  obtain ⟨count, counted, card⟩ := valid j inside pending dst located
  obtain ⟨next, repaired, delta⟩ := (redirect_drops scratch run).2 j inside count counted
  refine ⟨next, repaired, ?_⟩
  have different : dst ≠ mach.MLoc.Reg temp := by
    intro same
    exact scratch (same ▸ List.mem_of_getElem? located)
  rw [alloc.vec.Vec.set_val_eq, readers_after_redirect sourceRange different, delta, card]
  by_cases affects : j ≠ removed.val ∧ dst = victim
  · obtain ⟨differentIndex, rfl⟩ := affects
    have found : removed.val ∈ readers srcs.val finished.val dst j n.val :=
      mem_readers.mpr ⟨inRange, Ne.symm differentIndex, active, source⟩
    rw [Finset.card_erase_of_mem found, ite_eq_left ⟨differentIndex, pending, located⟩]
  · have notFound : removed.val ∉ readers srcs.val finished.val dst j n.val := by
      intro found
      obtain ⟨_, notSame, _, read⟩ := mem_readers.mp found
      exact affects ⟨Ne.symm notSame, Option.some.inj (read.symm.trans source)⟩
    have preserved : ¬ losesReader dsts.val finished.val victim removed.val j := by
      intro evidence
      exact affects ⟨evidence.1, Option.some.inj (located.symm.trans evidence.2.2)⟩
    rw [Finset.erase_eq_of_notMem notFound, ite_eq_right preserved, Nat.sub_zero]

end BeamcProofs.Sim.SsaToMach.MachLowerMoveCounts
