import BeamcProofs.Sim.SsaToMach.MachLowerMoves
import BeamcProofs.Opt.EscapeCommon

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveReaders

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok add1_ok deref_val)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

theorem mloc_eq_true {a b : mach.MLoc} {equal : Bool}
    (run : mach.MLoc.Insts.CoreCmpPartialEqMLoc.eq a b = ok equal) :
    equal = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [mach.MLoc.Insts.CoreCmpPartialEqMLoc.eq, mach.MLoc.read_discriminant,
      core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqI32.eq, lift] at run ⊢ <;>
    simp [← run]

def Reads (srcs : List mach.MLoc) (finished : List Bool) (loc : mach.MLoc)
    (except index : Nat) : Prop :=
  index ≠ except ∧ finished[index]? = some false ∧ srcs[index]? = some loc

noncomputable def readers (srcs : List mach.MLoc) (finished : List Bool)
    (loc : mach.MLoc) (except upper : Nat) : Finset Nat :=
  open Classical in
  (Finset.range upper).filter (Reads srcs finished loc except)

theorem mem_readers {srcs : List mach.MLoc} {finished : List Bool}
    {loc : mach.MLoc} {except upper index : Nat} :
    index ∈ readers srcs finished loc except upper ↔
      index < upper ∧ Reads srcs finished loc except index := by
  classical
  simp [readers]

private theorem readers_step (srcs : List mach.MLoc) (finished : List Bool)
    (loc : mach.MLoc) (except upper : Nat) :
    (readers srcs finished loc except (upper + 1)).card =
      (readers srcs finished loc except upper).card +
        (open Classical in if Reads srcs finished loc except upper then 1 else 0) := by
  classical
  have outside : upper ∉ readers srcs finished loc except upper :=
    fun h => (Nat.lt_irrefl upper) (mem_readers.mp h).1
  unfold readers
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · exact Finset.card_insert_of_notMem outside
  · simp

theorem vec_index_value {α : Type} {xs : alloc.vec.Vec α} {index : Usize} {x : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) xs index = ok x) :
    xs.val[index.val]? = some x := by
  obtain ⟨inside, selected⟩ := vidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem inside, ← selected]

private theorem count_step {dsts : Slice mach.MLoc} {loc : mach.MLoc} {j : Usize}
    (dst : dsts.val[j.val]? = some loc) (srcs : alloc.vec.Vec mach.MLoc)
    (finished : alloc.vec.Vec Bool) (i : Usize) (old count : U32)
    (run : (do
      if i != j then
        let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) finished i
        if b then ok old
        else
          let src ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice mach.MLoc) srcs i
          let tgt ← Slice.index_usize dsts j
          let equal ← mach.MLoc.Insts.CoreCmpPartialEqMLoc.eq src tgt
          if equal then old + 1#u32 else ok old
      else ok old) = ok count) :
    count.val = old.val + (open Classical in
      if Reads srcs.val finished.val loc j.val i.val then 1 else 0) := by
  classical
  split at run
  · rename_i notEqual
    have different : i.val ≠ j.val := by
      intro same
      have : i = j := UScalar.eq_of_val_eq same
      simp [this] at notEqual
    obtain ⟨completed, checked, rest⟩ := (bind_eq_ok _ _ _).mp run
    have atFlag := vec_index_value checked
    cases completed with
    | true =>
      have : old = count := Result.ok_injective rest
      simp [Reads, atFlag, ← this]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at rest
      obtain ⟨src, read, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨tgt, readDst, rest⟩ := (bind_eq_ok _ _ _).mp rest
      obtain ⟨inside, selected⟩ := sidx_ok _ _ _ readDst
      have tgtEq : tgt = loc := by
        rw [List.getElem?_eq_getElem inside, ← selected] at dst
        exact Option.some.inj dst
      have continued := rest
      rw [tgtEq] at continued
      obtain ⟨equal, compared, result⟩ := (bind_eq_ok _ _ _).mp continued
      have atSrc := vec_index_value read
      cases equal with
      | false =>
        have diff : src ≠ loc := fun h => Bool.noConfusion ((mloc_eq_true compared).mpr h)
        have : old = count := Result.ok_injective result
        simp [Reads, atFlag, atSrc, diff, ← this]
      | true =>
        have srEq := (mloc_eq_true compared).mp rfl
        subst src
        simp [Reads, atFlag, atSrc, different]
        have spec := UScalar.add_equiv old 1#u32
        change old + 1#u32 = ok count at result
        rw [result] at spec
        simp at spec
        simpa using spec.2.1
  · rename_i notDifferent
    have same : i = j := UScalar.eq_of_val_eq (by simpa using notDifferent)
    have : old = count := Result.ok_injective run
    simp [Reads, same, ← this]

/-- The count used by the actual scheduler equals the cardinality of the
pending readers of this destination. -/
theorem count_readers {dsts : Slice mach.MLoc} {loc : mach.MLoc} {j n : Usize}
    (dst : dsts.val[j.val]? = some loc) {srcs : alloc.vec.Vec mach.MLoc}
    {finished : alloc.vec.Vec Bool} {count : U32}
    (run : mach.parallel_move_into_loop3_loop0 dsts n srcs finished j 0#u32 0#usize =
      ok count) :
    count.val = (readers srcs.val finished.val loc j.val n.val).card := by
  unfold mach.parallel_move_into_loop3_loop0 at run
  refine loop_success _
    (fun (c, i) => i.val ≤ n.val ∧ c.val = (readers srcs.val finished.val loc j.val i.val).card)
    (fun c => c.val = (readers srcs.val finished.val loc j.val n.val).card)
    ?_ ?_ _ _ (by simp [readers]) run
  · rintro ⟨old, i⟩ ⟨next, k⟩ invariant step
    simp only [mach.parallel_move_into_loop3_loop0.body] at step
    split at step
    · rename_i inside
      obtain ⟨c, tested, rest⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨newIndex, advance, finish⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective finish
      change k.val ≤ n.val ∧ next.val = (readers srcs.val finished.val loc j.val k.val).card
      rw [add1_ok _ _ advance]
      exact ⟨by scalar_tac, (count_step dst srcs finished i old next tested).trans
        (by rw [invariant.2, readers_step])⟩
    · cases Result.ok_injective step
  · rintro ⟨old, i⟩ c invariant step
    simp only [mach.parallel_move_into_loop3_loop0.body] at step
    split at step
    · iterate 2
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      have same : i.val = n.val := by scalar_tac
      simpa only [same] using invariant.2

private theorem pending_step (srcs : Slice mach.MLoc) (finished : Slice Bool)
    (loc : mach.MLoc) (except i : Usize) (found next : Bool)
    (run : (do
      if i != except then
        let b ← Slice.index_usize finished i
        if b then ok found
        else
          let src ← Slice.index_usize srcs i
          let good ← mach.MLoc.Insts.CoreCmpPartialEqMLoc.eq src loc
          if good then ok true else ok found
      else ok found) = ok next) :
    next = true ↔ found = true ∨ Reads srcs.val finished.val loc except.val i.val := by
  split at run
  · rename_i notEq
    have diff : i.val ≠ except.val := by simpa using notEq
    obtain ⟨completed, checked, afterFlag⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, atFlag⟩ := sidx_ok _ _ _ checked
    have status : finished.val[i.val]? = some completed := by
      rw [List.getElem?_eq_getElem inside, ← atFlag]
    cases completed with
    | true =>
      have same : found = next := Result.ok_injective afterFlag
      simp [Reads, status, same]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at afterFlag
      obtain ⟨src, read, afterSrc⟩ := (bind_eq_ok _ _ _).mp afterFlag
      obtain ⟨matchLoc, compared, result⟩ := (bind_eq_ok _ _ _).mp afterSrc
      obtain ⟨inside, atSrc⟩ := sidx_ok _ _ _ read
      have selected : srcs.val[i.val]? = some src := by
        rw [List.getElem?_eq_getElem inside, ← atSrc]
      cases matchLoc with
      | true =>
        have same := (mloc_eq_true compared).mp rfl
        have yes : true = next := Result.ok_injective result
        simp [Reads, selected, status, diff, same, ← yes]
      | false =>
        have different : src ≠ loc := by
          intro same
          cases (mloc_eq_true compared).mpr same
        have same : found = next := Result.ok_injective result
        simp [Reads, selected, status, different, same]
  · rename_i same
    have sameIndex : i.val = except.val := by simpa using same
    have sameFlag : found = next := Result.ok_injective run
    simp [Reads, sameIndex, sameFlag]

theorem pending_readers {srcs : Slice mach.MLoc} {finished : Slice Bool} {loc : mach.MLoc}
    {except : Usize} {found : Bool}
    (run : mach.is_pending_src srcs finished loc except = ok found) :
    found = true ↔ ∃ index < srcs.val.length, Reads srcs.val finished.val loc except.val index := by
  unfold mach.is_pending_src mach.is_pending_src_loop at run
  refine loop_success _
    (fun (k, flag) => flag = true ↔ ∃ index < k.val, Reads srcs.val finished.val loc except.val index)
    (fun flag => flag = true ↔ ∃ index < srcs.val.length, Reads srcs.val finished.val loc except.val index)
    ?_ ?_ _ _ (by simp) run
  · rintro ⟨i, seen⟩ ⟨k, next⟩ invariant step
    simp only [mach.is_pending_src_loop.body] at step
    split at step
    · obtain ⟨flag, foundNext, rest⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j, advance, finish⟩ := (bind_eq_ok _ _ _).mp rest
      cases Result.ok_injective finish
      change next = true ↔ ∃ idx < k.val, Reads srcs.val finished.val loc except.val idx
      change seen = true ↔ ∃ idx < i.val, Reads srcs.val finished.val loc except.val idx at invariant
      rw [add1_ok _ _ advance, pending_step srcs finished loc except i seen next foundNext, invariant]
      constructor
      · rintro (⟨idx, hi, read⟩ | read)
        · exact ⟨idx, by omega, read⟩
        · exact ⟨i.val, by omega, read⟩
      · rintro ⟨idx, hi, read⟩
        by_cases latest : idx = i.val
        · exact .inr (latest ▸ read)
        · exact .inl ⟨idx, by omega, read⟩
    · cases Result.ok_injective step
  · rintro ⟨i, seen⟩ flag invariant step
    simp only [mach.is_pending_src_loop.body] at step
    split at step
    · iterate 2
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      have full : srcs.val.length ≤ i.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using outside
      change seen = true ↔ ∃ idx < i.val, Reads srcs.val finished.val loc except.val idx at invariant
      rw [invariant]
      constructor
      · rintro ⟨idx, _, read⟩
        exact ⟨idx, List.getElem?_eq_some_iff.mp read.2.2 |>.choose, read⟩
      · rintro ⟨idx, bound, read⟩
        exact ⟨idx, by omega, read⟩

def pendingIndices (finished : List Bool) (n : Nat) : Finset Nat :=
  (Finset.range n).filter (fun index => finished[index]? = some false)

private theorem mem_pending {finished : List Bool} {n i : Nat} :
    i ∈ pendingIndices finished n ↔ i < n ∧ finished[i]? = some false := by
  simp [pendingIndices]

/-- When every uncompleted destination has a pending reader, no pending source
can be the cycle temporary. Distinct destinations pick distinct readers. -/
theorem scratch_free_when_blocked {srcs dsts : List mach.MLoc} {finished : List Bool}
    {n : Nat} {temp : mach.MLoc} (notDestination : temp ∉ dsts)
    (unique : dsts.Nodup)
    (blocked : ∀ i ∈ pendingIndices finished n, ∃ dst,
      dsts[i]? = some dst ∧ (readers srcs finished dst i n).Nonempty) :
    ∀ i ∈ pendingIndices finished n, srcs[i]? ≠ some temp := by
  classical
  intro i pending atTemp
  have select (j : Nat) (active : j ∈ pendingIndices finished n) :
      ∃ k, k ∈ pendingIndices finished n ∧
        ∃ dst, dsts[j]? = some dst ∧ srcs[k]? = some dst := by
    obtain ⟨dst, selected, k, reads⟩ := blocked j active
    obtain ⟨bounded, _, status, atSource⟩ := mem_readers.mp reads
    exact ⟨k, mem_pending.mpr ⟨bounded, status⟩, dst, selected, atSource⟩
  let pick (j : Nat) : Nat :=
    if active : j ∈ pendingIndices finished n then (select j active).choose else 0
  have picked {j : Nat} (active : j ∈ pendingIndices finished n) :
      pick j ∈ pendingIndices finished n ∧
        ∃ dst, dsts[j]? = some dst ∧ srcs[pick j]? = some dst := by
    simpa only [pick, dite_eq_left active] using (select j active).choose_spec
  have into : Set.MapsTo pick ↑(pendingIndices finished n) ↑((pendingIndices finished n).erase i) := by
    intro j active
    obtain ⟨member, dst, selected, copy⟩ := picked active
    apply Finset.mem_erase.mpr ⟨?_, member⟩
    intro same
    rw [same, atTemp] at copy
    have shared : temp = dst := Option.some.inj copy
    exact notDestination (shared ▸ List.mem_of_getElem? selected)
  have inj : Set.InjOn pick ↑(pendingIndices finished n) := by
    intro a activeA b activeB equal
    obtain ⟨_, da, atA, fromA⟩ := picked activeA
    obtain ⟨_, db, atB, fromB⟩ := picked activeB
    have shared : da = db := Option.some.inj (fromA.symm.trans (equal ▸ fromB))
    subst db
    obtain ⟨aBound, aVal⟩ := List.getElem?_eq_some_iff.mp atA
    obtain ⟨bBound, bVal⟩ := List.getElem?_eq_some_iff.mp atB
    exact unique.getElem_inj_iff.mp (aVal.trans bVal.symm)
  have card := Finset.card_le_card_of_injOn pick into inj
  have positive : 0 < (pendingIndices finished n).card := Finset.card_pos.mpr ⟨i, pending⟩
  rw [Finset.card_erase_of_mem pending] at card
  omega


def CountsOK (srcs dsts : List mach.MLoc) (finished : List Bool) (n : Nat)
    (counts : List U32) : Prop :=
  ∀ j < n, finished[j]? = some false → ∀ dst, dsts[j]? = some dst →
    ∃ c, counts[j]? = some c ∧ c.val = (readers srcs finished dst j n).card

/-- The real blocker initialization records the exact number of current readers
of every destination still awaiting its move. -/
theorem initialize_counts {srcs : alloc.vec.Vec mach.MLoc} {dsts : Slice mach.MLoc}
    {finished : alloc.vec.Vec Bool} {before after : alloc.vec.Vec U32} {n : Usize}
    (size : srcs.val.length = n.val)
    (initial : ∀ j < n.val, before.val[j]? = some 0#u32)
    (run : mach.parallel_move_into_loop3 dsts n srcs finished before 0#usize = ok after) :
    CountsOK srcs.val dsts.val finished.val n.val after.val := by
  let PrefixOK (counts : alloc.vec.Vec U32) (k : Usize) :=
    k.val ≤ n.val ∧
    ∀ j < n.val, finished.val[j]? = some false → ∀ dst, dsts.val[j]? = some dst →
      if j < k.val then
        ∃ c, counts.val[j]? = some c ∧ c.val = (readers srcs.val finished.val dst j n.val).card
      else counts.val[j]? = some 0#u32
  have initialOK : PrefixOK before 0#usize := by
    refine ⟨by scalar_tac, ?_⟩
    intro j bounded _ dst _
    simpa using initial j bounded
  unfold mach.parallel_move_into_loop3 at run
  refine loop_success _ (fun (counts, k) => PrefixOK counts k)
    (fun counts => CountsOK srcs.val dsts.val finished.val n.val counts.val) ?_ ?_ _ _ initialOK run
  · rintro ⟨counts, k⟩ ⟨next, k'⟩ invariant step
    change PrefixOK counts k at invariant
    change PrefixOK next k'
    simp only [mach.parallel_move_into_loop3.body] at step
    split at step
    · rename_i inRange
      obtain ⟨b, readFlag, checked⟩ := (bind_eq_ok _ _ _).mp step
      have atFlag := vec_index_value readFlag
      have bounded : k.val < n.val := by scalar_tac
      have extend {state : alloc.vec.Vec U32}
          (increment : k + 1#usize = ok k')
          (unchanged : ∀ j, j ≠ k.val → state.val[j]? = counts.val[j]?)
          (updated : b = false → ∀ dst, dsts.val[k.val]? = some dst →
            ∃ c, state.val[k.val]? = some c ∧ c.val =
              (readers srcs.val finished.val dst k.val n.val).card) :
          PrefixOK state k' := by
        refine ⟨by have := add1_ok _ _ increment; omega, ?_⟩
        intro j bound active dst placed
        have inc := add1_ok _ _ increment
        by_cases same : j = k.val
        · subst j
          have isActive : b = false := Option.some.inj (atFlag.symm.trans active)
          simp only [ite_eq_left (by omega : k.val < k'.val)]
          exact updated isActive dst placed
        · have continuity : j < k'.val ↔ j < k.val := by omega
          simpa only [continuity, unchanged j same] using invariant.2 j bound active dst placed
      cases b with
      | true =>
        obtain ⟨_, advance, finish⟩ := (bind_eq_ok _ _ _).mp checked
        cases Result.ok_injective finish
        exact extend advance (fun _ _ => rfl) (fun impossible => by contradiction)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at checked
        obtain ⟨dst, readDst, tested⟩ := (bind_eq_ok _ _ _).mp checked
        obtain ⟨found, scan, continued⟩ := (bind_eq_ok _ _ _).mp tested
        obtain ⟨isIndex, atDst⟩ := sidx_ok _ _ _ readDst
        have placed : dsts.val[k.val]? = some dst := by
          rw [List.getElem?_eq_getElem isIndex, ← atDst]
        cases found with
        | true =>
          obtain ⟨count, readCount, stored⟩ := (bind_eq_ok _ _ _).mp continued
          obtain ⟨⟨old, write⟩, edit, advanced⟩ := (bind_eq_ok _ _ _).mp stored
          obtain ⟨_, advance, finish⟩ := (bind_eq_ok _ _ _).mp advanced
          cases Result.ok_injective finish
          obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ old write edit
          apply extend advance
          · intro j ne
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set, ite_eq_right (Ne.symm ne)]
          · intro _ src atSrc
            obtain rfl := Option.some.inj (atSrc.symm.trans placed)
            have stored : (counts.set k count).val[k.val]? = some count := by
              rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
            exact ⟨count, stored, count_readers placed readCount⟩
        | false =>
          obtain ⟨_, advance, finish⟩ := (bind_eq_ok _ _ _).mp continued
          cases Result.ok_injective finish
          apply extend advance (fun _ _ => rfl)
          intro _ src atSrc
          have empty : (readers srcs.val finished.val src k.val n.val).card = 0 := by
            apply Finset.card_eq_zero.mpr
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro i member
            obtain ⟨range, reads⟩ := mem_readers.mp member
            have alignment : src = dst := Option.some.inj (atSrc.symm.trans placed)
            subst src
            have yes := (pending_readers scan).mpr ⟨i, by simpa only [deref_val, size] using range,
              by simpa only [deref_val] using reads⟩
            cases yes
          refine ⟨0#u32, ?_, by simp [empty]⟩
          simpa using invariant.2 k.val bounded atFlag src atSrc
    · cases Result.ok_injective step
  · rintro ⟨counts, k⟩ out invariant step
    change PrefixOK counts k at invariant
    simp only [mach.parallel_move_into_loop3.body] at step
    split at step
    · obtain ⟨b, _, branch⟩ := (bind_eq_ok _ _ _).mp step
      cases b
      · simp only [Bool.false_eq_true, ite_false] at branch
        obtain ⟨_, _, tested⟩ := (bind_eq_ok _ _ _).mp branch
        obtain ⟨found, _, result⟩ := (bind_eq_ok _ _ _).mp tested
        cases found
        · obtain ⟨_, _, result⟩ := (bind_eq_ok _ _ _).mp result
          cases Result.ok_injective result
        · iterate 3
            obtain ⟨_, _, result⟩ := (bind_eq_ok _ _ _).mp result
          cases Result.ok_injective result
      · obtain ⟨_, _, result⟩ := (bind_eq_ok _ _ _).mp branch
        cases Result.ok_injective result
    · rename_i outside
      cases Result.ok_injective step
      intro j bounded active dst placed
      have finished : j < k.val := by scalar_tac
      simpa only [ite_eq_left finished] using invariant.2 j bounded active dst placed


/-- The actual cycle picker returns an unfinished row, or the sentinel if
every row has completed. -/
theorem pick_pending {n pick : Usize} {finished : alloc.vec.Vec Bool}
    (run : mach.parallel_move_into_loop4_loop1 n finished n 0#usize = ok pick) :
    (pick = n ∧ ∀ j < n.val, finished.val[j]? ≠ some false) ∨
      pick.val < n.val ∧ finished.val[pick.val]? = some false := by
  let PickOK (selected k : Usize) :=
    (selected = n ∧ ∀ j < k.val, finished.val[j]? ≠ some false) ∨
      selected.val < n.val ∧ finished.val[selected.val]? = some false
  unfold mach.parallel_move_into_loop4_loop1 at run
  refine loop_success _ (fun (selected, k) => PickOK selected k) (fun selected => PickOK selected n)
    ?_ ?_ _ _ (Or.inl ⟨rfl, by simp⟩) run
  · rintro ⟨selected, k⟩ ⟨next, k'⟩ invariant step
    change PickOK selected k at invariant
    change PickOK next k'
    simp only [mach.parallel_move_into_loop4_loop1.body] at step
    split at step
    · rename_i range
      obtain ⟨selection, tested, continued⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, finish⟩ := (bind_eq_ok _ _ _).mp continued
      cases Result.ok_injective finish
      split at tested
      · rename_i unpicked
        obtain ⟨b, checked, chosen⟩ := (bind_eq_ok _ _ _).mp tested
        have atFlag := vec_index_value checked
        cases b with
        | false =>
          obtain rfl := Result.ok_injective chosen
          exact .inr ⟨by scalar_tac, atFlag⟩
        | true =>
          obtain rfl := Result.ok_injective chosen
          refine .inl ⟨unpicked, ?_⟩
          intro j bounded
          by_cases same : j = k.val
          · simp [same, atFlag]
          · have earlier : j < k.val := by have := add1_ok _ _ advance; omega
            rcases invariant with ⟨_, previous⟩ | ⟨impossible, _⟩
            · exact previous j earlier
            · simp [unpicked] at impossible
      · rename_i chosen
        obtain rfl := Result.ok_injective tested
        rcases invariant with ⟨absent, _⟩ | active
        · contradiction
        · exact .inr active
    · cases Result.ok_injective step
  · rintro ⟨selected, k⟩ output invariant step
    simp only [mach.parallel_move_into_loop4_loop1.body] at step
    split at step
    · iterate 2
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      rcases invariant with ⟨none, allDone⟩ | found
      · exact .inl ⟨none, fun j bounded => allDone _ (by scalar_tac)⟩
      · exact .inr found

theorem readers_after_done {srcs : List mach.MLoc} {finished : List Bool} {dst : mach.MLoc}
    {except n i : Nat} (range : i < finished.length) :
    readers srcs (finished.set i true) dst except n =
      (readers srcs finished dst except n).erase i := by
  ext j
  by_cases same : j = i
  · subst j
    simp [mem_readers, Reads, List.getElem?_set_self range]
  · simp [mem_readers, Reads, same, Ne.symm same]

theorem readers_after_redirect {srcs : List mach.MLoc} {finished : List Bool} {dst temp : mach.MLoc}
    {except n i : Nat} (range : i < srcs.length) (different : dst ≠ temp) :
    readers (srcs.set i temp) finished dst except n =
      (readers srcs finished dst except n).erase i := by
  ext j
  by_cases same : j = i
  · subst j
    simp [mem_readers, Reads, List.getElem?_set_self range, Ne.symm different]
  · simp [mem_readers, Reads, same, Ne.symm same]

end BeamcProofs.Sim.SsaToMach.MachLowerMoveReaders
