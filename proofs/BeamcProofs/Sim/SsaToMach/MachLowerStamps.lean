import BeamcProofs.Sim.SsaToMach.MachLowerLocations

namespace BeamcProofs.Sim.SsaToMach.MachLowerStamps

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok add1_ok cast_usize)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)

private abbrev Table := alloc.vec.Vec (Option witness.PhysLoc)

def locationOf (locs : Table) (id : ssa.ValId) : Option witness.PhysLoc :=
  locs.val[id.val]?.join

def Marked (stamp : mach.Stamp) (loc : witness.PhysLoc) : Prop :=
  ∃ index, mach.loc_id loc = ok index ∧ stamp.marks.val[index.val]? = some stamp.cur

/-- Successful scans assign mutually distinct locations and mark exactly the
newly checked locations in addition to the ones already marked. -/
structure StampScan (locs : Table) (rows : List ssa.ValId) (before after : mach.Stamp) : Prop where
  current : after.cur = before.cur
  keeps : ∀ loc, Marked before loc → Marked after loc
  added : ∀ id ∈ rows, ∃ loc, locationOf locs id = some loc ∧ Marked after loc ∧ ¬ Marked before loc
  distinct : rows.Pairwise (fun a b => locationOf locs a ≠ locationOf locs b)

private theorem StampScan.empty (locs : Table) (stamp : mach.Stamp) :
    StampScan locs [] stamp stamp :=
  ⟨rfl, fun _ h => h, by simp, .nil⟩

theorem StampScan.append {locs : Table} {firstRows nextRows : List ssa.ValId}
    {start mid finish : mach.Stamp} (left : StampScan locs firstRows start mid)
    (right : StampScan locs nextRows mid finish) :
    StampScan locs (firstRows ++ nextRows) start finish := by
  refine ⟨right.current.trans left.current, fun l m => right.keeps l (left.keeps l m), ?_, ?_⟩
  · intro v member
    rcases List.mem_append.mp member with a | b
    · obtain ⟨l, placed, active, fresh⟩ := left.added v a
      exact ⟨l, placed, right.keeps _ active, fresh⟩
    · obtain ⟨l, placed, active, fresh⟩ := right.added v b
      exact ⟨l, placed, active, fun prior => fresh (left.keeps l prior)⟩
  · refine List.pairwise_append.mpr ⟨left.distinct, right.distinct, ?_⟩
    intro a first b second same
    obtain ⟨la, atA, mark, _⟩ := left.added a first
    obtain ⟨lb, atB, _, fresh⟩ := right.added b second
    have aligned := Option.some.inj (atA.symm.trans (same.trans atB))
    exact fresh (aligned ▸ mark)

private theorem stamp_one {locs : Table} {id : ssa.ValId} {loc : witness.PhysLoc}
    {before : mach.Stamp} {index : Usize} {prior old : U32} {write : U32 → alloc.vec.Vec U32}
    (atId : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) locs
      (UScalar.cast .Usize id) = ok (some loc))
    (indexed : mach.loc_id loc = ok index)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) before.marks index = ok prior)
    (fresh : prior ≠ before.cur)
    (edit : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) before.marks index =
      ok (old, write)) :
    StampScan locs [id] before { before with marks := write before.cur } := by
  obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ old write edit
  have value := (vidx_ok _ _ _ read).choose_spec
  obtain ⟨idBound, atLoc⟩ := vidx_ok _ _ _ atId
  have placed : locationOf locs id = some loc := by
    unfold locationOf
    rw [← cast_usize id, List.getElem?_eq_getElem idBound, ← atLoc]
    rfl
  refine ⟨rfl, ?_, ?_, by simp⟩
  · intro other ⟨k, lookup, marked⟩
    refine ⟨k, lookup, ?_⟩
    change (before.marks.set index before.cur).val[k.val]? = some before.cur
    rw [alloc.vec.Vec.set_val_eq]
    by_cases same : index.val = k.val
    · rw [← same, List.getElem?_set_self inside]
    · rw [List.getElem?_set, ite_eq_right same]
      exact marked
  · intro v member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨loc, placed, ⟨index, indexed, ?_⟩, ?_⟩
    · change (before.marks.set index before.cur).val[index.val]? = some before.cur
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
    · rintro ⟨other, atOther, already⟩
      obtain rfl := Result.ok_injective (atOther.symm.trans indexed)
      rw [List.getElem?_eq_getElem inside, ← value] at already
      exact fresh (Option.some.inj already)

private theorem stamp_skips {skip : Slice ssa.ValId} {v : ssa.ValId} {flag : Bool}
    (run : mach.stamp_set_loop0_loop0 skip v false 0#usize = ok flag) :
    flag = true ↔ v ∈ skip.val := by
  unfold mach.stamp_set_loop0_loop0 at run
  refine loop_success _
    (fun (seen, k) => seen = true ↔ v ∈ skip.val.take k.val)
    (fun flag => flag = true ↔ v ∈ skip.val) ?_ ?_ _ _ (by simp) run
  · rintro ⟨seen, k⟩ ⟨next, nextIndex⟩ invariant step
    simp only [mach.stamp_set_loop0_loop0.body] at step
    split at step
    · obtain ⟨item, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, matched, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨inside, selected⟩ := sidx_ok _ _ _ atIndex
      change seen = true ↔ v ∈ skip.val.take k.val at invariant
      change next = true ↔ v ∈ skip.val.take nextIndex.val
      rw [add1_ok _ _ advance, List.take_succ_eq_append_getElem inside, ← selected,
        List.mem_append, List.mem_singleton]
      by_cases same : item = v
      · simp only [ite_eq_left same] at matched
        rw [← Result.ok_injective matched]
        simp [same]
      · simp only [ite_eq_right same] at matched
        rw [← Result.ok_injective matched, invariant]
        simp [Ne.symm same]
    · cases Result.ok_injective step
  · rintro ⟨seen, k⟩ final invariant step
    simp only [mach.stamp_set_loop0_loop0.body] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      have exhausted : skip.val.length ≤ k.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using outside
      simpa only [List.take_of_length_le exhausted] using invariant

def nondefinitions (values excluded : List ssa.ValId) : List ssa.ValId :=
  values.filter (fun v => decide (v ∉ excluded))

theorem stamp_set_sound {before after : mach.Stamp} {locs : Table}
    {set skip : Slice ssa.ValId} (run : mach.stamp_set before locs set skip = ok (true, after)) :
    StampScan locs (nondefinitions set.val skip.val) before after := by
  unfold mach.stamp_set mach.stamp_set_loop0 at run
  refine loop_success _
    (fun (stamp, flag, k) => flag = true →
      StampScan locs (nondefinitions (set.val.take k.val) skip.val) before stamp)
    (fun (flag, stamp) => flag = true → StampScan locs (nondefinitions set.val skip.val) before stamp)
    ?_ ?_ _ _ (fun _ => StampScan.empty _ _) run rfl
  · rintro ⟨current, flag, k⟩ ⟨next, nextFlag, nextIndex⟩ invariant step
    simp only [mach.stamp_set_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨id, atIndex, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨skipped, scanned, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _⟩, checked, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, advance, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      intro good
      change nextFlag = true at good
      have inc := add1_ok _ _ advance
      obtain ⟨inside, selected⟩ := sidx_ok _ _ _ atIndex
      change StampScan locs (nondefinitions (set.val.take nextIndex.val) skip.val) before next
      rw [inc, List.take_succ_eq_append_getElem inside, ← selected]
      unfold nondefinitions
      rw [List.filter_append]
      by_cases ignored : skipped = true
      · have member := (stamp_skips scanned).mp ignored
        simp only [ite_eq_left ignored] at checked
        obtain ⟨same, flags⟩ := Prod.mk.inj (Result.ok_injective checked)
        subst next
        simpa [member, nondefinitions] using invariant (flags.trans good)
      · have member : id ∉ skip.val := fun found => ignored ((stamp_skips scanned).mpr found)
        simp only [ite_eq_right ignored] at checked
        obtain ⟨loc, readLoc, checked⟩ := (bind_eq_ok _ _ _).mp checked
        cases loc with
        | none =>
          have incompatible := (Prod.mk.inj (Result.ok_injective checked)).2.trans good
          cases incompatible
        | some loc =>
          obtain ⟨index, indexed, checked⟩ := (bind_eq_ok _ _ _).mp checked
          obtain ⟨prior, read, checked⟩ := (bind_eq_ok _ _ _).mp checked
          obtain ⟨accepted, checkedFlag, checked⟩ := (bind_eq_ok _ _ _).mp checked
          obtain ⟨⟨old, write⟩, edit, checked⟩ := (bind_eq_ok _ _ _).mp checked
          obtain ⟨same, equalFlag⟩ := Prod.mk.inj (Result.ok_injective checked)
          have acceptedTrue : accepted = true := equalFlag.trans good
          have fresh : prior ≠ current.cur := by
            intro already
            simp only [ite_eq_left already, acceptedTrue] at checkedFlag
            cases Result.ok_injective checkedFlag
          have continued : flag = true := by
            simp only [ite_eq_right fresh, acceptedTrue] at checkedFlag
            exact Result.ok_injective checkedFlag
          subst next
          have single := stamp_one readLoc indexed read fresh edit
          simpa [member, nondefinitions] using (invariant continued).append single
    · cases Result.ok_injective step
  · rintro ⟨current, flag, k⟩ ⟨outputFlag, out⟩ invariant step
    simp only [mach.stamp_set_loop0.body] at step
    split at step
    · iterate 4
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      intro good
      have exhausted : set.val.length ≤ k.val := by
        simpa only [UScalar.lt_equiv, Slice.len_val, Nat.not_lt] using outside
      simpa only [List.take_of_length_le exhausted] using invariant good

private def emptyValues : Slice ssa.ValId := Slice.from [] (by simp)

private theorem no_skip (value : ssa.ValId) :
    mach.stamp_set_loop0_loop0 emptyValues value false 0#usize = ok false := by
  unfold mach.stamp_set_loop0_loop0
  rw [loop.eq_1]
  simp [mach.stamp_set_loop0_loop0.body, emptyValues, Slice.from_val, bind_ok]

private theorem stamp_vals_as_set (before : mach.Stamp) (locs : Table) (values : Slice ssa.ValId) :
    mach.stamp_vals before locs values = mach.stamp_set before locs values emptyValues := by
  unfold mach.stamp_vals mach.stamp_vals_loop mach.stamp_set mach.stamp_set_loop0
  congr 1
  funext state
  obtain ⟨stamp, flag, k⟩ := state
  simp only [mach.stamp_vals_loop.body, mach.stamp_set_loop0.body]
  split
  · congr 1
    funext value
    simp only [no_skip, bind_ok, Std.bind_assoc, Bool.false_eq_true, ite_false]
  · rfl

theorem stamp_vals_sound {before after : mach.Stamp} {locs : Table}
    {values : Slice ssa.ValId} (run : mach.stamp_vals before locs values = ok (true, after)) :
    StampScan locs values.val before after := by
  rw [stamp_vals_as_set] at run
  simpa [nondefinitions, emptyValues] using stamp_set_sound run

end BeamcProofs.Sim.SsaToMach.MachLowerStamps
