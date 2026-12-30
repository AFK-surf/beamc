import BeamcProofs.Sim.SsaToMach.MachLowerMoveReaders

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveInit

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok add1_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)
open MachLowerMoveReaders

private theorem mem_pending {finished : List Bool} {n i : Nat} :
    i ∈ pendingIndices finished n ↔ i < n ∧ finished[i]? = some false := by
  simp [pendingIndices]

def RemainingOK (done : List Bool) (n : Nat) (remaining : I32) : Prop :=
  remaining.val = ((pendingIndices done n).card : Int)

theorem remaining_done {oldDone : alloc.vec.Vec Bool} {n : Nat} {i : Usize}
    {before after : I32} (range : i.val < n) (atIndex : i.val < oldDone.val.length)
    (active : oldDone.val[i.val]? = some false)
    (count : RemainingOK oldDone.val n before) (subtracted : before - 1#i32 = ok after) :
    RemainingOK (oldDone.set i true).val n after := by
  have shape : pendingIndices (oldDone.set i true).val n =
      (pendingIndices oldDone.val n).erase i.val := by
    ext j
    by_cases same : j = i.val
    · subst j
      simp [mem_pending, alloc.vec.Vec.set_val_eq, List.getElem?_set_self atIndex]
    · simp [mem_pending, alloc.vec.Vec.set_val_eq, same, Ne.symm same]
  have pending := mem_pending.mpr ⟨range, active⟩
  have nonempty : 0 < (pendingIndices oldDone.val n).card := Finset.card_pos.mpr ⟨i.val, pending⟩
  have spec := IScalar.sub_equiv before 1#i32
  rw [subtracted] at spec
  simp at spec
  unfold RemainingOK at count ⊢
  rw [shape, Finset.card_erase_of_mem pending]
  omega

private theorem pending_append (flags : List Bool) (flag : Bool) :
    (pendingIndices (flags ++ [flag]) (flags.length + 1)).card =
      (pendingIndices flags flags.length).card + (if flag then 0 else 1) := by
  have shape : pendingIndices (flags ++ [flag]) (flags.length + 1) =
      if flag then pendingIndices flags flags.length
      else insert flags.length (pendingIndices flags flags.length) := by
    ext j
    by_cases inside : j < flags.length
    · cases flag <;> simp [mem_pending, inside,
          Nat.ne_of_lt inside, Nat.lt_succ_of_lt inside]
    · by_cases same : j = flags.length
      · subst j
        cases flag <;> simp [mem_pending]
      · have outside : ¬ j < flags.length + 1 := by omega
        cases flag <;> simp [mem_pending, inside, same, outside]
  have fresh : flags.length ∉ pendingIndices flags flags.length := by simp [mem_pending]
  cases flag <;> simp [shape, Finset.card_insert_of_notMem fresh]

/-- Setup copies the original source rows and marks precisely the identity
copies done before the first overflow move is emitted. -/
theorem initialize_moves {srcs dsts : Slice mach.MLoc} {n : Usize}
    {copied : alloc.vec.Vec mach.MLoc} {finished : alloc.vec.Vec Bool} {remaining : I32}
    (length : srcs.val.length = n.val)
    (run : mach.parallel_move_into_loop0 srcs dsts n (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      0#i32 0#usize = ok (copied, finished, remaining)) :
    copied.val = srcs.val ∧ finished.val.length = n.val ∧ RemainingOK finished.val n.val remaining ∧
      ∀ i < n.val, ∀ src dst, srcs.val[i]? = some src → dsts.val[i]? = some dst →
        (finished.val[i]? = some true ↔ src = dst) := by
  let InitOK (sources : alloc.vec.Vec mach.MLoc) (flags : alloc.vec.Vec Bool) (count : I32) (k : Nat) :=
    sources.val = srcs.val.take k ∧ flags.val.length = k ∧ RemainingOK flags.val k count ∧
    ∀ i < k, ∀ src dst, srcs.val[i]? = some src → dsts.val[i]? = some dst →
      (flags.val[i]? = some true ↔ src = dst)
  unfold mach.parallel_move_into_loop0 at run
  have initialized : InitOK copied finished remaining n.val := by
    refine loop_success _ (fun (sources, flags, count, k) =>
      k.val ≤ n.val ∧ InitOK sources flags count k.val)
      (fun (sources, flags, count) => InitOK sources flags count n.val) ?_ ?_ _ _ ?_ run
    · rintro ⟨sources, flags, count, k⟩ ⟨nextSrcs, nextFlags, nextCount, k'⟩ ⟨_, invariant⟩ step
      change k'.val ≤ n.val ∧ InitOK nextSrcs nextFlags nextCount k'.val
      simp only [mach.parallel_move_into_loop0.body] at step
      split at step
      · rename_i range
        obtain ⟨src, atSrc, readNext⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨pushSrc, pushedSrc, readDst⟩ := (bind_eq_ok _ _ _).mp readNext
        obtain ⟨dst, atDst, compare⟩ := (bind_eq_ok _ _ _).mp readDst
        obtain ⟨same, compared, pushFlag⟩ := (bind_eq_ok _ _ _).mp compare
        obtain ⟨pushFlags, pushedFlag, countMove⟩ := (bind_eq_ok _ _ _).mp pushFlag
        obtain ⟨newCount, counted, advance⟩ := (bind_eq_ok _ _ _).mp countMove
        obtain ⟨newIndex, increment, finish⟩ := (bind_eq_ok _ _ _).mp advance
        cases Result.ok_injective finish
        obtain ⟨srcBound, source⟩ := sidx_ok _ _ _ atSrc
        obtain ⟨dstBound, target⟩ := sidx_ok _ _ _ atDst
        have srcAt : srcs.val[k.val]? = some src := by rw [List.getElem?_eq_getElem srcBound, ← source]
        have dstAt : dsts.val[k.val]? = some dst := by rw [List.getElem?_eq_getElem dstBound, ← target]
        obtain ⟨oldSources, oldLength, oldCount, oldFlags⟩ := invariant
        have sourcesAppended := push_ok _ _ _ pushedSrc
        have flagsAppended := push_ok _ _ _ pushedFlag
        have nextIndex := add1_ok _ _ increment
        refine ⟨by scalar_tac, ?_, ?_, ?_, ?_⟩
        · rw [sourcesAppended, oldSources, nextIndex, List.take_succ_eq_append_getElem srcBound, ← source]
        · simp [flagsAppended, oldLength, nextIndex]
        · unfold RemainingOK at oldCount ⊢
          rw [flagsAppended, nextIndex, ← oldLength, pending_append]
          cases same with
          | true =>
            obtain rfl := Result.ok_injective counted
            simp [oldCount, oldLength]
          | false =>
            have spec := IScalar.add_equiv count 1#i32
            change count + 1#i32 = ok nextCount at counted
            rw [counted] at spec
            simp at spec
            simp only [Bool.false_eq_true, ite_false]
            rw [oldLength]
            omega
        · intro i hi original dest atOriginal atDest
          rw [flagsAppended]
          by_cases latest : i = k.val
          · subst i
            rw [List.getElem?_append_right (by omega), oldLength, Nat.sub_self]
            obtain rfl := Option.some.inj (atOriginal.symm.trans srcAt)
            obtain rfl := Option.some.inj (atDest.symm.trans dstAt)
            simpa only [List.getElem?_cons_zero, Option.some.injEq] using mloc_eq_true compared
          · rw [List.getElem?_append_left (by omega)]
            exact oldFlags i (by omega) original dest atOriginal atDest
      · cases Result.ok_injective step
    · rintro ⟨sources, flags, count, k⟩ ⟨outSrc, outFlags, outCount⟩ ⟨bounded, invariant⟩ step
      simp only [mach.parallel_move_into_loop0.body] at step
      split at step
      · iterate 7
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · rename_i outside
        cases Result.ok_injective step
        have full : k.val = n.val := by scalar_tac
        simpa only [full] using invariant
    · simp [InitOK, RemainingOK, pendingIndices, alloc.vec.Vec.new]
  obtain ⟨src, flags, count, rows⟩ := initialized
  exact ⟨by simpa only [← length, List.take_length] using src, flags, count, rows⟩

end BeamcProofs.Sim.SsaToMach.MachLowerMoveInit
