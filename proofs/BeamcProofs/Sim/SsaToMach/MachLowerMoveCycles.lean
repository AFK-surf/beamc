import BeamcProofs.Sim.SsaToMach.MachLowerMoveSchedule

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveCycles

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok add1_ok sidx_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open MachLowerMoveReaders MachLowerMoveCounts MachLowerMoveInit MachLowerMoveValues
open MachLowerMoveEffects MachLowerMoveSchedule

private noncomputable def redirectAt (sources : List mach.MLoc) (done : Flags)
    (victim temp : mach.MLoc) (upper index : Nat) : Option mach.MLoc :=
  open Classical in
  if index < upper ∧ done.val[index]? = some false ∧ sources[index]? = some victim
  then some temp else sources[index]?

private theorem redirect_same_prefix {sources : List mach.MLoc} {done : Flags}
    {victim temp : mach.MLoc} {old new index : Nat} (same : index < old ↔ index < new) :
    redirectAt sources done victim temp old index = redirectAt sources done victim temp new index := by
  unfold redirectAt
  split <;> split
  · rfl
  · rename_i read notRead
    exact (notRead ⟨same.mp read.1, read.2⟩).elim
  · rename_i notRead read
    exact (notRead ⟨same.mpr read.1, read.2⟩).elim
  · rfl

private theorem redirect_sources {dsts : Slice mach.MLoc} {n : Usize}
    {srcs output : Sources} {done : Flags} {counts newCounts : Counters}
    {temp : U8} {victim : mach.MLoc} (scratch : mach.MLoc.Reg temp ∉ dsts.val)
    (valid : CountsOK srcs.val dsts.val done.val n.val counts.val)
    (run : mach.parallel_move_into_loop4_loop2 dsts n srcs done temp counts victim 0#usize =
      ok (output, newCounts)) :
    output.val.length = srcs.val.length ∧
      (∀ j, output.val[j]? = redirectAt srcs.val done victim (.Reg temp) n.val j) ∧
      CountsOK output.val dsts.val done.val n.val newCounts.val := by
  let Inv (s : Sources) (c : Counters) (k : Usize) :=
    s.val.length = srcs.val.length ∧
    (∀ j, s.val[j]? = redirectAt srcs.val done victim (.Reg temp) k.val j) ∧
    CountsOK s.val dsts.val done.val n.val c.val
  unfold mach.parallel_move_into_loop4_loop2 at run
  refine loop_success _ (fun (s,c,k) => k.val ≤ n.val ∧ Inv s c k) (fun (s,c) => Inv s c n)
    ?_ ?_ _ _ ⟨by scalar_tac, rfl, by simp [redirectAt], valid⟩ run
  · rintro ⟨s,c,k⟩ ⟨s',c',k'⟩ ⟨_, length, exactSrc, exactCounts⟩ step
    simp only [mach.parallel_move_into_loop4_loop2.body] at step
    split at step
    · rename_i range
      obtain ⟨b, atB, read⟩ := (bind_eq_ok _ _ _).mp step
      have flag := vec_index_value atB
      have unchanged (inc : k + 1#usize = ok k')
          (skip : ¬ (done.val[k.val]? = some false ∧ srcs.val[k.val]? = some victim)) :
          k'.val ≤ n.val ∧ Inv s c k' := by
        have next := add1_ok _ _ inc
        refine ⟨by scalar_tac, length, ?_, exactCounts⟩
        intro j
        rw [exactSrc]
        by_cases same : j = k.val
        · subst j
          simp [redirectAt, skip]
        · have samePrefix : j < k.val ↔ j < k'.val := by omega
          exact redirect_same_prefix samePrefix
      cases b with
      | true =>
        obtain ⟨_, inc, finish⟩ := (bind_eq_ok _ _ _).mp read
        cases Result.ok_injective finish
        exact unchanged inc (by simp [flag])
      | false =>
        simp only [Bool.false_eq_true, ite_false] at read
        obtain ⟨source, readSrc, tested⟩ := (bind_eq_ok _ _ _).mp read
        obtain ⟨matched, compared, result⟩ := (bind_eq_ok _ _ _).mp tested
        have atSrc := vec_index_value readSrc
        have atOrig : srcs.val[k.val]? = some source := by
          simpa [exactSrc, redirectAt] using atSrc
        cases matched with
        | false =>
          obtain ⟨_, inc, finish⟩ := (bind_eq_ok _ _ _).mp result
          cases Result.ok_injective finish
          have mismatch : source ≠ victim := by
            intro eq
            cases (mloc_eq_true compared).mpr eq
          exact unchanged inc (by simp [atOrig, mismatch])
        | true =>
          obtain ⟨⟨old, write⟩, edited, updated⟩ := (bind_eq_ok _ _ _).mp result
          obtain ⟨newCount, counted, advance⟩ := (bind_eq_ok _ _ _).mp updated
          obtain ⟨newIndex, inc, finish⟩ := (bind_eq_ok _ _ _).mp advance
          cases Result.ok_injective finish
          obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ old write edited
          have equal := (mloc_eq_true compared).mp rfl
          have next := add1_ok _ _ inc
          refine ⟨by scalar_tac, by simp [alloc.vec.Vec.set_val_eq, length], ?_, ?_⟩
          · intro j
            rw [alloc.vec.Vec.set_val_eq]
            by_cases same : j = k.val
            · subst j
              rw [List.getElem?_set_self inside]
              simp [redirectAt, next, flag, atOrig, equal]
            · have samePrefix : j < k.val ↔ j < k'.val := by omega
              rw [List.getElem?_set, ite_eq_right (Ne.symm same), exactSrc]
              exact redirect_same_prefix samePrefix
          · exact redirect_counts scratch (by scalar_tac) inside flag
              (atSrc.trans (congrArg some equal)) exactCounts counted
    · cases Result.ok_injective step
  · rintro ⟨s,c,k⟩ ⟨s',c'⟩ ⟨bound, invariant⟩ step
    simp only [mach.parallel_move_into_loop4_loop2.body] at step
    split at step
    · obtain ⟨b, _, result⟩ := (bind_eq_ok _ _ _).mp step
      cases b
      · simp only [Bool.false_eq_true, ite_false] at result
        obtain ⟨_, _, tested⟩ := (bind_eq_ok _ _ _).mp result
        obtain ⟨matched, _, branch⟩ := (bind_eq_ok _ _ _).mp tested
        cases matched
        · obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp branch
          cases Result.ok_injective finish
        · iterate 3
            obtain ⟨_, _, branch⟩ := (bind_eq_ok _ _ _).mp branch
          cases Result.ok_injective branch
      · obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp result
        cases Result.ok_injective finish
    · rename_i outside
      cases Result.ok_injective step
      have full : k = n := UScalar.eq_of_val_eq (by scalar_tac)
      exact full ▸ invariant


private theorem temp_not_ordinary {regs : mach.MoveRegs} {base : MoveBases}
    {original dsts : List mach.MLoc} (layout : BatchLayout regs base original dsts) :
    mach.MLoc.Reg regs.s1 ∉ original ++ dsts := by
  intro member
  exact (layout.noScratch _ member).2 rfl

private theorem one_cycle {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {original : List mach.MLoc} {dsts : Slice mach.MLoc} {n : Usize}
    (aligned : n.val = original.length)
    {deferred : List Usize} {prefixOps ops nextOps : Ops}
    {current next : Sources} {flags : Flags} {left : I32} {counts nextCounts : Counters}
    (layout : BatchLayout regs base original dsts.val)
    (state : SweepState regs base m original dsts.val deferred prefixOps ops current flags left counts)
    (blocked : BlockedThrough flags counts n.val) {victim : mach.MLoc}
    (member : victim ∈ dsts.val)
    (run : mach.emit_move_into ops regs victim (.Reg regs.s1) = ok nextOps)
    (redirect : mach.parallel_move_into_loop4_loop2 dsts n current flags regs.s1 counts victim 0#usize =
      ok (next, nextCounts)) :
    SweepState regs base m original dsts.val deferred prefixOps nextOps next flags left nextCounts := by
  have tempFree := temp_not_ordinary layout
  have absent : mach.MLoc.Reg regs.s1 ∉ dsts.val := fun mem => tempFree (List.mem_append_right _ mem)
  obtain ⟨length, targets, valid⟩ := redirect_sources absent
    (by simpa only [aligned] using state.countsOK) redirect
  have noReadTemp : ∀ j < n.val, flags.val[j]? = some false →
      current.val[j]? ≠ some (.Reg regs.s1) := by
    intro j inside pending
    refine scratch_free_when_blocked (srcs := current.val) (finished := flags.val) (n := n.val)
      absent layout.distinct ?_ j (by simp [pendingIndices, inside, pending])
    intro idx member
    have ⟨inRange, active⟩ : idx < n.val ∧ flags.val[idx]? = some false := by
      simpa [pendingIndices] using member
    obtain ⟨dst, located⟩ := source_at (n := n.val) (by rw [layout.sameLength, aligned]) inRange
    obtain ⟨c, atC, positive⟩ := blocked idx inRange active
    obtain ⟨counter, atCounter, exactCount⟩ :=
      state.countsOK idx (by omega) active dst located
    have equal : counter = c := Option.some.inj (atCounter.symm.trans atC)
    have nonempty : 0 < (readers current.val flags.val dst idx n.val).card := by
      rw [aligned, ← exactCount, equal]
      have nonzero : c.val ≠ 0 := by
        intro z
        exact positive (UScalar.eq_of_val_eq (by simpa using z))
      omega
    exact ⟨dst, located, Finset.card_pos.mp nonempty⟩
  have shape : MainRows regs original dsts.val next.val flags.val deferred := by
    refine ⟨length.trans state.rows.srcLength, state.rows.doneLength, ?_,
      state.rows.ordinaryDst, ?_⟩
    · intro j loc placed
      rw [targets] at placed
      unfold redirectAt at placed
      split at placed
      · exact .inr (Option.some.inj placed.symm)
      · exact state.rows.sources j loc placed
    · intro j member
      obtain ⟨assigned, source, fromOriginal, fromCurrent, extra⟩ :=
        state.rows.deferredRows j member
      exact ⟨assigned, source, fromOriginal, by simp [targets, redirectAt, assigned, fromCurrent], extra⟩
  refine ⟨shape, ?_, state.remainingOK, by simpa only [aligned] using valid⟩
  apply copy_values layout state.values run (by simp [member]) (by simp) trivial
  intro j fromOrigin loc located atLoc
  have sourceBound := (List.getElem?_eq_some_iff.mp located).choose
  by_cases deferredRow : j ∈ deferred.map UScalar.val
  · obtain ⟨assigned, source, fromOriginal, fromCurrent, _⟩ :=
      state.rows.deferredRows j deferredRow
    rw [row_deferred deferredRow, targets] at atLoc
    have same : source = loc := by
      simpa [redirectAt, assigned, fromCurrent] using atLoc
    subst loc
    have member := List.mem_of_getElem? fromOriginal
    refine .inr ⟨(row_deferred deferredRow).trans fromCurrent, by simp [member], ?_, by simp [IsExtra]⟩
    intro renamed
    exact tempFree (renamed ▸ List.mem_append_left _ member)
  · rcases bool_at state.rows.doneLength sourceBound with assigned | pending
    · rw [row_assigned assigned deferredRow] at atLoc
      refine .inr ⟨(row_assigned assigned deferredRow).trans atLoc,
        by simp [List.mem_of_getElem? atLoc], ?_, by simp [IsExtra]⟩
      intro renamed
      exact absent (renamed ▸ List.mem_of_getElem? atLoc)
    · rw [row_pending pending, targets] at atLoc
      have within : j < n.val := by omega
      by_cases same : current.val[j]? = some victim
      · have chosen : mach.MLoc.Reg regs.s1 = loc := by
          simpa [redirectAt, within, pending, same] using atLoc
        exact .inl ⟨chosen.symm, (row_pending pending).trans same⟩
      · have stays : current.val[j]? = some loc := by
          simpa [redirectAt, same] using atLoc
        have notTemp : loc ≠ .Reg regs.s1 := by
          intro renamed
          exact noReadTemp j within pending (renamed ▸ stays)
        refine .inr ⟨(row_pending pending).trans stays, ?_, notTemp, by simp [IsExtra]⟩
        rcases state.rows.sources j loc stays with old | bad
        · simp [List.mem_of_getElem? old]
        · exact (notTemp bad).elim

theorem cycles_sound {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {original : List mach.MLoc} {dsts : Slice mach.MLoc} {n : Usize}
    (aligned : n.val = original.length)
    {deferred : List Usize} {prefixOps ops out : Ops}
    {current outSrcs : Sources} {flags : Flags} {remaining : I32} {counts : Counters}
    (layout : BatchLayout regs base original dsts.val)
    (state : SweepState regs base m original dsts.val deferred prefixOps ops current flags remaining counts)
    (run : mach.parallel_move_into_loop4 ops regs.sp regs.ctx regs.s0 regs.s1 dsts n
      current flags remaining regs.s1 counts = ok (out, outSrcs)) :
    ∃ finished, MainRows regs original dsts.val outSrcs.val finished deferred ∧
      (∀ j < n.val, finished[j]? = some true) ∧
      BatchValues regs base original dsts.val m prefixOps out
        (rowLocation dsts.val outSrcs.val finished deferred) := by
  unfold mach.parallel_move_into_loop4 at run
  refine loop_success _ (fun (o,s,d,r,c) =>
    SweepState regs base m original dsts.val deferred prefixOps o s d r c)
    (fun (o,s) => ∃ finished, MainRows regs original dsts.val s.val finished deferred ∧
      (∀ j < n.val, finished[j]? = some true) ∧
      BatchValues regs base original dsts.val m prefixOps o
        (rowLocation dsts.val s.val finished deferred))
    ?_ ?_ _ _ state run
  · rintro ⟨o,s,d,r,c⟩ ⟨o',s',d',r',c'⟩ invariant step
    simp only [mach.parallel_move_into_loop4.body] at step
    split at step
    · obtain ⟨⟨readyOps, readyDone, readyRemaining, readyCounts⟩, swept, continued⟩ :=
        (bind_eq_ok _ _ _).mp step
      obtain ⟨ready, blocked⟩ := sweep_to_blocked aligned layout invariant swept
      change (if readyRemaining > 0#i32 then _ else _) = _ at continued
      by_cases more : readyRemaining > 0#i32
      · simp only [ite_eq_left more] at continued
        obtain ⟨pick, picked, atVictim⟩ := (bind_eq_ok _ _ _).mp continued
        obtain ⟨victim, readVictim, emit⟩ := (bind_eq_ok _ _ _).mp atVictim
        obtain ⟨_, emitted, afterMove⟩ := (bind_eq_ok _ _ _).mp emit
        obtain ⟨⟨_, _⟩, redirected, finish⟩ := (bind_eq_ok _ _ _).mp afterMove
        cases Result.ok_injective finish
        obtain ⟨inside, chosen⟩ := sidx_ok _ _ _ readVictim
        have atVictim : dsts.val[pick.val]? = some victim := by
          rw [List.getElem?_eq_getElem inside, ← chosen]
        exact one_cycle aligned layout ready blocked (List.mem_of_getElem? atVictim) emitted redirected
      · simp only [ite_eq_right more] at continued
        cases Result.ok_injective continued
        exact ready
    · cases Result.ok_injective step
  · rintro ⟨o,s,d,r,c⟩ ⟨o',s'⟩ invariant step
    simp only [mach.parallel_move_into_loop4.body] at step
    split at step
    · obtain ⟨⟨_, _, left, _⟩, _, result⟩ := (bind_eq_ok _ _ _).mp step
      change (if left > 0#i32 then _ else _) = _ at result
      by_cases more : left > 0#i32
      · simp only [ite_eq_left more] at result
        iterate 4
          obtain ⟨_, _, result⟩ := (bind_eq_ok _ _ _).mp result
        cases Result.ok_injective result
      · simp only [ite_eq_right more] at result
        cases Result.ok_injective result
    · rename_i complete
      cases Result.ok_injective step
      refine ⟨d.val, invariant.rows, ?_, invariant.values⟩
      intro j bound
      rcases bool_at invariant.rows.doneLength (by omega : j < original.length) with done | pending
      · exact done
      · have member : j ∈ pendingIndices d.val original.length := by
          simp [pendingIndices, pending, ← aligned, bound]
        have positive : 0 < (pendingIndices d.val original.length).card :=
          Finset.card_pos.mpr ⟨j, member⟩
        have left := invariant.remainingOK
        unfold RemainingOK at left
        have zero : r.val ≤ 0 := by scalar_tac
        omega

end BeamcProofs.Sim.SsaToMach.MachLowerMoveCycles
