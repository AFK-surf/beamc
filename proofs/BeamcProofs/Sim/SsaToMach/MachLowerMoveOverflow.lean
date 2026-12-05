import BeamcProofs.Sim.SsaToMach.MachLowerMoveSchedule

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveOverflow

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok add1_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open MachLowerMoveReaders MachLowerMoveInit MachLowerMoveValues
open MachLowerMoveEffects MachLowerMoveSchedule

theorem is_extra {loc : mach.MLoc} {flag : Bool} (run : mach.is_x_extra loc = ok flag) :
    flag = true ↔ IsExtra loc := by
  cases loc <;> simp [mach.is_x_extra, IsExtra] at run ⊢ <;> simp [← run]

def OrdinaryBelow (dsts : List mach.MLoc) (flags : Flags) (limit : Nat) : Prop :=
  ∀ i < limit, flags.val[i]? = some false → ∀ dst, dsts[i]? = some dst → ¬ IsExtra dst

structure EarlyState (regs : mach.MoveRegs) (base : MoveBases) (m : MState)
    (original dsts : List mach.MLoc) (initial ops : Ops) (done : Flags) (count : I32) (limit : Nat) :
    Prop where
  size : done.val.length = original.length
  countOK : RemainingOK done.val original.length count
  ordinary : OrdinaryBelow dsts done limit
  values : BatchValues regs base original dsts m initial ops (rowLocation dsts original done.val [])

private theorem write_extra {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {srcs dsts : List mach.MLoc} {initial ops out : Ops} {done : Flags} {j : Usize}
    {r r' : I32} {src dst : mach.MLoc}
    (layout : BatchLayout regs base srcs dsts) (before : EarlyState regs base m srcs dsts initial ops done r j.val)
    (inside : j.val < srcs.length) (active : done.val[j.val]? = some false)
    (atSrc : srcs[j.val]? = some src) (atDst : dsts[j.val]? = some dst) (extra : IsExtra dst)
    (run : mach.emit_move_into ops regs src dst = ok out) (reduce : r - 1#i32 = ok r') :
    EarlyState regs base m srcs dsts initial out (done.set j true) r' (j.val + 1) := by
  have doneRange : j.val < done.val.length := by rw [before.size]; exact inside
  have sourceMember := List.mem_of_getElem? atSrc
  have destMember := List.mem_of_getElem? atDst
  have marked : (done.set j true).val[j.val]? = some true := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self doneRange]
  refine ⟨by simpa [alloc.vec.Vec.set_val_eq] using before.size,
    remaining_done inside doneRange active before.countOK reduce, ?_, ?_⟩
  · intro k processed pending
    by_cases same : k = j.val
    · subst k
      exact Bool.noConfusion (Option.some.inj (marked.symm.trans pending))
    · have previous : done.val[k]? = some false := by
        simpa [alloc.vec.Vec.set_val_eq, same, Ne.symm same] using pending
      exact before.ordinary k (by omega) previous
  · apply copy_values layout before.values run (by simp [sourceMember]) (by simp [destMember])
      (extra_source_safe layout (List.mem_append_left _ sourceMember))
    intro k original loc atOriginal selected
    by_cases same : k = j.val
    · subst k
      rw [row_assigned marked (by simp), atDst] at selected
      exact .inl ⟨Option.some.inj selected.symm, (row_pending active).trans atSrc⟩
    · have old := (row_after_mark (flags := done) (j := j) (deferred := [])
        (current := srcs) (dsts := dsts) same).symm.trans selected
      have inRange := (List.getElem?_eq_some_iff.mp atOriginal).choose
      rcases bool_at before.size inRange with assigned | pending
      · rw [row_assigned assigned (by simp)] at old
        have member := List.mem_of_getElem? old
        refine .inr ⟨(row_assigned assigned (by simp)).trans old, by simp [member],
          fun equal => same (distinct_at layout.distinct (equal ▸ old) atDst), ?_⟩
        intro _ equal
        have disjoint := (layout.noScratch loc (List.mem_append_right _ member)).2
        subst loc
        exact disjoint rfl
      · rw [row_pending pending] at old
        have member := List.mem_of_getElem? old
        refine .inr ⟨(row_pending pending).trans old, by simp [member], ?_, ?_⟩
        · intro equal
          exact layout.extraDirection loc member (equal.symm ▸ extra) dst destMember extra
        · intro _ equal
          have disjoint := (layout.noScratch loc (List.mem_append_left _ member)).2
          subst loc
          exact disjoint rfl

theorem extra_writes {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {original : List mach.MLoc} {dsts : Slice mach.MLoc} {n : Usize}
    (size : n.val = original.length) {current : Sources} (copy : current.val = original)
    {initial ops out : Ops} {done outDone : Flags} {remaining outRemaining : I32}
    (layout : BatchLayout regs base original dsts.val)
    (before : EarlyState regs base m original dsts.val initial ops done remaining 0)
    (run : mach.parallel_move_into_loop1 ops regs dsts n current done remaining 0#usize =
      ok (out, outDone, outRemaining)) :
    EarlyState regs base m original dsts.val initial out outDone outRemaining n.val := by
  unfold mach.parallel_move_into_loop1 at run
  refine loop_success _
    (fun (o,d,r,k) => EarlyState regs base m original dsts.val initial o d r k.val)
    (fun (o,d,r) => EarlyState regs base m original dsts.val initial o d r n.val) ?_ ?_ _ _ before run
  · rintro ⟨o,d,r,k⟩ ⟨o',d',r',k'⟩ valid step
    simp only [mach.parallel_move_into_loop1.body] at step
    split at step
    · rename_i range
      obtain ⟨flag, readFlag, tested⟩ := (bind_eq_ok _ _ _).mp step
      have active := vec_index_value readFlag
      obtain ⟨⟨_, _, _⟩, branch, continued⟩ := (bind_eq_ok _ _ _).mp tested
      obtain ⟨_, advance, finish⟩ := (bind_eq_ok _ _ _).mp continued
      cases Result.ok_injective finish
      have advanceValue := add1_ok _ _ advance
      have skip (last : ∀ dst, d.val[k.val]? = some false → dsts.val[k.val]? = some dst → ¬ IsExtra dst) :
          EarlyState regs base m original dsts.val initial o d r k'.val := by
        refine ⟨valid.size, valid.countOK, ?_, valid.values⟩
        intro i bound pending dst placed
        by_cases same : i = k.val
        · subst i
          exact last dst pending placed
        · exact valid.ordinary i (by omega) pending dst placed
      cases flag with
      | true =>
        cases Result.ok_injective branch
        exact skip (by simp [active])
      | false =>
        simp only [Bool.false_eq_true, ite_false] at branch
        obtain ⟨dst, destRead, matched⟩ := (bind_eq_ok _ _ _).mp branch
        obtain ⟨flag, extraCheck, result⟩ := (bind_eq_ok _ _ _).mp matched
        have dest := at_slice destRead
        cases flag with
        | false =>
          cases Result.ok_injective result
          exact skip (fun later _ atLater => by
            have same := Option.some.inj (atLater.symm.trans dest)
            intro extra
            cases (is_extra extraCheck).mpr (same ▸ extra))
        | true =>
          obtain ⟨src, sourceRead, emittedMove⟩ := (bind_eq_ok _ _ _).mp result
          obtain ⟨_, emitted, editDone⟩ := (bind_eq_ok _ _ _).mp emittedMove
          obtain ⟨⟨old, write⟩, edited, arithmetic⟩ := (bind_eq_ok _ _ _).mp editDone
          obtain ⟨_, reduced, saved⟩ := (bind_eq_ok _ _ _).mp arithmetic
          cases Result.ok_injective saved
          obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ old write edited
          have started := vec_index_value sourceRead
          rw [copy] at started
          change EarlyState regs base m original dsts.val initial o' (d.set k true) r' k'.val
          rw [advanceValue]
          exact write_extra layout valid (by scalar_tac) active started dest
            ((is_extra extraCheck).mp rfl) emitted reduced
    · cases Result.ok_injective step
  · rintro ⟨o,d,r,k⟩ ⟨o',d',r'⟩ valid step
    simp only [mach.parallel_move_into_loop1.body] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      exact ⟨valid.size, valid.countOK, fun j bound => valid.ordinary j (by scalar_tac), valid.values⟩


private theorem defer_one {regs : mach.MoveRegs} {srcs dsts : List mach.MLoc}
    {flags : Flags} {j : Usize} {deferred : List Usize} {src : mach.MLoc}
    (rows : MainRows regs srcs dsts srcs flags.val deferred)
    (active : flags.val[j.val]? = some false) (inside : j.val < flags.val.length)
    (atSrc : srcs[j.val]? = some src) (extra : IsExtra src) :
    MainRows regs srcs dsts srcs (flags.set j true).val (deferred ++ [j]) ∧
      (∀ i, rowLocation dsts srcs (flags.set j true).val (deferred ++ [j]) i =
        rowLocation dsts srcs flags.val deferred i) := by
  have previous := rows_mark_done inside active rows
  have marked : (flags.set j true).val[j.val]? = some true := by
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
  refine ⟨⟨previous.srcLength, previous.doneLength, previous.sources, previous.ordinaryDst, ?_⟩, ?_⟩
  · intro i member
    rw [List.map_append, List.map_singleton] at member
    rcases List.mem_append.mp member with old | new
    · exact previous.deferredRows _ old
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨marked, src, atSrc, atSrc, extra⟩
  · intro i
    by_cases equal : i = j.val
    · subst i
      rw [row_deferred (by simp), row_pending active]
    · simp [rowLocation, alloc.vec.Vec.set_val_eq, Ne.symm equal, equal]

theorem defer_extra_reads {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {original : List mach.MLoc} {dsts : Slice mach.MLoc} {n : Usize}
    (size : n.val = original.length) {current : Sources} (copy : current.val = original)
    {prefixOps ops : Ops} {done outDone : Flags} {remaining outRemaining : I32}
    {deferred : alloc.vec.Vec Usize}
    (before : EarlyState regs base m original dsts.val prefixOps ops done remaining n.val)
    (run : mach.parallel_move_into_loop2 n current done remaining 0#usize (alloc.vec.Vec.new _) =
      ok (outDone, outRemaining, deferred)) :
    MainRows regs original dsts.val original outDone.val deferred.val ∧
      RemainingOK outDone.val original.length outRemaining ∧
      BatchValues regs base original dsts.val m prefixOps ops
        (rowLocation dsts.val original outDone.val deferred.val) := by
  let Inv (d : Flags) (r : I32) (defer : alloc.vec.Vec Usize) :=
    MainRows regs original dsts.val original d.val defer.val ∧
    RemainingOK d.val original.length r ∧
    BatchValues regs base original dsts.val m prefixOps ops
      (rowLocation dsts.val original d.val defer.val)
  have initial : Inv done remaining (alloc.vec.Vec.new _) := by
    refine ⟨⟨rfl, before.size, fun _ _ found => .inl found, ?_, by simp [alloc.vec.Vec.new]⟩,
      before.countOK, before.values⟩
    intro j pending dst placed
    have inside := (List.getElem?_eq_some_iff.mp pending).choose
    exact before.ordinary j (by rw [size, ← before.size]; exact inside) pending dst placed
  unfold mach.parallel_move_into_loop2 at run
  refine loop_success _ (fun (d,r,_,defer) => Inv d r defer) (fun (d,r,defer) => Inv d r defer)
    ?_ ?_ _ _ initial run
  · rintro ⟨d,r,k,defer⟩ ⟨d',r',k',defer'⟩ ⟨rows, count, values⟩ step
    simp only [mach.parallel_move_into_loop2.body] at step
    split at step
    · rename_i inside
      obtain ⟨flag, readFlag, check⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨_, _, _⟩, tested, advance⟩ := (bind_eq_ok _ _ _).mp check
      obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective finish
      have active := vec_index_value readFlag
      cases flag with
      | true =>
        cases Result.ok_injective tested
        exact ⟨rows, count, values⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at tested
        obtain ⟨src, readSrc, afterRead⟩ := (bind_eq_ok _ _ _).mp tested
        obtain ⟨extra, said, result⟩ := (bind_eq_ok _ _ _).mp afterRead
        cases extra with
        | false =>
          cases Result.ok_injective result
          exact ⟨rows, count, values⟩
        | true =>
          obtain ⟨_, pushed, appended⟩ := (bind_eq_ok _ _ _).mp result
          obtain ⟨⟨old, write⟩, edited, counted⟩ := (bind_eq_ok _ _ _).mp appended
          obtain ⟨_, reduced, saved⟩ := (bind_eq_ok _ _ _).mp counted
          cases Result.ok_injective saved
          obtain ⟨flagRange, _, rfl⟩ := vidx_mut_ok _ _ old write edited
          have placed := vec_index_value readSrc
          rw [copy] at placed
          obtain ⟨newRows, equal⟩ := defer_one rows active flagRange placed ((is_extra said).mp rfl)
          have grew := push_ok _ _ _ pushed
          change MainRows regs original dsts.val original (d.set k true).val defer'.val ∧ _ ∧ _
          rw [grew]
          exact ⟨newRows, remaining_done (by scalar_tac) flagRange active count reduced,
            unchanged_values values (fun j _ => equal j)⟩
    · cases Result.ok_injective step
  · rintro ⟨d,r,k,defer⟩ ⟨d',r',defer'⟩ valid step
    simp only [mach.parallel_move_into_loop2.body] at step
    split at step
    · iterate 3
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · cases Result.ok_injective step
      exact valid


private theorem read_extra {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {srcs dsts current : List mach.MLoc} {initial ops out : Ops} {finished : List Bool}
    {deferred : List Usize} {j : Usize} {src dst : mach.MLoc}
    (layout : BatchLayout regs base srcs dsts)
    (assigned : ∀ (i : Nat), i < srcs.length → finished[i]? = some true)
    (extraRows : ∀ i ∈ (j :: deferred).map UScalar.val,
      ∃ source, srcs[i]? = some source ∧ current[i]? = some source ∧ IsExtra source)
    (atSrc : current[j.val]? = some src) (atDst : dsts[j.val]? = some dst)
    (run : mach.emit_move_into ops regs src dst = ok out)
    (before : BatchValues regs base srcs dsts m initial ops
      (rowLocation dsts current finished (j :: deferred))) :
    BatchValues regs base srcs dsts m initial out (rowLocation dsts current finished deferred) := by
  have destMember := List.mem_of_getElem? atDst
  obtain ⟨original, sourceBefore, sourceNow, extra⟩ := extraRows j.val (by simp)
  have same : original = src := Option.some.inj (sourceNow.symm.trans atSrc)
  subst original
  have ordinary := layout.extraDirection src (List.mem_of_getElem? sourceBefore) extra dst destMember
  have sourceMember := List.mem_of_getElem? sourceBefore
  apply copy_values layout before run (by simp [sourceMember]) (by simp [destMember])
  · cases dst <;> first | trivial | exact (ordinary trivial).elim
  · intro k original loc located selected
    by_cases later : k ∈ deferred.map UScalar.val
    · have deferredBefore : k ∈ (j :: deferred).map UScalar.val := by simp [later]
      obtain ⟨value, atValue, atCurrent, extraValue⟩ := extraRows k deferredBefore
      rw [row_deferred later, atCurrent] at selected
      have eq : value = loc := Option.some.inj selected
      subst loc
      refine .inr ⟨(row_deferred deferredBefore).trans atCurrent, by simp [List.mem_of_getElem? atValue],
        ?_, fun h => (ordinary h).elim⟩
      intro equal
      exact ordinary (equal ▸ extraValue)
    · have marked := assigned k (List.getElem?_eq_some_iff.mp located).choose
      rw [row_assigned marked later] at selected
      by_cases same : k = j.val
      · subst k
        exact .inl ⟨Option.some.inj (selected.symm.trans atDst), (row_deferred (by simp)).trans atSrc⟩
      · have notDeferred : k ∉ (j :: deferred).map UScalar.val := by simp [later, same]
        refine .inr ⟨(row_assigned marked notDeferred).trans selected,
          by simp [List.mem_of_getElem? selected], ?_, fun h => (ordinary h).elim⟩
        intro different
        exact same (distinct_at layout.distinct (different ▸ selected) atDst)

theorem finish_extra_reads {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {original : List mach.MLoc} {dsts : Slice mach.MLoc} {current : Sources}
    {finished : List Bool} {deferred : alloc.vec.Vec Usize} {initial ops out : Ops}
    (layout : BatchLayout regs base original dsts.val)
    (assigned : ∀ (i : Nat), i < original.length → finished[i]? = some true)
    (rows : MainRows regs original dsts.val current.val finished deferred.val)
    (before : BatchValues regs base original dsts.val m initial ops
      (rowLocation dsts.val current.val finished deferred.val))
    (run : mach.parallel_move_into_loop5 ops regs.sp regs.ctx regs.s0 regs.s1 dsts current deferred
      0#usize = ok out) :
    BatchValues regs base original dsts.val m initial out (fun j => dsts.val[j]?) := by
  let Inv (o : Ops) (k : Usize) :=
    BatchValues regs base original dsts.val m initial o
      (rowLocation dsts.val current.val finished (deferred.val.drop k.val))
  unfold mach.parallel_move_into_loop5 at run
  refine loop_success _ (fun (o,k) => Inv o k)
    (fun o => BatchValues regs base original dsts.val m initial o (fun j => dsts.val[j]?))
    ?_ ?_ _ _ (by simpa [Inv] using before) run
  · rintro ⟨o,k⟩ ⟨o',k'⟩ valid step
    change Inv o k at valid
    change Inv o' k'
    simp only [mach.parallel_move_into_loop5.body] at step
    split at step
    · obtain ⟨j, readIndex, afterIndex⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨src, readSrc, afterSrc⟩ := (bind_eq_ok _ _ _).mp afterIndex
      obtain ⟨dst, readDst, afterDst⟩ := (bind_eq_ok _ _ _).mp afterSrc
      obtain ⟨_, emitted, afterOp⟩ := (bind_eq_ok _ _ _).mp afterDst
      obtain ⟨_, advance, finish⟩ := (bind_eq_ok _ _ _).mp afterOp
      cases Result.ok_injective finish
      have stored := vec_index_value readIndex
      obtain ⟨inside, found⟩ := List.getElem?_eq_some_iff.mp stored
      have headAt : deferred.val.drop k.val = j :: deferred.val.drop k'.val := by
        rw [add1_ok _ _ advance, List.drop_eq_getElem_cons inside, found]
      unfold Inv at valid
      rw [headAt] at valid
      apply read_extra layout assigned _ (vec_index_value readSrc) (at_slice readDst) emitted valid
      intro i later
      rw [← headAt] at later
      obtain ⟨idx, found, equal⟩ := List.mem_map.mp later
      exact (rows.deferredRows i (List.mem_map.mpr ⟨idx, List.mem_of_mem_drop found, equal⟩)).2
    · cases Result.ok_injective step
  · rintro ⟨o,k⟩ out valid step
    simp only [mach.parallel_move_into_loop5.body] at step
    split at step
    · iterate 5
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i outside
      cases Result.ok_injective step
      have exhausted : deferred.val.length ≤ k.val := by
        simpa only [UScalar.lt_equiv, alloc.vec.Vec.len_val, Nat.not_lt] using outside
      change BatchValues regs base original dsts.val m initial o
        (rowLocation dsts.val current.val finished (deferred.val.drop k.val)) at valid
      rw [List.drop_of_length_le exhausted] at valid
      apply unchanged_values valid
      intro i someSrc
      have inside : i < original.length := by
        by_contra outside
        simp [List.getElem?_eq_none (by omega : original.length ≤ i)] at someSrc
      exact (row_assigned (assigned i inside) (by simp)).symm

end BeamcProofs.Sim.SsaToMach.MachLowerMoveOverflow
