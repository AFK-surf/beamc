import BeamcProofs.Sim.SsaToMach.MachLowerMoveCounts
import BeamcProofs.Sim.SsaToMach.MachLowerMoveValues

namespace BeamcProofs.Sim.SsaToMach.MachLowerMoveSchedule

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach
open BeamcProofs.Ssa (bind_eq_ok sidx_ok add1_ok)
open BeamcProofs.Opt.Escape (loop_success vidx_mut_ok)
open MachLowerMoveReaders MachLowerMoveCounts MachLowerMoveInit MachLowerMoveValues
open MachLowerMoveEffects

abbrev Flags := alloc.vec.Vec Bool
abbrev Counters := alloc.vec.Vec U32
abbrev Sources := alloc.vec.Vec mach.MLoc

theorem at_slice {α : Type} {slice : Slice α} {j : Usize} {value : α}
    (read : Slice.index_usize slice j = ok value) : slice.val[j.val]? = some value := by
  obtain ⟨range, indexed⟩ := sidx_ok _ _ _ read
  rw [List.getElem?_eq_getElem range, ← indexed]

theorem bool_at {flags : List Bool} {j n : Nat} (length : flags.length = n) (range : j < n) :
    flags[j]? = some true ∨ flags[j]? = some false := by
  have inFlags : j < flags.length := by omega
  rw [List.getElem?_eq_getElem inFlags]
  cases flags[j] <;> simp

theorem source_at {sources : List mach.MLoc} {j n : Nat}
    (length : sources.length = n) (range : j < n) :
    ∃ src, sources[j]? = some src := by
  have inSources : j < sources.length := by omega
  exact ⟨sources[j], List.getElem?_eq_getElem inSources⟩

theorem distinct_at {dsts : List mach.MLoc} (unique : dsts.Nodup)
    {j k : Nat} {dest : mach.MLoc} (atJ : dsts[j]? = some dest) (atK : dsts[k]? = some dest) :
    j = k := by
  obtain ⟨inJ, wordJ⟩ := List.getElem?_eq_some_iff.mp atJ
  obtain ⟨inK, wordK⟩ := List.getElem?_eq_some_iff.mp atK
  exact unique.getElem_inj_iff.mp (wordJ.trans wordK.symm)

structure MainRows (regs : mach.MoveRegs) (srcs dsts current : List mach.MLoc)
    (finished : List Bool) (deferred : List Usize) : Prop where
  srcLength : current.length = srcs.length
  doneLength : finished.length = srcs.length
  sources : ∀ (j : Nat) (loc : mach.MLoc), current[j]? = some loc →
    srcs[j]? = some loc ∨ loc = mach.MLoc.Reg regs.s1
  ordinaryDst : ∀ (j : Nat), finished[j]? = some false → ∀ dst, dsts[j]? = some dst → ¬ IsExtra dst
  deferredRows : ∀ (j : Nat), j ∈ deferred.map UScalar.val →
    finished[j]? = some true ∧ ∃ src, srcs[j]? = some src ∧ current[j]? = some src ∧ IsExtra src

private theorem source_member {regs : mach.MoveRegs} {srcs dsts current : List mach.MLoc}
    {finished : List Bool} {deferred : List Usize}
    (rows : MainRows regs srcs dsts current finished deferred)
    {j : Nat} {loc : mach.MLoc} (selected : current[j]? = some loc) :
    loc ∈ srcs ++ dsts ++ [.Reg regs.s1] := by
  rcases rows.sources j loc selected with inSrc | rfl
  · simp [List.mem_of_getElem? inSrc]
  · simp

theorem row_after_mark {current dsts : List mach.MLoc} {flags : Flags} {j : Usize}
    {deferred : List Usize} {k : Nat} (neq : k ≠ j.val) :
    rowLocation dsts current (flags.set j true).val deferred k =
      rowLocation dsts current flags.val deferred k := by
  simp [rowLocation, alloc.vec.Vec.set_val_eq, Ne.symm neq]

theorem row_pending {current dsts : List mach.MLoc} {flags : List Bool} {j : Nat}
    {deferred : List Usize} (pending : flags[j]? = some false) :
    rowLocation dsts current flags deferred j = current[j]? := by
  simp [rowLocation, pending]

theorem row_assigned {current dsts : List mach.MLoc} {flags : List Bool} {j : Nat}
    {deferred : List Usize} (assigned : flags[j]? = some true) (now : j ∉ deferred.map UScalar.val) :
    rowLocation dsts current flags deferred j = dsts[j]? := by
  simp [rowLocation, assigned, now]


theorem row_deferred {current dsts : List mach.MLoc} {flags : List Bool} {j : Nat}
    {deferred : List Usize} (later : j ∈ deferred.map UScalar.val) :
    rowLocation dsts current flags deferred j = current[j]? := by
  simp [rowLocation, later]

theorem rows_mark_done {regs : mach.MoveRegs} {srcs dsts current : List mach.MLoc}
    {flags : Flags} {deferred : List Usize} {j : Usize} (inFlags : j.val < flags.val.length)
    (active : flags.val[j.val]? = some false)
    (rows : MainRows regs srcs dsts current flags.val deferred) :
    MainRows regs srcs dsts current (flags.set j true).val deferred := by
  refine ⟨rows.srcLength, ?_, rows.sources, ?_, ?_⟩
  · simpa [alloc.vec.Vec.set_val_eq] using rows.doneLength
  · intro k pending
    by_cases same : k = j.val
    · subst k
      simp [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inFlags] at pending
    · exact rows.ordinaryDst k (by simpa [alloc.vec.Vec.set_val_eq, same, Ne.symm same] using pending)
  · intro k later
    obtain ⟨already, witnesses⟩ := rows.deferredRows k later
    have diff : k ≠ j.val := by
      intro same
      simp [same, active] at already
    exact ⟨by simpa [alloc.vec.Vec.set_val_eq, diff, Ne.symm diff] using already, witnesses⟩

structure SweepState (regs : mach.MoveRegs) (base : MoveBases) (initial : MState)
    (original dsts : List mach.MLoc) (deferred : List Usize) (prefixOps : Ops)
    (ops : Ops) (current : Sources) (flags : Flags) (remaining : I32)
    (counts : Counters) : Prop where
  rows : MainRows regs original dsts current.val flags.val deferred
  values : BatchValues regs base original dsts initial prefixOps ops
    (rowLocation dsts current.val flags.val deferred)
  remainingOK : RemainingOK flags.val original.length remaining
  countsOK : CountsOK current.val dsts flags.val original.length counts.val

private theorem one_ready {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {original : List mach.MLoc} {dsts : Slice mach.MLoc} {n j : Usize}
    (aligned : n.val = original.length) (range : j.val < n.val)
    {deferred : List Usize} {prefixOps ops nextOps : Ops} {current : Sources}
    {flags : Flags} {remaining nextRemaining : I32} {counts nextCounts : Counters}
    (layout : BatchLayout regs base original dsts.val)
    (state : SweepState regs base m original dsts.val deferred prefixOps ops current flags remaining counts)
    (flagBound : j.val < flags.val.length) (active : flags.val[j.val]? = some false)
    (ready : counts.val[j.val]? = some 0#u32)
    {src dst : mach.MLoc}
    (readSrc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) current j = ok src)
    (readDst : dsts.val[j.val]? = some dst)
    (run : mach.emit_move_into ops regs src dst = ok nextOps)
    (subtract : remaining - 1#i32 = ok nextRemaining)
    (update : mach.parallel_move_into_loop4_loop0_loop0_loop0 dsts n current (flags.set j true)
      counts j 0#usize = ok nextCounts) :
    SweepState regs base m original dsts.val deferred prefixOps nextOps current (flags.set j true)
      nextRemaining nextCounts := by
  have noExtra := state.rows.ordinaryDst j.val active dst readDst
  have atSource := vec_index_value readSrc
  have memberDst : dst ∈ dsts.val := List.mem_of_getElem? readDst
  have future := rows_mark_done flagBound active state.rows
  have noReaders : (readers current.val flags.val dst j.val n.val).card = 0 := by
    obtain ⟨c, selected, count⟩ := state.countsOK j.val (by omega) active dst readDst
    have eq : c = 0#u32 := Option.some.inj (selected.symm.trans ready)
    rw [eq, ← aligned] at count
    simpa using count.symm
  have notDeferred : j.val ∉ deferred.map UScalar.val := by
    intro happens
    have already := (state.rows.deferredRows _ happens).1
    simp [active] at already
  refine ⟨future, ?_, ?_, ?_⟩
  · apply copy_values layout state.values run (source_member state.rows atSource) (by simp [memberDst])
    · cases dst <;> first | trivial | exact (noExtra trivial).elim
    · intro k srcOriginal loc atOriginal selected
      by_cases same : k = j.val
      · subst k
        have marked : (flags.set j true).val[j.val]? = some true := by
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self flagBound]
        rw [row_assigned marked notDeferred, readDst] at selected
        exact .inl ⟨Option.some.inj selected.symm, (row_pending active).trans atSource⟩
      · have old := (row_after_mark (current := current.val) (dsts := dsts.val)
          (flags := flags) (deferred := deferred) same).symm.trans selected
        have inRange := (List.getElem?_eq_some_iff.mp atOriginal).choose
        refine .inr ⟨old, ?_, ?_, fun extra => (noExtra extra).elim⟩
        · by_cases later : k ∈ deferred.map UScalar.val
          · rw [row_deferred later] at old
            exact source_member state.rows old
          · rcases bool_at state.rows.doneLength inRange with assigned | pending
            · rw [row_assigned assigned later] at old
              simp [List.mem_of_getElem? old]
            · rw [row_pending pending] at old
              exact source_member state.rows old
        · intro sameLoc
          subst loc
          by_cases later : k ∈ deferred.map UScalar.val
          · obtain ⟨_, source, _, located, extra⟩ := state.rows.deferredRows k later
            rw [row_deferred later, located] at old
            have equal : source = dst := Option.some.inj old
            exact noExtra (equal ▸ extra)
          · rcases bool_at state.rows.doneLength inRange with assigned | pending
            · rw [row_assigned assigned later] at old
              exact same (distinct_at layout.distinct old readDst)
            · rw [row_pending pending] at old
              have found : k ∈ readers current.val flags.val dst j.val n.val :=
                mem_readers.mpr ⟨by omega, same, pending, old⟩
              have positive : 0 < (readers current.val flags.val dst j.val n.val).card :=
                Finset.card_pos.mpr ⟨k, found⟩
              omega
  · exact remaining_done (by omega) flagBound active state.remainingOK subtract
  · simpa only [aligned] using ready_counts range flagBound active readSrc
      (by simpa only [aligned] using state.countsOK) update


def BlockedThrough (flags : Flags) (counts : Counters) (upper : Nat) : Prop :=
  ∀ j < upper, flags.val[j]? = some false → ∃ c, counts.val[j]? = some c ∧ c ≠ 0#u32

private theorem sweep {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {original : List mach.MLoc} {dsts : Slice mach.MLoc} {n : Usize}
    (aligned : n.val = original.length) {deferred : List Usize} {prefixOps ops out : Ops}
    {current : Sources} {flags outFlags : Flags} {remaining outRemaining : I32}
    {counts outCounts : Counters} {progress : Bool}
    (layout : BatchLayout regs base original dsts.val)
    (state : SweepState regs base m original dsts.val deferred prefixOps ops current flags remaining counts)
    (run : mach.parallel_move_into_loop4_loop0_loop0 ops regs.sp regs.ctx regs.s0 regs.s1 dsts n
      current flags remaining counts false 0#usize = ok (out, outFlags, outRemaining, outCounts, progress)) :
    SweepState regs base m original dsts.val deferred prefixOps out current outFlags outRemaining outCounts ∧
      (progress = false → BlockedThrough outFlags outCounts n.val) := by
  let Inv (o : Ops) (d : Flags) (r : I32) (c : Counters) (p : Bool) (k : Usize) :=
    SweepState regs base m original dsts.val deferred prefixOps o current d r c ∧
      (p = false → BlockedThrough d c k.val)
  unfold mach.parallel_move_into_loop4_loop0_loop0 at run
  refine loop_success _ (fun (o,d,r,c,p,k) => Inv o d r c p k)
    (fun (o,d,r,c,p) => Inv o d r c p n) ?_ ?_ _ _ ⟨state, by simp [BlockedThrough]⟩ run
  · rintro ⟨o,d,r,c,p,k⟩ ⟨o',d',r',c',p',k'⟩ ⟨valid, read⟩ step
    simp only [mach.parallel_move_into_loop4_loop0_loop0.body] at step
    split at step
    · rename_i range
      obtain ⟨b, atB, inspected⟩ := (bind_eq_ok _ _ _).mp step
      have flag := vec_index_value atB
      have skip (advance : k + 1#usize = ok k')
          (atK : d.val[k.val]? = some false → ∃ x, c.val[k.val]? = some x ∧ x ≠ 0#u32) :
          Inv o d r c p k' := by
        refine ⟨valid, ?_⟩
        intro stalled j before pending
        by_cases same : j = k.val
        · subst j
          exact atK pending
        · have inc := add1_ok _ _ advance
          exact read stalled j (by omega) pending
      cases b with
      | true =>
        obtain ⟨_, inc, finish⟩ := (bind_eq_ok _ _ _).mp inspected
        cases Result.ok_injective finish
        exact skip inc (by simp [flag])
      | false =>
        simp only [Bool.false_eq_true, ite_false] at inspected
        obtain ⟨blocker, getBlocker, branch⟩ := (bind_eq_ok _ _ _).mp inspected
        have blockerAt := vec_index_value getBlocker
        split at branch
        · rename_i ready
          obtain ⟨src, getSrc, readDest⟩ := (bind_eq_ok _ _ _).mp branch
          obtain ⟨dst, getDst, emit⟩ := (bind_eq_ok _ _ _).mp readDest
          obtain ⟨_, emitted, mark⟩ := (bind_eq_ok _ _ _).mp emit
          obtain ⟨⟨old, write⟩, edit, sub⟩ := (bind_eq_ok _ _ _).mp mark
          obtain ⟨_, subtract, count⟩ := (bind_eq_ok _ _ _).mp sub
          obtain ⟨_, updated, inc⟩ := (bind_eq_ok _ _ _).mp count
          obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp inc
          cases Result.ok_injective finish
          obtain ⟨within, _, rfl⟩ := vidx_mut_ok _ _ old write edit
          exact ⟨one_ready aligned (by scalar_tac) layout valid within flag
            (ready ▸ blockerAt) getSrc (at_slice getDst) emitted subtract updated,
            fun impossible => by contradiction⟩
        · rename_i positive
          obtain ⟨_, inc, finish⟩ := (bind_eq_ok _ _ _).mp branch
          cases Result.ok_injective finish
          exact skip inc (fun _ => ⟨blocker, blockerAt, positive⟩)
    · cases Result.ok_injective step
  · rintro ⟨o,d,r,c,p,k⟩ ⟨o',d',r',c',p'⟩ ⟨valid, read⟩ step
    simp only [mach.parallel_move_into_loop4_loop0_loop0.body] at step
    split at step
    · obtain ⟨b, _, result⟩ := (bind_eq_ok _ _ _).mp step
      cases b
      · simp only [Bool.false_eq_true, ite_false] at result
        obtain ⟨_, _, branch⟩ := (bind_eq_ok _ _ _).mp result
        split at branch
        · iterate 7
            obtain ⟨_, _, branch⟩ := (bind_eq_ok _ _ _).mp branch
          cases Result.ok_injective branch
        · obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp branch
          cases Result.ok_injective finish
      · obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp result
        cases Result.ok_injective finish
    · rename_i outside
      cases Result.ok_injective step
      exact ⟨valid, fun stalled i bound => read stalled i (by scalar_tac)⟩

theorem sweep_to_blocked {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    {original : List mach.MLoc} {dsts : Slice mach.MLoc} {n : Usize}
    (aligned : n.val = original.length) {deferred : List Usize} {prefixOps ops out : Ops}
    {current : Sources} {flags outFlags : Flags} {remaining outRemaining : I32}
    {counts outCounts : Counters}
    (layout : BatchLayout regs base original dsts.val)
    (state : SweepState regs base m original dsts.val deferred prefixOps ops current flags remaining counts)
    (run : mach.parallel_move_into_loop4_loop0 ops regs.sp regs.ctx regs.s0 regs.s1 dsts n
      current flags remaining counts true = ok (out, outFlags, outRemaining, outCounts)) :
    SweepState regs base m original dsts.val deferred prefixOps out current outFlags outRemaining outCounts ∧
      BlockedThrough outFlags outCounts n.val := by
  unfold mach.parallel_move_into_loop4_loop0 at run
  refine loop_success _
    (fun (o,d,r,c,p) =>
      SweepState regs base m original dsts.val deferred prefixOps o current d r c ∧
      (p = false → BlockedThrough d c n.val))
    (fun (o,d,r,c) =>
      SweepState regs base m original dsts.val deferred prefixOps o current d r c ∧
      BlockedThrough d c n.val)
    ?_ ?_ _ _ ⟨state, fun impossible => by contradiction⟩ run
  · rintro ⟨o,d,r,c,p⟩ ⟨o',d',r',c',p'⟩ ⟨valid, _⟩ step
    simp only [mach.parallel_move_into_loop4_loop0.body] at step
    split at step
    · obtain ⟨⟨_, _, _, _, _⟩, swept, finish⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective finish
      exact sweep aligned layout valid swept
    · cases Result.ok_injective step
  · rintro ⟨o,d,r,c,p⟩ ⟨o',d',r',c'⟩ ⟨valid, blocked⟩ step
    simp only [mach.parallel_move_into_loop4_loop0.body] at step
    split at step
    · obtain ⟨⟨_, _, _, _, _⟩, _, finish⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective finish
    · rename_i stalled
      cases Result.ok_injective step
      have notChanged : p = false := by cases p <;> simp_all
      exact ⟨valid, blocked notChanged⟩

end BeamcProofs.Sim.SsaToMach.MachLowerMoveSchedule
