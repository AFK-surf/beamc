import BeamcProofs.Opt.Extracted.SinkUses
/-
  Where a sweep moves an instruction.

  The production decision moves an instruction only to the one block that
  the use table records for its result, so every use of the result is in
  the destination. The moved instruction ends up in the destination's
  bucket of the sweep.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok sidx_ok vidx_ok add1_ok)
open BeamcProofs.Opt.FullPassSound (Compaction.compact Compaction.position)

private theorem accepted_tail {f : ssa.SsaFunction} {indeg site : Slice U32} {b target : Usize}
    {dst : ssa.ValId} (here : target ≠ core.num.Usize.MAX)
    (run : (do
      let i ← lift (UScalar.cast UScalarTy.Usize dst)
      let u ← site.index_usize i
      if (u != opt.sink.NO_BLOCK) = true then do
          let i1 ← opt.sink.MANY
          if (u != i1) = true then do
              let i2 ← lift (UScalar.cast UScalarTy.Usize u)
              let b2 ← opt.sink.only_pred_is f indeg b i2
              if b2 = true then ok (UScalar.cast UScalarTy.Usize u) else ok core.num.Usize.MAX
            else ok core.num.Usize.MAX
        else ok core.num.Usize.MAX) = ok target) :
    ∃ u, site.val[dst.val]? = some u ∧ u ≠ opt.sink.NO_BLOCK ∧ u.val ≠ manyBlocks ∧
      target = UScalar.cast .Usize u := by
  simp only [lift, bind_ok] at run
  obtain ⟨u, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, at_⟩ := sidx_ok _ _ _ read
  have recorded : site.val[dst.val]? = some u := by
    rw [at_, ← List.getElem?_eq_getElem inside]
    simp only [BeamcProofs.Ssa.cast_usize]
  split at run
  · rename_i notNone
    obtain ⟨many, manyRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have manyIs := many_value manyRun
    split at run
    · rename_i notMany
      obtain ⟨allowed, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · refine ⟨u, recorded, fun same => by simp [same] at notNone, fun same => ?_,
          (Result.ok_injective run).symm⟩
        apply (show ¬(u != many) = false from by simpa using notMany)
        have : u = many := UScalar.eq_of_val_eq (by rw [same, manyIs])
        simp [this]
      · exact (here (Result.ok_injective run).symm).elim
    · exact (here (Result.ok_injective run).symm).elim
  · exact (here (Result.ok_injective run).symm).elim

/-- A move decision reads a movable instruction whose result has one
recorded use block, and moves it there. -/
theorem chosen_use_block {f : ssa.SsaFunction} {indeg site : Slice U32} {b k target : Usize}
    {instrs : Slice ssa.SsaInstr} (here : target ≠ core.num.Usize.MAX)
    (run : opt.sink.sink_target f indeg site b instrs k = ok target) :
    ∃ (instr : ssa.SsaInstr) (dst : ssa.ValId) (u : U32), instrs.val[k.val]? = some instr ∧
      Movable instr dst ∧ site.val[dst.val]? = some u ∧ u ≠ opt.sink.NO_BLOCK ∧ u.val ≠ manyBlocks ∧
      target = UScalar.cast .Usize u := by
  unfold opt.sink.sink_target at run
  obtain ⟨instr, read, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dest, classified, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, at_⟩ := sidx_ok _ _ _ read
  have readAt : instrs.val[k.val]? = some instr := by rw [at_, ← List.getElem?_eq_getElem inside]
  cases dest with
  | none => exact (here (Result.ok_injective run).symm).elim
  | some dst =>
    have isMovable := movable classified
    obtain ⟨positions, _, run⟩ := (bind_eq_ok _ _ _).mp run
    split at run
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨kept, _, run⟩ := (bind_eq_ok _ _ _).mp run
      split at run
      · obtain ⟨u, recorded, notNone, notMany, same⟩ := accepted_tail here run
        exact ⟨instr, dst, u, readAt, isMovable, recorded, notNone, notMany, same⟩
      · exact (here (Result.ok_injective run).symm).elim
    · obtain ⟨u, recorded, notNone, notMany, same⟩ := accepted_tail here run
      exact ⟨instr, dst, u, readAt, isMovable, recorded, notNone, notMany, same⟩

/-- A bucket only grows in one partition step. -/
theorem Route.keeps {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {k : Usize} {before after : PartitionState}
    (action : Route f indeg site b old k before after) {t : Nat} {row : Instructions}
    {x : ssa.SsaInstr} (at_ : before.1.val[t]? = some row) (member : x ∈ row.val) :
    ∃ row', after.1.val[t]? = some row' ∧ x ∈ row'.val := by
  cases action with
  | kept => exact ⟨row, at_, member⟩
  | @queued _ _ _ _ _ target prefixRow resultRow _ _ _ oldRow contents _ =>
    simp only [alloc.vec.Vec.set_val_eq]
    by_cases same : target.val = t
    · subst same
      have inside := (List.getElem?_eq_some_iff.mp oldRow).1
      refine ⟨resultRow, List.getElem?_set_self inside, ?_⟩
      cases Option.some.inj (at_.symm.trans oldRow)
      rw [contents]
      exact List.mem_append_left _ member
    · exact ⟨row, by rw [List.getElem?_set_ne same]; exact at_, member⟩

/-- A bucket only grows during a partition. -/
theorem Routed.keeps {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {start finish : PartitionState} {cursor : Nat}
    (routed : Routed f indeg site b old start cursor finish) {t : Nat} {row : Instructions}
    {x : ssa.SsaInstr} (at_ : start.1.val[t]? = some row) (member : x ∈ row.val) :
    ∃ row', finish.1.val[t]? = some row' ∧ x ∈ row'.val := by
  induction routed with
  | initial => exact ⟨row, at_, member⟩
  | next prior action ih =>
    obtain ⟨row', at', member'⟩ := ih
    exact action.keeps at' member'

/-- A partition keeps a compaction of its instructions and puts each other
one in the bucket of the block recorded for its result. -/
theorem Routed.placed {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {start finish : PartitionState} {cursor : Nat}
    (routed : Routed f indeg site b old start cursor finish) (within : cursor ≤ old.val.length) :
    ∃ keep : Nat → Bool, finish.2.2.val = start.2.2.val ++ Compaction.compact keep (old.val.take cursor) ∧
      ∀ k (inside : k < cursor), keep k = false → ∃ (dst : ssa.ValId) (u : U32) (row : Instructions),
        Movable (old.val[k]'(by omega)) dst ∧ site.val[dst.val]? = some u ∧ u ≠ opt.sink.NO_BLOCK ∧
        u.val ≠ manyBlocks ∧ u.val ≠ b.val ∧ finish.1.val[u.val]? = some row ∧ old.val[k]'(by omega) ∈ row.val := by
  induction routed with
  | initial => exact ⟨fun _ => true, by simp [Compaction.compact], fun _ inside => by omega⟩
  | @next k previous after prior action ih =>
    obtain ⟨keep, retained, placedBefore⟩ := ih (by omega)
    have inside : k.val < old.val.length := by omega
    have taken : old.val.take (k.val + 1) = old.val.take k.val ++ [old.val[k.val]] :=
      List.take_succ_eq_append_getElem inside
    have takenLength : (old.val.take k.val).length = k.val := by simp; omega
    have prefixSame (bit : Bool) :
        Compaction.compact (fun i => if i = k.val then bit else keep i) (old.val.take k.val) =
          Compaction.compact keep (old.val.take k.val) := by
      apply compact_congr
      intro i below
      rw [takenLength] at below
      simp [Nat.ne_of_lt below]
    have extended (bit : Bool) :
        Compaction.compact (fun i => if i = k.val then bit else keep i) (old.val.take (k.val + 1)) =
          Compaction.compact keep (old.val.take k.val) ++ (if bit then [old.val[k.val]] else []) := by
      rw [taken, compact_snoc, prefixSame, takenLength]
      simp
    -- Earlier moves stay in their buckets.
    have persist (i : Nat) (below : i < k.val) (dropped : keep i = false) :
        ∃ (dst : ssa.ValId) (u : U32) (row : Instructions),
          Movable (old.val[i]'(by omega)) dst ∧ site.val[dst.val]? = some u ∧ u ≠ opt.sink.NO_BLOCK ∧
          u.val ≠ manyBlocks ∧ u.val ≠ b.val ∧ after.1.val[u.val]? = some row ∧ old.val[i]'(by omega) ∈ row.val := by
      obtain ⟨dst, u, row, isMovable, recorded, notNone, notMany, away, rowAt, member⟩ :=
        placedBefore i below dropped
      obtain ⟨row', rowAt', member'⟩ := action.keeps rowAt member
      exact ⟨dst, u, row', isMovable, recorded, notNone, notMany, away, rowAt', member'⟩
    cases action with
    | kept _ source contents =>
      refine ⟨fun i => if i = k.val then true else keep i, ?_, fun i below dropped => ?_⟩
      · have instr := (List.getElem?_eq_some_iff.mp source).2
        simp only at retained ⊢
        rw [contents, retained, extended true, instr]
        simp
      · by_cases same : i = k.val
        · simp [same] at dropped
        · simp only [same, ite_false] at dropped
          exact persist i (by omega) dropped
    | @queued _ _ _ _ instr target prefixRow resultRow placed decision source oldRow contents _ =>
      refine ⟨fun i => if i = k.val then false else keep i, ?_, fun i below dropped => ?_⟩
      · simp only at retained ⊢
        rw [retained, extended false]
        simp
      · by_cases same : i = k.val
        · subst same
          obtain ⟨instr', dst, u, read, isMovable, recorded, notNone, notMany, targetIs⟩ :=
            chosen_use_block placed decision
          rw [BeamcProofs.Ssa.deref_val] at read recorded
          have instrAt := (List.getElem?_eq_some_iff.mp source).2
          have sameInstr : instr' = old.val[k.val] := by
            rw [List.getElem?_eq_getElem inside] at read
            exact (Option.some.inj read).symm
          subst sameInstr
          have targetVal : target.val = u.val := by rw [targetIs, BeamcProofs.Ssa.cast_usize]
          obtain ⟨_, _, _, _, _, _, _, onlyPred⟩ := chosen placed decision
          have away : u.val ≠ b.val := by
            rw [← targetVal]
            exact fun same => (Sink.only_pred_is_true onlyPred).1 (UScalar.eq_of_val_eq same)
          refine ⟨dst, u, resultRow, isMovable, recorded, notNone, notMany, away, ?_, ?_⟩
          · simp only [alloc.vec.Vec.set_val_eq]
            rw [← targetVal]
            exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp oldRow).1
          · rw [contents, ← instrAt]
            simp
        · simp only [same, ite_false] at dropped
          exact persist i (by omega) dropped

/-- The moves of one scanned row: a compaction stays, and every other
instruction is in the bucket of the block recorded for its result. -/
def RowPlaced (site : alloc.vec.Vec U32) (j : Nat) (old : ssa.SsaBlock) (kept : ssa.SsaBlock) (buckets : Buckets) : Prop :=
  ∃ keep : Nat → Bool, kept = { old with instrs := kept.instrs } ∧
    kept.instrs.val = Compaction.compact keep old.instrs.val ∧
    ∀ k (inside : k < old.instrs.val.length), keep k = false → ∃ (dst : ssa.ValId) (u : U32) (row : Instructions),
      Movable (old.instrs.val[k]) dst ∧ site.val[dst.val]? = some u ∧ u ≠ opt.sink.NO_BLOCK ∧
      u.val ≠ manyBlocks ∧ u.val ≠ j ∧ buckets.val[u.val]? = some row ∧ old.instrs.val[k] ∈ row.val

theorem RowPlaced.grow {site : alloc.vec.Vec U32} {j : Nat} {old kept : ssa.SsaBlock} {buckets buckets' : Buckets}
    (placed : RowPlaced site j old kept buckets)
    (grows : ∀ (t : Nat) (row : Instructions) (x : ssa.SsaInstr), buckets.val[t]? = some row → x ∈ row.val →
      ∃ row', buckets'.val[t]? = some row' ∧ x ∈ row'.val) :
    RowPlaced site j old kept buckets' := by
  obtain ⟨keep, shape, contents, moved⟩ := placed
  refine ⟨keep, shape, contents, fun k inside dropped => ?_⟩
  obtain ⟨dst, u, row, isMovable, recorded, notNone, notMany, away, rowAt, member⟩ := moved k inside dropped
  obtain ⟨row', rowAt', member'⟩ := grows _ _ _ rowAt member
  exact ⟨dst, u, row', isMovable, recorded, notNone, notMany, away, rowAt', member'⟩

theorem SourceScan.placed_rows {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {cursor : Nat} (scanned : SourceScan f indeg site start cursor finish) :
    ∀ j < cursor, ∀ old, start.1.val[j]? = some old →
      ∃ kept, finish.1.val[j]? = some kept ∧ RowPlaced site j old kept finish.2.1 := by
  induction scanned with
  | initial => intro j below; omega
  | @next b previous after queued queuedAfter count countAfter prior edit ih =>
    intro j below old original
    rw [edit.updated, alloc.vec.Vec.set_val_eq]
    by_cases same : j = b.val
    · subst same
      have inside := (List.getElem?_eq_some_iff.mp edit.source).1
      have sameOld : edit.old = old :=
        Option.some.inj (edit.source.symm.trans ((prior.unvisited _ (Nat.le_refl _)).trans original))
      subst sameOld
      obtain ⟨keep, retained, moved⟩ := edit.partitioned.placed (Nat.le_refl _)
      refine ⟨_, List.getElem?_set_self inside, keep, rfl, ?_, fun k kInside dropped => ?_⟩
      · simpa [alloc.vec.Vec.with_capacity] using retained
      · simpa using moved k kInside dropped
    · rw [List.getElem?_set_ne (Ne.symm same)]
      obtain ⟨kept, keptAt, placed⟩ := ih j (by omega) old original
      exact ⟨kept, keptAt, placed.grow fun t row x at_ member => edit.partitioned.keeps at_ member⟩

/-- **The moves of a sweep.** Each output row is its input row with the
moved-in instructions in front of a compaction of its own, and each
instruction that leaves a row is a box placed in the bucket of the one block
that uses its result. -/
theorem Sweep.placed_rows {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
    {j : Nat} {old : ssa.SsaBlock} (original : before.blocks.val[j]? = some old) :
    ∃ (keep : Nat → Bool) (prefixRow : Instructions) (installed : ssa.SsaBlock),
      sweep.queued.val[j]? = some prefixRow ∧ after.blocks.val[j]? = some installed ∧
      installed = { old with instrs := installed.instrs } ∧
      installed.instrs.val = prefixRow.val ++ Compaction.compact keep old.instrs.val ∧
      ∀ k (inside : k < old.instrs.val.length), keep k = false → ∃ (dst : ssa.ValId) (u : U32) (row : Instructions),
        Movable (old.instrs.val[k]) dst ∧ sweep.site.val[dst.val]? = some u ∧ u ≠ opt.sink.NO_BLOCK ∧
        u.val ≠ manyBlocks ∧ u.val ≠ j ∧ sweep.queued.val[u.val]? = some row ∧ old.instrs.val[k] ∈ row.val := by
  have inside := (List.getElem?_eq_some_iff.mp original).1
  obtain ⟨kept, prefixRow, installed, keptAt, queuedAt, installedAt, shape, contents⟩ :=
    sweep.destination j inside
  obtain ⟨kept', keptAt', keep, keptShape, keptContents, moved⟩ :=
    sweep.scanned.placed_rows j inside old original
  cases Option.some.inj (keptAt.symm.trans keptAt')
  refine ⟨keep, prefixRow, installed, queuedAt, installedAt, ?_, by rw [contents, keptContents], moved⟩
  rw [shape, keptShape]

end BeamcProofs.Opt.Extracted.SinkLayout
