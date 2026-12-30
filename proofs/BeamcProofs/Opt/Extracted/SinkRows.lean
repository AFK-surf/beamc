import BeamcProofs.Opt.Extracted.SinkLayout
import BeamcProofs.Opt.FullPassSound.Layout
/-
  The rows of one sink sweep.

  A sweep keeps, in each block, the instructions that the production scan
  does not move, in their order, and puts the instructions moved into the
  block in front of them. Parameters, ids and terminators do not change.
-/

namespace BeamcProofs.Opt.Extracted.SinkLayout

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (Compaction.compact Compaction.position)

theorem compact_snoc {α : Type} (keep : Nat → Bool) (xs : List α) (x : α) :
    Compaction.compact keep (xs ++ [x]) =
      Compaction.compact keep xs ++ (if keep xs.length then [x] else []) := by
  induction xs generalizing keep with
  | nil => simp [Compaction.compact]
  | cons head tail ih =>
    simp only [List.cons_append, Compaction.compact, ih, List.length_cons]
    split <;> simp

theorem compact_congr {α : Type} {keep keep' : Nat → Bool} (xs : List α)
    (same : ∀ i < xs.length, keep i = keep' i) : Compaction.compact keep xs = Compaction.compact keep' xs := by
  induction xs generalizing keep keep' with
  | nil => rfl
  | cons head tail ih =>
    simp only [Compaction.compact]
    rw [ih (fun i inside => same (i + 1) (by simp; omega)), same 0 (by simp)]

/-- A partition keeps a compaction of the instructions it has scanned. -/
theorem Routed.compacted {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {start finish : PartitionState} {cursor : Nat}
    (routed : Routed f indeg site b old start cursor finish) (within : cursor ≤ old.val.length) :
    ∃ keep : Nat → Bool, finish.2.2.val = start.2.2.val ++ Compaction.compact keep (old.val.take cursor) ∧
      ∀ k (inside : k < cursor), keep k = false → ∃ dst, Movable (old.val[k]'(by omega)) dst := by
  induction routed with
  | initial => exact ⟨fun _ => true, by simp [Compaction.compact], fun _ inside => by omega⟩
  | @next k previous after prior action ih =>
    obtain ⟨keep, retained, movable⟩ := ih (by omega)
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
    cases action with
    | kept _ source contents =>
      refine ⟨fun i => if i = k.val then true else keep i, ?_, fun i inside dropped => ?_⟩
      · have instr := (List.getElem?_eq_some_iff.mp source).2
        simp only at retained ⊢
        rw [contents, retained, extended true, instr]
        simp
      · by_cases same : i = k.val
        · simp [same] at dropped
        · simp only [same, ite_false] at dropped
          exact movable i (by omega) dropped
    | queued placed decision source _ _ _ =>
      refine ⟨fun i => if i = k.val then false else keep i, ?_, fun i inside dropped => ?_⟩
      · simp only at retained ⊢
        rw [retained, extended false]
        simp
      · by_cases same : i = k.val
        · subst same
          obtain ⟨instr, dst, _, read, isMovable, _⟩ := chosen placed decision
          have instrAt := (List.getElem?_eq_some_iff.mp source).2
          have same : instr = old.val[k.val] := by
            have : (alloc.vec.Vec.deref old).val[k.val]? = some instr := read
            rw [BeamcProofs.Ssa.deref_val, List.getElem?_eq_getElem (by omega)] at this
            exact (Option.some.inj this).symm
          exact ⟨dst, same ▸ isMovable⟩
        · simp only [same, ite_false] at dropped
          exact movable i (by omega) dropped

/-- Each scanned row keeps a compaction of its original instructions and
the rest of the original row. -/
theorem SourceScan.kept_rows {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {cursor : Nat} (scanned : SourceScan f indeg site start cursor finish)
    {j : Nat} (visited : j < cursor) {old : ssa.SsaBlock} (original : start.1.val[j]? = some old) :
    ∃ (keep : Nat → Bool) (kept : ssa.SsaBlock), finish.1.val[j]? = some kept ∧
      kept = { old with instrs := kept.instrs } ∧ kept.instrs.val = Compaction.compact keep old.instrs.val ∧
      ∀ k (inside : k < old.instrs.val.length), keep k = false → ∃ dst, Movable (old.instrs.val[k]) dst := by
  induction scanned with
  | initial => omega
  | @next b previous after queued queuedAfter count countAfter prior edit ih =>
    rw [edit.updated, alloc.vec.Vec.set_val_eq]
    by_cases same : j = b.val
    · subst same
      have inside := (List.getElem?_eq_some_iff.mp edit.source).1
      have sameOld : edit.old = old :=
        Option.some.inj (edit.source.symm.trans ((prior.unvisited _ (Nat.le_refl _)).trans original))
      subst sameOld
      obtain ⟨keep, retained, movable⟩ := edit.partitioned.compacted (Nat.le_refl _)
      refine ⟨keep, _, List.getElem?_set_self inside, rfl, ?_, movable⟩
      simpa [alloc.vec.Vec.with_capacity] using retained
    · rw [List.getElem?_set_ne (Ne.symm same)]
      exact ih (by omega)

/-- **The rows of a sweep.** Each output row is the input row with the
instructions moved into it in front of a compaction of its own. -/
theorem Sweep.rows {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves)
    {j : Nat} {old : ssa.SsaBlock} (original : before.blocks.val[j]? = some old) :
    ∃ (keep : Nat → Bool) (prefixRow : Instructions) (installed : ssa.SsaBlock),
      sweep.queued.val[j]? = some prefixRow ∧ after.blocks.val[j]? = some installed ∧
      installed = { old with instrs := installed.instrs } ∧
      installed.instrs.val = prefixRow.val ++ Compaction.compact keep old.instrs.val ∧
      ∀ k (inside : k < old.instrs.val.length), keep k = false → ∃ dst, Movable (old.instrs.val[k]) dst := by
  have inside := (List.getElem?_eq_some_iff.mp original).1
  obtain ⟨kept, prefixRow, installed, keptAt, queuedAt, installedAt, shape, contents⟩ :=
    sweep.destination j inside
  obtain ⟨keep, kept', keptAt', keptShape, keptContents, movable⟩ := sweep.scanned.kept_rows inside original
  cases Option.some.inj (keptAt.symm.trans keptAt')
  refine ⟨keep, prefixRow, installed, queuedAt, installedAt, ?_, by rw [contents, keptContents], movable⟩
  rw [shape, keptShape]

/-- The number of instructions in a list of buckets. -/
def bucketTotal (buckets : Buckets) : Nat := (buckets.val.map (·.val.length)).sum

/-- The number of instructions in a list of rows. -/
def rowTotal (rows : List ssa.SsaBlock) : Nat := (rows.map (·.instrs.val.length)).sum

theorem sum_map_set {α : Type} (g : α → Nat) (xs : List α) {i : Nat} {x y : α} (at_ : xs[i]? = some y) :
    ((xs.set i x).map g).sum + g y = (xs.map g).sum + g x := by
  induction xs generalizing i with
  | nil => simp at at_
  | cons head tail ih =>
    cases i with
    | zero =>
      simp at at_
      subst at_
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at at_
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      have := ih at_
      omega

theorem Routed.total {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {b : Usize} {old : Instructions} {start finish : PartitionState} {cursor : Nat}
    (routed : Routed f indeg site b old start cursor finish) :
    bucketTotal finish.1 + finish.2.2.val.length = bucketTotal start.1 + start.2.2.val.length + cursor := by
  induction routed with
  | initial => rfl
  | next prior action ih =>
    cases action with
    | kept _ _ contents =>
      simp only at ih ⊢
      rw [contents, List.length_append]
      simp only [List.length_singleton]
      omega
    | @queued _ _ _ _ _ _ _ resultRow _ _ _ oldRow contents _ =>
      simp only at ih ⊢
      unfold bucketTotal at ih ⊢
      have moved := sum_map_set (fun row : Instructions => row.val.length) _ (x := resultRow) oldRow
      rw [alloc.vec.Vec.set_val_eq]
      rw [contents] at moved
      simp only [List.length_append, List.length_singleton] at moved
      omega

theorem SourceScan.total {f : ssa.SsaFunction} {indeg site : alloc.vec.Vec U32}
    {start finish : SourceState} {cursor : Nat} (scanned : SourceScan f indeg site start cursor finish) :
    bucketTotal finish.2.1 + rowTotal finish.1.val = bucketTotal start.2.1 + rowTotal start.1.val := by
  induction scanned with
  | initial => rfl
  | @next b previous after queued queuedAfter count countAfter prior edit ih =>
    have routed := edit.partitioned.total
    simp only at routed
    have empty : (alloc.vec.Vec.with_capacity ssa.SsaInstr edit.old.instrs.len).val.length = 0 := rfl
    simp only at ih ⊢
    rw [edit.updated]
    unfold rowTotal at ih ⊢
    have replaced := sum_map_set (fun row : ssa.SsaBlock => row.instrs.val.length)
      previous.val (x := { edit.old with instrs := edit.retained }) edit.source
    rw [alloc.vec.Vec.set_val_eq]
    simp only at replaced
    omega

theorem sum_add_pointwise {α β γ : Type} (fa : α → Nat) (fb : β → Nat) (fc : γ → Nat)
    (xs : List α) (ys : List β) (zs : List γ) (lengthB : ys.length = xs.length) (lengthC : zs.length = xs.length)
    (point : ∀ (j : Nat) a b c, xs[j]? = some a → ys[j]? = some b → zs[j]? = some c → fa a = fb b + fc c) :
    (xs.map fa).sum = (ys.map fb).sum + (zs.map fc).sum := by
  induction xs generalizing ys zs with
  | nil =>
    rw [List.length_eq_zero_iff.mp lengthB, List.length_eq_zero_iff.mp lengthC]
    rfl
  | cons a rest ih =>
    cases ys with
    | nil => simp at lengthB
    | cons b ys =>
      cases zs with
      | nil => simp at lengthC
      | cons c zs =>
        simp only [List.map_cons, List.sum_cons]
        have head := point 0 a b c rfl rfl rfl
        have tail := ih ys zs (by simpa using lengthB) (by simpa using lengthC)
          (fun j a b c atA atB atC => point (j + 1) a b c atA atB atC)
        omega

/-- A sweep keeps the number of instructions of the function. -/
theorem Sweep.total {before after : ssa.SsaFunction} {moves : U32} (sweep : Sweep before after moves) :
    rowTotal after.blocks.val = rowTotal before.blocks.val := by
  have scanned := sweep.scanned.total
  simp only at scanned
  have empty : bucketTotal sweep.initial = 0 := by
    unfold bucketTotal
    rw [sweep.empty]
    simp [alloc.vec.Vec.new]
  have keptLength : sweep.keep.val.length = before.blocks.val.length := sweep.scanned.row_count
  have queuedLength : sweep.queued.val.length = before.blocks.val.length := by
    rw [sweep.scanned.bucket_count, sweep.empty, List.length_replicate]
  have afterLength : after.blocks.val.length = before.blocks.val.length :=
    (destination_scan sweep.inserted).1.trans keptLength
  have split : rowTotal after.blocks.val = rowTotal sweep.keep.val + bucketTotal sweep.queued := by
    unfold rowTotal bucketTotal
    apply sum_add_pointwise _ _ _ _ _ _ (keptLength.trans afterLength.symm) (queuedLength.trans afterLength.symm)
    intro j installed kept prefixRow installedAt keptAt queuedAt
    have inside : j < before.blocks.val.length := by
      rw [← afterLength]; exact (List.getElem?_eq_some_iff.mp installedAt).1
    obtain ⟨kept', prefixRow', installed', keptAt', queuedAt', installedAt', _, contents⟩ :=
      sweep.destination j inside
    cases Option.some.inj (keptAt.symm.trans keptAt')
    cases Option.some.inj (queuedAt.symm.trans queuedAt')
    cases Option.some.inj (installedAt.symm.trans installedAt')
    simp only [contents, List.length_append]
    omega
  omega

end BeamcProofs.Opt.Extracted.SinkLayout
