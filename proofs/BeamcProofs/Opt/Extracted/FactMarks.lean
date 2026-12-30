import BeamcProofs.Opt.Extracted.FactWorklist

namespace BeamcProofs.Opt.Extracted.FactMarks

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open FactWorklist (QueueValid advance_pending new_valid push_pending)

private def markQueue (m : opt.facts.Marks) (cursor : Usize) : opt.facts.Worklist :=
  { queue := m.list, head := cursor, in_queue := m.set }

/-- Marks used by the production driver have one bit per recorded entry. -/
def Valid (m : opt.facts.Marks) : Prop :=
  m.dense = true ∧ QueueValid (markQueue m 0#usize)

theorem new_valid_marks {nf : Usize} {m : opt.facts.Marks}
    (ran : opt.facts.Marks.new nf = ok m) : Valid m := by
  unfold opt.facts.Marks.new at ran
  obtain ⟨bits, made, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  refine ⟨rfl, new_valid (size := nf) ?_⟩
  simp [markQueue, opt.facts.Worklist.new, made, bind_ok]

theorem mark_records {m next : opt.facts.Marks} {target : Usize}
    (valid : Valid m) (fits : (UScalar.cast .U32 target).val = target.val)
    (ran : opt.facts.Marks.mark m target = ok next) :
    Valid next ∧ UScalar.cast .U32 target ∈ next.list.val ∧
      ∀ id, id ∈ m.list.val → id ∈ next.list.val := by
  have ⟨nextDense, queueRun⟩ : next.dense = true ∧
      opt.facts.Worklist.push (markQueue m 0#usize) target = ok (markQueue next 0#usize) := by
    simp only [opt.facts.Marks.mark, valid.1, ite_true] at ran
    obtain ⟨⟨fresh, bits⟩, put, updated⟩ := (bind_eq_ok _ _ _).mp ran
    unfold opt.facts.Worklist.push
    simp only [markQueue, put, bind_ok]
    cases fresh
    · cases Result.ok_injective updated
      exact ⟨rfl, rfl⟩
    · simp only [lift, bind_ok] at updated ⊢
      obtain ⟨list, pushed, updated⟩ := (bind_eq_ok _ _ _).mp updated
      cases Result.ok_injective updated
      exact ⟨rfl, by simp [pushed, bind_ok]⟩
  obtain ⟨nextValid, targetRecorded, kept⟩ := push_pending valid.2 fits queueRun
  exact ⟨⟨nextDense, nextValid⟩, by simpa [markQueue, FactWorklist.pending] using targetRecorded, by
    simpa [markQueue, FactWorklist.pending] using kept⟩

theorem reset_empty {m next : opt.facts.Marks} (valid : Valid m)
    (ran : opt.facts.Marks.reset m = ok next) : Valid next ∧ next.list.val = [] := by
  unfold opt.facts.Marks.reset at ran
  obtain ⟨⟨bits, dense, list⟩, cleared, ran⟩ := (bind_eq_ok _ _ _).mp ran
  simp only [BeamcCore.Opt.alloc.vec.Vec.clear, bind_ok] at ran
  cases Result.ok_injective ran
  unfold opt.facts.Marks.reset_loop at cleared
  have ⟨isDense, noneMarked⟩ := loop_partial _
    (fun state : opt.facts.Marks × Usize =>
      state.1.dense = true ∧ QueueValid (markQueue state.1 state.2))
    (fun result : opt.util.BitSet × Bool × alloc.vec.Vec U32 =>
      result.2.1 = true ∧ ∀ id : U32, BeamcCore.Opt.InterfProofs.bmem result.1 id.val ≠ true)
    (by
      rintro ⟨marks, cursor⟩ ⟨isDense, consistent⟩
      constructor
      · intro result stopped
        simp only [opt.facts.Marks.reset_loop.body] at stopped
        split at stopped
        · simp [bind_eq_ok, lift, bind_ok] at stopped
        · rename_i complete
          cases Result.ok_injective stopped
          refine ⟨isDense, fun id marked => ?_⟩
          have bound : marks.list.val.length ≤ cursor.val := by simpa using complete
          have present := (consistent.contains id).mp marked
          simp [markQueue, FactWorklist.pending, List.drop_eq_nil_of_le bound] at present
      · rintro ⟨updated, nextCursor⟩ advanced
        simp only [opt.facts.Marks.reset_loop.body] at advanced
        split at advanced
        · obtain ⟨id, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          simp only [lift, bind_ok] at advanced
          obtain ⟨_, cleared, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, advancedCursor, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          cases Result.ok_injective advanced
          exact ⟨isDense, (advance_pending consistent read advancedCursor cleared).1⟩
        · cases Result.ok_injective advanced)
    (m, 0#usize) valid _ cleared
  refine ⟨⟨isDense, ⟨by simp [markQueue, alloc.vec.Vec.new], by simp [markQueue, FactWorklist.pending], ?_⟩⟩, rfl⟩
  intro id
  simp [markQueue, FactWorklist.pending, noneMarked id]

theorem copy_marks {marks copied : alloc.vec.Vec U32}
    (ran : opt.facts.CheckRun.step_loop0 marks
      (alloc.vec.Vec.with_capacity U32 (alloc.vec.Vec.len marks)) 0#usize = ok copied) :
    copied.val = marks.val := by
  unfold opt.facts.CheckRun.step_loop0 at ran
  refine loop_partial _
    (fun state : alloc.vec.Vec U32 × Usize => state.1.val = marks.val.take state.2.val)
    (fun output => output.val = marks.val) ?_ _ (by simp [alloc.vec.Vec.with_capacity]) _ ran
  rintro ⟨out, cursor⟩ scanned
  constructor
  · intro result stopped
    simp only [opt.facts.CheckRun.step_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      have complete : marks.val.length ≤ cursor.val := by simpa using outside
      simpa [List.take_of_length_le complete] using scanned
  · rintro ⟨next, i⟩ advanced
    simp only [opt.facts.CheckRun.step_loop0.body] at advanced
    split at advanced
    · obtain ⟨id, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, pushed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨inside, atCursor⟩ := vidx_ok _ _ _ read
      have here : marks.val[cursor.val]? = some id :=
        List.getElem?_eq_some_iff.mpr ⟨inside, atCursor.symm⟩
      change next.val = marks.val.take i.val
      rw [push_ok _ _ _ pushed, show out.val = marks.val.take cursor.val from scanned,
        add1_ok _ _ moved, List.take_add_one, here]
      rfl
    · cases Result.ok_injective advanced

end BeamcProofs.Opt.Extracted.FactMarks
