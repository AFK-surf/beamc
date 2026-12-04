import BeamcProofs.Opt.Extracted.FactWorklist
import BeamcProofs.Opt.Extracted.FactDowngrade

namespace BeamcProofs.Opt.Extracted.FactFreshness

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize vidx_ok)
open FactWorklist FactDowngrade

def Affects (table : opt.facts.Callers) (callee caller : U32) : Prop :=
  caller = callee ∨ ReverseCaller table callee caller

/-- A still-accepted mark which will force the function to be scheduled when
the production mark loop consumes it. -/
def PendingInvalidation (table : opt.facts.Callers) (marks : alloc.vec.Vec U32)
    (cursor : Usize) (facts : opt.facts.Facts) (id : U32) : Prop :=
  ∃ (i : Nat) (target : U32), cursor.val ≤ i ∧ marks.val[i]? = some target ∧
    bmem facts.accepted target.val = true ∧ Affects table target id

def Fresh (checked : opt.facts.Facts → U32 → Prop)
    (facts : opt.facts.Facts) (live : opt.util.BitSet) (wl : opt.facts.Worklist) : Prop :=
  QueueValid wl ∧ ∀ id : U32, bmem live id.val = true → id ∈ FactWorklist.pending wl ∨ checked facts id

/-- Applying the marks consumes every provisional invalidation. A live
function retains a valid check or has a pending production queue entry. -/
theorem apply_marks {p : ssa.SsaProgram} {info nextInfo : opt.facts.CallInfo}
    {marks : alloc.vec.Vec U32} {before after : opt.facts.Facts}
    {live nextLive dirty nextDirty : opt.util.BitSet}
    {wl next : opt.facts.Worklist} {version nextVersion : U32}
    {checked : opt.facts.Facts → U32 → Prop} {invariant : opt.facts.Facts → Prop}
    (preserved : ∀ {facts changed : opt.facts.Facts} {target : Usize},
      opt.facts.Facts.downgrade facts p target = ok changed → invariant facts → invariant changed)
    (initial : invariant before)
    (stable : ∀ {facts changed : opt.facts.Facts} {target id : U32},
      opt.facts.Facts.downgrade facts p (UScalar.cast .Usize target) = ok changed →
      ¬Affects info.callers target id → checked facts id → checked changed id)
    (valid : QueueValid wl)
    (obligation : ∀ id : U32, bmem live id.val = true →
      id ∈ FactWorklist.pending wl ∨ checked before id ∨ PendingInvalidation info.callers marks 0#usize before id)
    (ran : opt.facts.CheckRun.step_loop1 before info wl live version dirty p marks 0#usize =
      ok (after, nextInfo, next, nextLive, nextVersion, nextDirty)) :
    nextInfo = info ∧ Fresh checked after nextLive next ∧ invariant after := by
  unfold opt.facts.CheckRun.step_loop1 at ran
  refine loop_partial _
    (fun state : opt.facts.Facts × opt.facts.Worklist × opt.util.BitSet × U32 × opt.util.BitSet × Usize =>
      invariant state.1 ∧ QueueValid state.2.1 ∧
        ∀ id : U32, bmem state.2.2.1 id.val = true → id ∈ FactWorklist.pending state.2.1 ∨
          checked state.1 id ∨ PendingInvalidation info.callers marks state.2.2.2.2.2 state.1 id)
    (fun result : opt.facts.Facts × opt.facts.CallInfo × opt.facts.Worklist × opt.util.BitSet ×
      U32 × opt.util.BitSet => result.2.1 = info ∧ Fresh checked result.1 result.2.2.2.1 result.2.2.1 ∧ invariant result.1)
    ?_ _ ⟨initial, valid, obligation⟩ _ ran
  rintro ⟨facts, queue, active, counter, dirtyNow, cursor⟩ ⟨unchanged, queueValid, covered⟩
  constructor
  · intro final stopped
    simp only [opt.facts.CheckRun.step_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · rename_i complete
      cases Result.ok_injective stopped
      have exhausted : marks.val.length ≤ cursor.val := by simpa using complete
      refine ⟨rfl, ⟨queueValid, fun id liveNow => ?_⟩, unchanged⟩
      rcases covered id liveNow with queued | checkedNow | ⟨i, target, future, found, _, _⟩
      · exact .inl queued
      · exact .inr checkedNow
      · have inside := (List.getElem?_eq_some_iff.mp found).1
        change cursor.val ≤ i at future
        omega
  · rintro ⟨nextFacts, nextQueue, activeNext, newVersion, nextDirty, nextIndex⟩ advanced
    have actual := advanced
    simp only [opt.facts.CheckRun.step_loop1.body] at advanced
    split at advanced
    · obtain ⟨target, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨inside, atCursor⟩ := vidx_ok _ _ _ read
      have found : marks.val[cursor.val]? = some target :=
        List.getElem?_eq_some_iff.mpr ⟨inside, atCursor.symm⟩
      simp only [lift, contains_eq, cast_usize, bind_ok] at advanced
      by_cases accepted : bmem facts.accepted target.val = true
      · obtain ⟨moved, lowered, grew, rescheduled⟩ :=
          downgrade_queues_affected queueValid found accepted actual
        refine ⟨preserved lowered unchanged, grew.valid, fun id nowLive => ?_⟩
        by_cases affected : Affects info.callers target id
        · exact .inl (rescheduled id nowLive affected)
        · cases wasLive : bmem active id.val
          · exact .inl (grew.enqueue id wasLive nowLive)
          · rcases covered id wasLive with queued | previous | ⟨i, culprit, future, marked, kept, dependency⟩
            · exact .inl (grew.keep id queued)
            · exact .inr (.inl (stable lowered affected previous))
            · have later : cursor.val < i := by
                change cursor.val ≤ i at future
                by_contra! here
                have samePos : i = cursor.val := by omega
                subst i
                have sameId := Option.some.inj (found.symm.trans marked)
                exact affected (sameId.symm ▸ dependency)
              have other : (UScalar.cast .Usize target).val ≠ culprit.val := by
                rw [cast_usize]
                intro equal
                have sameTarget : target = culprit := UScalar.eq_of_val_eq equal
                exact affected (sameTarget.symm ▸ dependency)
              have acceptedSame := (downgrade_other lowered other).2.2.2
              exact .inr (.inr ⟨i, culprit, show nextIndex.val ≤ i by omega, marked,
                acceptedSame ▸ kept, dependency⟩)
      · simp only [accepted] at advanced
        obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        refine ⟨unchanged, queueValid, fun id liveNow => ?_⟩
        rcases covered id liveNow with queued | checkedNow | ⟨i, culprit, future, marked, kept, dependency⟩
        · exact .inl queued
        · exact .inr (.inl checkedNow)
        · have nextVal := add1_ok _ _ moved
          change cursor.val ≤ i at future
          have later : cursor.val < i := by
            by_contra! here
            have samePos : i = cursor.val := by omega
            subst i
            have sameId := Option.some.inj (found.symm.trans marked)
            exact accepted (sameId.symm ▸ kept)
          exact .inr (.inr ⟨i, culprit, show nextIndex.val ≤ i by omega, marked, kept, dependency⟩)
    · cases Result.ok_injective advanced

end BeamcProofs.Opt.Extracted.FactFreshness
