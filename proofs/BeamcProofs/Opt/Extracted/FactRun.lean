import BeamcProofs.Opt.Extracted.FactFreshness
import BeamcProofs.Opt.Extracted.FactMarks
import BeamcProofs.Opt.Extracted.FactReverseCalls

namespace BeamcProofs.Opt.Extracted.FactRun

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem)
open BeamcProofs.Ssa (bind_eq_ok cast_usize vidx_ok)
open FactValidation (LocallySound)
open FactFreshness (Affects Fresh PendingInvalidation apply_marks)
open FactDependencies (RowsAgree checked_rows)
open FactWorklist (advance_pending)

/-- A completed local check uses the same definitions that the production step
loaded from the function's row of the definition table. -/
def Checked (p : ssa.SsaProgram) (defs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite))
    (facts : opt.facts.Facts) (id : U32) : Prop :=
  ∃ row, defs.val[id.val]? = some row ∧
    LocallySound p (UScalar.cast .Usize id) row.deref facts

/-- The scheduling table covers the direct calls in the input program. -/
def Covers (p : ssa.SsaProgram) (info : opt.facts.CallInfo) : Prop :=
  ∀ {caller callee : U32} {f : ssa.SsaFunction},
    p.functions.val[caller.val]? = some f → callee.val < p.functions.val.length →
    ∀ {b : Nat} (inside : b < f.blocks.val.length),
      FactDependencies.DirectCallee f.blocks.val[b] callee →
      FactWorklist.ReverseCaller info.callers callee caller

theorem rows_cover {p : ssa.SsaProgram} {provided : alloc.vec.Vec opt.facts.FunctionCalls}
    {info : opt.facts.CallInfo} (fits : p.functions.val.length ≤ UScalar.max .U32)
    (rows : ∀ i : Usize, i.val < p.functions.val.length → FactCallGraph.ExactCallRow p provided i)
    (ran : opt.facts.CallInfo.new p provided = ok info) : Covers p info := by
  obtain ⟨collected, table⟩ := FactCallGraph.call_info_rows rows ran
  intro caller callee f found inProgram b inside call
  exact FactReverseCalls.call_info_covers fits collected table found inProgram inside call

private theorem downgrade_in_range {p : ssa.SsaProgram} {facts changed : opt.facts.Facts} {target : Usize}
    (ran : opt.facts.Facts.downgrade facts p target = ok changed) :
    target.val < p.functions.val.length := by
  simp only [opt.facts.Facts.downgrade] at ran
  obtain ⟨_, read, _⟩ := (bind_eq_ok _ _ _).mp ran
  exact (vidx_ok _ _ _ read).1

private theorem downgrade_stable {p : ssa.SsaProgram} {info : opt.facts.CallInfo}
    {defs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)} {facts changed : opt.facts.Facts}
    {target id : U32} (coverage : Covers p info)
    (lowered : opt.facts.Facts.downgrade facts p (UScalar.cast .Usize target) = ok changed)
    (unaffected : ¬ Affects info.callers target id)
    (checked : Checked p defs facts id) : Checked p defs changed id := by
  have rowsAgree : ∀ other : U32, target ≠ other → RowsAgree facts changed other.val := by
    intro other unequal
    have different : (UScalar.cast .Usize target).val ≠ other.val := by
      rw [cast_usize]
      exact fun equal => unequal (UScalar.eq_of_val_eq equal)
    obtain ⟨vals, rets, exec, accepted⟩ := FactDowngrade.downgrade_other lowered different
    exact ⟨vals, rets, exec, accepted⟩
  obtain ⟨row, found, valid⟩ := checked
  refine ⟨row, found, checked_rows ?_ ?_ valid⟩
  · rw [cast_usize]
    exact rowsAgree id (fun equal => unaffected (.inl equal.symm))
  · intro f functionAt b inFunction _ callee call
    apply rowsAgree
    intro same
    subst callee
    exact unaffected (.inr (coverage (by simpa only [cast_usize] using functionAt)
      (by simpa only [cast_usize] using downgrade_in_range lowered) inFunction call))

/-- The current function either satisfies the local checks or is affected by a
still-accepted mark that this invocation returned. -/
def CheckOutcome (p : ssa.SsaProgram) (info : opt.facts.CallInfo) (facts : opt.facts.Facts)
    (id : U32) (defs : Slice opt.cfg.DefSite) (marks : opt.facts.Marks) : Prop :=
  FactMarks.Valid marks ∧
  (LocallySound p (UScalar.cast .Usize id) defs facts ∨
    ∃ target ∈ marks.list.val, bmem facts.accepted target.val = true ∧ Affects info.callers target id)

private theorem invalidation_from_list {info : opt.facts.CallInfo} {facts : opt.facts.Facts}
    {marks : alloc.vec.Vec U32} {id target : U32} (listed : target ∈ marks.val)
    (accepted : bmem facts.accepted target.val = true) (affected : Affects info.callers target id) :
    PendingInvalidation info.callers marks 0#usize facts id := by
  obtain ⟨i, earlier, atIndex⟩ := List.mem_iff_getElem.mp listed
  exact ⟨i, target, by simp, List.getElem?_eq_some_iff.mpr ⟨earlier, atIndex⟩, accepted, affected⟩

/-- If the local checker accounts for all its failures, one production iteration
preserves freshness for all live functions, including newly discovered callees. -/
theorem step_fresh {p : ssa.SsaProgram} {run next : opt.facts.CheckRun}
    {invariant : opt.facts.Facts → Prop}
    (preserved : ∀ {facts changed : opt.facts.Facts} {target : Usize},
      opt.facts.Facts.downgrade facts p target = ok changed → invariant facts → invariant changed)
    (initial : invariant run.facts)
    (coverage : Covers p run.info)
    (validMarks : FactMarks.Valid run.marks)
    (before : Fresh (Checked p run.defs_all) run.facts run.live run.wl)
    (check : ∀ {id : U32} {defs : Slice opt.cfg.DefSite} {start result : opt.facts.Marks}
      {changed : Bool}, FactMarks.Valid start →
      opt.facts.check_function p (UScalar.cast .Usize id) defs run.facts start = ok (changed, result) →
      CheckOutcome p run.info run.facts id defs result)
    (ran : opt.facts.CheckRun.step run p none = ok (true, next)) :
    next.info = run.info ∧ next.defs_all = run.defs_all ∧ FactMarks.Valid next.marks ∧
      Fresh (Checked p next.defs_all) next.facts next.live next.wl ∧ invariant next.facts := by
  simp only [opt.facts.CheckRun.step] at ran
  split at ran
  · cases Result.ok_injective ran
  · obtain ⟨id, read, ran⟩ := (bind_eq_ok _ _ _).mp ran
    simp only [lift, bind_ok] at ran
    obtain ⟨head, moved, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨bits, cleared, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨start, reset, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨defs, readDefs, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, checkedMarks⟩, checked, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨marks, copied, ran⟩ := (bind_eq_ok _ _ _).mp ran
    obtain ⟨⟨_, _, _, _, _, _⟩, applied, ran⟩ := (bind_eq_ok _ _ _).mp ran
    cases Result.ok_injective ran
    obtain ⟨queueValid, advanced⟩ := advance_pending before.1 read moved cleared
    obtain ⟨marksValid, outcome⟩ := check (FactMarks.reset_empty validMarks reset).1 checked
    have markList := FactMarks.copy_marks copied
    obtain ⟨defsInRange, defsAt⟩ := vidx_ok _ _ _ readDefs
    have found : run.defs_all.val[id.val]? = some defs := by
      rw [← cast_usize id]
      exact List.getElem?_eq_some_iff.mpr ⟨defsInRange, defsAt.symm⟩
    have obligation : ∀ query : U32, bmem run.live query.val = true →
        query ∈ FactWorklist.pending { run.wl with head, in_queue := bits } ∨
          Checked p run.defs_all run.facts query ∨
          PendingInvalidation run.info.callers marks 0#usize run.facts query := by
      intro query active
      rcases before.2 query active with prior | already
      · rw [advanced, List.mem_cons] at prior
        rcases prior with same | remains
        · subst query
          rcases outcome with sound | ⟨target, marked, accepted, affected⟩
          · exact .inr (.inl ⟨defs, found, sound⟩)
          · exact .inr (.inr (invalidation_from_list (markList.symm ▸ marked) accepted affected))
        · exact .inl remains
      · exact .inr (.inl already)

    obtain ⟨same, fresh, property⟩ := apply_marks preserved initial (downgrade_stable coverage) queueValid obligation applied
    exact ⟨same, rfl, marksValid, fresh, property⟩

/-- A local certificate is required only for a successful real production check. -/
def Certificates (p : ssa.SsaProgram) (info : opt.facts.CallInfo) : Prop :=
  ∀ {facts : opt.facts.Facts} {id : U32} {defs : Slice opt.cfg.DefSite}
    {start result : opt.facts.Marks} {changed : Bool},
    FactMarks.Valid start →
    opt.facts.check_function p (UScalar.cast .Usize id) defs facts start = ok (changed, result) →
    CheckOutcome p info facts id defs result

theorem drain_fresh {p : ssa.SsaProgram} {run final : opt.facts.CheckRun}
    {invariant : opt.facts.Facts → Prop}
    (preserved : ∀ {facts changed : opt.facts.Facts} {target : Usize},
      opt.facts.Facts.downgrade facts p target = ok changed → invariant facts → invariant changed)
    (property : invariant run.facts)
    (coverage : Covers p run.info) (certify : Certificates p run.info)
    (validMarks : FactMarks.Valid run.marks)
    (initial : Fresh (Checked p run.defs_all) run.facts run.live run.wl)
    (ran : opt.facts.CheckRun.finish_loop0 run p true = ok final) :
    final.info = run.info ∧ final.defs_all = run.defs_all ∧ invariant final.facts ∧
      ∀ id : U32, bmem final.live id.val = true → Checked p final.defs_all final.facts id := by
  have exhausted := FactValidation.finish_queue_exhausted ran
  unfold opt.facts.CheckRun.finish_loop0 at ran
  have reached := loop_partial _
    (fun state : opt.facts.CheckRun × Bool =>
      state.1.info = run.info ∧ state.1.defs_all = run.defs_all ∧ FactMarks.Valid state.1.marks ∧
        Fresh (Checked p state.1.defs_all) state.1.facts state.1.live state.1.wl ∧ invariant state.1.facts)
    (fun result => result.info = run.info ∧ result.defs_all = run.defs_all ∧
      Fresh (Checked p result.defs_all) result.facts result.live result.wl ∧ invariant result.facts)
    (by
      rintro ⟨state, more⟩ ⟨sameInfo, sameDefs, marks, fresh, property⟩
      constructor
      · intro result stopped
        simp only [opt.facts.CheckRun.finish_loop0.body] at stopped
        split at stopped
        · simp [bind_eq_ok] at stopped
        · cases Result.ok_injective stopped
          exact ⟨sameInfo, sameDefs, fresh, property⟩
      · rintro ⟨next, running⟩ advanced
        simp only [opt.facts.CheckRun.finish_loop0.body] at advanced
        split at advanced
        · obtain ⟨⟨_, _⟩, step, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          cases Result.ok_injective advanced
          cases running
          · obtain ⟨_, rfl⟩ := FactValidation.step_exhausted step
            exact ⟨sameInfo, sameDefs, marks, fresh, property⟩
          · obtain ⟨newInfo, newDefs, newMarks, newFresh, newProperty⟩ :=
              step_fresh preserved property (sameInfo.symm ▸ coverage) marks fresh
                (sameInfo.symm ▸ certify) step
            exact ⟨newInfo.trans sameInfo, newDefs.trans sameDefs, newMarks, newFresh, newProperty⟩
        · cases Result.ok_injective advanced)
    (run, true) ⟨rfl, rfl, validMarks, initial, property⟩ final ran
  obtain ⟨sameInfo, sameDefs, fresh, complete⟩ := reached
  refine ⟨sameInfo, sameDefs, complete, fun id active => ?_⟩
  have empty : FactWorklist.pending final.wl = [] := List.drop_eq_nil_of_le exhausted
  simpa only [empty, List.not_mem_nil, false_or] using fresh.2 id active

private theorem new_loop_info {facts : opt.facts.Facts} {info result : opt.facts.CallInfo}
    {nf : Usize} {work workNext : opt.facts.Worklist} {live liveNext : opt.util.BitSet}
    (ran : opt.facts.CheckRun.new_loop facts info nf work live 0#usize = ok (result, workNext, liveNext)) :
    result = info := by
  unfold opt.facts.CheckRun.new_loop at ran
  refine loop_partial _ (fun _ => True) (fun out => out.1 = info) ?_ _ trivial _ ran
  rintro ⟨wl, active, cursor⟩ _
  constructor
  · intro out stopped
    simp only [opt.facts.CheckRun.new_loop.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      rfl
  · intro _ _
    trivial

theorem initial_fresh {p : ssa.SsaProgram} {facts : opt.facts.Facts} {info : opt.facts.CallInfo}
    {defs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)} {run : opt.facts.CheckRun}
    (fits : p.functions.val.length ≤ UScalar.max .U32)
    (ran : opt.facts.CheckRun.new p facts defs info = ok run) :
    run.info = info ∧ run.defs_all = defs ∧ FactMarks.Valid run.marks ∧
      Fresh (Checked p run.defs_all) run.facts run.live run.wl := by
  obtain ⟨ready, queued⟩ := FactWorklist.new_run_queues
    (fun i inside => BeamcCore.Opt.NothrowProofs.cast_val .U32 i (by omega)) ran
  simp only [opt.facts.CheckRun.new] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, initialized, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, marks, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  exact ⟨new_loop_info initialized, rfl, FactMarks.new_valid_marks marks,
    ready, fun id active => .inl (queued id active)⟩

theorem initial_facts {p : ssa.SsaProgram} {facts : opt.facts.Facts} {info : opt.facts.CallInfo}
    {defs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)} {run : opt.facts.CheckRun}
    (ran : opt.facts.CheckRun.new p facts defs info = ok run) : run.facts = facts := by
  simp only [opt.facts.CheckRun.new] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  exact (congrArg opt.facts.CheckRun.facts (Result.ok_injective ran)).symm

end BeamcProofs.Opt.Extracted.FactRun
