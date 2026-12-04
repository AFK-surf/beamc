import BeamcCore.Opt.Stages
import BeamcProofs.Opt.Extracted.Dce
import BeamcProofs.Opt.Extracted.LocalInductiveChecks
import BeamcProofs.Opt.FactsCheckSound

namespace BeamcProofs.Opt.Extracted.FactValidation

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.FactsCheckProofs (BlockOK CallsOK Exec check_function_calls check_function_sound)
open BeamcCore.Opt.InterfProofs (bmem contains_eq)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open LocalInductive (slice_read)

def LocallySound (p : ssa.SsaProgram) (fi : Usize) (defs : Slice opt.cfg.DefSite)
    (facts : opt.facts.Facts) : Prop :=
  ∃ f, p.functions.val[fi.val]? = some f ∧
    ∀ b (inside : b < f.blocks.val.length), Exec facts fi.val b →
      CallsOK p fi.val f.blocks.val[b] facts ∧
      (bmem facts.accepted fi.val = true → BlockOK p fi.val f.blocks.val[b] defs facts)

theorem unmarked_sound {p : ssa.SsaProgram} {fi : Usize} {defs : Slice opt.cfg.DefSite}
    {facts : opt.facts.Facts} {marks result : opt.facts.Marks}
    (unmarked : opt.facts.check_function p fi defs facts marks = ok (false, result)) :
    LocallySound p fi defs facts := by
  obtain ⟨f, found, calls⟩ := check_function_calls _ _ _ _ _ _ unmarked
  refine ⟨f, found, fun b inside exec => ⟨calls b inside exec, fun accepted => ?_⟩⟩
  obtain ⟨actual, actualFound, blocks⟩ := check_function_sound _ _ _ _ _ _ unmarked accepted
  have same : actual = f := Option.some.inj (actualFound.symm.trans found)
  subst actual
  exact blocks b inside exec

/-- The production step with no precomputed marks checks the head of the worklist
against the incoming facts and stores the resulting marks. A check without marks
also certifies the executable blocks and their calls under those facts. -/
theorem step_checks {p : ssa.SsaProgram} {run next : opt.facts.CheckRun}
    (stepped : opt.facts.CheckRun.step run p none = ok (true, next)) :
    ∃ id defs marks changed,
      run.wl.queue.val[run.wl.head.val]? = some id ∧
      run.defs_all.val[(UScalar.cast .Usize id).val]? = some defs ∧
      opt.facts.Marks.reset run.marks = ok marks ∧
      opt.facts.check_function p (UScalar.cast .Usize id) (alloc.vec.Vec.deref defs)
        run.facts marks = ok (changed, next.marks) ∧
      (changed = false → LocallySound p (UScalar.cast .Usize id)
        (alloc.vec.Vec.deref defs) run.facts) := by
  simp only [opt.facts.CheckRun.step] at stepped
  split at stepped
  · cases Result.ok_injective stepped
  · obtain ⟨id, head, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨marks, reset, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨defs, readDefs, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨changed, result⟩, checked, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨_, _, _, _, _, _⟩, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases Result.ok_injective stepped
    obtain ⟨headInRange, headValue⟩ := vidx_ok _ _ _ head
    obtain ⟨defsInRange, defsValue⟩ := vidx_ok _ _ _ readDefs
    refine ⟨id, defs, marks, changed, ?_, ?_, reset, checked, fun noMarks => unmarked_sound (noMarks ▸ checked)⟩
    · exact List.getElem?_eq_some_iff.mpr ⟨headInRange, headValue.symm⟩
    · exact List.getElem?_eq_some_iff.mpr ⟨defsInRange, defsValue.symm⟩

theorem step_exhausted {p : ssa.SsaProgram} {run next : opt.facts.CheckRun}
    (stepped : opt.facts.CheckRun.step run p none = ok (false, next)) :
    run.wl.queue.val.length ≤ run.wl.head.val ∧ next = run := by
  simp only [opt.facts.CheckRun.step] at stepped
  split at stepped
  · rename_i exhausted
    have same := Result.ok_injective stepped
    exact ⟨by simpa using exhausted, (congrArg Prod.snd same).symm⟩
  · simp [bind_eq_ok, lift, bind_ok] at stepped

/-- The first phase of finish runs until the production queue is exhausted. -/
theorem finish_queue_exhausted {p : ssa.SsaProgram} {run final : opt.facts.CheckRun}
    (finished : opt.facts.CheckRun.finish_loop0 run p true = ok final) :
    final.wl.queue.val.length ≤ final.wl.head.val := by
  unfold opt.facts.CheckRun.finish_loop0 at finished
  refine loop_partial _
    (fun state : opt.facts.CheckRun × Bool =>
      state.2 = false → state.1.wl.queue.val.length ≤ state.1.wl.head.val)
    (fun final => final.wl.queue.val.length ≤ final.wl.head.val) ?_ _
    (by simp) _ finished
  rintro ⟨state, more⟩ invariant
  cases more
  · constructor
    · intro final stopped
      simp only [opt.facts.CheckRun.finish_loop0.body, Bool.false_eq_true, ite_false] at stopped
      cases Result.ok_injective stopped
      exact invariant rfl
    · intro next advanced
      simp [opt.facts.CheckRun.finish_loop0.body] at advanced
  · constructor
    · intro final stopped
      simp [opt.facts.CheckRun.finish_loop0.body, bind_eq_ok] at stopped
    · rintro ⟨next, more⟩ advanced stopped
      change more = false at stopped
      subst more
      simp only [opt.facts.CheckRun.finish_loop0.body, ite_true] at advanced
      obtain ⟨⟨remaining, checked⟩, ran, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      exact (step_exhausted ran).2 ▸ (step_exhausted ran).1

private def VersionStable (before after : opt.facts.Facts) (initial result : U32) : Prop :=
  initial.val ≤ result.val ∧ (result = initial → after = before)

private theorem downgrade_version {p : ssa.SsaProgram} {before after : opt.facts.Facts}
    {info nextInfo : opt.facts.CallInfo} {work nextWork : opt.facts.Worklist}
    {live nextLive dirty nextDirty : opt.util.BitSet} {version nextVersion : U32}
    {list : alloc.vec.Vec U32}
    (applied : opt.facts.CheckRun.step_loop1 before info work live version dirty p list 0#usize =
      ok (after, nextInfo, nextWork, nextLive, nextVersion, nextDirty)) :
    VersionStable before after version nextVersion := by
  unfold opt.facts.CheckRun.step_loop1 at applied
  refine loop_partial _
    (fun state : opt.facts.Facts × opt.facts.Worklist × opt.util.BitSet × U32 × opt.util.BitSet × Usize =>
      VersionStable before state.1 version state.2.2.2.1)
    (fun state : opt.facts.Facts × opt.facts.CallInfo × opt.facts.Worklist × opt.util.BitSet ×
      U32 × opt.util.BitSet => VersionStable before state.1 version state.2.2.2.2.1)
    ?_ _ ⟨Nat.le_refl _, fun _ => rfl⟩ _ applied
  rintro ⟨facts, wl, active, oldVersion, invalid, cursor⟩ stable
  change VersionStable before facts version oldVersion at stable
  constructor
  · intro final stopped
    simp only [opt.facts.CheckRun.step_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · cases Result.ok_injective stopped
      exact stable
  · intro next advanced
    simp only [opt.facts.CheckRun.step_loop1.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      split at advanced
      · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨newVersion, incremented, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨⟨_, _⟩, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        have increment := UScalar.add_equiv oldVersion 1#u32
        rw [incremented] at increment
        have increasing : newVersion.val = oldVersion.val + 1 := by
          simp at increment
          simpa using increment.2.1
        have prior := stable.1
        exact ⟨show version.val ≤ newVersion.val by omega, fun same => by
          change newVersion = version at same
          rw [same] at increasing
          omega⟩
      · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        exact stable
    · cases Result.ok_injective advanced

/-- A successful step with no precomputed marks can change the claims only by
advancing the version. Version increments cannot wrap in a successful run. -/
theorem step_version {p : ssa.SsaProgram} {run next : opt.facts.CheckRun} {advanced : Bool}
    (stepped : opt.facts.CheckRun.step run p none = ok (advanced, next)) :
    run.version.val ≤ next.version.val ∧ (next.version = run.version → next.facts = run.facts) := by
  simp only [opt.facts.CheckRun.step] at stepped
  split at stepped
  · cases Result.ok_injective stepped
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    simp only [lift, bind_ok] at stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨_, _⟩, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨_, _, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    obtain ⟨⟨_, _, _, _, _, _⟩, applied, stepped⟩ := (bind_eq_ok _ _ _).mp stepped
    cases Result.ok_injective stepped
    exact downgrade_version applied

/-- Local checks survive later worklist steps when the facts version stays
the same. The final cleanup is handled separately. -/
theorem finish_version {p : ssa.SsaProgram} {run final : opt.facts.CheckRun}
    (finished : opt.facts.CheckRun.finish_loop0 run p true = ok final) :
    run.version.val ≤ final.version.val ∧ (final.version = run.version → final.facts = run.facts) := by
  unfold opt.facts.CheckRun.finish_loop0 at finished
  refine loop_partial _
    (fun state : opt.facts.CheckRun × Bool =>
      VersionStable run.facts state.1.facts run.version state.1.version)
    (fun state => VersionStable run.facts state.facts run.version state.version)
    ?_ _ ⟨Nat.le_refl _, fun _ => rfl⟩ _ finished
  rintro ⟨state, more⟩ stable
  constructor
  · intro final stopped
    simp only [opt.facts.CheckRun.finish_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact stable
  · intro next advanced
    simp only [opt.facts.CheckRun.finish_loop0.body] at advanced
    split at advanced
    · obtain ⟨⟨_, stepped⟩, ran, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨later, sameFacts⟩ := step_version ran
      refine ⟨stable.1.trans later, fun unchanged => ?_⟩
      change stepped.version = run.version at unchanged
      have currentVersion : state.version = run.version := by
        apply UScalar.eq_of_val_eq
        exact Nat.le_antisymm (unchanged ▸ later) stable.1
      exact (sameFacts (unchanged.trans currentVersion.symm)).trans (stable.2 currentVersion)
    · cases Result.ok_injective advanced

private def SameClaims (before after : opt.facts.Facts) : Prop :=
  after.accepted = before.accepted ∧ after.exec = before.exec ∧ after.rets = before.rets

private theorem cleanup_claims {fi : Usize} {defs : Slice opt.cfg.DefSite}
    {before after : opt.facts.Facts}
    (cleared : opt.facts.clear_dead_vals_loop fi defs before 0#usize = ok after) :
    SameClaims before after := by
  unfold opt.facts.clear_dead_vals_loop at cleared
  refine loop_partial _ (fun state : opt.facts.Facts × Usize => SameClaims before state.1)
    (SameClaims before) ?_ _ ⟨rfl, rfl, rfl⟩ _ cleared
  rintro ⟨facts, i⟩ same
  constructor
  · intro result stopped
    simp only [opt.facts.clear_dead_vals_loop.body] at stopped
    split at stopped
    · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact same
    · cases Result.ok_injective stopped
      exact same
  · intro next advanced
    simp only [opt.facts.clear_dead_vals_loop.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      split at advanced
      · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        exact same
      · cases Result.ok_injective advanced
    · cases Result.ok_injective advanced

theorem finish_cleanup_claims {p : ssa.SsaProgram} {before after : opt.facts.CheckRun}
    (cleared : opt.facts.CheckRun.finish_loop1 before p 0#usize = ok after) :
    SameClaims before.facts after.facts := by
  unfold opt.facts.CheckRun.finish_loop1 at cleared
  refine loop_partial _
    (fun state : opt.facts.CheckRun × Usize => SameClaims before.facts state.1.facts)
    (fun state => SameClaims before.facts state.facts) ?_ _ ⟨rfl, rfl, rfl⟩ _ cleared
  rintro ⟨state, i⟩ same
  constructor
  · intro result stopped
    simp only [opt.facts.CheckRun.finish_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact same
  · intro next advanced
    simp only [opt.facts.CheckRun.finish_loop1.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, cleaned, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨accepted, exec, rets⟩ := cleanup_claims cleaned
      exact ⟨accepted.trans same.1, exec.trans same.2.1, rets.trans same.2.2⟩
    · cases Result.ok_injective advanced

def valueClaim (rows : alloc.vec.Vec (alloc.vec.Vec witness.ValFact))
    (fi value : Nat) : Option witness.ValFact :=
  rows.val[fi]?.bind fun row => row.val[value]?

private theorem other_value {rows : alloc.vec.Vec (alloc.vec.Vec witness.ValFact)}
    {fi v : Usize} {row : alloc.vec.Vec witness.ValFact}
    {replaceRow : alloc.vec.Vec witness.ValFact → alloc.vec.Vec (alloc.vec.Vec witness.ValFact)}
    {item : witness.ValFact} {replaceValue : witness.ValFact → alloc.vec.Vec witness.ValFact}
    {queryFn queryVal : Nat}
    (rowEdit : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec witness.ValFact)) rows fi =
        ok (row, replaceRow))
    (valueEdit : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice witness.ValFact) row v = ok (item, replaceValue))
    (different : fi.val ≠ queryFn ∨ v.val ≠ queryVal) :
    valueClaim (replaceRow (replaceValue .Any)) queryFn queryVal = valueClaim rows queryFn queryVal := by
  obtain ⟨inside, rowAt, rfl⟩ := vidx_mut_ok _ _ _ _ rowEdit
  obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ valueEdit
  unfold valueClaim
  rw [alloc.vec.Vec.set_val_eq]
  by_cases sameFn : fi.val = queryFn
  · subst queryFn
    have differentValue := different.resolve_left (fun notSame => notSame rfl)
    rw [List.getElem?_set_self inside, List.getElem?_eq_getElem inside, ← rowAt]
    simp only [Option.bind_some, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne differentValue]
  · rw [List.getElem?_set_ne sameFn]

/-- Cleanup keeps the value table's rows and only replaces claims by `Any`. -/
def WeakenedValues (before after : opt.facts.Facts) : Prop :=
  after.vals.val.length = before.vals.val.length ∧
    ∀ fi v, valueClaim after.vals fi v = valueClaim before.vals fi v ∨
      valueClaim after.vals fi v = some .Any

private theorem WeakenedValues.refl (facts : opt.facts.Facts) : WeakenedValues facts facts :=
  ⟨rfl, fun _ _ => .inl rfl⟩

private theorem WeakenedValues.trans {a b c : opt.facts.Facts}
    (ab : WeakenedValues a b) (bc : WeakenedValues b c) : WeakenedValues a c := by
  refine ⟨bc.1.trans ab.1, fun fi v => ?_⟩
  rcases bc.2 fi v with same | any
  · rw [same]
    exact ab.2 fi v
  · exact .inr any

private theorem replace_with_any {facts : opt.facts.Facts}
    {fi v : Usize} {row : alloc.vec.Vec witness.ValFact}
    {replaceRow : alloc.vec.Vec witness.ValFact → alloc.vec.Vec (alloc.vec.Vec witness.ValFact)}
    {item : witness.ValFact} {replaceValue : witness.ValFact → alloc.vec.Vec witness.ValFact}
    (rowEdit : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec witness.ValFact)) facts.vals fi =
        ok (row, replaceRow))
    (valueEdit : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice witness.ValFact) row v = ok (item, replaceValue)) :
    WeakenedValues facts { facts with vals := replaceRow (replaceValue .Any) } := by
  have rowSet := vidx_mut_ok _ _ _ _ rowEdit
  have valSet := vidx_mut_ok _ _ _ _ valueEdit
  refine ⟨by simp [rowSet.2.2, alloc.vec.Vec.set_val_eq], fun queryFn queryVal => ?_⟩
  by_cases sameFn : fi.val = queryFn
  · by_cases sameVal : v.val = queryVal
    · subst queryFn
      subst queryVal
      exact .inr (by
        simp only [valueClaim, rowSet.2.2, valSet.2.2, alloc.vec.Vec.set_val_eq,
          List.getElem?_set_self rowSet.1, Option.bind_some, List.getElem?_set_self valSet.1])
    · exact .inl (other_value rowEdit valueEdit (.inr sameVal))
  · exact .inl (other_value rowEdit valueEdit (.inl sameFn))

private theorem cleanup_values {fi : Usize} {defs : Slice opt.cfg.DefSite}
    {before after : opt.facts.Facts}
    (cleared : opt.facts.clear_dead_vals_loop fi defs before 0#usize = ok after) :
    WeakenedValues before after := by
  unfold opt.facts.clear_dead_vals_loop at cleared
  refine loop_partial _ (fun state : opt.facts.Facts × Usize => WeakenedValues before state.1)
    (WeakenedValues before) ?_ _ (.refl before) _ cleared
  rintro ⟨facts, i⟩ weak
  constructor
  · intro result stopped
    simp only [opt.facts.clear_dead_vals_loop.body] at stopped
    split at stopped
    · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact weak
    · cases Result.ok_injective stopped
      exact weak
  · intro next advanced
    simp only [opt.facts.clear_dead_vals_loop.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      split at advanced
      · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, updated, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
        cases Result.ok_injective advanced
        split at updated
        · obtain ⟨⟨_, _⟩, editRow, updated⟩ := (bind_eq_ok _ _ _).mp updated
          obtain ⟨⟨_, _⟩, editValue, updated⟩ := (bind_eq_ok _ _ _).mp updated
          cases Result.ok_injective updated
          exact weak.trans (replace_with_any editRow editValue)
        · obtain ⟨_, _, updated⟩ := (bind_eq_ok _ _ _).mp updated
          obtain ⟨_, _, updated⟩ := (bind_eq_ok _ _ _).mp updated
          split at updated
          · cases Result.ok_injective updated
            exact weak
          · obtain ⟨⟨_, _⟩, editRow, updated⟩ := (bind_eq_ok _ _ _).mp updated
            obtain ⟨⟨_, _⟩, editValue, updated⟩ := (bind_eq_ok _ _ _).mp updated
            cases Result.ok_injective updated
            exact weak.trans (replace_with_any editRow editValue)
      · cases Result.ok_injective advanced
    · cases Result.ok_injective advanced

theorem finish_values_weaken {p : ssa.SsaProgram} {before after : opt.facts.CheckRun}
    (cleared : opt.facts.CheckRun.finish_loop1 before p 0#usize = ok after) :
    WeakenedValues before.facts after.facts := by
  unfold opt.facts.CheckRun.finish_loop1 at cleared
  refine loop_partial _
    (fun state : opt.facts.CheckRun × Usize => WeakenedValues before.facts state.1.facts)
    (fun state => WeakenedValues before.facts state.facts) ?_ _ (.refl before.facts) _ cleared
  rintro ⟨state, i⟩ weak
  constructor
  · intro result stopped
    simp only [opt.facts.CheckRun.finish_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact weak
  · intro next advanced
    simp only [opt.facts.CheckRun.finish_loop1.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, cleaned, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      exact weak.trans (cleanup_values cleaned)
    · cases Result.ok_injective advanced

def ExecutableDefinition (facts : opt.facts.Facts) (fi : Nat) (defs : Slice opt.cfg.DefSite)
    (v : Nat) : Prop :=
  ∃ site block, defs.val[v]? = some site ∧ opt.facts.def_block site = ok block ∧
    block ≠ core.num.Usize.MAX ∧ Exec facts fi block.val

private theorem cleanup_step_value {facts : opt.facts.Facts} {fi v : Usize}
    {defs : Slice opt.cfg.DefSite} {next : opt.facts.Facts × Usize}
    {queryFn queryVal : Nat}
    (step : opt.facts.clear_dead_vals_loop.body fi defs facts v = ok (cont next))
    (keepDefinition : fi.val = queryFn → ExecutableDefinition facts queryFn defs queryVal) :
    next.1.exec = facts.exec ∧
      valueClaim next.1.vals queryFn queryVal = valueClaim facts.vals queryFn queryVal := by
  simp only [opt.facts.clear_dead_vals_loop.body] at step
  split at step
  · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨site, readDef, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨block, blockOf, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨vals, cleaned, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      refine ⟨rfl, ?_⟩
      by_cases same : fi.val = queryFn ∧ v.val = queryVal
      · obtain ⟨sameFn, sameVal⟩ := same
        subst queryFn
        subst queryVal
        obtain ⟨actual, defining, atSlot, defBlock, notMissing, isExec⟩ := keepDefinition rfl
        obtain ⟨e, eAt, eExec⟩ := isExec
        have same := Option.some.inj ((slice_read readDef).symm.trans atSlot)
        subst actual
        have same := Result.ok_injective (blockOf.symm.trans defBlock)
        subst defining
        simp only [notMissing, ite_false] at cleaned
        obtain ⟨actual, readExec, cleaned⟩ := (bind_eq_ok _ _ _).mp cleaned
        obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ readExec
        rw [List.getElem?_eq_getElem inside, ← atIndex] at eAt
        have same : actual = e := Option.some.inj eAt
        simp only [contains_eq, same, eExec, bind_ok, ite_true] at cleaned
        cases Result.ok_injective cleaned
        rfl
      · have different : fi.val ≠ queryFn ∨ v.val ≠ queryVal := by
          by_cases sameFn : fi.val = queryFn
          · exact Or.inr (fun sameVal => same ⟨sameFn, sameVal⟩)
          · exact Or.inl sameFn
        split at cleaned
        · obtain ⟨⟨_, _⟩, editRow, cleaned⟩ := (bind_eq_ok _ _ _).mp cleaned
          obtain ⟨⟨_, _⟩, editValue, cleaned⟩ := (bind_eq_ok _ _ _).mp cleaned
          cases Result.ok_injective cleaned
          exact other_value editRow editValue different
        · obtain ⟨_, _, cleaned⟩ := (bind_eq_ok _ _ _).mp cleaned
          obtain ⟨_, _, cleaned⟩ := (bind_eq_ok _ _ _).mp cleaned
          split at cleaned
          · cases Result.ok_injective cleaned
            rfl
          · obtain ⟨⟨_, _⟩, editRow, cleaned⟩ := (bind_eq_ok _ _ _).mp cleaned
            obtain ⟨⟨_, _⟩, editValue, cleaned⟩ := (bind_eq_ok _ _ _).mp cleaned
            cases Result.ok_injective cleaned
            exact other_value editRow editValue different
    · cases Result.ok_injective step
  · cases Result.ok_injective step

private theorem cleanup_preserves_value {fi : Usize} {defs : Slice opt.cfg.DefSite}
    {before after : opt.facts.Facts} {queryFn queryVal : Nat}
    (cleared : opt.facts.clear_dead_vals_loop fi defs before 0#usize = ok after)
    (keepDefinition : fi.val = queryFn → ExecutableDefinition before queryFn defs queryVal) :
    after.exec = before.exec ∧
      valueClaim after.vals queryFn queryVal = valueClaim before.vals queryFn queryVal := by
  unfold opt.facts.clear_dead_vals_loop at cleared
  refine loop_partial _
    (fun state : opt.facts.Facts × Usize => state.1.exec = before.exec ∧
      valueClaim state.1.vals queryFn queryVal = valueClaim before.vals queryFn queryVal)
    (fun facts => facts.exec = before.exec ∧
      valueClaim facts.vals queryFn queryVal = valueClaim before.vals queryFn queryVal)
    ?_ _ ⟨rfl, rfl⟩ _ cleared
  rintro ⟨facts, i⟩ ⟨sameExec, sameValue⟩
  change facts.exec = before.exec at sameExec
  constructor
  · intro result stopped
    simp only [opt.facts.clear_dead_vals_loop.body] at stopped
    split at stopped
    · obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
      split at stopped
      · simp [bind_eq_ok] at stopped
      · cases Result.ok_injective stopped
        exact ⟨sameExec, sameValue⟩
    · cases Result.ok_injective stopped
      exact ⟨sameExec, sameValue⟩
  · intro next step
    obtain ⟨exec, value⟩ := cleanup_step_value step (queryFn := queryFn) (queryVal := queryVal)
      (fun same => by
        have keep := keepDefinition same
        simpa only [ExecutableDefinition, Exec, sameExec] using keep)
    exact ⟨exec.trans sameExec, value.trans sameValue⟩

/-- Final dead-value cleanup preserves the claim for a value with an executable
definition in the exact definition table of the exhausted worklist. -/
theorem finish_preserves_executable_value {p : ssa.SsaProgram} {before after : opt.facts.CheckRun}
    {queryFn queryVal : Nat} {defs : alloc.vec.Vec opt.cfg.DefSite}
    (cleared : opt.facts.CheckRun.finish_loop1 before p 0#usize = ok after)
    (row : before.defs_all.val[queryFn]? = some defs)
    (keepDefinition : ExecutableDefinition before.facts queryFn (alloc.vec.Vec.deref defs) queryVal) :
    valueClaim after.facts.vals queryFn queryVal = valueClaim before.facts.vals queryFn queryVal := by
  unfold opt.facts.CheckRun.finish_loop1 at cleared
  refine loop_partial _
    (fun state : opt.facts.CheckRun × Usize => state.1.defs_all = before.defs_all ∧
      state.1.facts.exec = before.facts.exec ∧
      valueClaim state.1.facts.vals queryFn queryVal = valueClaim before.facts.vals queryFn queryVal)
    (fun run => valueClaim run.facts.vals queryFn queryVal = valueClaim before.facts.vals queryFn queryVal)
    ?_ _ ⟨rfl, rfl, rfl⟩ _ cleared
  rintro ⟨state, fi⟩ ⟨sameDefs, sameExec, sameValue⟩
  change state.facts.exec = before.facts.exec at sameExec
  constructor
  · intro result stopped
    simp only [opt.facts.CheckRun.finish_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact sameValue
  · intro next step
    simp only [opt.facts.CheckRun.finish_loop1.body] at step
    split at step
    · obtain ⟨current, table, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, cleaned, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      obtain ⟨exec, value⟩ := cleanup_preserves_value cleaned
        (queryFn := queryFn) (queryVal := queryVal) (fun same => by
          obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ table
          have found : state.defs_all.val[fi.val]? = some current :=
            List.getElem?_eq_some_iff.mpr ⟨inside, atIndex.symm⟩
          rw [sameDefs, same, row] at found
          cases Option.some.inj found
          simpa only [ExecutableDefinition, Exec, sameExec] using keepDefinition)
      exact ⟨sameDefs, exec.trans sameExec, value.trans sameValue⟩
    · cases Result.ok_injective step

/-- The returned facts use the accepted, executable-block and return claims of
the exhausted worklist. Cleanup preserves individual claims with executable
definitions in its actual definition table. -/
theorem check_final_claims {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {facts : opt.facts.Facts} (checked : opt.facts.check p w = ok facts) :
    ∃ (start exhausted : opt.facts.CheckRun),
      opt.facts.CheckRun.finish_loop0 start p true = ok exhausted ∧
      exhausted.wl.queue.val.length ≤ exhausted.wl.head.val ∧
      facts.accepted = exhausted.facts.accepted ∧ facts.exec = exhausted.facts.exec ∧
      facts.rets = exhausted.facts.rets ∧
      ∀ (fi v : Nat) defs, exhausted.defs_all.val[fi]? = some defs →
        ExecutableDefinition exhausted.facts fi (alloc.vec.Vec.deref defs) v →
        valueClaim facts.vals fi v = valueClaim exhausted.facts.vals fi v := by
  simp only [opt.facts.check] at checked
  obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
  obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
  obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
  obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
  obtain ⟨_, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
  obtain ⟨start, _, checked⟩ := (bind_eq_ok _ _ _).mp checked
  simp only [opt.facts.CheckRun.finish] at checked
  obtain ⟨exhausted, drained, checked⟩ := (bind_eq_ok _ _ _).mp checked
  obtain ⟨_, cleaned, checked⟩ := (bind_eq_ok _ _ _).mp checked
  cases Result.ok_injective checked
  obtain ⟨accepted, exec, rets⟩ := finish_cleanup_claims cleaned
  exact ⟨start, exhausted, drained, finish_queue_exhausted drained, accepted, exec, rets,
    fun _ _ _ row executable => finish_preserves_executable_value cleaned row executable⟩

end BeamcProofs.Opt.Extracted.FactValidation
