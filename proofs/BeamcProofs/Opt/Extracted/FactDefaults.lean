import BeamcProofs.Opt.Extracted.FactDowngrade
import BeamcProofs.Opt.FactsCheckSound

namespace BeamcProofs.Opt.Extracted.FactDefaults

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem clear_spec insert_spec)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open FactDowngrade (downgrade_other other_row)

private abbrev ValRow := alloc.vec.Vec witness.ValFact

/-- A rejected row carries only the default value fact. The checker's reads
fall back to this same fact when a value is missing. -/
def DefaultValues (facts : opt.facts.Facts) : Prop :=
  ∀ fi, bmem facts.accepted fi = false →
    ∀ row : ValRow, facts.vals.val[fi]? = some row → ∀ v ∈ row.val, v = .Any

private theorem reset_vals {facts : opt.facts.Facts} {target : Usize}
    {vals rets : alloc.vec.Vec ValRow} {exec : alloc.vec.Vec opt.util.BitSet}
    {accepted : opt.util.BitSet}
    (ran : opt.facts.Facts.downgrade_loop0 facts target 0#usize = ok (vals, rets, exec, accepted)) :
    accepted = facts.accepted ∧
      ∀ row : ValRow, vals.val[target.val]? = some row → ∀ v ∈ row.val, v = .Any := by
  unfold opt.facts.Facts.downgrade_loop0 at ran
  refine loop_partial _
    (fun s : opt.facts.Facts × Usize => s.1.accepted = facts.accepted ∧
      ∀ row : ValRow, s.1.vals.val[target.val]? = some row →
        ∀ i, i < s.2.val → ∀ v, row.val[i]? = some v → v = .Any)
    (fun out => out.2.2.2 = facts.accepted ∧
      ∀ row : ValRow, out.1.val[target.val]? = some row → ∀ v ∈ row.val, v = .Any)
    ?_ _ ⟨rfl, by intro row found i bound; simp at bound⟩ _ ran
  rintro ⟨current, cursor⟩ ⟨same, prior⟩
  constructor
  · intro output stopped
    simp only [opt.facts.Facts.downgrade_loop0.body] at stopped
    obtain ⟨read, got, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i outside
      cases Result.ok_injective stopped
      obtain ⟨inside, atTarget⟩ := vidx_ok _ _ _ got
      refine ⟨same, fun row found v stored => ?_⟩
      rw [List.getElem?_eq_getElem inside, ← atTarget] at found
      have exhausted : read.val.length ≤ cursor.val := by simpa using outside
      cases Option.some.inj found
      obtain ⟨i, index, atValue⟩ := List.mem_iff_getElem.mp stored
      exact prior read (List.getElem?_eq_some_iff.mpr ⟨inside, atTarget.symm⟩)
        i (show i < cursor.val by omega) v (List.getElem?_eq_some_iff.mpr ⟨index, atValue⟩)
  · rintro ⟨after, next⟩ advanced
    simp only [opt.facts.Facts.downgrade_loop0.body] at advanced
    obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
    split at advanced
    · obtain ⟨⟨row, _⟩, rowRead, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, cellRead, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, moved, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨range, readAt, rfl⟩ := vidx_mut_ok _ _ _ _ rowRead
      obtain ⟨cell, _, rfl⟩ := vidx_mut_ok _ _ _ _ cellRead
      refine ⟨same, fun actual found i bound v stored => ?_⟩
      change (current.vals.set target (row.set cursor .Any)).val[target.val]? = some actual at found
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self range] at found
      cases Option.some.inj found
      change i < next.val at bound
      have nextVal := add1_ok _ _ moved
      rw [alloc.vec.Vec.set_val_eq] at stored
      by_cases here : i = cursor.val
      · subst i
        rw [List.getElem?_set_self cell] at stored
        exact (Option.some.inj stored).symm
      · rw [List.getElem?_set_ne (Ne.symm here)] at stored
        exact prior row (List.getElem?_eq_some_iff.mpr ⟨range, readAt.symm⟩)
          i (show i < cursor.val by omega) v stored
    · cases Result.ok_injective advanced

/-- Downgrade clears acceptance and resets every value in its target row. -/
theorem downgrade_target_defaults {p : ssa.SsaProgram} {before after : opt.facts.Facts} {target : Usize}
    (ran : opt.facts.Facts.downgrade before p target = ok after) :
    bmem after.accepted target.val = false ∧
      ∀ row : ValRow, after.vals.val[target.val]? = some row → ∀ v ∈ row.val, v = .Any := by
  simp only [opt.facts.Facts.downgrade] at ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _, _, flags⟩, clearedVals, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨nextFlags, changed, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨_, cleared, bits⟩ := clear_spec flags target
  have rejected : bmem nextFlags target.val = false := by
    rw [Result.ok_injective (changed.symm.trans cleared), bits]
    simp
  exact ⟨rejected, (reset_vals clearedVals).2⟩

theorem downgrade_defaults {p : ssa.SsaProgram} {before after : opt.facts.Facts} {target : Usize}
    (defaults : DefaultValues before)
    (ran : opt.facts.Facts.downgrade before p target = ok after) :
    bmem after.accepted target.val = false ∧ DefaultValues after := by
  obtain ⟨rejected, reset⟩ := downgrade_target_defaults ran
  refine ⟨rejected, fun fi notAccepted row found v item => ?_⟩
  by_cases same : fi = target.val
  · subst fi
    exact reset row found v item
  · obtain ⟨values, _, _, accepted⟩ := downgrade_other ran (Ne.symm same)
    exact defaults fi (accepted.trans notAccepted) row (values.trans found) v item

/-- Every installed value starts with the unrestricted claim. -/
theorem all_any_values {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    (ran : opt.facts.Facts.all_any p = ok facts) :
    ∀ row ∈ facts.vals.val, ∀ v ∈ row.val, v = .Any := by
  simp only [opt.facts.Facts.all_any] at ran
  obtain ⟨⟨_, _, _⟩, populated, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  unfold opt.facts.Facts.all_any_loop0 at populated
  have allDefault := loop_partial _
    (fun (state : alloc.vec.Vec ValRow × alloc.vec.Vec ValRow × alloc.vec.Vec opt.util.BitSet × Usize) =>
      ∀ row ∈ state.1.val, ∀ v ∈ row.val, v = .Any)
    (fun out => ∀ row ∈ out.1.val, ∀ v ∈ row.val, v = .Any)
    (by
      rintro ⟨vals, rets, exec, cursor⟩ prior
      constructor
      · intro out stopped
        simp only [opt.facts.Facts.all_any_loop0.body] at stopped
        split at stopped
        · simp [bind_eq_ok] at stopped
        · cases Result.ok_injective stopped
          exact prior
      · rintro ⟨valsNext, retsNext, execNext, next⟩ advanced
        simp only [opt.facts.Facts.all_any_loop0.body] at advanced
        split at advanced
        · obtain ⟨f, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨newRow, resized, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, pushed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          cases Result.ok_injective advanced
          have spec := alloc.vec.Vec.resize_spec witness.ValFact.Insts.CoreCloneClone
            (alloc.vec.Vec.new witness.ValFact) f.val_types.len .Any rfl
          rw [resized] at spec
          have content : newRow.val = List.replicate f.val_types.val.length witness.ValFact.Any := by
            simpa [List.resize] using (WP.spec_ok newRow).mp spec
          intro row found v stored
          change row ∈ valsNext.val at found
          rw [push_ok _ _ _ pushed, List.mem_append, List.mem_singleton] at found
          rcases found with before | rfl
          · exact prior row before v stored
          · rw [content] at stored
            exact List.eq_of_mem_replicate stored
        · cases Result.ok_injective advanced)
    _ (by simp [alloc.vec.Vec.with_capacity]) _ populated
  exact allDefault

private theorem initialization {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    (ran : opt.facts.Facts.all_any p = ok facts) : DefaultValues facts :=
  fun _ _ row read => all_any_values ran row (List.mem_of_getElem? read)

private theorem writes_preserve {before after : opt.facts.Facts} {fi : Usize}
    {claim : witness.FuncFactsWitness}
    (initial : DefaultValues before)
    (ran : (do
      let vals ← alloc.vec.CloneVec.clone witness.ValFact.Insts.CoreCloneClone claim.vals
      let (_, putVals) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ValRow) before.vals fi
      let rets ← alloc.vec.CloneVec.clone witness.ValFact.Insts.CoreCloneClone claim.rets
      let (_, putRets) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice ValRow) before.rets fi
      let (_, accepted) ← before.accepted.insert fi
      ok { before with vals := putVals vals, rets := putRets rets, accepted }) = ok after) :
    DefaultValues after := by
  obtain ⟨vals, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, putVals, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, nextFlags⟩, putBit, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨_, actual, stored⟩ := insert_spec before.accepted fi
  intro other rejected row found
  change bmem nextFlags other = false at rejected
  rw [(Prod.mk.inj (Result.ok_injective (putBit.symm.trans actual))).2, stored] at rejected
  have distinct : other ≠ fi.val := by
    intro same
    simp [same] at rejected
  have unchanged : bmem before.accepted other = false := by
    simpa [distinct] using rejected
  exact initial other unchanged row ((other_row (replacement := vals) putVals (Ne.symm distinct)).symm.trans found)

set_option maxHeartbeats 800000 in
private theorem install_claim_defaults {before after : opt.facts.Facts} {fi : Usize}
    {f : ssa.SsaFunction} {claim : witness.FuncFactsWitness} {exported : opt.util.BitSet}
    (initial : DefaultValues before)
    (ran : opt.facts.install_claim f claim exported fi before = ok after) :
    DefaultValues after := by
  unfold opt.facts.install_claim at ran
  -- Validation branches either return the old table or perform the same install.
  repeat first
    | solve
      | exact writes_preserve (fi := fi) (claim := claim) initial ran
      | change ok before = ok after at ran
        cases Result.ok_injective ran
        exact initial
    | split at ran
    | obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran

private theorem install_seen {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {exported seen dup dupNext : opt.util.BitSet} {start final : opt.facts.Facts}
    {Invariant : opt.facts.Facts → Prop}
    (step : ∀ {f : ssa.SsaFunction} {i : Usize} {claim : witness.FuncFactsWitness} {before after},
      p.functions.val[i.val]? = some f → Invariant before →
      opt.facts.install_claim f claim exported i before = ok after → Invariant after)
    (initial : Invariant start)
    (ran : opt.facts.install_loop0 p.functions w exported p.functions.len start seen dup 0#usize =
      ok (final, dupNext)) : Invariant final := by
  unfold opt.facts.install_loop0 at ran
  refine loop_partial _ (fun (s : opt.facts.Facts × opt.util.BitSet × opt.util.BitSet × Usize) => Invariant s.1)
    (fun result => Invariant result.1) ?_ _ initial _ ran
  rintro ⟨state, seen, dup, cursor⟩ prior
  constructor
  · intro out stopped
    simp only [opt.facts.install_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok, lift, bind_ok] at stopped
    · cases Result.ok_injective stopped
      exact prior
  · rintro ⟨next, _, _, _⟩ advanced
    simp only [opt.facts.install_loop0.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      simp only [lift, bind_ok] at advanced
      obtain ⟨⟨_, _, _⟩, inserted, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      split at inserted
      · obtain ⟨⟨_, _⟩, ins, inserted⟩ := (bind_eq_ok _ _ _).mp inserted
        obtain ⟨⟨_, _⟩, result, inserted⟩ := (bind_eq_ok _ _ _).mp inserted
        cases Result.ok_injective inserted
        split at result
        · obtain ⟨f, read, result⟩ := (bind_eq_ok _ _ _).mp result
          obtain ⟨_, installed, result⟩ := (bind_eq_ok _ _ _).mp result
          cases Result.ok_injective result
          obtain ⟨inside, loaded⟩ := vidx_ok _ _ _ read
          exact step (List.getElem?_eq_some_iff.mpr ⟨inside, loaded.symm⟩) prior installed
        · obtain ⟨⟨_, _⟩, _, result⟩ := (bind_eq_ok _ _ _).mp result
          cases Result.ok_injective result
          exact prior
      · cases Result.ok_injective inserted
        exact prior
    · cases Result.ok_injective advanced

private theorem discard_duplicates {p : ssa.SsaProgram} {dup : opt.util.BitSet}
    {start final : opt.facts.Facts} {Invariant : opt.facts.Facts → Prop}
    (step : ∀ {before after} {target : Usize},
      opt.facts.Facts.downgrade before p target = ok after → Invariant before → Invariant after)
    (initial : Invariant start)
    (ran : opt.facts.install_loop1 p.atom_table p.functions p.exports p.literals p.on_load p.records
      p.functions.len start dup 0#usize = ok final) : Invariant final := by
  unfold opt.facts.install_loop1 at ran
  refine loop_partial _ (fun (s : opt.facts.Facts × Usize) => Invariant s.1)
    Invariant ?_ _ initial _ ran
  rintro ⟨state, cursor⟩ prior
  constructor
  · intro out stopped
    simp only [opt.facts.install_loop1.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact prior
  · rintro ⟨next, index⟩ advanced
    simp only [opt.facts.install_loop1.body] at advanced
    split at advanced
    · obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, installed, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      split at installed
      · exact step installed prior
      · cases Result.ok_injective installed
        exact prior
    · cases Result.ok_injective advanced

/-- The same production installation traversal preserves any invariant
preserved by initialization, witness installation, and duplicate rejection. -/
theorem install_preserves {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {info : opt.facts.CallInfo} {facts : opt.facts.Facts} {Invariant : opt.facts.Facts → Prop}
    (initial : ∀ {start}, opt.facts.Facts.all_any p = ok start → Invariant start)
    (install : ∀ {f : ssa.SsaFunction} {i : Usize} {claim : witness.FuncFactsWitness} {before after},
      p.functions.val[i.val]? = some f → Invariant before →
      opt.facts.install_claim f claim info.roots i before = ok after → Invariant after)
    (downgrade : ∀ {before after} {target : Usize},
      opt.facts.Facts.downgrade before p target = ok after → Invariant before → Invariant after)
    (ran : opt.facts.check_install_with p w info = ok facts) : Invariant facts := by
  simp only [opt.facts.check_install_with, opt.facts.install] at ran
  obtain ⟨_, ranAny, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, loaded, ran⟩ := (bind_eq_ok _ _ _).mp ran
  exact discard_duplicates downgrade (install_seen install (initial ranAny) loaded) ran

theorem installed_defaults {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {info : opt.facts.CallInfo} {facts : opt.facts.Facts}
    (ran : opt.facts.check_install_with p w info = ok facts) : DefaultValues facts :=
  install_preserves initialization (fun _ prior loaded => install_claim_defaults prior loaded)
    (fun loaded prior => (downgrade_defaults prior loaded).2) ran

end BeamcProofs.Opt.Extracted.FactDefaults
