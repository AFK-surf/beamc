import BeamcProofs.Opt.Extracted.FactDefaults
import BeamcProofs.Opt.Extracted.FactSoundness
import BeamcProofs.Opt.FullPassSound.Fold.FactRanges

namespace BeamcProofs.Opt.Extracted.FactRows

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcCore.Opt.InterfProofs (bmem insert_spec)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok vidx_ok)
open FullPassSound.Fold (FactWellFormed FactRowsWellFormed clone_vector production_fact_well_formed)

private abbrev Table := alloc.vec.Vec witness.ValFact
private abbrev Tables := alloc.vec.Vec Table
private abbrev BitRows := alloc.vec.Vec opt.util.BitSet

private def RowRange (table : Table) : Prop :=
  ∀ fact ∈ table.val, FactWellFormed fact

private structure RowData (f : ssa.SsaFunction) (vals rets : Table)
    (exec : opt.util.BitSet) (accepted : Bool) : Prop where
  valsLength : vals.val.length = f.val_types.val.length
  valsRange : RowRange vals
  retsRange : RowRange rets
  defaultReturns : accepted = false → ∀ fact ∈ rets.val, fact = .Any
  defaultExec : accepted = false → ∀ b < f.blocks.val.length, bmem exec b = true

private def RowAt (vals rets : Tables) (exec : BitRows) (accepted : Nat → Bool)
    (i : Nat) (f : ssa.SsaFunction) : Prop :=
  ∃ v r b, vals.val[i]? = some v ∧ rets.val[i]? = some r ∧ exec.val[i]? = some b ∧
    RowData f v r b (accepted i)

/-- The installed table supplies a complete row for each function. A
rejected row retains unrestricted returns and marks every block. -/
structure Rows (p : ssa.SsaProgram) (facts : opt.facts.Facts) : Prop where
  valsLength : facts.vals.val.length = p.functions.val.length
  retsLength : facts.rets.val.length = p.functions.val.length
  atFunction : ∀ {i f}, p.functions.val[i]? = some f →
    RowAt facts.vals facts.rets facts.exec (bmem facts.accepted) i f

theorem Rows.value_row {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    (rows : Rows p facts) {i : Nat} {f : ssa.SsaFunction}
    (found : p.functions.val[i]? = some f) :
    ∃ vals : Table, facts.vals.val[i]? = some vals ∧ vals.val.length = f.val_types.val.length := by
  obtain ⟨v, _, _, stored, _, _, data⟩ := rows.atFunction found
  exact ⟨v, stored, data.valsLength⟩

theorem Rows.ranges {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    (rows : Rows p facts) : FactRowsWellFormed facts.vals ∧ FactRowsWellFormed facts.rets := by
  constructor
  all_goals
    intro i j table fact stored read
    have inside := (List.getElem?_eq_some_iff.mp stored).1
  · rw [rows.valsLength] at inside
    obtain ⟨v, _, _, found, _, _, data⟩ := rows.atFunction
      (List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩)
    cases Option.some.inj (found.symm.trans stored)
    exact data.valsRange fact (List.mem_of_getElem? read)
  · rw [rows.retsLength] at inside
    obtain ⟨_, r, _, _, found, _, data⟩ := rows.atFunction
      (List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩)
    cases Option.some.inj (found.symm.trans stored)
    exact data.retsRange fact (List.mem_of_getElem? read)

theorem Rows.rejected {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    (rows : Rows p facts) {i : Nat} {f : ssa.SsaFunction}
    (found : p.functions.val[i]? = some f) (rejected : bmem facts.accepted i = false) :
    (∀ fact ∈ FactsCheckProofs.retsOf facts i, fact = .Any) ∧
    ∀ row < f.blocks.val.length, FactsCheckProofs.Exec facts i row := by
  obtain ⟨_, r, b, _, rets, exec, data⟩ := rows.atFunction found
  refine ⟨?_, fun row inside => ⟨b, exec, data.defaultExec rejected row inside⟩⟩
  simpa only [FactsCheckProofs.retsOf, rets, Option.map_some, Option.getD_some] using
    data.defaultReturns rejected

private theorem mark_blocks {blocks : alloc.vec.Vec ssa.SsaBlock} {before after : opt.util.BitSet}
    (ran : opt.facts.Facts.all_any_loop0_loop0 blocks before 0#usize = ok after) :
    ∀ row < blocks.val.length, bmem after row = true := by
  unfold opt.facts.Facts.all_any_loop0_loop0 at ran
  refine loop_partial _
    (fun s : opt.util.BitSet × Usize => ∀ row < s.2.val, bmem s.1 row = true)
    (fun bits => ∀ row < blocks.val.length, bmem bits row = true)
    ?_ _ (by simp) _ ran
  rintro ⟨bits, cursor⟩ prior
  change ∀ row < cursor.val, bmem bits row = true at prior
  constructor
  · intro out stopped
    simp only [opt.facts.Facts.all_any_loop0_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i done
      cases Result.ok_injective stopped
      intro row inside
      apply prior
      have bound : blocks.val.length ≤ cursor.val := by simpa using done
      omega
  · rintro ⟨bits', cursor'⟩ advanced
    simp only [opt.facts.Facts.all_any_loop0_loop0.body] at advanced
    split at advanced
    · obtain ⟨⟨_, updated⟩, put, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨next, step, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨canonical, actual, bitsAt⟩ := insert_spec bits cursor
      cases (Prod.mk.inj (Result.ok_injective (put.symm.trans actual))).2
      intro row inside
      change row < cursor'.val at inside
      rw [bitsAt]
      by_cases current : row = cursor.val
      · simp [current]
      · have grew := add1_ok _ _ step
        simp [prior row (by omega), current]
    · cases Result.ok_injective advanced

private theorem resize_any {n : Usize} {row : Table}
    (ran : alloc.vec.Vec.resize witness.ValFact.Insts.CoreCloneClone
      (alloc.vec.Vec.new witness.ValFact) n .Any = ok row) :
    row.val = List.replicate n.val witness.ValFact.Any := by
  have spec := alloc.vec.Vec.resize_spec witness.ValFact.Insts.CoreCloneClone
    (alloc.vec.Vec.new witness.ValFact) n .Any rfl
  rw [ran] at spec
  simpa [List.resize] using (WP.spec_ok row).mp spec

private def InitialPrefix (functions : alloc.vec.Vec ssa.SsaFunction)
    (vals rets : Tables) (exec : BitRows) (endIndex : Nat) : Prop :=
  endIndex ≤ functions.val.length ∧
    vals.val.length = endIndex ∧ rets.val.length = endIndex ∧ exec.val.length = endIndex ∧
    ∀ {i f}, i < endIndex → functions.val[i]? = some f →
      RowAt vals rets exec (fun _ => false) i f

private theorem initial_prefix {functions : alloc.vec.Vec ssa.SsaFunction}
    {startVals startRets vals rets : Tables} {startExec exec : BitRows}
    (initial : InitialPrefix functions startVals startRets startExec 0)
    (ran : opt.facts.Facts.all_any_loop0 functions startVals startRets startExec 0#usize =
      ok (vals, rets, exec)) : InitialPrefix functions vals rets exec functions.val.length := by
  unfold opt.facts.Facts.all_any_loop0 at ran
  refine loop_partial _
    (fun s : Tables × Tables × BitRows × Usize => InitialPrefix functions s.1 s.2.1 s.2.2.1 s.2.2.2.val)
    (fun out : Tables × Tables × BitRows => InitialPrefix functions out.1 out.2.1 out.2.2 functions.val.length)
    ?_ _ initial _ ran
  rintro ⟨oldVals, oldRets, oldExec, cursor⟩ ⟨cursorFits, valsLength, retsLength, execLength, rows⟩
  constructor
  · intro out stopped
    simp only [opt.facts.Facts.all_any_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i done
      cases Result.ok_injective stopped
      have bound : functions.val.length ≤ cursor.val := by simpa using done
      have exactLength := Nat.le_antisymm cursorFits bound
      exact exactLength ▸ ⟨cursorFits, valsLength, retsLength, execLength, rows⟩
  · rintro ⟨newVals, newRets, newExec, next⟩ advanced
    simp only [opt.facts.Facts.all_any_loop0.body] at advanced
    split at advanced
    · rename_i more
      obtain ⟨f, loaded, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨valueRow, madeVals, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, putVals, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨returnRow, madeRets, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, putRets, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨bits, filled, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, putBits, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, stepped, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      have grew := add1_ok _ _ stepped
      have values := push_ok _ _ _ putVals
      have returns := push_ok _ _ _ putRets
      have mask := push_ok _ _ _ putBits
      have moreRows : cursor.val < functions.val.length := by simpa using more
      refine ⟨by simpa [grew] using Nat.succ_le_of_lt moreRows, by rw [values]; simp [valsLength, grew],
        by rw [returns]; simp [retsLength, grew], by rw [mask]; simp [execLength, grew], ?_⟩
      intro i fn prior located
      change i < next.val at prior
      unfold RowAt
      rw [values, returns, mask]
      by_cases atEnd : i = cursor.val
      · subst i
        obtain ⟨inside, atInput⟩ := vidx_ok _ _ _ loaded
        have indexed : functions.val[cursor.val]? = some f :=
          List.getElem?_eq_some_iff.mpr ⟨inside, atInput.symm⟩
        cases Option.some.inj (indexed.symm.trans located)
        refine ⟨valueRow, returnRow, bits, ?_, ?_, ?_, ?_⟩
        · simp [valsLength]
        · simp [retsLength]
        · simp [execLength]
        · refine ⟨by simp [resize_any madeVals], ?_, ?_, ?_, fun _ => mark_blocks filled⟩
          · intro fact mem
            rw [resize_any madeVals] at mem
            cases List.eq_of_mem_replicate mem
            trivial
          · intro fact mem
            rw [resize_any madeRets] at mem
            cases List.eq_of_mem_replicate mem
            trivial
          · intro _ fact mem
            rw [resize_any madeRets] at mem
            exact List.eq_of_mem_replicate mem
      · have earlier : i < cursor.val := by omega
        simp only [List.getElem?_append, valsLength, retsLength, execLength, earlier, ite_true]
        exact rows earlier located
    · cases Result.ok_injective advanced

private theorem all_any {p : ssa.SsaProgram} {facts : opt.facts.Facts}
    (ran : opt.facts.Facts.all_any p = ok facts) : Rows p facts := by
  unfold opt.facts.Facts.all_any at ran
  obtain ⟨⟨vals, rets, exec⟩, rows, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨accepted, loaded, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨_, make, clear⟩ := InterfProofs.new_spec p.functions.len
  cases Result.ok_injective (loaded.symm.trans make)
  obtain ⟨_, valsLength, retsLength, _, all⟩ := initial_prefix (by
    simp [InitialPrefix, alloc.vec.Vec.with_capacity]) rows
  refine ⟨valsLength, retsLength, fun {i f} found => ?_⟩
  have known := all (List.getElem?_eq_some_iff.mp found).1 found
  simpa only [RowAt, clear] using known

private structure TableSizes (after before : Tables) : Prop where
  length_eq : after.val.length = before.val.length
  row_eq : ∀ i : Nat, (after.val[i]?).map (fun r => r.val.length) =
    (before.val[i]?).map (fun r => r.val.length)

private theorem TableSizes.refl (table : Tables) : TableSizes table table :=
  ⟨rfl, fun _ => rfl⟩

private theorem TableSizes.trans {a b c : Tables}
    (step : TableSizes a b) (prior : TableSizes b c) : TableSizes a c :=
  ⟨step.length_eq.trans prior.length_eq, fun i => (step.row_eq i).trans (prior.row_eq i)⟩

private theorem TableSizes.exists_row {after before : Tables}
    (same : TableSizes after before) {i : Nat} {row : Table}
    (found : before.val[i]? = some row) :
    ∃ next : Table, after.val[i]? = some next ∧ next.val.length = row.val.length := by
  have lengths := same.row_eq i
  rw [found] at lengths
  cases actual : after.val[i]? with
  | none => simp [actual] at lengths
  | some next => exact ⟨next, rfl, Option.some.inj (by simpa only [actual, Option.map_some] using lengths)⟩

private theorem set_cell_sizes {rows : Tables} {i j : Usize} {row : Table}
    (inside : i.val < rows.val.length) (read : rows.val[i.val] = row) :
    TableSizes (rows.set i (row.set j .Any)) rows := by
  constructor
  · simp [alloc.vec.Vec.set_val_eq]
  · intro k
    rw [alloc.vec.Vec.set_val_eq]
    by_cases same : k = i.val
    · subst k
      rw [List.getElem?_set_self inside, List.getElem?_eq_getElem inside, read]
      simp [alloc.vec.Vec.set_val_eq]
    · rw [List.getElem?_set_ne (Ne.symm same)]

private theorem reset_value_sizes {before : opt.facts.Facts} {i : Usize}
    {vals rets : Tables} {exec : BitRows} {accepted : opt.util.BitSet}
    (ran : opt.facts.Facts.downgrade_loop0 before i 0#usize = ok (vals, rets, exec, accepted)) :
    TableSizes vals before.vals ∧ rets = before.rets ∧ exec = before.exec := by
  unfold opt.facts.Facts.downgrade_loop0 at ran
  refine loop_partial _
    (fun s : opt.facts.Facts × Usize =>
      TableSizes s.1.vals before.vals ∧ s.1.rets = before.rets ∧ s.1.exec = before.exec)
    (fun out : Tables × Tables × BitRows × opt.util.BitSet =>
      TableSizes out.1 before.vals ∧ out.2.1 = before.rets ∧ out.2.2.1 = before.exec)
    ?_ _ ⟨.refl _, rfl, rfl⟩ _ ran
  rintro ⟨current, cursor⟩ ⟨sizes, returns, exec⟩
  constructor
  · intro out stopped
    simp only [opt.facts.Facts.downgrade_loop0.body] at stopped
    obtain ⟨_, _, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact ⟨sizes, returns, exec⟩
  · intro out advanced
    simp only [opt.facts.Facts.downgrade_loop0.body] at advanced
    obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
    split at advanced
    · obtain ⟨⟨row, _⟩, read, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, cell, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨inside, atRow, rfl⟩ := vidx_mut_ok _ _ _ _ read
      obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ cell
      exact ⟨(set_cell_sizes inside atRow.symm).trans sizes, returns, exec⟩
    · cases Result.ok_injective advanced

private theorem reset_returns {before after : Tables} {i : Usize}
    (ran : opt.facts.Facts.downgrade_loop1 before i 0#usize = ok after) :
    TableSizes after before ∧
    ∀ {row : Table}, after.val[i.val]? = some row → ∀ fact ∈ row.val, fact = .Any := by
  unfold opt.facts.Facts.downgrade_loop1 at ran
  refine loop_partial _
    (fun s : Tables × Usize => TableSizes s.1 before ∧
      ∀ {row : Table}, s.1.val[i.val]? = some row →
        ∀ j < s.2.val, ∀ {fact : witness.ValFact}, row.val[j]? = some fact → fact = .Any)
    (fun out : Tables => TableSizes out before ∧
      ∀ {row : Table}, out.val[i.val]? = some row → ∀ fact ∈ row.val, fact = .Any)
    ?_ _ ⟨.refl _, by intro row found j bound; simp at bound⟩ _ ran
  rintro ⟨rets, cursor⟩ ⟨sizes, prior⟩
  change ∀ {row : Table}, rets.val[i.val]? = some row →
    ∀ j < cursor.val, ∀ {fact : witness.ValFact}, row.val[j]? = some fact → fact = .Any at prior
  constructor
  · intro out stopped
    simp only [opt.facts.Facts.downgrade_loop1.body] at stopped
    obtain ⟨row, read, stopped⟩ := (bind_eq_ok _ _ _).mp stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · rename_i done
      cases Result.ok_injective stopped
      refine ⟨sizes, ?_⟩
      intro actual stored fact member
      obtain ⟨inside, loaded⟩ := vidx_ok _ _ _ read
      have canonical : rets.val[i.val]? = some row :=
        List.getElem?_eq_some_iff.mpr ⟨inside, loaded.symm⟩
      cases Option.some.inj (canonical.symm.trans stored)
      obtain ⟨j, inRow, found⟩ := List.mem_iff_getElem.mp member
      have limit : row.val.length ≤ cursor.val := by simpa using done
      exact prior canonical j (by omega) (List.getElem?_eq_some_iff.mpr ⟨inRow, found⟩)
  · rintro ⟨out, next⟩ advanced
    simp only [opt.facts.Facts.downgrade_loop1.body] at advanced
    obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
    split at advanced
    · obtain ⟨⟨row, _⟩, rowRead, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨⟨_, _⟩, cellRead, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, step, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      obtain ⟨inside, loaded, rfl⟩ := vidx_mut_ok _ _ _ _ rowRead
      obtain ⟨cell, _, rfl⟩ := vidx_mut_ok _ _ _ _ cellRead
      refine ⟨(set_cell_sizes inside loaded.symm).trans sizes, ?_⟩
      intro actual stored j earlier fact found
      change (rets.set i (row.set cursor .Any)).val[i.val]? = some actual at stored
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside] at stored
      cases Option.some.inj stored
      change j < next.val at earlier
      have grown := add1_ok _ _ step
      rw [alloc.vec.Vec.set_val_eq] at found
      by_cases current : j = cursor.val
      · subst j
        rw [List.getElem?_set_self cell] at found
        exact (Option.some.inj found).symm
      · rw [List.getElem?_set_ne (Ne.symm current)] at found
        exact prior (List.getElem?_eq_some_iff.mpr ⟨inside, loaded.symm⟩) j (by omega) found
    · cases Result.ok_injective advanced

private theorem downgrade {p : ssa.SsaProgram} {before after : opt.facts.Facts} {i : Usize}
    (ran : opt.facts.Facts.downgrade before p i = ok after) (prior : Rows p before) : Rows p after := by
  have transition := ran
  obtain ⟨_, allAny⟩ := FactDefaults.downgrade_target_defaults ran
  simp only [opt.facts.Facts.downgrade] at transition
  obtain ⟨source, sourceRead, transition⟩ := (bind_eq_ok _ _ _).mp transition
  obtain ⟨⟨vals, rets, exec, accepted⟩, rewriteVals, transition⟩ := (bind_eq_ok _ _ _).mp transition
  obtain ⟨newRets, rewriteRets, transition⟩ := (bind_eq_ok _ _ _).mp transition
  obtain ⟨_, _, transition⟩ := (bind_eq_ok _ _ _).mp transition
  obtain ⟨mask, filled, transition⟩ := (bind_eq_ok _ _ _).mp transition
  obtain ⟨⟨_, putExec⟩, written, transition⟩ := (bind_eq_ok _ _ _).mp transition
  obtain ⟨cleared, _, transition⟩ := (bind_eq_ok _ _ _).mp transition
  change ok { vals := vals, rets := newRets, exec := putExec mask, accepted := cleared } = ok after at transition
  obtain ⟨valSizes, sameRets, _⟩ := reset_value_sizes rewriteVals
  obtain ⟨originalRetSizes, defaults⟩ := reset_returns rewriteRets
  have retSizes : TableSizes newRets before.rets := sameRets ▸ originalRetSizes
  cases Result.ok_injective transition
  refine ⟨valSizes.length_eq.trans prior.valsLength, retSizes.length_eq.trans prior.retsLength, ?_⟩
  intro j f functionAt
  obtain ⟨oldV, oldR, oldBits, vRead, rRead, bRead, data⟩ := prior.atFunction functionAt
  by_cases here : j = i.val
  · subst j
    obtain ⟨v, vAt, vSize⟩ := valSizes.exists_row vRead
    obtain ⟨r, rAt, _⟩ := retSizes.exists_row rRead
    obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ written
    refine ⟨v, r, mask, vAt, rAt, ?_, vSize.trans data.valsLength, ?_, ?_, fun _ => defaults rAt, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
    · intro fact member
      cases allAny v vAt fact member
      trivial
    · intro fact member
      cases defaults rAt fact member
      trivial
    · intro _
      have located := vidx_ok _ _ _ sourceRead
      have same := Option.some.inj
        ((List.getElem?_eq_some_iff.mpr ⟨located.1, located.2.symm⟩).symm.trans functionAt)
      cases same
      exact mark_blocks filled
  · obtain ⟨v, r, b, a⟩ := FactDowngrade.downgrade_other ran (Ne.symm here)
    exact ⟨oldV, oldR, oldBits, v.symm.trans vRead, r.symm.trans rRead, b.symm.trans bRead, a ▸ data⟩

private theorem validated_range {row : Table} {start : Bool}
    (ran : opt.facts.install_claim_loop0 row start 0#usize = ok true) :
    start = true ∧ RowRange row := by
  unfold opt.facts.install_claim_loop0 at ran
  have result := loop_partial _
    (fun s : Bool × Usize => s.1 = true → start = true ∧
      ∀ j < s.2.val, ∀ {fact : witness.ValFact}, row.val[j]? = some fact → FactWellFormed fact)
    (fun out : Bool => out = true → start = true ∧ RowRange row)
    ?_ (start, 0#usize) (by intro good; exact ⟨good, by simp⟩) true ran
  · exact result rfl
  · rintro ⟨status, cursor⟩ prior
    change status = true → start = true ∧
      ∀ j < cursor.val, ∀ {fact : witness.ValFact}, row.val[j]? = some fact → FactWellFormed fact at prior
    constructor
    · intro out stopped passed
      simp only [opt.facts.install_claim_loop0.body] at stopped
      split at stopped
      · rename_i good
        split at stopped
        · simp [bind_eq_ok] at stopped
        · rename_i finished
          obtain ⟨init, previous⟩ := prior good
          refine ⟨init, ?_⟩
          intro fact member
          obtain ⟨j, inside, atIndex⟩ := List.mem_iff_getElem.mp member
          have limit : row.val.length ≤ cursor.val := by simpa using finished
          exact previous j (by omega) (List.getElem?_eq_some_iff.mpr ⟨inside, atIndex⟩)
      · rename_i bad
        cases Result.ok_injective stopped
        exact (bad passed).elim
    · rintro ⟨nextStatus, next⟩ advanced passed
      simp only [opt.facts.install_claim_loop0.body] at advanced
      split at advanced
      · rename_i good
        split at advanced
        · obtain ⟨read, loaded, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨valid, checked, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨flag, checkFlag, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          obtain ⟨_, step, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
          cases Result.ok_injective advanced
          by_cases accepted : valid = true
          · obtain ⟨init, previous⟩ := prior good
            refine ⟨init, ?_⟩
            intro j earlier fact slot
            change j < next.val at earlier
            have grown := add1_ok _ _ step
            by_cases here : j = cursor.val
            · subst j
              obtain ⟨inside, atIndex⟩ := vidx_ok _ _ _ loaded
              have stored := List.getElem?_eq_some_iff.mpr ⟨inside, atIndex.symm⟩
              cases Option.some.inj (stored.symm.trans slot)
              exact production_fact_well_formed (accepted ▸ checked)
            · exact previous j (by omega) slot
          · change nextStatus = true at passed
            have bad : nextStatus = false := Result.ok_injective (by simpa [accepted] using checkFlag.symm)
            rw [passed] at bad
            cases bad
        · cases Result.ok_injective advanced
      · cases Result.ok_injective advanced

private theorem install_write {p : ssa.SsaProgram} {f : ssa.SsaFunction}
    {i : Usize} {claim : witness.FuncFactsWitness} {before after : opt.facts.Facts}
    (atFunction : p.functions.val[i.val]? = some f)
    (prior : Rows p before) (width : claim.vals.val.length = f.val_types.val.length)
    (valsRange : RowRange claim.vals) (retsRange : RowRange claim.rets)
    (ran : (do
      let vals ← alloc.vec.CloneVec.clone witness.ValFact.Insts.CoreCloneClone claim.vals
      let (_, putVals) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Table) before.vals i
      let rets ← alloc.vec.CloneVec.clone witness.ValFact.Insts.CoreCloneClone claim.rets
      let (_, putRets) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Table) before.rets i
      let (_, accepted) ← before.accepted.insert i
      ok { before with vals := putVals vals, rets := putRets rets, accepted }) = ok after) :
    Rows p after := by
  have copy := clone_vector witness.ValFact.Insts.CoreCloneClone (fun _ => rfl)
  simp only [copy, bind_ok] at ran
  obtain ⟨⟨_, _⟩, putVals, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, putRets, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨⟨_, _⟩, putBit, ran⟩ := (bind_eq_ok _ _ _).mp ran
  cases Result.ok_injective ran
  obtain ⟨_, actual, bits⟩ := insert_spec before.accepted i
  cases Result.ok_injective (putBit.symm.trans actual)
  obtain ⟨vin, _, rfl⟩ := vidx_mut_ok _ _ _ _ putVals
  obtain ⟨rin, _, rfl⟩ := vidx_mut_ok _ _ _ _ putRets
  refine ⟨by simpa [alloc.vec.Vec.set_val_eq] using prior.valsLength,
    by simpa [alloc.vec.Vec.set_val_eq] using prior.retsLength, ?_⟩
  intro j fn found
  obtain ⟨v, r, b, vAt, rAt, bAt, data⟩ := prior.atFunction found
  by_cases here : j = i.val
  · subst j
    cases Option.some.inj (atFunction.symm.trans found)
    refine ⟨claim.vals, claim.rets, b, ?_, ?_, bAt, width, valsRange, retsRange, ?_, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self vin]
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self rin]
    · intro rejected
      simp [bits] at rejected
    · intro rejected
      simp [bits] at rejected
  · refine ⟨v, r, b, ?_, ?_, bAt, ?_⟩
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm here), vAt]
    · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm here), rAt]
    · simpa only [bits, decide_eq_false here, Bool.or_false] using data

set_option maxHeartbeats 800000 in
private theorem install_claim {p : ssa.SsaProgram} {f : ssa.SsaFunction}
    {i : Usize} {claim : witness.FuncFactsWitness} {roots : opt.util.BitSet}
    {before after : opt.facts.Facts}
    (atFunction : p.functions.val[i.val]? = some f) (prior : Rows p before)
    (ran : opt.facts.install_claim f claim roots i before = ok after) : Rows p after := by
  unfold opt.facts.install_claim at ran
  obtain ⟨sized, shape, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨valsReady, valsCheck, ran⟩ := (bind_eq_ok _ _ _).mp ran
  obtain ⟨retsReady, retsCheck, ran⟩ := (bind_eq_ok _ _ _).mp ran
  by_cases good : retsReady = true
  · rw [good] at retsCheck
    have validatedRets := validated_range (show opt.facts.install_claim_loop0 claim.rets valsReady 0#usize =
      ok true from retsCheck)
    rw [validatedRets.1] at valsCheck
    have validatedVals := validated_range valsCheck
    rw [validatedVals.1] at shape
    have width : claim.vals.val.length = f.val_types.val.length := by
      split at shape
      · rename_i same
        exact congrArg UScalar.val same
      · cases Result.ok_injective shape
    simp only [good, ite_true] at ran
    repeat first
      | solve
        | exact install_write atFunction prior width validatedVals.2 validatedRets.2 ran
        | change ok before = ok after at ran
          cases Result.ok_injective ran
          exact prior
      | split at ran
      | obtain ⟨_, _, ran⟩ := (bind_eq_ok _ _ _).mp ran
  · simp only [good] at ran
    cases Result.ok_injective ran
    exact prior

theorem installed {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {info : opt.facts.CallInfo} {facts : opt.facts.Facts}
    (ran : opt.facts.check_install_with p w info = ok facts) : Rows p facts :=
  FactDefaults.install_preserves all_any install_claim downgrade ran

private theorem analyze {p : ssa.SsaProgram} {before after : opt.facts.Facts}
    {defs : alloc.vec.Vec (alloc.vec.Vec opt.cfg.DefSite)}
    (prior : Rows p before)
    (ran : opt.facts.check_loop2 p.atom_table p.functions p.exports p.literals p.on_load p.records
      p.functions.len 0#usize before defs = ok after) : Rows p after := by
  unfold opt.facts.check_loop2 at ran
  refine loop_partial _ (fun s : Usize × opt.facts.Facts => Rows p s.2)
    (Rows p) ?_ _ prior _ ran
  rintro ⟨cursor, facts⟩ rows
  constructor
  · intro out stopped
    simp only [opt.facts.check_loop2.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped
      exact rows
  · rintro ⟨next, out⟩ advanced
    simp only [opt.facts.check_loop2.body] at advanced
    split at advanced
    · obtain ⟨sites, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨computed, exec, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, written, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      obtain ⟨_, _, advanced⟩ := (bind_eq_ok _ _ _).mp advanced
      cases Result.ok_injective advanced
      cases computed with
      | none =>
        cases Result.ok_injective written
        exact rows
      | some bits =>
        obtain ⟨⟨_, _⟩, lookup, written⟩ := (bind_eq_ok _ _ _).mp written
        cases Result.ok_injective written
        obtain ⟨inside, _, rfl⟩ := vidx_mut_ok _ _ _ _ lookup
        have accepted : bmem facts.accepted cursor.val = true := by
          simp only [opt.facts.check_exec, InterfProofs.contains_eq, bind_ok] at exec
          split at exec
          · assumption
          · cases Result.ok_injective exec
        refine ⟨rows.valsLength, rows.retsLength, ?_⟩
        intro i f found
        obtain ⟨v, r, b, vAt, rAt, bAt, data⟩ := rows.atFunction found
        by_cases current : i = cursor.val
        · subst i
          refine ⟨v, r, bits, vAt, rAt, ?_, data.valsLength, data.valsRange, data.retsRange,
            data.defaultReturns, ?_⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self inside]
          · intro rejected
            simp [accepted] at rejected
        · refine ⟨v, r, b, vAt, rAt, ?_, data⟩
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm current), bAt]
    · cases Result.ok_injective advanced

/-- At worklist exhaustion, the original table has the row widths, fact
ranges, and rejected-row defaults needed by the runtime invariant. -/
theorem checker_rows {p : ssa.SsaProgram} {w : Slice witness.FuncFactsWitness}
    {run : opt.facts.CheckRun} {facts : opt.facts.Facts}
    (fits : p.functions.val.length ≤ UScalar.max .U32)
    (actual : FactSoundness.CheckerRun p w run facts) : Rows p run.facts := by
  obtain ⟨_, info, _, _, _, started, _, calls, collected, install, _, analyzed, start, drained, _, _⟩ := actual
  obtain ⟨sameInfo, _, marks, fresh⟩ := FactRun.initial_fresh fits start
  have covers : FactRun.Covers p info :=
    FactRun.rows_cover fits (FactCallGraph.check_calls_exact calls) collected
  have coverage : FactRun.Covers p started.info := sameInfo.symm ▸ covers
  have before : Rows p started.facts :=
    (FactRun.initial_facts start).symm ▸ analyze (installed install) analyzed
  exact (FactRun.drain_fresh downgrade before coverage (FactCheckMarks.certificates coverage)
    marks fresh drained).2.2.1

end BeamcProofs.Opt.Extracted.FactRows
