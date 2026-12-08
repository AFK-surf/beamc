import BeamcProofs.Opt.Extracted.SroaRewrite
import BeamcProofs.Opt.Extracted.SroaProjection
/-
  The projection pass of one call edit, row by row.

  The pass drops exactly the projections of the replaced call's tuple from
  every row, keeping the other instructions in order (`projection_rows`),
  and maps each dropped destination to the matching fresh result. When each
  dropped destination has the type of its result, the table maps every value
  to one of the same type (`ProjectionScan.typed`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open Specret (read_row open_row written_row Values Blocks Instructions)

/-- The projection pass keeps every instruction but the projections of `t`. -/
def KeptBy (t : ssa.ValId) : ssa.SsaInstr → Bool
  | .TupleGet _ src _ => !(src == t)
  | _ => true

theorem Projection.kept_rows {t : ssa.ValId} {elements before after : Values} {instr : ssa.SsaInstr}
    {emitted more : Instructions} (step : Projection t elements instr before emitted after more) :
    more.val = emitted.val ++ [instr].filter (KeptBy t) := by
  cases step with
  | kept notGet extended =>
    rw [extended]
    have keep : KeptBy t instr = true := by
      cases instr with
      | TupleGet dst src index =>
        simp only [KeptBy, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro same
        subst same
        exact notGet dst index rfl
      | _ => rfl
    simp [List.filter, keep]
  | erased isGet _ =>
    subst isGet
    simp [KeptBy]

/-- **The scan keeps exactly the non-projections, in order.** -/
theorem ProjectionScan.kept_rows {t : ssa.ValId} {elements initial final : Values}
    {old emitted result : Instructions} {n : Usize}
    (scan : ProjectionScan t elements old initial emitted n final result) :
    result.val = emitted.val ++ (old.val.take n.val).filter (KeptBy t) := by
  induction scan with
  | start => simp
  | @append i next before after prior more instr _ read step inc ih =>
    rw [step.kept_rows, ih, inc, List.take_add_one, read]
    simp [List.filter_append]

/-- A table maps every value to one with the same image. -/
def TableRespects {α : Type} (values : ssa.ValId → α) (table : Values) : Prop :=
  ∀ (id : ssa.ValId) replacement, table.val[id.val]? = some replacement → values id = values replacement

/-- **The scan keeps the table typed** when each dropped destination has
the image of its result. -/
theorem ProjectionScan.typed {α : Type} {values : ssa.ValId → α} {t : ssa.ValId} {elements initial final : Values}
    {old emitted result : Instructions} {n : Usize}
    (scan : ProjectionScan t elements old initial emitted n final result)
    (start : TableRespects values initial)
    (erased : ∀ dst index value, ssa.SsaInstr.TupleGet dst t index ∈ old.val →
      elements.val[index.val]? = some value → values dst = values value) :
    TableRespects values final := by
  induction scan with
  | start => exact start
  | @append i next before after prior more instr _ read step _ ih =>
    cases step with
    | kept => exact ih
    | @erased dst index value isGet found =>
      subst isGet
      intro id replacement entry
      have castDst : (UScalar.cast .Usize dst).val = dst.val := by simp
      rw [alloc.vec.Vec.set_val_eq, castDst, List.getElem?_set] at entry
      split at entry
      · rename_i same
        have sameId : dst = id := UScalar.eq_of_val_eq same
        subst sameId
        split at entry
        · cases Option.some.inj entry
          exact erased dst index _ (List.mem_of_getElem? read) found
        · cases entry
      · exact ih id replacement entry

/-- Rows processed so far are filtered; the rest are untouched. -/
def FilteredUpTo (t : ssa.ValId) (source current : Blocks) (cursor : Nat) : Prop :=
  current.val.length = source.val.length ∧
  ∀ (j : Nat) row, source.val[j]? = some row → ∃ row', current.val[j]? = some row' ∧
    (j < cursor → row' = { row with instrs := row'.instrs } ∧ row'.instrs.val = row.instrs.val.filter (KeptBy t)) ∧
    (cursor ≤ j → row' = row)

/-- **The projection pass filters every row**, and keeps any table invariant
that each row's scan keeps. -/
theorem projection_rows_with {t : ssa.ValId} {elements initial final : Values}
    {source out : Blocks} (Inv : Values → Nat → Prop)
    (run : opt.sroa.rewrite_calls_loop1_loop1 t elements source initial 0#usize = ok (out, final))
    (start : Inv initial 0)
    (step : ∀ (bb : Nat) (row : ssa.SsaBlock) (table table' : Values) (emitted kept : Instructions),
      Inv table bb → source.val[bb]? = some row →
      ProjectionScan t elements row.instrs table emitted row.instrs.len table' kept → Inv table' (bb + 1)) :
    FilteredUpTo t source out source.val.length ∧ Inv final source.val.length := by
  unfold opt.sroa.rewrite_calls_loop1_loop1 at run
  refine loop_partial _
    (fun (current, table, bb) => bb.val ≤ source.val.length ∧ FilteredUpTo t source current bb.val ∧
      Inv table bb.val)
    (fun (current, table) => FilteredUpTo t source current source.val.length ∧ Inv table source.val.length)
    ?_ _ ⟨by simp, ⟨rfl, fun j row at_ => ⟨row, at_, fun h => (Nat.not_lt_zero _ h).elim, fun _ => rfl⟩⟩,
      start⟩ _ run
  rintro ⟨current, table, bb⟩ ⟨bound, filtered, typed⟩
  constructor
  · rintro ⟨done, doneTable⟩ stop
    simp only [opt.sroa.rewrite_calls_loop1_loop1.body] at stop
    split at stop
    · simp [bind_eq_ok] at stop
    · rename_i beyond
      cases Result.ok_injective stop
      have atEnd : bb.val = source.val.length := by
        have := filtered.1
        simp only [alloc.vec.Vec.len, not_lt] at beyond
        have : current.val.length ≤ bb.val := by scalar_tac
        omega
      exact ⟨atEnd ▸ filtered, atEnd ▸ typed⟩
  · rintro ⟨next, nextTable, bb'⟩ advance
    simp only [opt.sroa.rewrite_calls_loop1_loop1.body] at advance
    split at advance
    · rename_i within
      obtain ⟨⟨row, putRow⟩, openedRow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨table', kept⟩, scanned, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨⟨row', putRow'⟩, openedRow', advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨bbNext, inc, advance⟩ := (bind_eq_ok _ _ _).mp advance
      have eqs := Result.ok_injective advance
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at eqs
      obtain ⟨rfl, rfl, rfl⟩ := eqs
      obtain ⟨rowAt, rfl⟩ := open_row openedRow
      obtain ⟨rowAt', rfl⟩ := open_row openedRow'
      have inside : bb.val < source.val.length := by
        have := filtered.1
        simp only [alloc.vec.Vec.len] at within
        have : bb.val < current.val.length := by scalar_tac
        omega
      have scan := projection_scan scanned
      obtain ⟨original, originalAt⟩ : ∃ original, source.val[bb.val]? = some original :=
        ⟨_, List.getElem?_eq_getElem inside⟩
      obtain ⟨cur, curAt, _, untouched⟩ := filtered.2 bb.val original originalAt
      rw [untouched (Nat.le_refl _)] at curAt
      obtain rfl : original = row := (Option.some.inj (rowAt.symm.trans curAt)).symm
      have bbVal : bbNext.val = bb.val + 1 := by
        have spec := UScalar.add_equiv bb 1#usize
        rw [inc] at spec
        simp at spec
        simpa using spec.2.1
      have row'Eq : row' = { original with instrs := core.mem.replace original.instrs (alloc.vec.Vec.new _) |>.2 } := by
        have inCurrent : bb.val < current.val.length := by rw [filtered.1]; exact inside
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (by simpa using inCurrent)] at rowAt'
        exact (Option.some.inj rowAt').symm
      refine ⟨by omega, ⟨?_, ?_⟩, bbVal ▸ step bb.val original table table' _ kept typed originalAt scan⟩
      · simp [filtered.1]
      · intro j row at_
        obtain ⟨rowJ, atJ, earlier, later⟩ := filtered.2 j row at_
        by_cases atBb : j = bb.val
        · subst atBb
          rw [originalAt] at at_
          cases Option.some.inj at_
          refine ⟨{ row' with instrs := kept }, ?_, fun _ => ⟨?_, ?_⟩, fun h => by omega⟩
          · rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq,
              List.getElem?_set_self (by simpa [filtered.1] using inside)]
          · rw [row'Eq]
          · rw [scan.kept_rows]
            simp [alloc.vec.Vec.with_capacity]
        · refine ⟨rowJ, ?_, fun h => earlier (by omega), fun h => later (by omega)⟩
          rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm atBb),
            List.getElem?_set_ne (Ne.symm atBb)]
          exact atJ
    · cases Result.ok_injective advance

/-- **The projection pass filters every row** and keeps the table typed. -/
theorem projection_rows {α : Type} (values : ssa.ValId → α) {t : ssa.ValId} {elements initial final : Values}
    {source out : Blocks}
    (run : opt.sroa.rewrite_calls_loop1_loop1 t elements source initial 0#usize = ok (out, final))
    (start : TableRespects values initial)
    (erased : ∀ dst index value, (∃ row ∈ source.val, ssa.SsaInstr.TupleGet dst t index ∈ row.instrs.val) →
      elements.val[index.val]? = some value → values dst = values value) :
    FilteredUpTo t source out source.val.length ∧ TableRespects values final :=
  projection_rows_with (fun table _ => TableRespects values table) run start
    fun _ row _ _ _ _ typed at_ scan => scan.typed typed (fun dst index value member found =>
      erased dst index value ⟨row, List.mem_of_getElem? at_, member⟩ found)

end BeamcProofs.Opt.Extracted.Sroa
