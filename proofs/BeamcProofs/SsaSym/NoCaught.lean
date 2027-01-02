import BeamcProofs.SsaSym.Extracted
import BeamcProofs.Opt.EscapeLoop

/-!
# NO-CAUGHT-EDGE: an accepted row's failure edge does not land in a handler

`path_check::src_row` and `join_row` reject a row for which `edge_into_handler f ins` is true.
`noCaught_of_edge`: when it is false the row satisfies `NoCaughtEdge`, the premise of
`instrSymR_sound`. The checker decides the landing as the lowering does (`handlerAt`): the first
row after the leading runtime checks of the edge's block, and of the block it jumps to when it has
no other row.
-/

namespace BeamcProofs.SsaSym.Ext

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa

private theorem ite_pos_ok {α : Type} {p : Prop} [Decidable p] {a b : Result α} {y : α} (hp : p)
    (h : (if p then a else b) = ok y) : a = ok y := by rwa [if_pos hp] at h

private theorem ite_neg_ok {α : Type} {p : Prop} [Decidable p] {a b : Result α} {y : α} (hp : ¬p)
    (h : (if p then a else b) = ok y) : b = ok y := by rwa [if_neg hp] at h

/-- One turn of the header scan on a row: a runtime check moves on, any other row is found. -/
private theorem header_turn {body : Slice ssa.SsaInstr} {i i' : Usize} {found' : Option Usize}
    (hlt : i.val < body.val.length)
    (step : BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop.body body i none
      = ok (ControlFlow.cont (i', found'))) :
    (isRuntimeCheck (body.val[i.val]'hlt) = false ∧ i' = i ∧ found' = some i) ∨
    (isRuntimeCheck (body.val[i.val]'hlt) = true ∧ i'.val = i.val + 1 ∧ found' = none) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop.body at step
  have hlt' : i < Slice.len body := by simpa using hlt
  replace step := ite_pos_ok hlt' step
  replace step := ite_pos_ok (show Aeneas.Std.core.option.Option.is_none (none : Option Usize) = true from rfl) step
  obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  obtain ⟨_, ex⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hx
  rw [← ex]
  clear hx ex
  cases x
  case RedsCheck =>
    obtain ⟨i2, h2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    have st := Result.ok_injective step
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
    exact .inr ⟨rfl, by rw [← st.1]; exact BeamcProofs.Ssa.add1_ok _ _ h2, st.2.symm⟩
  case HeapCheck =>
    obtain ⟨i2, h2, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    have st := Result.ok_injective step
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
    exact .inr ⟨rfl, by rw [← st.1]; exact BeamcProofs.Ssa.add1_ok _ _ h2, st.2.symm⟩
  all_goals
    have st := Result.ok_injective step
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at st
    exact .inl ⟨rfl, st.1.symm, st.2.symm⟩

/-- A turn on a row with nothing found yet does not end the scan. -/
private theorem header_not_done {body : Slice ssa.SsaInstr} {i : Usize} {o : Option Usize}
    (hlt : i.val < body.val.length)
    (step : BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop.body body i none
      = ok (ControlFlow.done o)) : False := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop.body at step
  have hlt' : i < Slice.len body := by simpa using hlt
  replace step := ite_pos_ok hlt' step
  replace step := ite_pos_ok (show Aeneas.Std.core.option.Option.is_none (none : Option Usize) = true from rfl) step
  obtain ⟨x, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
  cases x
  case RedsCheck =>
    obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
  case HeapCheck =>
    obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    cases Result.ok_injective step
  all_goals cases Result.ok_injective step

/-- What the scan returns: the index of the first row that is not a runtime check, or `none` when
there is no such row. -/
def HeaderAt (body : List ssa.SsaInstr) : Option Usize → Prop
  | none => afterReductionHeader body = []
  | some i => ∃ hi : i.val < body.length, (afterReductionHeader body).head? = some (body[i.val]'hi)

/-- `after_reduction_header` finds the head of `afterReductionHeader`. -/
theorem header_spec {body : Slice ssa.SsaInstr} {o : Option Usize}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header body = ok o) :
    HeaderAt body.val o := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header
    BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun (st : Usize × Option Usize) =>
      afterReductionHeader body.val = afterReductionHeader (body.val.drop st.1.val) ∧
      ∀ j, st.2 = some j → j = st.1 ∧ HeaderAt body.val (some j))
    (fun (r : Option Usize) => HeaderAt body.val r)
    ?_ ?_ (0#usize, none) o ⟨by simp, fun j hj => by cases hj⟩ h
  · rintro ⟨i, found⟩ ⟨i', found'⟩ ⟨hd, hf⟩ step
    dsimp only at hd hf step ⊢
    by_cases hlt : i.val < body.val.length
    · cases found with
      | some j =>
        exfalso
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop.body at step
        have hlt' : i < Slice.len body := by simpa using hlt
        replace step := ite_pos_ok hlt' step
        replace step := ite_neg_ok
          (show ¬ Aeneas.Std.core.option.Option.is_none (some j) = true from Bool.false_ne_true) step
        cases Result.ok_injective step
      | none =>
        have cut := List.drop_eq_getElem_cons hlt
        rcases header_turn hlt step with ⟨hc, rfl, rfl⟩ | ⟨hc, e, rfl⟩
        · refine ⟨hd, fun j hj => ?_⟩
          cases hj
          refine ⟨rfl, hlt, ?_⟩
          rw [hd, cut]
          unfold afterReductionHeader
          rw [List.dropWhile_cons_of_neg (by rw [hc]; exact Bool.false_ne_true), List.head?_cons]
        · refine ⟨?_, fun j hj => by cases hj⟩
          rw [hd, cut, e]
          unfold afterReductionHeader
          rw [List.dropWhile_cons_of_pos hc]
    · exfalso
      unfold BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop.body at step
      have hlt' : ¬ i < Slice.len body := by simpa using hlt
      replace step := ite_neg_ok hlt' step
      cases Result.ok_injective step
  · rintro ⟨i, found⟩ r ⟨hd, hf⟩ step
    dsimp only at hd hf step ⊢
    by_cases hlt : i.val < body.val.length
    · cases found with
      | none => exact (header_not_done hlt step).elim
      | some j =>
        unfold BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop.body at step
        have hlt' : i < Slice.len body := by simpa using hlt
        replace step := ite_pos_ok hlt' step
        replace step := ite_neg_ok
          (show ¬ Aeneas.Std.core.option.Option.is_none (some j) = true from Bool.false_ne_true) step
        cases Result.ok_injective step
        exact (hf j rfl).2
    · unfold BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header_loop.body at step
      have hlt' : ¬ i < Slice.len body := by simpa using hlt
      replace step := ite_neg_ok hlt' step
      cases Result.ok_injective step
      cases found with
      | some j => exact (hf j rfl).2
      | none =>
        show afterReductionHeader body.val = []
        rw [hd, List.drop_eq_nil_of_le (by omega)]
        rfl

/-- The row `lands_on` reads is the head of `afterReductionHeader`. -/
private theorem lands_on_row {body : Slice ssa.SsaInstr} {c r : Bool} {x : ssa.SsaInstr}
    {rest : List ssa.SsaInstr} (e : afterReductionHeader body.val = x :: rest)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.lands_on body c = ok r) :
    ∃ i : Usize, BeamcCore.CertCheck.certcheck_mach.path_check.after_reduction_header body = ok (some i) ∧
      Slice.index_usize body i = ok x := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.lands_on at h
  obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have sp := header_spec ho
  cases o with
  | none =>
    have sp' : afterReductionHeader body.val = [] := sp
    rw [e] at sp'
    cases sp'
  | some i =>
    obtain ⟨hi, sp⟩ := sp
    obtain ⟨y, hy, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨_, ey⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
    rw [e, List.head?_cons, Option.some.injEq] at sp
    exact ⟨i, ho, by rw [hy, ey, sp]⟩

/-- `lands_on` is false: the landing row is no `GetException`. -/
theorem lands_on_get {body : Slice ssa.SsaInstr} {c : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.lands_on body c = ok false)
    (d : alloc.vec.Vec ssa.ValId) (a : alloc.vec.Vec ssa.ValId) (rest : List ssa.SsaInstr) :
    afterReductionHeader body.val ≠ .Prim d .GetException a none :: rest := by
  intro e
  obtain ⟨i, ho, hx⟩ := lands_on_row e h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.lands_on at h
  rw [ho] at h
  simp only [Std.bind_ok] at h
  rw [hx] at h
  simp only [Std.bind_ok] at h
  exact absurd (Result.ok_injective h) (by decide)

/-- `lands_on … true` is false: the landing row is no `CatchValue`. -/
theorem lands_on_catch {body : Slice ssa.SsaInstr}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.lands_on body true = ok false)
    (d : alloc.vec.Vec ssa.ValId) (a : alloc.vec.Vec ssa.ValId) (rest : List ssa.SsaInstr) :
    afterReductionHeader body.val ≠ .Prim d .CatchValue a none :: rest := by
  intro e
  obtain ⟨i, ho, hx⟩ := lands_on_row e h
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.lands_on at h
  rw [ho] at h
  simp only [Std.bind_ok] at h
  rw [hx] at h
  simp only [Std.bind_ok] at h
  exact absurd (Result.ok_injective h) (by decide)

/-- `handler_at` is false: the lowering finds no handler at the edge. -/
theorem handlerAt_none {f : ssa.SsaFunction} {edge : Usize} {e : ssa.BlockId}
    (ee : edge.val = e.val)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.handler_at f edge = ok false) :
    handlerAt f e = none := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.handler_at at h
  by_cases hge : edge ≥ alloc.vec.Vec.len f.blocks
  · have : f.blocks.val.length ≤ e.val := by
      have hge' := hge
      simp [alloc.vec.Vec.len] at hge'
      omega
    unfold handlerAt
    rw [List.getElem?_eq_none this]
    rfl
  · replace h := ite_neg_ok hge h
    obtain ⟨row, hrow, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨hi, er⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
    have get : f.blocks.val[e.val]? = some row := by
      rw [← ee, List.getElem?_eq_getElem hi, er]
    obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have sp := header_spec ho
    rw [BeamcProofs.Ssa.deref_val] at sp
    cases hh : handlerAt f e with
    | none => rfl
    | some kind =>
      exfalso
      unfold handlerAt at hh
      rw [get] at hh
      simp only [Option.bind_eq_bind, Option.bind_some] at hh
      cases o with
      | some i =>
        obtain ⟨hi', sp⟩ := sp
        dsimp only at h
        have hget := lands_on_get h
        have hcatch := lands_on_catch h
        rw [BeamcProofs.Ssa.deref_val] at hget hcatch
        split at hh
        · rename_i heq; exact hcatch _ _ _ heq
        · rename_i heq; exact hget _ _ _ heq
        · rename_i heq; rw [heq] at sp; cases sp
        · cases hh
      | none =>
        have sp' : afterReductionHeader row.instrs.val = [] := sp
        rw [sp'] at hh
        dsimp only at hh
        cases ht : row.term with
        | Jump target args =>
          rw [ht] at h hh
          dsimp only at hh
          obtain ⟨d, hd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          have ed : d.val = target.val := by
            rw [← Result.ok_injective hd]
            exact BeamcProofs.Ssa.cast_usize target
          cases hl : f.blocks.val[target.val]? with
          | none => rw [hl] at hh; cases hh
          | some landing =>
            obtain ⟨hlt, el⟩ := List.getElem?_eq_some_iff.mp hl
            have hlt' : d < alloc.vec.Vec.len f.blocks := by
              simp [alloc.vec.Vec.len]
              omega
            replace h := ite_pos_ok hlt' h
            obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
            obtain ⟨hi2, esb⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
            have same : sb = landing := by
              have : f.blocks.val[d.val]? = some sb := by rw [List.getElem?_eq_getElem hi2, esb]
              rw [ed, hl] at this
              exact (Option.some.inj this).symm
            subst same
            have hget := lands_on_get h
            rw [BeamcProofs.Ssa.deref_val] at hget
            rw [hl] at hh
            -- `hget` rules out the handler arm of the match
            simp only [Option.bind_some] at hh
            cases hh
        | _ => rw [ht] at hh; cases hh

/-- `lands_on` is true: `afterReductionHeader` starts with `GetException` (or `CatchValue` when `catch = true`). -/
private theorem lands_on_true {body : Slice ssa.SsaInstr} {c : Bool}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.lands_on body c = ok true) :
    (∃ d a rest, afterReductionHeader body.val = .Prim d .GetException a none :: rest) ∨
    (c = true ∧ ∃ d a rest, afterReductionHeader body.val = .Prim d .CatchValue a none :: rest) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.lands_on at h
  obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have sp := header_spec ho
  cases o with
  | none =>
    cases Result.ok_injective h
  | some i =>
    obtain ⟨hi, sp⟩ := sp
    obtain ⟨si, hsi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨hlt, esi⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hsi
    have hhd : ∃ rest, afterReductionHeader body.val = si :: rest := by
      cases hh : afterReductionHeader body.val with
      | nil => rw [hh] at sp; cases sp
      | cons x rest =>
        rw [hh, List.head?_cons, Option.some.injEq] at sp
        exact ⟨rest, by rw [sp, esi]⟩
    obtain ⟨rest, hrest⟩ := hhd
    cases si with
    | Prim d po a o1 =>
      cases po with
      | GetException =>
        cases o1 with
        | none => exact .inl ⟨d, a, rest, hrest⟩
        | some _ => cases Result.ok_injective h
      | CatchValue =>
        cases o1 with
        | none =>
          have hc : c = true := Result.ok_injective h
          exact .inr ⟨hc, d, a, rest, hrest⟩
        | some _ => cases Result.ok_injective h
      | _ => cases Result.ok_injective h
    | _ => cases Result.ok_injective h

/-- `handler_at` is true: the lowering finds a handler at the edge. -/
theorem handlerAt_some {f : ssa.SsaFunction} {edge : Usize} {e : ssa.BlockId}
    (ee : edge.val = e.val)
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.handler_at f edge = ok true) :
    (handlerAt f e).isSome = true := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.handler_at at h
  by_cases hge : edge ≥ alloc.vec.Vec.len f.blocks
  · replace h := ite_pos_ok hge h
    cases Result.ok_injective h
  · replace h := ite_neg_ok hge h
    obtain ⟨row, hrow, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨hi, er⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hrow
    have get : f.blocks.val[e.val]? = some row := by
      rw [← ee, List.getElem?_eq_getElem hi, er]
    obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have sp := header_spec ho
    rw [BeamcProofs.Ssa.deref_val] at sp
    unfold handlerAt
    rw [get]
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases o with
    | some i =>
      dsimp only at h
      rcases lands_on_true h with ⟨d, a, rest, hrest⟩ | ⟨-, d, a, rest, hrest⟩
      · rw [BeamcProofs.Ssa.deref_val] at hrest; rw [hrest]; rfl
      · rw [BeamcProofs.Ssa.deref_val] at hrest; rw [hrest]; rfl
    | none =>
      have sp' : afterReductionHeader row.instrs.val = [] := sp
      rw [sp']
      dsimp only at h
      cases ht : row.term with
      | Jump target args =>
        rw [ht] at h
        dsimp only
        obtain ⟨d, hd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
        have ed : d.val = target.val := by
          rw [← Result.ok_injective hd]
          exact BeamcProofs.Ssa.cast_usize target
        by_cases hlt' : d < alloc.vec.Vec.len f.blocks
        · replace h := ite_pos_ok hlt' h
          obtain ⟨sb, hsb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
          obtain ⟨hi2, esb⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hsb
          have get2 : f.blocks.val[target.val]? = some sb := by
            rw [← ed, List.getElem?_eq_getElem hi2, esb]
          rw [get2]
          rcases lands_on_true h with ⟨d', a', rest', hrest'⟩ | ⟨hc, -⟩
          · rw [BeamcProofs.Ssa.deref_val] at hrest'; rw [hrest']; rfl
          · cases hc
        · replace h := ite_neg_ok hlt' h
          cases Result.ok_injective h
      | _ => rw [ht] at h; cases Result.ok_injective h

/-- **NO-CAUGHT-EDGE**: a row `edge_into_handler` lets through has no failure edge into a
handler. -/
theorem noCaught_of_edge {f : ssa.SsaFunction} {base : Nat} {ins : ssa.SsaInstr}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.edge_into_handler f ins = ok false) :
    NoCaughtEdge f base ins := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.edge_into_handler at h
  obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have eo : rawFailure ins = o := Result.ok_injective ((rawFailure_eq ins).symm.trans ho)
  unfold NoCaughtEdge
  rw [eo]
  cases o with
  | none => rfl
  | some e =>
    obtain ⟨i, hi, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have ei : i.val = e.val := by
      rw [← Result.ok_injective hi]
      exact BeamcProofs.Ssa.cast_usize e
    simp [exceptionTarget, handlerAt_none ei h]

/-- A row `is_call_bif` answers `true` for is a BIF call or a direct call. -/
theorem callBif_of_is {ins : ssa.SsaInstr}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.is_call_bif ins = ok true) :
    (∃ d m fn xs e, ins = .CallBif d m fn xs e) ∨
      (∃ d fn xs e, ins = .CallDirect d fn xs e) := by
  cases ins <;> first
    | exact .inl ⟨_, _, _, _, _, rfl⟩
    | exact .inr ⟨_, _, _, _, rfl⟩
    | (exfalso; simp [BeamcCore.CertCheck.certcheck_mach.path_check.is_call_bif] at h; done)

/-- **What `src_row` asks of a failure edge** (`handler_edge_unrelated`): it enters no handler landing, or the row is a
BIF or direct call with an exception edge (U1 relates those, `src_taken_exc_sound`). -/
theorem noCaught_of_unrelated {f : ssa.SsaFunction} {base : Nat} {ins : ssa.SsaInstr}
    (h : BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated f ins = ok false) :
    NoCaughtEdge f base ins ∨
      (∃ d m fn xs e, ins = .CallBif d m fn xs (some e)) ∨
      (∃ d fn xs e, ins = .CallDirect d fn xs (some e)) := by
  unfold BeamcCore.CertCheck.certcheck_mach.path_check.handler_edge_unrelated at h
  obtain ⟨b, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases b with
  | false => exact .inl (noCaught_of_edge hb)
  | true =>
    rw [if_pos rfl] at h
    obtain ⟨b1, h1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain rfl : b1 = true := by simpa using Result.ok_injective h
    rcases callBif_of_is h1 with ⟨d, m, fn, xs, e, rfl⟩ | ⟨d, fn, xs, e, rfl⟩
    · rcases e with _ | e
      · exact .inl rfl
      · exact .inr (.inl ⟨d, m, fn, xs, e, rfl⟩)
    · rcases e with _ | e
      · exact .inl rfl
      · exact .inr (.inr ⟨d, fn, xs, e, rfl⟩)

end BeamcProofs.SsaSym.Ext
