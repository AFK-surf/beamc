import BeamcProofs.Opt.Extracted.SroaReturns

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok push_ok sidx_ok)

abbrev Callers := alloc.vec.Vec (alloc.vec.Vec U32)

/-- Each production plan row either leaves the program unchanged or
applies one verified tuple-return specialization to the current program. -/
inductive PlanStep (plans : Slice witness.SroaReturnPlan) (callers : Callers) (i : Usize)
    (before after : ssa.SsaProgram) : Prop where
  | skip : after = before → PlanStep plans callers i before after
  | apply {plan : witness.SroaReturnPlan} {fi : Usize} {f : ssa.SsaFunction}
      {facts updated : opt.facts.Facts} {count : U32} :
      plans.val[i.val]? = some plan → UScalar.cast .Usize plan.func = fi →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaFunction) before.functions fi = ok f →
      0 < plan.arity.val →
      opt.sroa.returns_fresh_tuple f plan.arity = ok true →
      opt.sroa.apply_one before facts fi plan.arity callers.deref = ok (count, after, updated) →
      PlanStep plans callers i before after

private theorem plan_step {plans : Slice witness.SroaReturnPlan} {callers : Callers}
    {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count total : U32} {i j : Usize}
    (run : opt.sroa.sroa_loop1.body plans callers p facts visited wrappers count i =
      ok (.cont (q, updated, marked, more, total, j))) :
    PlanStep plans callers i p q ∧ i + 1#usize = ok j := by
  simp only [opt.sroa.sroa_loop1.body] at run
  split at run
  · obtain ⟨plan, read, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨fi, cast, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨chosen, _, _, _, _⟩, action, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, inc, run⟩ := (bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    refine ⟨?_, inc⟩
    split at action
    · obtain ⟨_, _, action⟩ := (bind_eq_ok _ _ _).mp action
      split at action
      · cases Result.ok_injective action
        exact .skip rfl
      · split at action
        · rename_i positive
          obtain ⟨f, fn, action⟩ := (bind_eq_ok _ _ _).mp action
          obtain ⟨_, checked, action⟩ := (bind_eq_ok _ _ _).mp action
          split at action
          · rename_i accepted
            obtain ⟨⟨_, _⟩, _, action⟩ := (bind_eq_ok _ _ _).mp action
            obtain ⟨⟨_, _, _⟩, applied, action⟩ := (bind_eq_ok _ _ _).mp action
            obtain ⟨_, _, action⟩ := (bind_eq_ok _ _ _).mp action
            obtain ⟨_, _, action⟩ := (bind_eq_ok _ _ _).mp action
            obtain ⟨_, _, action⟩ := (bind_eq_ok _ _ _).mp action
            cases Result.ok_injective action
            obtain ⟨inBounds, definition⟩ := sidx_ok _ _ _ read
            exact .apply ((List.getElem?_eq_getElem inBounds).trans (congrArg some definition.symm))
              (Result.ok_injective (by simpa only [lift] using cast)) fn (by scalar_tac)
              (by simpa [accepted] using checked) applied
          · cases Result.ok_injective action
            exact .skip rfl
        · cases Result.ok_injective action
          exact .skip rfl
    · cases Result.ok_injective action
      exact .skip rfl
  · cases Result.ok_injective run

/-- Exact order in which the validated production plan loop consumes its
rows. Ineligible, duplicate and out-of-range rows are identity steps. -/
inductive PlanSequence (plans : Slice witness.SroaReturnPlan) (callers : Callers) (source : ssa.SsaProgram) :
    Usize → ssa.SsaProgram → Prop where
  | initial : PlanSequence plans callers source 0#usize source
  | advance {i j before after} : PlanSequence plans callers source i before →
      PlanStep plans callers i before after → i + 1#usize = ok j →
      PlanSequence plans callers source j after

private theorem plan_sequence {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {callers : Callers} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa_loop1 p facts plans visited wrappers callers 0#u32 0#usize =
      ok (count, q, updated, marked, more)) : PlanSequence plans callers p plans.len q := by
  unfold opt.sroa.sroa_loop1 at run
  refine loop_partial _ (fun (cur, _, _, _, _, i) => i ≤ plans.len ∧ PlanSequence plans callers p i cur)
    (fun (_, cur, _, _, _) => PlanSequence plans callers p plans.len cur) ?_ _ ⟨by scalar_tac, .initial⟩ _ run
  rintro ⟨cur, fx, seen, tags, n, i⟩ ⟨within, prior⟩
  constructor
  · intro out stop
    simp only [opt.sroa.sroa_loop1.body] at stop
    split at stop
    · obtain ⟨⟨_, _, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨⟨_, _, _, _, _⟩, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      obtain ⟨_, _, stop⟩ := (bind_eq_ok _ _ _).mp stop
      cases Result.ok_injective stop
    · rename_i beyond
      have endPos : i = plans.len := le_antisymm within (le_of_not_gt beyond)
      cases Result.ok_injective stop
      exact endPos ▸ prior
  · rintro ⟨next, fx', seen', tags', n', j⟩ advance
    obtain ⟨action, inc⟩ := plan_step advance
    have index := add1_ok _ _ inc
    have inside : i < plans.len := by
      by_contra outside
      simp [opt.sroa.sroa_loop1.body, outside] at advance
    exact ⟨by scalar_tac, .advance prior action inc⟩

/-- The public extracted `sroa` builds its actual caller table once and
applies the validated plans in order to the successively updated program. -/
theorem production_sequence {p q : ssa.SsaProgram} {facts updated : opt.facts.Facts}
    {plans : Slice witness.SroaReturnPlan} {visited marked : opt.util.BitSet}
    {wrappers more : alloc.vec.Vec U32} {count : U32}
    (run : opt.sroa.sroa p facts plans visited wrappers = ok (count, q, updated, marked, more)) :
    ∃ empty callers : Callers, opt.sroa.sroa_loop0 p.functions p.functions.len empty 0#usize = ok callers ∧
      PlanSequence plans callers p plans.len q := by
  simp only [opt.sroa.sroa] at run
  obtain ⟨initial, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨callers, scanned, run⟩ := (bind_eq_ok _ _ _).mp run
  exact ⟨initial, callers, scanned, plan_sequence run⟩

end BeamcProofs.Opt.Extracted.Sroa
