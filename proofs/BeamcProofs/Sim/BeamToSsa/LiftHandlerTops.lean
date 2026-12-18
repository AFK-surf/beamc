import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis

/-! Every handler row of an analysed stack names a label whose block's recorded
entry stack is that stack up to and including the row.

A try or catch push records the stack after the push at its handler label
(`handler_instruction`), and every other stack change only drops rows from the
top. A `trim` would renumber the rows' `y` while the label keeps the stack it
was recorded with, so the invariant uses `TrimHandlerFree` (proved, `trimHandlerFree`, from E1's lifter check): a trim only fits an
empty stack (switch-gate row `TRIM-HANDLER-FREE`, owner E1, fail-closed in the
lifter's `apply_stack`). The analysis loops are walked once more for this
invariant: the stacks they record are the stacks after an instruction, the
stack at a block's end, or the empty entry stack. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private index_some clone_stack clone_effect cast_usize_u32 from
  BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis

abbrev Rows := List (U32 × U32 × Bool)

/-- **`TRIM-HANDLER-FREE`**: an effect with a frame trim fits only a stack that is empty after its
push and pop. Proved by `trimHandlerFree` from E1's lifter check (#1584). -/
def TrimHandlerFree : Prop :=
  ∀ (st st' : Stack) (e : BeamcCore.Lift.ssa.lift.Eff),
    FnLift.apply_stack st e = ok (true, st') → e.trim ≠ 0#u32 → st'.val = []

section TrimFree
open Aeneas Aeneas.Std Result

private theorem empty_of {st : alloc.vec.Vec (U32 × U32 × Bool)} {b : Bool}
    (run : alloc.vec.Vec.is_empty st = Result.ok b) (yes : b = true) : st.val = [] := by
  simp only [alloc.vec.Vec.is_empty] at run
  subst yes
  have := Result.ok_injective run
  simp only [decide_eq_true_eq] at this
  exact List.eq_nil_of_length_eq_zero (by simpa using this)

/-- **`TRIM-HANDLER-FREE`**: an accepted effect with a trim leaves no handler on the stack. -/
theorem trimHandlerFree : TrimHandlerFree := by
  intro st st' e run trim
  have pos : e.trim > 0#u32 := by
    have : e.trim.val ≠ 0 := fun h => trim (UScalar.eq_of_val_eq (by simpa using h))
    scalar_tac
  unfold FnLift.apply_stack at run
  obtain ⟨st1, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
  split at run
  · rw [if_pos pos] at run
    obtain ⟨⟨st2, k⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    split at run
    · obtain ⟨b, isEmpty, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact empty_of isEmpty rfl
    · cases (Prod.mk.inj (Result.ok_injective run)).1
  · obtain ⟨b, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    split at run
    · cases (Prod.mk.inj (Result.ok_injective run)).1
    obtain ⟨i1, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨⟨i2, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    split at run
    · cases (Prod.mk.inj (Result.ok_injective run)).1
    obtain ⟨n, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨out1, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    try rw [if_pos pos] at run
    obtain ⟨⟨st2, k⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    simp only [Aeneas.Std.uncurry_apply_pair] at run
    split at run
    · obtain ⟨b1, isEmpty, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact empty_of isEmpty rfl
    · cases (Prod.mk.inj (Result.ok_injective run)).1

end TrimFree

/-- The block of row `k`'s label records `rows` up to row `k`. -/
def TopsRecorded (s : FnLift) (rows : Rows) : Prop :=
  ∀ (k : Nat) (row : U32 × U32 × Bool), rows[k]? = some row → ∀ target : Usize, LabelBlock s row.2.1 target →
    ∃ st : Stack, Recorded s target.val st ∧ st.val = rows.take (k + 1)

/-- Every recorded entry stack satisfies `TopsRecorded`. -/
def TopsSound (s : FnLift) : Prop :=
  ∀ b st, Recorded s b st → TopsRecorded s st.val

/-- The records of `t` are those of `s` and records of stacks satisfying `P`. -/
def RecordsFrom (s t : FnLift) (P : Rows → Prop) : Prop :=
  ∀ b st, Recorded t b st → Recorded s b st ∨ P st.val

theorem RecordsFrom.refl (s : FnLift) (P : Rows → Prop) : RecordsFrom s s P := fun _ _ held => .inl held

theorem RecordsFrom.trans {s t u : FnLift} {P : Rows → Prop} (first : RecordsFrom s t P)
    (second : RecordsFrom t u P) : RecordsFrom s u P := fun b st held =>
  (second b st held).elim (first b st) .inr

theorem TopsRecorded.grow {s t : FnLift} {rows : Rows} (grows : Grows s t) (held : TopsRecorded s rows) :
    TopsRecorded t rows := fun k row at' target named => by
  obtain ⟨st, recorded, eq⟩ := held k row at' target (named.frozen grows)
  exact ⟨st, grows.kept _ _ recorded, eq⟩

theorem TopsRecorded.nil (s : FnLift) : TopsRecorded s [] := fun _ _ at' => by simp at at'

theorem TopsRecorded.take {s : FnLift} {rows : Rows} (held : TopsRecorded s rows) (n : Nat) :
    TopsRecorded s (rows.take n) := fun k row at' target named => by
  have low : k < n := by
    by_contra high
    rw [List.getElem?_take, if_neg high] at at'
    cases at'
  rw [List.getElem?_take, if_pos low] at at'
  obtain ⟨st, recorded, eq⟩ := held k row at' target named
  refine ⟨st, recorded, ?_⟩
  rw [eq, List.take_take, Nat.min_eq_left (by omega)]

theorem TopsRecorded.push {s : FnLift} {rows : Rows} {row : U32 × U32 × Bool}
    (held : TopsRecorded s rows)
    (pushed : ∀ target : Usize, LabelBlock s row.2.1 target → ∃ st : Stack, Recorded s target.val st ∧
      st.val = rows ++ [row]) : TopsRecorded s (rows ++ [row]) := fun k row' at' target named => by
  by_cases low : k < rows.length
  · rw [List.getElem?_append_left low] at at'
    obtain ⟨st', recorded', eq'⟩ := held k row' at' target named
    refine ⟨st', recorded', ?_⟩
    rw [eq', List.take_append_of_le_length (by omega)]
  · rw [List.getElem?_append_right (by omega)] at at'
    have last : k - rows.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp at').1
      simp at this
      omega
    rw [last] at at'
    obtain rfl := Option.some.inj (by simpa using at')
    obtain ⟨st, recorded, eq⟩ := pushed target named
    refine ⟨st, recorded, ?_⟩
    rw [eq, List.take_of_length_le (by simp; omega)]

/-- The rows the pop branch copies are the first `limit` rows. -/
private theorem copied_prefix {handlers result : Stack} {limit : Usize}
    (run : FnLift.apply_stack_loop1 handlers limit (alloc.vec.Vec.with_capacity _ limit) 0#usize = ok result) :
    result.val = handlers.val.take limit.val := by
  let body (cursor : Stack × Usize) := FnLift.apply_stack_loop1.body handlers limit cursor.1 cursor.2
  let inv (cursor : Stack × Usize) := cursor.2.val ≤ limit.val ∧
    cursor.1.val = handlers.val.take cursor.2.val
  refine BeamcProofs.Opt.Escape.loop_success body inv (fun out => out.val = handlers.val.take limit.val)
    ?_ ?_ _ _ ?_ run
  · rintro ⟨copiedRows, index⟩ next ⟨_, copied⟩ step
    simp only [body, FnLift.apply_stack_loop1.body] at step
    split at step
    · rename_i inside
      obtain ⟨row, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨updated, appended, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨advanced, added, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨bound, rowAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
      have advance := BeamcProofs.Ssa.add1_ok _ _ added
      have room : index.val < limit.val := inside
      refine ⟨by change advanced.val ≤ limit.val; omega, ?_⟩
      change updated.val = _
      rw [BeamcProofs.Ssa.push_ok _ _ _ appended, show copiedRows.val = handlers.val.take index.val from copied,
        show advanced.val = index.val + 1 from advance, List.take_succ_eq_append_getElem bound, rowAt]
    · cases Result.ok_injective step
  · rintro ⟨copiedRows, index⟩ out ⟨within, copied⟩ step
    simp only [body, FnLift.apply_stack_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i endReached
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      have cursor : index.val = limit.val := Nat.le_antisymm within (Nat.le_of_not_gt endReached)
      simpa only [cursor] using copied
  · exact ⟨by simp, by rfl⟩

/-- Without a frame trim, a fitting effect leaves a prefix of the stack with its push. -/
theorem apply_stack_prefix (free : TrimHandlerFree) {st st' : Stack} {e : BeamcCore.Lift.ssa.lift.Eff}
    (run : FnLift.apply_stack st e = ok (true, st')) :
    ∃ n, st'.val = (st.val ++ e.push.toList).take n := by
  by_cases trimmed : e.trim = 0#u32
  · have untrimmed : ¬ e.trim > 0#u32 := by rw [trimmed]; exact lt_irrefl _
    have pushed : ∀ st1 : Stack, (match e.push with | none => ok st | some p => alloc.vec.Vec.push st p) = ok st1 →
        st1.val = st.val ++ e.push.toList := by
      intro st1 ran
      cases push : e.push with
      | none =>
        rw [push] at ran
        obtain rfl := Result.ok_injective ran
        simp
      | some p =>
        rw [push] at ran
        rw [BeamcProofs.Ssa.push_ok _ _ _ ran]
        simp
    unfold FnLift.apply_stack at run
    obtain ⟨st1, first, run⟩ := (bind_eq_ok _ _ _).mp run
    have st1Val := pushed st1 first
    cases pop : e.pop with
    | none =>
      simp only [pop, if_neg untrimmed] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨st1.val.length, by rw [← st1Val, List.take_length]⟩
    | some y =>
      simp only [pop, alloc.vec.Vec.is_empty, if_neg untrimmed, bind_ok] at run
      split at run
      · cases Result.ok_injective run
      · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨slot, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        change (if (slot != y) = true then ok (false, st1) else _) = _ at run
        by_cases different : (slot != y) = true
        · simp only [ite_eq_left different] at run
          cases Result.ok_injective run
        · simp only [ite_eq_right different] at run
          obtain ⟨n, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨copied, copiedRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have same : copied = st' := congrArg Prod.snd (Result.ok_injective run)
          rw [← same, copied_prefix copiedRun, st1Val]
          exact ⟨n.val, rfl⟩
  · exact ⟨0, by rw [free st st' e run trimmed]; simp⟩

/-- A propagation records `st` at most. -/
theorem propagate_records {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32} {b : Usize}
    {st : Stack} {«at» : Usize} {out}
    (run : FnLift.propagate self input work b st «at» = ok out) :
    RecordsFrom self out.2.1 (· = st.val) := by
  unfold FnLift.propagate at run
  obtain ⟨old, read, run⟩ := (bind_eq_ok _ _ _).mp run
  have found := index_some read
  cases old with
  | none =>
    dsimp only at run
    rw [clone_stack, bind_ok] at run
    obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
    obtain ⟨number, cast, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨pushed, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    have setVal : (self.entry_state.set b (some st)).val = self.entry_state.val.set b.val (some st) :=
      alloc.vec.Vec.set_val_eq _ _ _
    intro k x held
    unfold Recorded at held ⊢
    change (self.entry_state.set b (some st)).val[k]? = _ at held
    rw [setVal] at held
    by_cases same : k = b.val
    · subst same
      rw [List.getElem?_set_self inside] at held
      obtain rfl := Option.some.inj (Option.some.inj held)
      exact .inr rfl
    · rw [List.getElem?_set_ne (Ne.symm same)] at held
      exact .inl held
  | some previous =>
    dsimp only at run
    obtain ⟨differs, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases differs
    · obtain rfl := (Result.ok_injective run).symm
      exact RecordsFrom.refl _ _
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := (Result.ok_injective run).symm
      exact RecordsFrom.refl _ _

/-- Propagating to an effect's edges records `st` at most. -/
theorem propagate_edges_records {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {bm : beam.BeamModule} {mc : ssa.program.ModCtx} {s1 : Slice ssa.LitNode} {work : alloc.vec.Vec U32}
    {edges : Slice U32} {st : Stack} {«at» k : Usize} {out}
    (run : FnLift.propagate_edges_loop self s a bm mc s1 work edges st «at» k = ok out) :
    RecordsFrom self out.2.1 (· = st.val) := by
  let Cursor := FnLift × alloc.vec.Vec U32 × Usize
  let Inv (c : Cursor) : Prop := RecordsFrom self c.1 (· = st.val)
  let Post (o : (core.result.Result Unit CompileError) × FnLift × alloc.vec.Vec U32) : Prop :=
    RecordsFrom self o.2.1 (· = st.val)
  unfold FnLift.propagate_edges_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (self, work, k) out (RecordsFrom.refl _ _) run
  · rintro ⟨cur, curWork, i⟩ ⟨next, nextWork, i'⟩ held step
    simp only [FnLift.propagate_edges_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨result, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨r1, s2, w2⟩, prop, step⟩ := (bind_eq_ok _ _ _).mp step
        have records := propagate_records prop
        cases r1 with
        | Err _ =>
          simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        | Ok _ =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨rfl, rfl, rfl⟩ : (s2, w2, _) = (next, nextWork, i') := by
            simpa using (ControlFlow.cont.inj (Result.ok_injective step))
          exact held.trans records
    · cases Result.ok_injective step
  · rintro ⟨cur, curWork, i⟩ o held step
    simp only [FnLift.propagate_edges_loop.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨result, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst step
        exact held
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨r1, s2, w2⟩, prop, step⟩ := (bind_eq_ok _ _ _).mp step
        have records := propagate_records prop
        cases r1 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
          subst step
          exact held.trans records
        | Ok _ =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact held

/-- One analysed instruction records only its output stack, and keeps the invariant. -/
theorem handler_instruction_tops (free : TrimHandlerFree) {self : FnLift} {input : LiftInput}
    {work : alloc.vec.Vec U32} {st : Stack} {i : Usize} {out}
    (sound : TopsSound self) (tops : TopsRecorded self st.val)
    (run : FnLift.handler_instruction self input work st i = ok out) :
    ∀ live, out.1 = .Ok live → TopsSound out.2.1 ∧ TopsRecorded out.2.1 out.2.2.2.val := by
  have facts := handler_instruction_facts run
  -- the records come from the edges and the push label, both with the output stack
  have records : RecordsFrom self out.2.1 (· = out.2.2.2.val) := by
    unfold FnLift.handler_instruction at run
    obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [clone_effect, bind_ok] at run
    obtain ⟨⟨fits, st1⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases fits with
    | false =>
      simp only at run
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := (Result.ok_injective run).symm
      exact RecordsFrom.refl _ _
    | true =>
      simp only at run
      obtain ⟨⟨r, self1, work1⟩, edgesRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have first := propagate_edges_records edgesRun
      cases r with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        subst run
        exact first
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
        cases push : e.push with
        | none =>
          simp only [push] at run
          obtain rfl := (Result.ok_injective run).symm
          exact first
        | some handler =>
          obtain ⟨y, lab, isCatch⟩ := handler
          simp only [push] at run
          obtain ⟨result, _, run⟩ := (bind_eq_ok _ _ _).mp run
          cases result with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
            subst run
            exact first
          | Ok target =>
            simp only [bind_ok] at run
            obtain ⟨⟨r2, self2, work2⟩, prop, run⟩ := (bind_eq_ok _ _ _).mp run
            have second := propagate_records prop
            cases r2 with
            | Err _ =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
              subst run
              exact first.trans second
            | Ok _ =>
              simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
              obtain rfl := (Result.ok_injective run).symm
              exact first.trans second
  intro live ok
  obtain ⟨keeps, result⟩ := facts
  obtain ⟨e, read, apply, _, _, pushes⟩ := result live ok
  have output : TopsRecorded out.2.1 out.2.2.2.val := by
    obtain ⟨n, prefixEq⟩ := apply_stack_prefix free apply
    have grown := tops.grow keeps.grows
    cases push : e.push with
    | none =>
      rw [prefixEq, push]
      simpa using grown.take n
    | some row =>
      obtain ⟨y, lab, isCatch⟩ := row
      rw [push, Option.toList_some] at prefixEq
      by_cases full : (st.val ++ [(y, lab, isCatch)]).length ≤ n
      · rw [List.take_of_length_le full] at prefixEq
        rw [prefixEq]
        exact (tops.grow keeps.grows).push fun target named =>
          ⟨_, pushes y lab isCatch target push (named.frozen keeps.grows), prefixEq⟩
      · rw [prefixEq]
        have shorter : n ≤ st.val.length := by simp at full; omega
        rw [List.take_append_of_le_length shorter]
        exact grown.take n
  refine ⟨fun b st' held => ?_, output⟩
  rcases records b st' held with old | new
  · exact (sound b st' old).grow keeps.grows
  · rw [new]; exact output

/-- The walk through a block keeps the invariant and the current stack's tops recorded. -/
theorem reaches_tops (free : TrimHandlerFree) {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {bm : beam.BeamModule} {mc : ssa.program.ModCtx} {s1 : Slice ssa.LitNode} {work : alloc.vec.Vec U32}
    {st : Stack} {i stop : Usize} {out}
    (sound : TopsSound self) (tops : TopsRecorded self st.val)
    (run : FnLift.handler_reaches_block_end_loop self s a bm mc s1 work st i stop = ok out) :
    ∀ live, out.1 = .Ok live → TopsSound out.2.1 ∧ TopsRecorded out.2.1 out.2.2.2.val := by
  let Cursor := FnLift × alloc.vec.Vec U32 × Stack × Usize
  let Inv (c : Cursor) : Prop := TopsSound c.1 ∧ TopsRecorded c.1 c.2.2.1.val
  let Post (o : (core.result.Result Bool CompileError) × FnLift × alloc.vec.Vec U32 × Stack) : Prop :=
    ∀ live, o.1 = .Ok live → TopsSound o.2.1 ∧ TopsRecorded o.2.1 o.2.2.2.val
  unfold FnLift.handler_reaches_block_end_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (self, work, st, i) out ⟨sound, tops⟩ run
  · rintro ⟨cur, curWork, stc, ic⟩ ⟨next, nextWork, stn, inext⟩ ⟨curSound, curTops⟩ step
    simp only [FnLift.handler_reaches_block_end_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨⟨r, s2, w2, st2⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
      have kept := handler_instruction_tops free curSound curTops instr
      cases r with
      | Err _ => simp at step
      | Ok live =>
        cases live with
        | false => simp at step
        | true =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨rfl, rfl, rfl, rfl⟩ : (s2, w2, st2, _) = (next, nextWork, stn, inext) := by
            simpa using (ControlFlow.cont.inj (Result.ok_injective step))
          exact kept true rfl
  · rintro ⟨cur, curWork, stc, ic⟩ o ⟨curSound, curTops⟩ step
    simp only [FnLift.handler_reaches_block_end_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact fun _ _ => ⟨curSound, curTops⟩
    · obtain ⟨⟨r, s2, w2, st2⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
      have kept := handler_instruction_tops free curSound curTops instr
      cases r with
      | Err _ =>
        simp at step
        subst step
        intro _ ok
        cases ok
      | Ok live =>
        cases live with
        | true =>
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        | false =>
          simp at step
          subst step
          exact fun _ _ => kept false rfl

/-- Processing a block keeps the invariant: the walk starts from a recorded stack and
falls through with the stack at the block's end. -/
theorem handler_block_tops (free : TrimHandlerFree) {self : FnLift} {input : LiftInput}
    {work : alloc.vec.Vec U32} {b : Usize} {out} (small : b.val + 1 ≤ U32.max)
    (sound : TopsSound self) (run : FnLift.handler_block self input work b = ok out) :
    out.1 = .Ok () → TopsSound out.2.1 := by
  unfold FnLift.handler_block at run
  obtain ⟨entry, read, run⟩ := (bind_eq_ok _ _ _).mp run
  have found := index_some read
  cases entry with
  | none =>
    obtain rfl := (Result.ok_injective run).symm
    exact fun _ => sound
  | some st0 =>
    dsimp only at run
    rw [clone_stack, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, self1, work1, st1⟩, walkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have walked := reaches_tops free sound (sound b.val st0 found) walkRun
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      subst run
      intro ok
      cases ok
    | Ok live =>
      obtain ⟨sound1, tops1⟩ := walked live rfl
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases live with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain rfl := (Result.ok_injective run).symm
        exact fun _ => sound1
      | true =>
        simp only [ite_true] at run
        obtain ⟨next, advance, run⟩ := (bind_eq_ok _ _ _).mp run
        have nextVal := BeamcProofs.Ssa.add1_ok _ _ advance
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r1, self2, work2⟩, prop, run⟩ := (bind_eq_ok _ _ _).mp run
          have records := propagate_records prop
          obtain ⟨keeps2, _⟩ := propagate_keeps (by omega) prop
          have output : TopsSound self2 := fun b' st' held => by
            rcases records b' st' held with old | new
            · exact (sound1 b' st' old).grow keeps2.grows
            · rw [new]; exact tops1.grow keeps2.grows
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
            subst run
            intro ok
            cases ok
          | Ok _ =>
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
            obtain rfl := (Result.ok_injective run).symm
            exact fun _ => output
        · obtain rfl := (Result.ok_injective run).symm
          exact fun _ => sound1

/-- The worklist loop keeps the invariant. -/
theorem worklist_tops (free : TrimHandlerFree) {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {s1 : String}
    {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec beam.ExportEntry} {v2 : alloc.vec.Vec beam.ImportEntry}
    {v3 : alloc.vec.Vec beam.FunEntry} {v4 : alloc.vec.Vec (alloc.vec.Vec U8)}
    {v5 : alloc.vec.Vec beam.NativeRecordDef} {v6 : alloc.vec.Vec beam.LineEntry} {v7 : alloc.vec.Vec U8}
    {v8 : alloc.vec.Vec beam.BeamInstr} {i i1 i2 : U32} {v9 : alloc.vec.Vec beam.ExportEntry}
    {v10 : alloc.vec.Vec U8} {v11 : alloc.vec.Vec String} {v12 v13 v14 : alloc.vec.Vec U8}
    {o : Option (U32 × U32)} {v15 : alloc.vec.Vec (U32 × U32)} {i3 : U32} {mc : ssa.program.ModCtx}
    {s2 : Slice ssa.LitNode} {work : alloc.vec.Vec U32} {wi : Usize} {out}
    (width : self.entry_state.val.length ≤ U32.max) (pending : Pending self work) (sound : TopsSound self)
    (run : FnLift.handler_analysis_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14
      o v15 i3 mc s2 work wi = ok out) :
    out.1 = .Ok () → TopsSound out.2 := by
  let Cursor := FnLift × alloc.vec.Vec U32 × Usize
  let Inv (c : Cursor) : Prop := Grows self c.1 ∧ Pending c.1 c.2.1 ∧ TopsSound c.1
  let Post (r : (core.result.Result Unit CompileError) × FnLift) : Prop := r.1 = .Ok () → TopsSound r.2
  unfold FnLift.handler_analysis_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (self, work, wi) out
    ⟨Grows.refl _, pending, sound⟩ run
  · rintro ⟨cur, curWork, ci⟩ ⟨next, nextWork, ni⟩ ⟨grows, pending', sound'⟩ step
    simp only [FnLift.handler_analysis_loop.body] at step
    split at step
    · obtain ⟨w, wRead, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s3, w3⟩, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      have wAt := index_some wRead
      obtain ⟨st0, recorded⟩ := pending' _ _ wAt
      have small : (UScalar.cast .Usize w).val + 1 ≤ U32.max := by
        rw [cast_usize_u32]
        have inside' := (List.getElem?_eq_some_iff.mp recorded).1
        rw [grows.width] at inside'
        omega
      obtain ⟨keeps, _⟩ := handler_block_facts small blockRun
      have kept := handler_block_tops free small sound' blockRun
      cases r with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨rfl, rfl, rfl⟩ : (s3, w3, _) = (next, nextWork, ni) := by
          simpa using (ControlFlow.cont.inj (Result.ok_injective step))
        exact ⟨grows.trans keeps.grows, keeps.pending pending', kept rfl⟩
    · cases Result.ok_injective step
  · rintro ⟨cur, curWork, ci⟩ r ⟨grows, pending', sound'⟩ step
    simp only [FnLift.handler_analysis_loop.body] at step
    split at step
    · obtain ⟨w, wRead, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r', s3, w3⟩, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      cases r' with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst step
        intro ok
        cases ok
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact fun _ => sound'

/-- **After a successful handler analysis from no recorded entries, every row of a recorded
entry stack names a label whose block records the stack up to that row** (under
`TRIM-HANDLER-FREE`). -/
theorem analysis_tops (free : TrimHandlerFree) {self fin : FnLift} {input : LiftInput}
    (fresh : self.entry_state.val = []) (width : self.bstart.val.length ≤ U32.max)
    (run : FnLift.handler_analysis self input = ok (.Ok (), fin)) : TopsSound fin := by
  unfold FnLift.handler_analysis at run
  obtain ⟨v, resize, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v', resized, vVal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (alloc.vec.Vec.resize_spec (core.option.Option.Insts.CoreCloneClone
      (core.clone.CloneallocvecVec (BuiltinClone (U32 × U32 × Bool)))) self.entry_state
      (alloc.vec.Vec.len self.bstart) none (by
        simp [core.option.Option.Insts.CoreCloneClone.clone]))
  obtain rfl := Result.ok_injective (resize.symm.trans resized)
  rw [fresh] at vVal
  let start : FnLift := { self with entry_state := v }
  have startWidth : start.entry_state.val.length ≤ U32.max := by
    change v.val.length ≤ U32.max
    rw [vVal]
    simpa [List.resize] using width
  have empty : ∀ b st, ¬Recorded start b st := by
    intro b st held
    change v.val[b]? = some (some st) at held
    rw [vVal] at held
    simp [List.resize, List.getElem?_replicate] at held
  have sound0 : TopsSound start := fun b st held => (empty b st held).elim
  have pending0 : Pending start (alloc.vec.Vec.new U32) := fun j w at' => by simp at at'
  have nilTops : ∀ s : FnLift, TopsRecorded s (alloc.vec.Vec.new (U32 × U32 × Bool)).val := fun s => by
    simpa using TopsRecorded.nil s
  obtain ⟨⟨r, self1, work⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨keeps1, _⟩ := propagate_keeps (by simp [U32.max]) first
  have records1 := propagate_records first
  have sound1 : TopsSound self1 := fun b st held => by
    rcases records1 b st held with old | new
    · exact (sound0 b st old).grow keeps1.grows
    · rw [new]; exact nilTops _
  cases r with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok _ =>
    simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨result, blockRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok target =>
      simp only [bind_ok] at run
      obtain ⟨⟨r2, self2, work2⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, small⟩ := block_of_label_ok blockRun
      obtain ⟨keeps2, _⟩ := propagate_keeps small second
      have records2 := propagate_records second
      have sound2 : TopsSound self2 := fun b st held => by
        rcases records2 b st held with old | new
        · exact (sound1 b st old).grow keeps2.grows
        · rw [new]; exact nilTops _
      cases r2 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
        have keeps := keeps1.trans keeps2
        have width2 : self2.entry_state.val.length ≤ U32.max := by
          rw [keeps.grows.width]; exact startWidth
        exact worklist_tops free width2 (keeps.pending pending0) sound2 run rfl

/-- Along an analysis walk whose visited instructions have their pushes recorded, the stack keeps
its tops recorded. -/
theorem walk_tops (free : TrimHandlerFree) {fin : FnLift} {stop : Usize} {start : Stack × Usize}
    (startTops : TopsRecorded fin start.1.val)
    (done : ∀ (stj : Stack) (j : Usize), AnalysisWalk fin stop start (stj, j) → j.val < stop.val →
      EdgesRecorded fin fin stj j) :
    ∀ {c : Stack × Usize}, AnalysisWalk fin stop start c → TopsRecorded fin c.1.val := by
  intro c walk
  induction walk with
  | refl => exact startTops
  | @step st st' i next e prior inside read apply _ _ ih =>
    have edges := (done st i prior inside).2 e st' read apply
    obtain ⟨n, prefixEq⟩ := apply_stack_prefix free apply
    change TopsRecorded fin st'.val
    cases push : e.push with
    | none =>
      rw [prefixEq, push]
      simpa using ih.take n
    | some row =>
      obtain ⟨y, lab, isCatch⟩ := row
      rw [push, Option.toList_some] at prefixEq
      by_cases full : (st.val ++ [(y, lab, isCatch)]).length ≤ n
      · rw [List.take_of_length_le full] at prefixEq
        rw [prefixEq]
        exact ih.push fun target named => ⟨_, edges.2 y lab isCatch target push named, prefixEq⟩
      · rw [prefixEq]
        have shorter : n ≤ st.val.length := by simp at full; omega
        rw [List.take_append_of_le_length shorter]
        exact ih.take n

/-- The invariant reads only the entry and label tables. -/
theorem TopsSound.tables {s t : FnLift} (entries : t.entry_state = s.entry_state)
    (labels : t.label_block = s.label_block) (held : TopsSound s) : TopsSound t := by
  have recorded : Recorded t = Recorded s := by
    funext b st
    unfold Recorded
    rw [entries]
  have named : LabelBlock t = LabelBlock s := by
    funext label target
    unfold LabelBlock
    rw [labels]
  unfold TopsSound TopsRecorded
  rw [recorded, named]
  exact held

/-- **The top handler row's label block records the whole stack**: given the walk to the stack
and its tops recorded, the last row's label block (when it has one) records the stack itself. -/
theorem TopsRecorded.top {s : FnLift} {st : Stack} {row : U32 × U32 × Bool} {target : Usize}
    (held : TopsRecorded s st.val) (top : st.val.getLast? = some row) (named : LabelBlock s row.2.1 target) :
    Recorded s target.val st := by
  have nonempty : st.val ≠ [] := by
    intro empty
    rw [empty] at top
    cases top
  have at' : st.val[st.val.length - 1]? = some row := by
    rw [List.getLast?_eq_getElem?] at top
    exact top
  obtain ⟨st', recorded, eq⟩ := held _ row at' target named
  have len : st.val.length - 1 + 1 = st.val.length := by
    have := List.length_pos_of_ne_nil nonempty
    omega
  rw [len, List.take_length] at eq
  have same : st' = st := alloc.vec.Vec.ext _ _ eq
  rw [same] at recorded
  exact recorded

end BeamcProofs.Sim.BeamToSsa.LiftHandlerAnalysis
