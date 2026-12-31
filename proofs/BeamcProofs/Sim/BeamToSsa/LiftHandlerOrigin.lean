import BeamcProofs.Sim.BeamToSsa.LiftPushEdges
import BeamcProofs.Sim.BeamToSsa.LiftEffectFields
import BeamcProofs.Sim.BeamToSsa.LiftHandlerStack
import BeamcProofs.Sim.BeamToSsa.LiftEdgeProduction

/-!
# Where a handler-stack row comes from (LV 12-14, EXC-EDGE-LANDING)

Every row `(y, label, isCatch)` of the lifter's handler stack was pushed by a `try` (`isCatch =
false`) or `catch` (`isCatch = true`) instruction of the module whose label operand is `label`
(`effect_of`, `lift.rs:1059`): pops and trims only drop rows or renumber their Y slot. This file
proves it for `effect_of` (`effect_push_origin`), for `apply_stack` (`apply_stack_pushed`), for the
handler analysis's recorded entry stacks, and for the stack at a live emission cursor.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)
open scoped LiftSelectEdges

/-- A handler row's label and kind name a `try` / `catch` instruction of the module. -/
def Pushed (m : beam.BeamModule) (label : U32) (isCatch : Bool) : Prop :=
  ∃ (j : Nat) (ins : beam.BeamInstr) (a : beam.BeamArg),
    m.code.val[j]? = some ins ∧ (ins.opcode = 104#u16 ∨ ins.opcode = 62#u16) ∧
    isCatch = decide (ins.opcode = 62#u16) ∧ ins.args.val[1]? = some a ∧ ssa.lift.label_of a = ok label

/-- Every row of a handler stack was pushed by a `try` / `catch` of the module. -/
def StackPushed (m : beam.BeamModule) (st : alloc.vec.Vec (U32 × U32 × Bool)) : Prop :=
  ∀ r ∈ st.val, Pushed m r.2.1 r.2.2

theorem op_of_bv {op target : U16} (same : op.bv = target.bv) : op = target := by
  cases op; cases target; cases same; rfl

/-- **`effect_of` pushes only for `try` / `catch`, their label operand.** -/
theorem effect_push_origin {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {y label : U32} {isCatch : Bool} (pushed : e0.push = some (y, label, isCatch)) :
    Pushed input.m label isCatch := by
  have indexed := LiftRegisters.indexed_of_getElem? _ _ _ atIndex
  cases handler : LiftEffectFields.handlerOpcode ins.opcode
  · have fields := LiftEffectFields.Worker.effect_of s input j indexed handler _ run
    simp [LiftEffectFields.resultFields, LiftEffectFields.fieldsOf, LiftEffectFields.defaultFields,
      pushed] at fields
  unfold FnLift.effect_of at run
  rw [indexed, bind_ok] at run
  obtain ⟨e, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  have freshPush : e.push = none := by
    unfold BeamcCore.Lift.ssa.lift.Eff.new at fresh
    cases Result.ok_injective fresh
    rfl
  simp only [LiftEffectFields.handlerOpcode, Bool.or_eq_true, decide_eq_true_eq] at handler
  rcases handler with ((((h | h) | h) | h) | h) | h
  · -- catch (62)
    have opcode := op_of_bv (target := 62#u16) h
    rw [opcode] at run
    reduce_at run
    obtain ⟨a0, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨y', _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a1, a1At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    simp only [Option.some.injEq, Prod.mk.injEq] at pushed
    obtain ⟨-, rfl, rfl⟩ := pushed
    obtain ⟨inside, a1Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a1At
    exact ⟨j.val, ins, a1, atIndex, .inr opcode, by simp [opcode, beam.opcodes.OP_CATCH],
      by rw [show (1 : Nat) = (1#usize).val from rfl, List.getElem?_eq_getElem inside, a1Val], targetRun⟩
  · -- catch_end (63)
    have opcode := op_of_bv (target := 63#u16) h
    rw [opcode] at run
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, e1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have : e1.push = none := by
      cases o with
      | none => cases Result.ok_injective e1Run; exact freshPush
      | some r =>
        obtain ⟨_, _, e1Run⟩ := (bind_eq_ok _ _ _).mp e1Run
        cases Result.ok_injective e1Run; exact freshPush
    simp [this] at pushed
  · -- try (104)
    have opcode := op_of_bv (target := 104#u16) h
    rw [opcode] at run
    reduce_at run
    obtain ⟨a0, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨y', _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨a1, a1At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨target, targetRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    simp only [Option.some.injEq, Prod.mk.injEq] at pushed
    obtain ⟨-, rfl, rfl⟩ := pushed
    obtain ⟨inside, a1Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a1At
    exact ⟨j.val, ins, a1, atIndex, .inl opcode, by simp [opcode, beam.opcodes.OP_CATCH],
      by rw [show (1 : Nat) = (1#usize).val from rfl, List.getElem?_eq_getElem inside, a1Val], targetRun⟩
  · -- try_end (105)
    have opcode := op_of_bv (target := 105#u16) h
    rw [opcode] at run
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, e1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have : e1.push = none := by
      cases o with
      | none => cases Result.ok_injective e1Run; exact freshPush
      | some r =>
        obtain ⟨_, _, e1Run⟩ := (bind_eq_ok _ _ _).mp e1Run
        cases Result.ok_injective e1Run; exact freshPush
    simp [this] at pushed
  · -- try_case (106)
    have opcode := op_of_bv (target := 106#u16) h
    rw [opcode] at run
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨o, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, e1Run, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have : e1.push = none := by
      cases o with
      | none => cases Result.ok_injective e1Run; exact freshPush
      | some r =>
        obtain ⟨_, _, e1Run⟩ := (bind_eq_ok _ _ _).mp e1Run
        cases Result.ok_injective e1Run; exact freshPush
    simp [this] at pushed
  · -- trim (136)
    have opcode := op_of_bv (target := 136#u16) h
    rw [opcode] at run
    reduce_at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    simp [freshPush] at pushed

/-! ## `apply_stack` keeps the rows' labels and kinds -/

abbrev Rows := alloc.vec.Vec (U32 × U32 × Bool)

/-- Rows whose label and kind satisfy `Q`. -/
def RowsOk (Q : U32 × Bool → Prop) (st : Rows) : Prop := ∀ r ∈ st.val, Q r.2

theorem rowsOk_set {Q : U32 × Bool → Prop} {st : Rows} (held : RowsOk Q st) {k : Usize}
    (inside : k.val < st.val.length) (y : U32) :
    RowsOk Q (st.set k (y, (st.val[k.val]'inside).2)) := by
  intro r mem
  rw [alloc.vec.Vec.set_val_eq] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | new
  · exact held r old
  · subst new; exact held (st.val[k.val]'inside) (List.getElem_mem inside)

/-- The trim loops (`apply_stack_loop0` / `_loop2`) renumber Y slots only. -/
theorem trim_loop0_rows {Q : U32 × Bool → Prop} {st : Rows} {n : U32} {k : Usize} {out : Rows × Usize}
    (held : RowsOk Q st) (run : FnLift.apply_stack_loop0 st n k = ok out) : RowsOk Q out.1 := by
  let body (c : Rows × Usize) := FnLift.apply_stack_loop0.body n c.1 c.2
  refine BeamcProofs.Opt.Escape.loop_success body (fun c => RowsOk Q c.1) (fun o => RowsOk Q o.1)
    ?_ ?_ (st, k) out held run
  · rintro ⟨cur, idx⟩ next inv step
    simp only [body, FnLift.apply_stack_loop0.body] at step
    split at step
    · obtain ⟨⟨i2, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      try simp only [Aeneas.Std.uncurry_apply_pair] at step
      by_cases hc : i2 ≥ n <;> simp only [hc, ↓reduceIte] at step
      · obtain ⟨⟨⟨i3, i4, b⟩, back⟩, mutAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i5, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨inside, itemEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ mutAt
        have pair : (i4, b) = (cur.val[idx.val]'inside).2 := by rw [← itemEq]
        change RowsOk Q (cur.set idx (i5, i4, b))
        rw [show ((i5, i4, b) : U32 × U32 × Bool) = (i5, (cur.val[idx.val]'inside).2) by rw [← pair]]
        exact rowsOk_set inv inside i5
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, idx⟩ o inv step
    simp only [body, FnLift.apply_stack_loop0.body] at step
    split at step
    · obtain ⟨⟨i2, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      try simp only [Aeneas.Std.uncurry_apply_pair] at step
      by_cases hc : i2 ≥ n <;> simp only [hc, ↓reduceIte] at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm; exact inv
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm; exact inv

theorem trim_loop2_rows {Q : U32 × Bool → Prop} {st : Rows} {n : U32} {k : Usize} {out : Rows × Usize}
    (held : RowsOk Q st) (run : FnLift.apply_stack_loop2 st n k = ok out) : RowsOk Q out.1 := by
  let body (c : Rows × Usize) := FnLift.apply_stack_loop2.body n c.1 c.2
  refine BeamcProofs.Opt.Escape.loop_success body (fun c => RowsOk Q c.1) (fun o => RowsOk Q o.1)
    ?_ ?_ (st, k) out held run
  · rintro ⟨cur, idx⟩ next inv step
    simp only [body, FnLift.apply_stack_loop2.body] at step
    split at step
    · obtain ⟨⟨i2, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      try simp only [Aeneas.Std.uncurry_apply_pair] at step
      by_cases hc : i2 ≥ n <;> simp only [hc, ↓reduceIte] at step
      · obtain ⟨⟨⟨i3, i4, b⟩, back⟩, mutAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i5, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨k1, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        obtain ⟨inside, itemEq, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ mutAt
        have pair : (i4, b) = (cur.val[idx.val]'inside).2 := by rw [← itemEq]
        change RowsOk Q (cur.set idx (i5, i4, b))
        rw [show ((i5, i4, b) : U32 × U32 × Bool) = (i5, (cur.val[idx.val]'inside).2) by rw [← pair]]
        exact rowsOk_set inv inside i5
      · cases Result.ok_injective step
    · cases Result.ok_injective step
  · rintro ⟨cur, idx⟩ o inv step
    simp only [body, FnLift.apply_stack_loop2.body] at step
    split at step
    · obtain ⟨⟨i2, _, _⟩, _, step⟩ := (bind_eq_ok _ _ _).mp step
      try simp only [Aeneas.Std.uncurry_apply_pair] at step
      by_cases hc : i2 ≥ n <;> simp only [hc, ↓reduceIte] at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm; exact inv
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm; exact inv

/-- The pop loop (`apply_stack_loop1`) copies rows of its input. -/
theorem copy_loop1_rows {Q : U32 × Bool → Prop} {st out0 : Rows} {n k : Usize} {out : Rows}
    (held : RowsOk Q st) (start : RowsOk Q out0) (run : FnLift.apply_stack_loop1 st n out0 k = ok out) :
    RowsOk Q out := by
  let body (c : Rows × Usize) := FnLift.apply_stack_loop1.body st n c.1 c.2
  refine BeamcProofs.Opt.Escape.loop_success body (fun c => RowsOk Q c.1) (fun o => RowsOk Q o)
    ?_ ?_ (out0, k) out start run
  · rintro ⟨cur, idx⟩ next inv step
    simp only [body, FnLift.apply_stack_loop1.body] at step
    split at step
    · obtain ⟨row, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨updated, appended, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
      obtain ⟨bound, rowAt⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
      intro r mem
      change r ∈ updated.val at mem
      rw [BeamcProofs.Ssa.push_ok _ _ _ appended] at mem
      rcases List.mem_append.mp mem with old | new
      · exact inv r old
      · rw [List.mem_singleton.mp new, rowAt]; exact held _ (List.getElem_mem bound)
    · cases Result.ok_injective step
  · rintro ⟨cur, idx⟩ o inv step
    simp only [body, FnLift.apply_stack_loop1.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm; exact inv

/-- **`apply_stack` keeps every row's label and kind, and adds only the pushed one.** -/
theorem apply_stack_rows {Q : U32 × Bool → Prop} {st st' : Rows} {e : BeamcCore.Lift.ssa.lift.Eff}
    {fits : Bool} (run : FnLift.apply_stack st e = ok (fits, st')) (held : RowsOk Q st)
    (pushed : ∀ p, e.push = some p → Q p.2) : RowsOk Q st' := by
  unfold FnLift.apply_stack at run
  obtain ⟨st1, pushRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have held1 : RowsOk Q st1 := by
    cases hp : e.push with
    | none => rw [hp] at pushRun; cases Result.ok_injective pushRun; exact held
    | some p =>
      rw [hp] at pushRun
      intro r mem
      rw [BeamcProofs.Ssa.push_ok _ _ _ pushRun] at mem
      rcases List.mem_append.mp mem with old | new
      · exact held r old
      · rw [List.mem_singleton.mp new]; exact pushed p hp
  cases hpop : e.pop with
  | none =>
    rw [hpop] at run
    simp only at run
    split at run
    · obtain ⟨⟨st2, k⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have rows := trim_loop0_rows held1 loopRun
      change (if k = st2.len then (do let b ← st2.is_empty; ok (b, st2)) else ok (false, st2)) =
        ok (fits, st') at run
      -- `TRIM-HANDLER-FREE`: the trim also asks for an empty stack
      have e : st' = st2 := by
        split at run
        · simp only [alloc.vec.Vec.is_empty, bind_ok, Result.ok.injEq, Prod.mk.injEq] at run
          exact run.2.symm
        · simp only [Result.ok.injEq, Prod.mk.injEq] at run
          exact run.2.symm
      subst e; exact rows
    · cases (Prod.mk.inj (Result.ok_injective run)).2; exact held1
  | some y =>
    rw [hpop] at run
    simp only [alloc.vec.Vec.is_empty, bind_ok] at run
    split at run
    · cases (Prod.mk.inj (Result.ok_injective run)).2; exact held1
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨slot, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
      try simp only [Aeneas.Std.uncurry_apply_pair] at run
      by_cases hc : (slot != y) = true <;> simp only [hc, ↓reduceIte] at run
      · cases (Prod.mk.inj (Result.ok_injective run)).2; exact held1
      · obtain ⟨n, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨copied, copiedRun, run⟩ := (bind_eq_ok _ _ _).mp run
        have copiedOk := copy_loop1_rows held1 (fun r mem => by first | cases mem | simp [alloc.vec.Vec.with_capacity] at mem) copiedRun
        split at run
        · obtain ⟨⟨st2, k⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
          have rows := trim_loop2_rows copiedOk loopRun
          change (if k = st2.len then ok (decide (st2.length = 0), st2) else ok (false, st2)) =
            ok (fits, st') at run
          have e : st' = st2 := by
            split at run <;> simp only [Result.ok.injEq, Prod.mk.injEq] at run <;> exact run.2.symm
          subst e; exact rows
        · cases (Prod.mk.inj (Result.ok_injective run)).2; exact copiedOk

/-! ## The handler analysis records only pushed rows -/

open LiftHandlerAnalysis (Stack Recorded)

/-- Every recorded entry stack satisfies `P`. -/
def RecP (P : Rows → Prop) (s : FnLift) : Prop := ∀ b st, Recorded s b st → P st

/-- Every recorded entry stack's rows satisfy `Q`. -/
def RecOk (Q : U32 × Bool → Prop) (s : FnLift) : Prop := RecP (RowsOk Q) s

/-- `t` is `s` with other entry stacks: the analysis changes nothing else. -/
def Same (s t : FnLift) : Prop := t = { s with entry_state := t.entry_state }

theorem Same.refl (s : FnLift) : Same s s := rfl

theorem Same.trans {s t u : FnLift} (first : Same s t) (second : Same t u) : Same s u := by
  unfold Same at *
  rw [second, first]

/-- The analysed effects of `base` push only rows satisfying `Q`. -/
def PushOk (Q : U32 × Bool → Prop) (base : FnLift) : Prop :=
  ∀ i e, FnLift.eff base i = ok e → ∀ p, e.push = some p → Q p.2

theorem PushOk.same {Q : U32 × Bool → Prop} {s t : FnLift} (held : PushOk Q s) (same : Same s t) :
    PushOk Q t := by
  intro i e read
  apply held i e
  rw [same] at read
  exact read

theorem clone_rows (stack : Rows) :
    alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32 × Bool)) stack = ok stack := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := stack.slice) (clone := (BuiltinClone (U32 × U32 × Bool)).clone) (fun _ _ => rfl))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone (BuiltinClone (U32 × U32 × Bool)).clone stack.slice) _ = _
  rw [run, bind_ok]

theorem clone_vec' {α : Type} (inst : core.clone.Clone α) (v : alloc.vec.Vec α)
    (same : ∀ x : α, inst.clone x = ok x) : alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨copy, run, equal⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
    (Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => same x))
  subst copy
  unfold alloc.vec.CloneVec.clone
  change Std.bind (Slice.clone inst.clone v.slice) _ = _
  rw [run, bind_ok]

theorem clone_option' {α : Type} (inst : core.clone.Clone α) (v : Option α)
    (same : ∀ x : α, inst.clone x = ok x) :
    core.option.Option.Insts.CoreCloneClone.clone inst v = ok v := by
  cases v <;> simp [core.option.Option.Insts.CoreCloneClone.clone, same, bind_ok]

theorem clone_eff (effect : BeamcCore.Lift.ssa.lift.Eff) :
    BeamcCore.Lift.ssa.lift.Eff.Insts.CoreCloneClone.clone effect = ok effect := by
  have vec (v : alloc.vec.Vec U32) := clone_vec' core.clone.CloneU32 v (fun _ => rfl)
  have pair (v : Option (U32 × U16)) := clone_option' (BuiltinClone _) v (fun _ => rfl)
  have handler (v : Option (U32 × U32 × Bool)) := clone_option' (BuiltinClone _) v (fun _ => rfl)
  have slot (v : Option U32) := clone_option' core.clone.CloneU32 v (fun _ => rfl)
  cases effect
  simp only [BeamcCore.Lift.ssa.lift.Eff.Insts.CoreCloneClone.clone, vec, pair, handler, slot, lift, bind_ok]

/-- `propagate` records `st` or nothing. -/
theorem propagate_rec {P : Rows → Prop} {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32}
    {b : Usize} {st : Rows} {«at» : Usize} {out}
    (run : FnLift.propagate self input work b st «at» = ok out) (held : RecP P self) (rows : P st) :
    RecP P out.2.1 ∧ Same self out.2.1 := by
  unfold FnLift.propagate at run
  obtain ⟨old, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases old with
  | none =>
    dsimp only at run
    rw [clone_rows, bind_ok] at run
    obtain ⟨⟨_, back⟩, slot, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ slot
    obtain ⟨number, cast, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨pushed, push, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    refine ⟨fun k x rec => ?_, rfl⟩
    unfold Recorded at rec
    change (self.entry_state.set b (some st)).val[k]? = _ at rec
    rw [alloc.vec.Vec.set_val_eq] at rec
    by_cases same : k = b.val
    · subst same
      rw [List.getElem?_set_self inside] at rec
      obtain rfl := Option.some.inj (Option.some.inj rec)
      exact rows
    · rw [List.getElem?_set_ne (Ne.symm same)] at rec
      exact held k x rec
  | some previous =>
    dsimp only at run
    obtain ⟨differs, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases differs
    · obtain rfl := (Result.ok_injective run).symm; exact ⟨held, rfl⟩
    · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain rfl := (Result.ok_injective run).symm; exact ⟨held, rfl⟩

theorem propagate_edges_rec {P : Rows → Prop} {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {bm : beam.BeamModule} {mc : ssa.program.ModCtx} {s1 : Slice ssa.LitNode} {work : alloc.vec.Vec U32}
    {edges : Slice U32} {st : Rows} {«at» k : Usize} {out}
    (run : FnLift.propagate_edges_loop self s a bm mc s1 work edges st «at» k = ok out)
    (held : RecP P self) (rows : P st) : RecP P out.2.1 ∧ Same self out.2.1 := by
  unfold FnLift.propagate_edges_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun c : FnLift × alloc.vec.Vec U32 × Usize => RecP P c.1 ∧ Same self c.1)
    (fun o : (core.result.Result Unit CompileError) × FnLift × alloc.vec.Vec U32 => RecP P o.2.1 ∧ Same self o.2.1)
    ?_ ?_ (self, work, k) out ⟨held, rfl⟩ run
  · rintro ⟨cur, curWork, i⟩ ⟨next, nextWork, i'⟩ ⟨inv, same⟩ step
    simp only [FnLift.propagate_edges_loop.body] at step
    split at step
    · obtain ⟨label, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨result, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok target =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨r1, s2, w2⟩, prop, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ok2, same2⟩ := propagate_rec prop inv rows
        cases r1 with
        | Err _ =>
          simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        | Ok _ =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at step
          obtain ⟨i1, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨rfl, rfl, rfl⟩ : (s2, w2, i1) = (next, nextWork, i') := by
            simpa using (ControlFlow.cont.inj (Result.ok_injective step))
          exact ⟨ok2, same.trans same2⟩
    · cases Result.ok_injective step
  · rintro ⟨cur, curWork, i⟩ o ⟨inv, same⟩ step
    simp only [FnLift.propagate_edges_loop.body] at step
    split at step
    · obtain ⟨label, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨result, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases result with
      | Err _ =>
        try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨inv, same⟩
      | Ok target =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨⟨r1, s2, w2⟩, prop, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ok2, same2⟩ := propagate_rec prop inv rows
        cases r1 with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
          subst step
          exact ⟨ok2, same.trans same2⟩
        | Ok _ =>
          simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at step
          obtain ⟨i1, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨inv, same⟩

theorem propagate_ok {Q : U32 × Bool → Prop} {self : FnLift} {input : LiftInput} {work : alloc.vec.Vec U32}
    {b : Usize} {st : Rows} {«at» : Usize} {out}
    (run : FnLift.propagate self input work b st «at» = ok out) (held : RecOk Q self) (rows : RowsOk Q st) :
    RecOk Q out.2.1 ∧ Same self out.2.1 := propagate_rec run held rows

theorem propagate_edges_ok {Q : U32 × Bool → Prop} {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {bm : beam.BeamModule} {mc : ssa.program.ModCtx} {s1 : Slice ssa.LitNode} {work : alloc.vec.Vec U32}
    {edges : Slice U32} {st : Rows} {«at» k : Usize} {out}
    (run : FnLift.propagate_edges_loop self s a bm mc s1 work edges st «at» k = ok out)
    (held : RecOk Q self) (rows : RowsOk Q st) : RecOk Q out.2.1 ∧ Same self out.2.1 :=
  propagate_edges_rec run held rows

theorem handler_instruction_ok {Q : U32 × Bool → Prop} {self : FnLift} {input : LiftInput}
    {work : alloc.vec.Vec U32} {st : Rows} {i : Usize} {out}
    (run : FnLift.handler_instruction self input work st i = ok out)
    (held : RecOk Q self) (rows : RowsOk Q st) (pushOk : PushOk Q self) :
    RecOk Q out.2.1 ∧ RowsOk Q out.2.2.2 ∧ Same self out.2.1 := by
  unfold FnLift.handler_instruction at run
  obtain ⟨e, read, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [clone_eff, bind_ok] at run
  obtain ⟨⟨fits, st1⟩, apply, run⟩ := (bind_eq_ok _ _ _).mp run
  have rows1 : RowsOk Q st1 := apply_stack_rows apply rows (pushOk i e read)
  cases fits with
  | false =>
    simp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    exact ⟨held, rows1, rfl⟩
  | true =>
    simp only at run
    obtain ⟨⟨r, self1, work1⟩, edgesRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ok1, same1⟩ := propagate_edges_ok edgesRun held rows1
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      subst run
      exact ⟨ok1, rows1, same1⟩
    | Ok _ =>
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases push : e.push with
      | none =>
        simp only [push] at run
        obtain rfl := (Result.ok_injective run).symm
        exact ⟨ok1, rows1, same1⟩
      | some handler =>
        obtain ⟨y, lab, isCatch⟩ := handler
        simp only [push] at run
        obtain ⟨result, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases result with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          subst run
          exact ⟨ok1, rows1, same1⟩
        | Ok target =>
          simp only [bind_ok] at run
          obtain ⟨⟨r2, self2, work2⟩, prop, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨ok2, same2⟩ := propagate_ok prop ok1 rows1
          cases r2 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
            subst run
            exact ⟨ok2, rows1, same1.trans same2⟩
          | Ok _ =>
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
            obtain rfl := (Result.ok_injective run).symm
            exact ⟨ok2, rows1, same1.trans same2⟩

/-- One analysed instruction records its own resulting stack or nothing, when it succeeds. -/
theorem handler_instruction_rec {P : Rows → Prop} {self : FnLift} {input : LiftInput}
    {work : alloc.vec.Vec U32} {st : Rows} {i : Usize} {out} {live : Bool}
    (run : FnLift.handler_instruction self input work st i = ok out) (success : out.1 = .Ok live)
    (held : RecP P self) (rows : P out.2.2.2) : RecP P out.2.1 := by
  unfold FnLift.handler_instruction at run
  obtain ⟨e, read, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [clone_eff, bind_ok] at run
  obtain ⟨⟨fits, st1⟩, apply, run⟩ := (bind_eq_ok _ _ _).mp run
  cases fits with
  | false =>
    simp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := (Result.ok_injective run).symm
    exact held
  | true =>
    simp only at run
    obtain ⟨⟨r, self1, work1⟩, edgesRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      subst run
      cases success
    | Ok _ =>
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases push : e.push with
      | none =>
        simp only [push] at run
        obtain rfl := (Result.ok_injective run).symm
        exact (propagate_edges_rec edgesRun held rows).1
      | some handler =>
        obtain ⟨y, lab, isCatch⟩ := handler
        simp only [push] at run
        obtain ⟨result, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases result with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
          subst run
          cases success
        | Ok target =>
          simp only [bind_ok] at run
          obtain ⟨⟨r2, self2, work2⟩, prop, run⟩ := (bind_eq_ok _ _ _).mp run
          cases r2 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
            subst run
            cases success
          | Ok _ =>
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
            obtain rfl := (Result.ok_injective run).symm
            exact (propagate_rec prop (propagate_edges_rec edgesRun held rows).1 rows).1

theorem reaches_ok {Q : U32 × Bool → Prop} {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {bm : beam.BeamModule} {mc : ssa.program.ModCtx} {s1 : Slice ssa.LitNode} {work : alloc.vec.Vec U32}
    {st : Rows} {i stop : Usize} {out}
    (run : FnLift.handler_reaches_block_end_loop self s a bm mc s1 work st i stop = ok out)
    (held : RecOk Q self) (rows : RowsOk Q st) (pushOk : PushOk Q self) :
    RecOk Q out.2.1 ∧ RowsOk Q out.2.2.2 ∧ Same self out.2.1 := by
  let Inv (c : FnLift × alloc.vec.Vec U32 × Rows × Usize) : Prop :=
    Same self c.1 ∧ RecOk Q c.1 ∧ RowsOk Q c.2.2.1
  let Post (o : (core.result.Result Bool CompileError) × FnLift × alloc.vec.Vec U32 × Rows) : Prop :=
    RecOk Q o.2.1 ∧ RowsOk Q o.2.2.2 ∧ Same self o.2.1
  unfold FnLift.handler_reaches_block_end_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (self, work, st, i) out
    ⟨rfl, held, rows⟩ run
  · rintro ⟨cur, curWork, stc, ic⟩ ⟨next, nextWork, stn, inext⟩ ⟨grows, recOk, rowsOk⟩ step
    simp only [FnLift.handler_reaches_block_end_loop.body] at step
    split at step
    · cases Result.ok_injective step
    · obtain ⟨⟨r, s2, w2, st2⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ok2, rows2, same2⟩ := handler_instruction_ok instr recOk rowsOk (pushOk.same grows)
      cases r with
      | Err _ => simp at step
      | Ok live =>
        cases live with
        | false => simp at step
        | true =>
          obtain ⟨i1, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨rfl, rfl, rfl, rfl⟩ : (s2, w2, st2, i1) = (next, nextWork, stn, inext) := by
            simpa using (ControlFlow.cont.inj (Result.ok_injective step))
          exact ⟨grows.trans same2, ok2, rows2⟩
  · rintro ⟨cur, curWork, stc, ic⟩ o ⟨grows, recOk, rowsOk⟩ step
    simp only [FnLift.handler_reaches_block_end_loop.body] at step
    split at step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact ⟨recOk, rowsOk, grows⟩
    · obtain ⟨⟨r, s2, w2, st2⟩, instr, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ok2, rows2, same2⟩ := handler_instruction_ok instr recOk rowsOk (pushOk.same grows)
      cases r with
      | Err _ =>
        try simp only at step
        obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
        exact ⟨ok2, rows2, grows.trans same2⟩
      | Ok live =>
        cases live with
        | false =>
          try simp only [Bool.false_eq_true, ite_false] at step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          exact ⟨ok2, rows2, grows.trans same2⟩
        | true =>
          try simp only [ite_true] at step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step

theorem handler_block_ok {Q : U32 × Bool → Prop} {self : FnLift} {input : LiftInput}
    {work : alloc.vec.Vec U32} {b : Usize} {out}
    (run : FnLift.handler_block self input work b = ok out)
    (held : RecOk Q self) (pushOk : PushOk Q self) : RecOk Q out.2.1 ∧ Same self out.2.1 := by
  unfold FnLift.handler_block at run
  obtain ⟨entry, read, run⟩ := (bind_eq_ok _ _ _).mp run
  cases entry with
  | none => obtain rfl := (Result.ok_injective run).symm; exact ⟨held, rfl⟩
  | some st0 =>
    dsimp only at run
    rw [clone_rows, bind_ok] at run
    have rows0 : RowsOk Q st0 := by
      obtain ⟨inside, val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
      exact held b.val st0 (by unfold Recorded; rw [List.getElem?_eq_getElem inside, val])
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, self1, work1, st1⟩, walkRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨ok1, rows1, same1⟩ := reaches_ok walkRun held rows0 pushOk
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      subst run
      exact ⟨ok1, same1⟩
    | Ok live =>
      simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
      cases live with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        obtain rfl := (Result.ok_injective run).symm
        exact ⟨ok1, same1⟩
      | true =>
        simp only [ite_true] at run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        split at run
        · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨r1, self2, work2⟩, prop, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨ok2, same2⟩ := propagate_ok prop ok1 rows1
          cases r1 with
          | Err _ =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
            subst run
            exact ⟨ok2, same1.trans same2⟩
          | Ok _ =>
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
            obtain rfl := (Result.ok_injective run).symm
            exact ⟨ok2, same1.trans same2⟩
        · obtain rfl := (Result.ok_injective run).symm
          exact ⟨ok1, same1⟩

theorem analysis_loop_ok {Q : U32 × Bool → Prop} {self : FnLift} {s : Slice String} {a : Array U32 7#usize}
    {s1 : String}
    {v : alloc.vec.Vec String} {v1 : alloc.vec.Vec beam.ExportEntry} {v2 : alloc.vec.Vec beam.ImportEntry}
    {v3 : alloc.vec.Vec beam.FunEntry} {v4 : alloc.vec.Vec (alloc.vec.Vec U8)}
    {v5 : alloc.vec.Vec beam.NativeRecordDef} {v6 : alloc.vec.Vec beam.LineEntry} {v7 : alloc.vec.Vec U8}
    {v8 : alloc.vec.Vec beam.BeamInstr} {i i1 i2 : U32} {v9 : alloc.vec.Vec beam.ExportEntry}
    {v10 : alloc.vec.Vec U8} {v11 : alloc.vec.Vec String} {v12 v13 v14 : alloc.vec.Vec U8}
    {o : Option (U32 × U32)} {v15 : alloc.vec.Vec (U32 × U32)} {i3 : U32} {mc : ssa.program.ModCtx}
    {s2 : Slice ssa.LitNode} {work : alloc.vec.Vec U32} {wi : Usize} {out}
    (run : FnLift.handler_analysis_loop self s a s1 v v1 v2 v3 v4 v5 v6 v7 v8 i i1 i2 v9 v10 v11 v12 v13 v14
      o v15 i3 mc s2 work wi = ok out)
    (held : RecOk Q self) (pushOk : PushOk Q self) : RecOk Q out.2 := by
  let Inv (c : FnLift × alloc.vec.Vec U32 × Usize) : Prop :=
    Same self c.1 ∧ RecOk Q c.1
  unfold FnLift.handler_analysis_loop at run
  refine BeamcProofs.Opt.Escape.loop_success _ Inv (fun r => RecOk Q r.2) ?_ ?_ (self, work, wi) out
    ⟨rfl, held⟩ run
  · rintro ⟨cur, curWork, ci⟩ ⟨next, nextWork, ni⟩ ⟨grows, recOk⟩ step
    simp only [FnLift.handler_analysis_loop.body] at step
    split at step
    · obtain ⟨w, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨ci1, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r, s3, w3⟩, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ok3, grows3⟩ := handler_block_ok blockRun recOk (pushOk.same grows)
      cases r with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        obtain ⟨rfl, rfl, rfl⟩ : (s3, w3, ci1) = (next, nextWork, ni) := by
          simpa using (ControlFlow.cont.inj (Result.ok_injective step))
        exact ⟨grows.trans grows3, ok3⟩
    · cases Result.ok_injective step
  · rintro ⟨cur, curWork, ci⟩ r ⟨grows, recOk⟩ step
    simp only [FnLift.handler_analysis_loop.body] at step
    split at step
    · obtain ⟨w, _, step⟩ := (bind_eq_ok _ _ _).mp step
      simp only [lift, bind_ok] at step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨⟨r', s3, w3⟩, blockRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨ok3, -⟩ := handler_block_ok blockRun recOk (pushOk.same grows)
      cases r' with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at step
        subst step
        exact ok3
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at step
        cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      exact recOk
/-- **The handler analysis records only stacks whose rows satisfy `Q`**, when every analysed effect
pushes such a row. -/
theorem handler_analysis_ok {Q : U32 × Bool → Prop} {self fin : FnLift} {input : LiftInput}
    (fresh : self.entry_state.val = []) (pushOk : PushOk Q self)
    (run : FnLift.handler_analysis self input = ok (.Ok (), fin)) : RecOk Q fin := by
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
  have empty : RecOk Q start := by
    intro b st held
    change v.val[b]? = some (some st) at held
    rw [vVal] at held
    simp [List.resize, List.getElem?_replicate] at held
  have startPush : PushOk Q start := pushOk.same rfl
  obtain ⟨⟨r, self1, work⟩, first, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ok1, same1⟩ := propagate_ok first empty (fun r mem => by first | cases mem | simp at mem)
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
    obtain ⟨result, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases result with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok target =>
      simp only [bind_ok] at run
      obtain ⟨⟨r2, self2, work2⟩, second, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ok2, same2⟩ := propagate_ok second ok1 (fun r mem => by first | cases mem | simp at mem)
      cases r2 with
      | Err _ =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      | Ok _ =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
        exact analysis_loop_ok run ok2 ((startPush.same same1).same same2)

/-! ## At a live emission cursor -/

theorem stepStack_ok {Q : U32 × Bool → Prop} {base : FnLift} {stack : Rows} {idx : Usize}
    (pushOk : PushOk Q base) (rows : RowsOk Q stack) :
    RowsOk Q (LiftHandlerStack.stepStack base stack idx) := by
  unfold LiftHandlerStack.stepStack LiftStackFields.appliedStack
  split
  · next h =>
    obtain ⟨e, read, apply⟩ := Classical.choose_spec h
    exact apply_stack_rows apply rows (pushOk idx e read)
  · exact rows

theorem stackWalk_ok {Q : U32 × Bool → Prop} {base : FnLift} {start finish : Rows × Usize}
    (pushOk : PushOk Q base) (walk : LiftHandlerStack.StackWalk base start finish) (rows : RowsOk Q start.1) :
    RowsOk Q finish.1 := by
  induction walk with
  | refl => exact rows
  | step _ _ ih => exact stepStack_ok pushOk ih

/-! ## On a linked lift -/

/-- A row whose label and kind name a `try` / `catch` of `m`. -/
abbrev PushedRow (m : beam.BeamModule) (p : U32 × Bool) : Prop := Pushed m p.1 p.2

theorem effect_of_index {s : FnLift} {input : LiftInput} {j : Usize} {r}
    (run : FnLift.effect_of s input j = ok r) : ∃ ins, input.m.code.val[j.val]? = some ins := by
  unfold FnLift.effect_of at run
  obtain ⟨ins, read, _⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ read
  exact ⟨ins, by rw [List.getElem?_eq_getElem inside, val]⟩

/-- A state whose handler effects are those `compute_effects` produced pushes only `try` / `catch`
rows. -/
theorem pushOk_of_computed {state effects s : FnLift} {input : LiftInput}
    (empty : state.effs.val = []) (computed : FnLift.compute_effects state input = ok (.Ok (), effects))
    (same : LiftLiteral.HandlerEffects s = LiftLiteral.HandlerEffects effects) :
    PushOk (PushedRow input.m) s := by
  intro i e read p pushed
  obtain ⟨prior, readPrior, push, _, _⟩ := LiftLiteral.handler_effect_read_before same read
  have row := LiftEffectTable.computed_row empty computed readPrior
  obtain ⟨ins, atIndex⟩ := effect_of_index row
  obtain ⟨y, lab, c⟩ := p
  exact effect_push_origin atIndex row (by rw [push]; exact pushed)

open LiftMixed in
/-- **Every entry stack the analysis recorded holds only `try` / `catch` rows.** -/
theorem LinkedLift.entries_pushed {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) : RecOk (PushedRow lifted.input.m) lifted.start := by
  obtain ⟨info, labels, split, layout, effects, pruned, handlers, _, splitRun, layoutRun, effectsRun, pruneRun,
    handlerRun, liveRun⟩ := lifted.prepared
  have splitEntries : split.entry_state = (alloc.vec.Vec.new _ : alloc.vec.Vec (Option Stack)) := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutShape := LiftEmissionGrowth.Worker.compute_layout_shape split lifted.input _ layoutRun
  have effectsShape : effects = { layout with effs := effects.effs } := by
    unfold FnLift.compute_effects at effectsRun
    obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp effectsRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have pruneShape := LiftPreparedFrames.guard_pruning_frame pruneRun
  have fresh : pruned.entry_state.val = [] := by
    rw [pruneShape, effectsShape, layoutShape, splitEntries]
    rfl
  have liveShape : lifted.ready = { handlers with live := lifted.ready.live } := by
    unfold FnLift.liveness at liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp liveRun
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    rw [← Result.ok_injective run]
  have readyTables : analysisTables lifted.ready = analysisTables handlers := by
    rw [liveShape]
    rfl
  have startTables := lifted.startTables.trans readyTables
  have splitEffs : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEffs : layout.effs.val = [] := by rw [layoutShape]; exact splitEffs
  have recorded := handler_analysis_ok fresh
    (pushOk_of_computed layoutEffs effectsRun (LiftLiteral.guard_pruning_handler_effects pruneRun)) handlerRun
  have entries : lifted.start.entry_state = handlers.entry_state := congrArg (fun x => x.2.2.2.2.2.1) startTables
  intro b st held
  apply recorded b st
  unfold Recorded at held ⊢
  rw [← entries]
  exact held

open LiftMixed in
/-- Effects at a state with the schedule start's handler effects push only `try` / `catch` rows. -/
theorem LinkedLift.pushOk {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {s : FnLift}
    (current : LiftLiteral.HandlerEffects s = LiftLiteral.HandlerEffects lifted.start) :
    PushOk (PushedRow lifted.input.m) s := by
  obtain ⟨_, _, split, layout, effects, pruned, _, _, splitRun, layoutRun, computed, prune, handlers, liveness⟩ :=
    lifted.prepared
  have splitEmpty : split.effs.val = [] := by
    unfold FnLift.split_blocks at splitRun
    obtain ⟨⟨_, _, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp splitRun
    obtain rfl := (Prod.mk.inj (Result.ok_injective run)).2.symm
    rfl
  have layoutEmpty : layout.effs.val = [] := by
    unfold FnLift.compute_layout at layoutRun
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp layoutRun
    obtain ⟨⟨_, _, _⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    split at run <;> obtain rfl := (Result.ok_injective run).symm <;> exact splitEmpty
  exact pushOk_of_computed layoutEmpty computed (current.trans
    (lifted.startEffects.trans ((LiftLiteral.liveness_handler_effects liveness).trans
      ((LiftLiteral.handler_analysis_effects handlers).trans (LiftLiteral.guard_pruning_handler_effects prune)))))

open LiftMixed in
/-- **At a live emission cursor whose block was entered, the handler stack holds only `try` /
`catch` rows.** -/
theorem LinkedLift.emitsIn_hstack_pushed {core : ssa.SsaProgram} [ProgOf core] {f : ssa.SsaFunction}
    (lifted : LinkedLift core f) {block index : Usize} {state : FnLift}
    (emission : lifted.emitsIn block index state) (open' : state.cur ≠ none)
    {st0 : Stack} (entered : lifted.start.entry_state.val[block.val]? = some (some st0)) :
    RowsOk (PushedRow lifted.input.m) state.hstack := by
  obtain ⟨blockIn, start, _, _, _, entry, walk⟩ := LiftHandlerStack.emission_stack lifted emission open'
  have startRows : RowsOk (PushedRow lifted.input.m) start.1.hstack := by
    rw [entry st0 entered]
    exact LinkedLift.entries_pushed lifted block.val st0 entered
  exact stackWalk_ok (LinkedLift.pushOk lifted rfl) walk startRows

end BeamcProofs.Sim.BeamToSsa.LiftHandlerOrigin
