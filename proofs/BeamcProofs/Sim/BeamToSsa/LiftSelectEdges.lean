import BeamcProofs.Sim.BeamToSsa.LiftLiteral

/-! The edges `effect_of` lists for a `select_val`: its failure label and
every case label. -/

namespace BeamcProofs.Sim.BeamToSsa.LiftSelectEdges

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open Lean Meta Elab Tactic in
/-- Reduce the left side of an equation hypothesis by `whnfCore`, which
evaluates the opcode matcher once the opcode is a literal. -/
scoped elab "reduce_at " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let some (_, lhs, rhs) := (← instantiateMVars decl.type).eq? | throwError "expected an equation"
  let reduced ← withTransparency .default <| whnfCore lhs
  replaceMainGoal [← (← getMainGoal).replaceLocalDeclDefEq decl.fvarId (← mkEq reduced rhs)]

/-- The case-label loop only appends, and appends the label of every second
list entry from where it starts. -/
theorem loop47_labels {l : Slice beam.BeamArg} {v out : alloc.vec.Vec U32} {k : Usize}
    (run : FnLift.effect_of_loop47 v l k = ok out) :
    v.val <+: out.val ∧ ∀ (m : Nat) (a : beam.BeamArg) (label : U32), k.val ≤ m → (m - k.val) % 2 = 0 →
      l.val[m]? = some a → ssa.lift.label_of a = ok label → label ∈ out.val := by
  unfold FnLift.effect_of_loop47 at run
  let Inv (c : alloc.vec.Vec U32 × Usize) : Prop :=
    v.val <+: c.1.val ∧ k.val ≤ c.2.val ∧ (c.2.val - k.val) % 2 = 0 ∧
      ∀ (m : Nat) (a : beam.BeamArg) (label : U32), k.val ≤ m → m < c.2.val → (m - k.val) % 2 = 0 →
        l.val[m]? = some a → ssa.lift.label_of a = ok label → label ∈ c.1.val
  let Post (o : alloc.vec.Vec U32) : Prop :=
    v.val <+: o.val ∧ ∀ (m : Nat) (a : beam.BeamArg) (label : U32), k.val ≤ m → (m - k.val) % 2 = 0 →
      l.val[m]? = some a → ssa.lift.label_of a = ok label → label ∈ o.val
  refine BeamcProofs.Opt.Escape.loop_success _ Inv Post ?_ ?_ (v, k) out
    ⟨List.prefix_refl _, le_refl _, by simp, fun m _ _ low high => by change m < k.val at high; omega⟩ run
  · rintro ⟨cur, kc⟩ ⟨next, kn⟩ ⟨pre, low, parity, seen⟩ step
    change k.val ≤ kc.val at low
    change (kc.val - k.val) % 2 = 0 at parity
    simp only [FnLift.effect_of_loop47.body] at step
    split at step
    · rename_i inside
      obtain ⟨a, at', step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨lab, labRun, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨pushed, push, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨k1, add, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      have pushedVal := BeamcProofs.Ssa.push_ok _ _ _ push
      have addVal := UScalar.add_equiv kc 2#usize
      rw [add] at addVal
      have k1Val : k1.val = kc.val + 2 := by have := addVal.2.1; simpa using this
      obtain ⟨insideVal, atVal⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ at'
      refine ⟨?_, show k.val ≤ k1.val by omega, show (k1.val - k.val) % 2 = 0 by omega, ?_⟩
      · rw [pushedVal]
        exact pre.trans (List.prefix_append _ _)
      · intro m a' label lo hi par found named
        change m < k1.val at hi
        change label ∈ pushed.val
        rw [pushedVal]
        by_cases here : m = kc.val
        · subst here
          have : a' = a := by
            rw [List.getElem?_eq_getElem insideVal] at found
            exact (Option.some.inj found).symm.trans atVal.symm |>.symm ▸ rfl
          subst this
          obtain rfl := Result.ok_injective (named.symm.trans labRun)
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · have below : m < kc.val := by omega
          exact List.mem_append_left _ (seen m a' label lo below par found named)
    · cases Result.ok_injective step
  · rintro ⟨cur, kc⟩ final ⟨pre, low, parity, seen⟩ step
    change k.val ≤ kc.val at low
    simp only [FnLift.effect_of_loop47.body] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i past
      obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      refine ⟨pre, fun m a label lo par found named => ?_⟩
      have high : m < kc.val := by
        have := (List.getElem?_eq_some_iff.mp found).1
        have lenEq : (Slice.len l).val = l.val.length := Slice.len_val l
        have : ¬ kc < Slice.len l := past
        scalar_tac
      exact seen m a label lo high par found named

/-- The `effect_of` of a `select_val` lists its failure label and the label
of every case. -/
theorem select_val_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (select : ins.opcode = 59#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0)) :
    (∀ (a : beam.BeamArg) (label : U32), ins.args.val[1]? = some a → ssa.lift.label_of a = ok label →
      label ∈ e0.edges.val) ∧
    ∀ (a : beam.BeamArg) (cases : Slice beam.BeamArg) (m : Nat) (c : beam.BeamArg) (label : U32),
      ins.args.val[2]? = some a → ssa.lift.list_of a = ok cases → m % 2 = 1 → cases.val[m]? = some c →
      ssa.lift.label_of c = ok label → label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [select] at run
  reduce_at run
  obtain ⟨a0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a1, a1At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fail, failRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a2, a2At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l, listRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  obtain ⟨pre, cases⟩ := loop47_labels loopRun
  have vVal := BeamcProofs.Ssa.push_ok _ _ _ push
  refine ⟨fun a label found named => ?_, fun a cs m c label found listed odd caseAt named => ?_⟩
  · have : a = a1 := by
      obtain ⟨inside1, a1Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a1At
      have h : ins.args.val[(1#usize).val]? = some a1 := by rw [List.getElem?_eq_getElem inside1, a1Val]
      change ins.args.val[1]? = some a1 at h
      rw [h] at found
      exact (Option.some.inj found).symm
    subst this
    obtain rfl := Result.ok_injective (named.symm.trans failRun)
    exact pre.subset (by rw [vVal]; exact List.mem_append_right _ (List.mem_singleton_self _))
  · have : a = a2 := by
      obtain ⟨inside2, a2Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a2At
      have h : ins.args.val[(2#usize).val]? = some a2 := by rw [List.getElem?_eq_getElem inside2, a2Val]
      change ins.args.val[2]? = some a2 at h
      rw [h] at found
      exact (Option.some.inj found).symm
    subst this
    obtain rfl := Result.ok_injective (listed.symm.trans listRun)
    exact cases m c label (by simp; omega) (by simp; omega) caseAt named

/-- The `select_tuple_arity` case-label loop is the `select_val` one. -/
theorem loop48_eq (v : alloc.vec.Vec U32) (l : Slice beam.BeamArg) (k : Usize) :
    FnLift.effect_of_loop48 v l k = FnLift.effect_of_loop47 v l k := by
  unfold FnLift.effect_of_loop48 FnLift.effect_of_loop47
  rfl

/-- The `effect_of` of a `select_tuple_arity` lists its failure label and the label of every
case. -/
theorem select_arity_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (select : ins.opcode = 60#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0)) :
    (∀ (a : beam.BeamArg) (label : U32), ins.args.val[1]? = some a → ssa.lift.label_of a = ok label →
      label ∈ e0.edges.val) ∧
    ∀ (a : beam.BeamArg) (cases : Slice beam.BeamArg) (m : Nat) (c : beam.BeamArg) (label : U32),
      ins.args.val[2]? = some a → ssa.lift.list_of a = ok cases → m % 2 = 1 → cases.val[m]? = some c →
      ssa.lift.label_of c = ok label → label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [select] at run
  reduce_at run
  obtain ⟨a0, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a1, a1At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨fail, failRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, push, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨a2, a2At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨l, listRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v1, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  rw [loop48_eq] at loopRun
  obtain ⟨pre, cases⟩ := loop47_labels loopRun
  have vVal := BeamcProofs.Ssa.push_ok _ _ _ push
  refine ⟨fun a label found named => ?_, fun a cs m c label found listed odd caseAt named => ?_⟩
  · have : a = a1 := by
      obtain ⟨inside1, a1Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a1At
      have h : ins.args.val[(1#usize).val]? = some a1 := by rw [List.getElem?_eq_getElem inside1, a1Val]
      change ins.args.val[1]? = some a1 at h
      rw [h] at found
      exact (Option.some.inj found).symm
    subst this
    obtain rfl := Result.ok_injective (named.symm.trans failRun)
    exact pre.subset (by rw [vVal]; exact List.mem_append_right _ (List.mem_singleton_self _))
  · have : a = a2 := by
      obtain ⟨inside2, a2Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a2At
      have h : ins.args.val[(2#usize).val]? = some a2 := by rw [List.getElem?_eq_getElem inside2, a2Val]
      change ins.args.val[2]? = some a2 at h
      rw [h] at found
      exact (Option.some.inj found).symm
    subst this
    obtain rfl := Result.ok_injective (listed.symm.trans listRun)
    exact cases m c label (by simp; omega) (by simp; omega) caseAt named

/-- Either select opcode. -/
theorem select_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (select : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0)) :
    (∀ (a : beam.BeamArg) (label : U32), ins.args.val[1]? = some a → ssa.lift.label_of a = ok label →
      label ∈ e0.edges.val) ∧
    ∀ (a : beam.BeamArg) (cases : Slice beam.BeamArg) (m : Nat) (c : beam.BeamArg) (label : U32),
      ins.args.val[2]? = some a → ssa.lift.list_of a = ok cases → m % 2 = 1 → cases.val[m]? = some c →
      ssa.lift.label_of c = ok label → label ∈ e0.edges.val := by
  rcases select with op | op
  · exact select_val_edges atIndex op run
  · exact select_arity_edges atIndex op run

end BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
