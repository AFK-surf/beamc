import BeamcProofs.Opt.FullPassSound.Gvn.Production

namespace BeamcProofs.Opt.FullPassSound.Gvn

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Opt
open BeamcProofs.Ssa (add1_ok bind_eq_ok cast_usize push_ok sidx_ok vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)

/-- Reflexive reachability in the exact substitution table consulted by
the extracted compiler while chasing a representative. -/
inductive AliasPath (aliases : Slice ssa.ValId) : ssa.ValId → ssa.ValId → Prop
  | refl (value) : AliasPath aliases value value
  | extend {start current next} : AliasPath aliases start current →
      aliases.val[current.val]? = some next → AliasPath aliases start next

/-- The inner loop of the real substitution resolver follows entries
of its input table and never invents a representative. -/
theorem production_alias_path {aliases : Slice ssa.ValId} {count remaining : Std.Usize}
    {start representative : ssa.ValId}
    (actual : opt.rewrite.resolve_subst_loop0_loop0 aliases count start remaining =
      ok representative) : AliasPath aliases start representative := by
  unfold opt.rewrite.resolve_subst_loop0_loop0 at actual
  refine Extracted.loop_partial _ (fun (current, _) => AliasPath aliases start current)
    (AliasPath aliases start) ?_ _ (.refl start) _ actual
  rintro ⟨current, steps⟩ prior
  constructor
  · intro result doneAt
    simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok] at doneAt
    split at doneAt
    · rw [bind_eq_ok] at doneAt
      obtain ⟨found, _, doneAt⟩ := doneAt
      rw [bind_eq_ok] at doneAt
      obtain ⟨different, _, doneAt⟩ := doneAt
      cases different
      · have same : current = result := by simpa using doneAt
        exact same ▸ prior
      · simp only [↓reduceIte] at doneAt
        split at doneAt
        · simp [bind_eq_ok] at doneAt
        · have same : current = result := by simpa using doneAt
          exact same ▸ prior
    · have same : current = result := by simpa using doneAt
      exact same ▸ prior
  · intro next step
    simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨found, _, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨different, _, step⟩ := step
      cases different
      · simp at step
      · simp only [↓reduceIte] at step
        split at step
        · rw [bind_eq_ok] at step
          obtain ⟨nextValue, read, step⟩ := step
          rw [bind_eq_ok] at step
          obtain ⟨advanced, _, step⟩ := step
          simp at step
          subst next
          obtain ⟨inside, atValue⟩ := sidx_ok _ _ _ read
          have known := (List.getElem?_eq_getElem inside).trans (congrArg some atValue.symm)
          exact .extend prior (by simpa only [cast_usize] using known)
        · simp at step
    · simp at step

private theorem AliasPath.preserves {aliases : Slice ssa.ValId}
    (relates : Nat → Nat → Prop) (reflexive : ∀ row, relates row row)
    (transitive : ∀ {a b c}, relates a b → relates b c → relates a c)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      relates row representative.val)
    {start representative : ssa.ValId} (path : AliasPath aliases start representative) :
    relates start.val representative.val := by
  induction path with
  | refl => exact reflexive _
  | extend _ edge ih => exact transitive ih (agrees _ _ edge)

/-- Resolving aliases preserves any reflexive transitive relation maintained
by the original rows. A source register can be undefined before the original
definition even when its representative already has a value. -/
theorem production_resolve_subst_relation {aliases resolved : Slice ssa.ValId}
    (relates : Nat → Nat → Prop) (reflexive : ∀ row, relates row row)
    (transitive : ∀ {a b c}, relates a b → relates b c → relates a c)
    (input : ∀ row representative, aliases.val[row]? = some representative →
      relates row representative.val)
    (run : opt.rewrite.resolve_subst aliases = ok resolved) :
    ∀ row representative, resolved.val[row]? = some representative →
      relates row representative.val := by
  let agrees (table : Slice ssa.ValId) : Prop :=
    ∀ row representative, table.val[row]? = some representative →
      relates row representative.val
  unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0 at run
  refine Extracted.loop_partial _ (fun (table, _) => agrees table) agrees ?_ _ input _ run
  rintro ⟨table, index⟩ represented
  constructor
  · intro result doneAt
    simp only [opt.rewrite.resolve_subst_loop0.body] at doneAt
    split at doneAt
    · simp [bind_eq_ok] at doneAt
    · have same : table = result := by simpa using doneAt
      exact same ▸ represented
  · intro next step
    simp only [opt.rewrite.resolve_subst_loop0.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨start, read, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨representative, chased, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨updated, written, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
      simp at step
      subst next
      have relation := (production_alias_path chased).preserves relates reflexive transitive represented
      obtain ⟨inside, readStart⟩ := sidx_ok _ _ _ read
      have starts : table.val[index.val]? = some start :=
        (List.getElem?_eq_getElem inside).trans (congrArg some readStart.symm)
      obtain ⟨_, updatedValues⟩ := BeamcCore.Opt.InterfProofs.update_ok _ _ _ _ written
      intro row final lookup
      rw [updatedValues] at lookup
      by_cases sameIndex : row = index.val
      · subst row
        rw [List.getElem?_set_self inside] at lookup
        rw [← Option.some.inj lookup]
        exact transitive (represented _ _ starts) relation
      · exact represented row final (by simpa only [List.getElem?_set_ne (Ne.symm sameIndex)] using lookup)
    · simp at step

/-- The resolved alias table preserves equality of denoted values. -/
theorem production_resolve_subst_values {aliases resolved : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (input : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    (run : opt.rewrite.resolve_subst aliases = ok resolved) :
    ∀ row representative, resolved.val[row]? = some representative →
      value row = value representative.val :=
  production_resolve_subst_relation (fun a b => value a = value b) (fun _ => rfl)
    Eq.trans input run

/-- A value that has been defined may be read through the resolved table
even when other original aliases have not yet been defined. -/
theorem production_resolve_subst_defined {aliases resolved : Slice ssa.ValId}
    {Value : Type} (value : Nat → Option Value)
    (input : ∀ row representative, aliases.val[row]? = some representative →
      ∀ v, value row = some v → value representative.val = some v)
    (run : opt.rewrite.resolve_subst aliases = ok resolved) :
    ∀ row representative, resolved.val[row]? = some representative →
      ∀ v, value row = some v → value representative.val = some v :=
  production_resolve_subst_relation (fun a b => ∀ v, value a = some v → value b = some v)
    (fun _ _ known => known) (fun first second v known => second v (first v known)) input run

/-- The real operand rewrite preserves the value denoted by the old
SSA operand when the table represents equal values. -/
theorem production_operand_substitution_value {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {operand replacement : ssa.ValId} (rewrite : opt.ir.r operand aliases = ok replacement) :
    value operand.val = value replacement.val := by
  simp only [opt.ir.r, lift, bind_ok] at rewrite
  split at rewrite
  · obtain ⟨inside, found⟩ := sidx_ok _ _ _ rewrite
    have hit := (List.getElem?_eq_getElem inside).trans (congrArg some found.symm)
    exact agrees _ _ (by simpa only [cast_usize] using hit)
  · have same := Result.ok_injective rewrite
    simp only [same]

/-- Rewriting an extracted operand slice preserves its sequence of
denoted values, including the ordering and multiplicity of operands. -/
theorem production_operand_list_substitution_values {aliases operands rewritten : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    (run : opt.ir.r_all operands aliases = ok rewritten) :
    rewritten.val.map (fun id => value id.val) = operands.val.map (fun id => value id.val) := by
  let values (xs : Slice ssa.ValId) := xs.val.map (fun id => value id.val)
  unfold opt.ir.r_all opt.ir.r_all_loop at run
  refine Extracted.loop_partial _ (fun (xs, _) => values xs = values operands)
    (fun xs => values xs = values operands) ?_ _ rfl _ run
  rintro ⟨xs, index⟩ preserved
  constructor
  · intro result doneAt
    simp only [opt.ir.r_all_loop.body] at doneAt
    split at doneAt
    · simp [bind_eq_ok] at doneAt
    · have equal : xs = result := by simpa using doneAt
      exact equal ▸ preserved
  · intro next step
    simp only [opt.ir.r_all_loop.body] at step
    split at step
    · rw [bind_eq_ok] at step
      obtain ⟨⟨original, restore⟩, read, step⟩ := step
      change Std.bind (opt.ir.r original aliases) _ = _ at step
      rw [bind_eq_ok] at step
      obtain ⟨replacement, substituted, step⟩ := step
      rw [bind_eq_ok] at step
      obtain ⟨_, _, step⟩ := step
      simp at step
      subst next
      change Std.bind (Slice.index_usize xs index) _ = _ at read
      rw [bind_eq_ok] at read
      obtain ⟨item, readItem, read⟩ := read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
      obtain ⟨inside, actual⟩ := sidx_ok _ _ _ readItem
      have sameValue := production_operand_substitution_value value agrees substituted
      change values (xs.set index replacement) = values operands
      rw [← preserved]
      apply List.ext_getElem?
      intro row
      simp only [values, Slice.set_val_eq, List.getElem?_map]
      by_cases here : index.val = row
      · subst row
        rw [List.getElem?_set_self inside, List.getElem?_eq_getElem inside, ← actual]
        exact congrArg some sameValue.symm
      · rw [List.getElem?_set_ne here]
    · simp at step

/-- Extract the actual rewritten argument vector from a terminating jump. -/
theorem production_jump_substitution_values {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {destination : ssa.BlockId} {arguments : alloc.vec.Vec ssa.ValId} {output : ssa.SsaTerm}
    (rewrite : opt.ir.term_subst_uses (.Jump destination arguments) aliases = ok output) :
    ∃ rewritten, output = .Jump destination rewritten ∧
      rewritten.val.map (fun id => value id.val) = arguments.val.map (fun id => value id.val) := by
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at rewrite
  change Std.bind (opt.ir.r_all arguments.slice aliases) _ = _ at rewrite
  rw [bind_eq_ok] at rewrite
  obtain ⟨resolved, applied, done⟩ := rewrite
  have same := Result.ok_injective done
  refine ⟨_, same.symm, ?_⟩
  exact production_operand_list_substitution_values value agrees applied

/-- Extracted return substitution preserves the order and values of
multiple return operands, including duplicate result operands. -/
theorem production_return_substitution_values {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {results : alloc.vec.Vec ssa.ValId} {output : ssa.SsaTerm}
    (rewrite : opt.ir.term_subst_uses (.Return results) aliases = ok output) :
    ∃ rewritten, output = .Return rewritten ∧
      rewritten.val.map (fun id => value id.val) = results.val.map (fun id => value id.val) := by
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at rewrite
  change Std.bind (opt.ir.r_all results.slice aliases) _ = _ at rewrite
  rw [bind_eq_ok] at rewrite
  obtain ⟨resolved, applied, done⟩ := rewrite
  have same := Result.ok_injective done
  refine ⟨_, same.symm, ?_⟩
  exact production_operand_list_substitution_values value agrees applied

/-- The production branch rewrite keeps both destinations and preserves
the condition and the ordered operands on each arm. -/
theorem production_branch_substitution_values {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {cond : ssa.ValId} {yes no : ssa.BlockId}
    {ys ns : alloc.vec.Vec ssa.ValId} {output : ssa.SsaTerm}
    (rewrite : opt.ir.term_subst_uses (.Branch cond yes ys no ns) aliases = ok output) :
    ∃ cond' ys' ns', output = .Branch cond' yes ys' no ns' ∧
      value cond.val = value cond'.val ∧
      ys'.val.map (fun id => value id.val) = ys.val.map (fun id => value id.val) ∧
      ns'.val.map (fun id => value id.val) = ns.val.map (fun id => value id.val) := by
  simp only [opt.ir.term_subst_uses, alloc.vec.Vec.deref_mut, lift, bind_ok] at rewrite
  rw [bind_eq_ok] at rewrite
  obtain ⟨condition, replaced, rest⟩ := rewrite
  change Std.bind (opt.ir.r_all ys.slice aliases) _ = _ at rest
  rw [bind_eq_ok] at rest
  obtain ⟨taken, rewrittenYes, rest⟩ := rest
  change Std.bind (opt.ir.r_all ns.slice aliases) _ = _ at rest
  rw [bind_eq_ok] at rest
  obtain ⟨untaken, rewrittenNo, rest⟩ := rest
  refine ⟨condition, _, _, (Result.ok_injective rest).symm,
    production_operand_substitution_value value agrees replaced,
    production_operand_list_substitution_values value agrees rewrittenYes,
    production_operand_list_substitution_values value agrees rewrittenNo⟩

/-- Rewriting uses in place cannot invalidate the side exits used by
the production GVN segment graph. Destinations and operation tags stay fixed. -/
theorem production_operand_substitution_frame {aliases : Slice ssa.ValId}
    {instruction rewritten : ssa.SsaInstr}
    (run : opt.ir.instr_subst_uses instruction aliases = ok rewritten) :
    opt.ir.instr_side_exit rewritten = opt.ir.instr_side_exit instruction ∧
    opt.ir.instr_defs rewritten (alloc.vec.Vec.new ssa.ValId) =
      opt.ir.instr_defs instruction (alloc.vec.Vec.new ssa.ValId) ∧
    (keyOperands rewritten).map Prod.fst = (keyOperands instruction).map Prod.fst := by
  cases instruction <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at run
  case' RecvWait timeout destination =>
    cases timeout <;> simp only [bind_eq_ok] at run
  case Prim dsts po args fail1 =>
    change Std.bind (opt.ir.r_all args.slice aliases) _ = _ at run
    rw [bind_eq_ok] at run
    obtain ⟨args', hr, run⟩ := run
    cases Result.ok_injective run
    have hlen : args'.val.length = args.val.length := by
      have hm := congrArg List.length
        (production_operand_list_substitution_values (fun _ => ()) (fun _ _ _ => rfl) hr)
      simp only [List.length_map] at hm
      exact hm
    refine ⟨rfl, rfl, ?_⟩
    cases po <;> cases fail1 <;> simp only [keyOperands]
    all_goals
      try rfl
      try
        by_cases hd : dsts.val.length = 1
        · simp only [hd, ite_true]
          change Option.map Prod.fst (match args'.val with | [arg] => _ | _ => none) =
            Option.map Prod.fst (match args.val with | [arg] => _ | _ => none)
          cases ha : args.val with
          | nil =>
            cases ha' : args'.val with
            | nil => rfl
            | cons _ _ => simp [ha, ha'] at hlen
          | cons a1 t1 =>
            cases t1 with
            | nil =>
              cases ha' : args'.val with
              | nil => simp [ha, ha'] at hlen
              | cons a2 t2 =>
                cases t2 with
                | nil => rfl
                | cons _ _ => simp [ha, ha'] at hlen
            | cons _ _ =>
              cases ha' : args'.val with
              | nil => simp [ha, ha'] at hlen
              | cons _ t2 =>
                cases t2 with
                | nil => simp [ha, ha'] at hlen
                | cons _ _ => rfl
        · simp [hd]
  all_goals
    repeat' first
      | obtain ⟨_, _, run⟩ := run
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at run
        rw [bind_eq_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl, rfl, rfl⟩

private theorem production_push_all_loop {args : Slice ssa.ValId}
    {before after : alloc.vec.Vec ssa.ValId} {start : Std.Usize}
    (run : opt.ir.push_all_loop args before start = ok after) :
    after.val = before.val ++ args.val.drop start.val := by
  let expected := before.val ++ args.val.drop start.val
  unfold opt.ir.push_all_loop at run
  refine Extracted.loop_partial _
    (fun (out, i) => out.val ++ args.val.drop i.val = expected)
    (fun output => output.val = expected) ?_ _ rfl _ run
  rintro ⟨out, i⟩ invariant
  constructor
  · intro output done
    simp only [opt.ir.push_all_loop.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i finished
      cases Result.ok_injective done
      have last : args.val.length ≤ i.val := Nat.le_of_not_gt (by simpa using finished)
      simpa only [List.drop_eq_nil_of_le last, List.append_nil] using invariant
  · intro next more
    simp only [opt.ir.push_all_loop.body] at more
    split at more
    · simp only [bind_eq_ok] at more
      obtain ⟨id, read, pushed, push, nextIndex, advance, more⟩ := more
      cases Result.ok_injective more
      obtain ⟨inBounds, idAt⟩ := sidx_ok _ _ _ read
      change pushed.val ++ args.val.drop nextIndex.val = expected
      rw [push_ok _ _ _ push, add1_ok _ _ advance, List.append_assoc,
        List.singleton_append, idAt, ← List.drop_eq_getElem_cons inBounds]
      exact invariant
    · simp at more

theorem production_push_all_values {args : Slice ssa.ValId}
    {before after : alloc.vec.Vec ssa.ValId} {Value : Type} (value : Nat → Value)
    (run : opt.ir.push_all args before = ok after) :
    after.val.map (fun id => value id.val) =
      before.val.map (fun id => value id.val) ++ args.val.map (fun id => value id.val) := by
  have this := production_push_all_loop (start := 0#usize) run
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at this
  rw [this, List.map_append]

/-- The actual Rust instruction substitution preserves the ordered values of
all extracted uses, including variable-arity primitives and calls. -/
theorem production_instruction_substitution_values {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {instruction rewritten : ssa.SsaInstr} {before after : alloc.vec.Vec ssa.ValId}
    (run : opt.ir.instr_subst_uses instruction aliases = ok rewritten)
    (usesBefore : opt.ir.instr_uses instruction (alloc.vec.Vec.new ssa.ValId) = ok before)
    (usesAfter : opt.ir.instr_uses rewritten (alloc.vec.Vec.new ssa.ValId) = ok after) :
    after.val.map (fun id => value id.val) = before.val.map (fun id => value id.val) := by
  have one := @production_operand_substitution_value aliases Value value agrees
  have many {original replaced : Slice ssa.ValId}
      (rewrite : opt.ir.r_all original aliases = ok replaced) :
      replaced.val.map (fun id => value id.val) = original.val.map (fun id => value id.val) :=
    production_operand_list_substitution_values value agrees rewrite
  cases instruction <;>
    simp only [opt.ir.instr_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at run
  case' RecvWait timeout destination =>
    cases timeout <;> simp only [bind_eq_ok] at run
  all_goals
    repeat' first
      | obtain ⟨_, changed, run⟩ := run
        first
        | replace changed := one changed
        | replace changed := many changed
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at run
        rw [bind_eq_ok] at run
    cases Result.ok_injective run
  all_goals
    simp only [opt.ir.instr_uses, bind_eq_ok] at usesBefore usesAfter
    repeat' first
      | obtain ⟨_, pushed, usesBefore⟩ := usesBefore
        replace pushed := push_ok _ _ _ pushed
      | obtain ⟨_, pushed, usesAfter⟩ := usesAfter
        replace pushed := push_ok _ _ _ pushed
    first
    | replace usesBefore := push_ok _ _ _ usesBefore
    | replace usesBefore := production_push_all_values value usesBefore
    | cases Result.ok_injective usesBefore
    first
    | replace usesAfter := push_ok _ _ _ usesAfter
    | replace usesAfter := production_push_all_values value usesAfter
    | cases Result.ok_injective usesAfter
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.deref,
      Slice.from_val, alloc.vec.Vec.val,
      List.map_nil, List.map_cons, List.map_append]

/-- The value and control data on each arm of a CoreSSA switch. -/
def switchArmValues {Value : Type} (value : Nat → Value) (arm : ssa.SwitchCase) :
    ssa.SwitchKey × ssa.BlockId × List Value :=
  (arm.key, arm.target, arm.args.val.map (fun id => value id.val))

private theorem production_switch_arms {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {cases output : alloc.vec.Vec ssa.SwitchCase} {start : Std.Usize}
    (run : opt.ir.term_subst_uses_loop aliases cases start = ok output) :
    output.val.map (switchArmValues value) = cases.val.map (switchArmValues value) := by
  unfold opt.ir.term_subst_uses_loop at run
  refine Extracted.loop_partial _
    (fun (current, _) => current.val.map (switchArmValues value) = cases.val.map (switchArmValues value))
    (fun result => result.val.map (switchArmValues value) = cases.val.map (switchArmValues value))
    ?_ _ rfl _ run
  rintro ⟨current, cursor⟩ preserved
  constructor
  · intro outcome done
    simp only [opt.ir.term_subst_uses_loop.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨⟨arm, restore⟩, _, done⟩ := done
      simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at done
      change Std.bind (opt.ir.r_all arm.args.slice aliases) _ = _ at done
      simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact preserved
  · rintro ⟨next, later⟩ more
    simp only [opt.ir.term_subst_uses_loop.body] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨⟨arm, restore⟩, read, more⟩ := more
      obtain ⟨inside, atCursor, rfl⟩ := vidx_mut_ok _ _ _ _ read
      simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at more
      change Std.bind (opt.ir.r_all arm.args.slice aliases) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨replaced, rewrite, more⟩ := more
      change Std.bind (cursor + 1#usize) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨_, _, more⟩ := more
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      have values := production_operand_list_substitution_values value agrees rewrite
      have sameArm : switchArmValues value { arm with args := ⟨replaced⟩ } =
          switchArmValues value arm := by
        simp only [switchArmValues, alloc.vec.Vec.val, values]
      have insideMap : cursor.val < (current.val.map (switchArmValues value)).length := by
        simpa only [List.length_map] using inside
      change (current.set cursor { arm with args := ⟨replaced⟩ }).val.map (switchArmValues value) =
        cases.val.map (switchArmValues value)
      have mappedAt : (current.val.map (switchArmValues value))[cursor.val]'insideMap =
          switchArmValues value current.val[cursor.val] := by simp
      rw [alloc.vec.Vec.set_val_eq, List.map_set, sameArm, atCursor,
        ← mappedAt, List.set_getElem_self insideMap]
      exact preserved
    · simp at more

/-- Production substitution preserves every key, destination and ordered
argument list of the switch, including the default edge. -/
theorem production_switch_substitution_values {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {scrutinee : ssa.ValId} {kind : ssa.SwitchKind} {arms : alloc.vec.Vec ssa.SwitchCase}
    {fallback : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId} {rewritten : ssa.SsaTerm}
    (run : opt.ir.term_subst_uses (.Switch scrutinee kind arms fallback args) aliases = ok rewritten) :
    ∃ newScrutinee newArms newArgs, rewritten = .Switch newScrutinee kind newArms fallback newArgs ∧
      value newScrutinee.val = value scrutinee.val ∧
      newArms.val.map (switchArmValues value) = arms.val.map (switchArmValues value) ∧
      newArgs.val.map (fun id => value id.val) = args.val.map (fun id => value id.val) := by
  simp only [opt.ir.term_subst_uses, bind_eq_ok, lift, bind_ok, alloc.vec.Vec.deref_mut] at run
  obtain ⟨selected, rewroteSelector, newArms, rewroteArms, run⟩ := run
  change Std.bind (opt.ir.r_all args.slice aliases) _ = _ at run
  rw [bind_eq_ok] at run
  obtain ⟨replaced, rewrite, run⟩ := run
  exact ⟨selected, newArms, ⟨replaced⟩, (Result.ok_injective run).symm,
    (production_operand_substitution_value value agrees rewroteSelector).symm,
    production_switch_arms value agrees rewroteArms,
    production_operand_list_substitution_values value agrees rewrite⟩

private def collectedSwitchValues {Value : Type} (value : Nat → Value)
    (arms : List ssa.SwitchCase) : List Value :=
  (arms.map fun arm => arm.args.val.map (fun id => value id.val)).flatten

private theorem production_switch_use_order {Value : Type} (value : Nat → Value)
    {arms : alloc.vec.Vec ssa.SwitchCase} {before after : alloc.vec.Vec ssa.ValId}
    {start : Std.Usize}
    (run : opt.ir.term_uses_loop arms before start = ok after) :
    after.val.map (fun id => value id.val) =
      before.val.map (fun id => value id.val) ++ collectedSwitchValues value (arms.val.drop start.val) := by
  let expected := before.val.map (fun id => value id.val) ++
    collectedSwitchValues value (arms.val.drop start.val)
  unfold opt.ir.term_uses_loop at run
  refine Extracted.loop_partial _
    (fun (out, i) => out.val.map (fun id => value id.val) ++ collectedSwitchValues value (arms.val.drop i.val) = expected)
    (fun output => output.val.map (fun id => value id.val) = expected) ?_ _ rfl _ run
  rintro ⟨out, i⟩ invariant
  constructor
  · intro result done
    simp only [opt.ir.term_uses_loop.body] at done
    split at done
    · simp [bind_eq_ok] at done
    · rename_i exhausted
      cases Result.ok_injective done
      have atEnd : arms.val.length ≤ i.val := Nat.le_of_not_gt (by simpa using exhausted)
      simpa [collectedSwitchValues, List.drop_eq_nil_of_le atEnd] using invariant
  · rintro ⟨next, later⟩ more
    simp only [opt.ir.term_uses_loop.body] at more
    split at more
    · simp only [bind_eq_ok] at more
      obtain ⟨arm, read, pushed, append, cursor, advanced, more⟩ := more
      obtain ⟨inside, armAt⟩ := vidx_ok _ _ _ read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      change pushed.val.map (fun id => value id.val) ++ collectedSwitchValues value (arms.val.drop cursor.val) = expected
      rw [production_push_all_values value append, add1_ok _ _ advanced, List.append_assoc]
      change out.val.map (fun id => value id.val) ++ collectedSwitchValues value (arms.val.drop i.val) = expected at invariant
      rw [List.drop_eq_getElem_cons inside, ← armAt] at invariant
      simpa [collectedSwitchValues, alloc.vec.Vec.deref, Slice.from_val] using invariant
    · simp at more

private theorem production_rewrite_switch_uses {Value : Type} {aliases : Slice ssa.ValId}
    (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {arms changed : alloc.vec.Vec ssa.SwitchCase}
    (rewrite : opt.ir.term_subst_uses_loop aliases arms 0#usize = ok changed) :
    collectedSwitchValues value changed.val = collectedSwitchValues value arms.val := by
  have same := production_switch_arms value agrees rewrite
  have args := congrArg (fun (rows : List (ssa.SwitchKey × ssa.BlockId × List Value)) =>
    (rows.map fun arm => arm.2.2).flatten) same
  simpa only [collectedSwitchValues, List.map_map, Function.comp_def, switchArmValues] using args

/-- The real terminator rewrite preserves the ordered values in the extracted
operand list, including every switch arm and the default arguments. -/
theorem production_terminator_substitution_values {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      value row = value representative.val)
    {term rewritten : ssa.SsaTerm} {before after : alloc.vec.Vec ssa.ValId}
    (run : opt.ir.term_subst_uses term aliases = ok rewritten)
    (usesBefore : opt.ir.term_uses term (alloc.vec.Vec.new ssa.ValId) = ok before)
    (usesAfter : opt.ir.term_uses rewritten (alloc.vec.Vec.new ssa.ValId) = ok after) :
    after.val.map (fun id => value id.val) = before.val.map (fun id => value id.val) := by
  have one := @production_operand_substitution_value aliases Value value agrees
  have many {original replaced : Slice ssa.ValId}
      (rewrite : opt.ir.r_all original aliases = ok replaced) :
      replaced.val.map (fun id => value id.val) = original.val.map (fun id => value id.val) :=
    production_operand_list_substitution_values value agrees rewrite
  cases term <;>
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok, bind_eq_ok] at run
  all_goals
    repeat' first
      | obtain ⟨_, changed, run⟩ := run
        first
        | replace changed := one changed
        | replace changed := many changed
        | replace changed := production_rewrite_switch_uses value agrees changed
      | change Std.bind (opt.ir.r_all _ aliases) _ = _ at run
        rw [bind_eq_ok] at run
    cases Result.ok_injective run
  all_goals
    simp only [opt.ir.term_uses, bind_eq_ok] at usesBefore usesAfter
    repeat' first
      | obtain ⟨_, pushed, usesBefore⟩ := usesBefore
        first
        | replace pushed := push_ok _ _ _ pushed
        | replace pushed := production_push_all_values value pushed
        | replace pushed := production_switch_use_order value pushed
      | obtain ⟨_, pushed, usesAfter⟩ := usesAfter
        first
        | replace pushed := push_ok _ _ _ pushed
        | replace pushed := production_push_all_values value pushed
        | replace pushed := production_switch_use_order value pushed
    first
    | replace usesBefore := push_ok _ _ _ usesBefore
    | replace usesBefore := production_push_all_values value usesBefore
    | cases Result.ok_injective usesBefore
    first
    | replace usesAfter := push_ok _ _ _ usesAfter
    | replace usesAfter := production_push_all_values value usesAfter
    | cases Result.ok_injective usesAfter
    simp_all (config := {failIfUnchanged := false}) only [alloc.vec.Vec.new, alloc.vec.Vec.deref,
      Slice.from_val, alloc.vec.Vec.val, List.map_nil, List.map_cons, List.map_append,
      UScalar.ofNatCore_val_eq, List.drop_zero]

/-- A production rewrite redirects a previously defined operand to the
same value. An operand still awaiting its definition need not agree yet. -/
theorem production_operand_substitution_read {aliases : Slice ssa.ValId}
    {Value : Type} (value : Nat → Option Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      ∀ v, value row = some v → value representative.val = some v)
    {operand replacement : ssa.ValId} {input : Value}
    (rewrite : opt.ir.r operand aliases = ok replacement)
    (read : value operand.val = some input) :
    value replacement.val = some input := by
  simp only [opt.ir.r, lift, bind_ok] at rewrite
  split at rewrite
  · obtain ⟨inside, found⟩ := sidx_ok _ _ _ rewrite
    have hit := (List.getElem?_eq_getElem inside).trans (congrArg some found.symm)
    exact agrees _ _ (by simpa only [cast_usize] using hit) input read
  · cases Result.ok_injective rewrite
    exact read

private theorem replace_defined_arg {Value : Type} (value : ssa.ValId → Option Value)
    {ids : List ssa.ValId} {index : Nat} {before after : ssa.ValId} {inputs : List Value}
    (atIndex : ids[index]? = some before)
    (stable : ∀ v, value before = some v → value after = some v)
    (reads : ids.mapM value = some inputs) :
    (ids.set index after).mapM value = some inputs := by
  induction ids generalizing index inputs with
  | nil => simp at atIndex
  | cons head tail ih =>
    cases index with
    | zero =>
      simp at atIndex
      subst head
      cases original : value before with
      | none => simp [List.mapM_cons, original] at reads
      | some v =>
        have replacement := stable v original
        simpa [List.mapM_cons, original, replacement] using reads
    | succ index =>
      have lookup : tail[index]? = some before := by simpa using atIndex
      cases first : value head with
      | none => simp [List.mapM_cons, first] at reads
      | some v =>
        cases rest : tail.mapM value with
        | none => simp [List.mapM_cons, first, rest] at reads
        | some suffix =>
          have remaining := ih lookup rest
          simpa [List.mapM_cons, first, rest, remaining] using reads

/-- The actual operand rewrite keeps the same evaluated list whenever all
original operands can be read. Other source registers can be undefined. -/
theorem production_operand_list_substitution_reads {aliases operands rewritten : Slice ssa.ValId}
    {Value : Type} (value : Nat → Option Value)
    (agrees : ∀ row representative, aliases.val[row]? = some representative →
      ∀ v, value row = some v → value representative.val = some v)
    {inputs : List Value}
    (run : opt.ir.r_all operands aliases = ok rewritten)
    (reads : operands.val.mapM (fun id => value id.val) = some inputs) :
    rewritten.val.mapM (fun id => value id.val) = some inputs := by
  unfold opt.ir.r_all opt.ir.r_all_loop at run
  refine Extracted.loop_partial _
    (fun (current, _) => current.val.mapM (fun id => value id.val) = some inputs)
    (fun result => result.val.mapM (fun id => value id.val) = some inputs)
    ?_ _ reads _ run
  rintro ⟨current, index⟩ prior
  constructor
  · intro result done
    simp only [opt.ir.r_all_loop.body] at done
    split at done
    · rw [bind_eq_ok] at done
      obtain ⟨⟨original, restore⟩, _, done⟩ := done
      change Std.bind (opt.ir.r original aliases) _ = _ at done
      simp [bind_eq_ok] at done
    · cases Result.ok_injective done
      exact prior
  · rintro ⟨next, later⟩ more
    simp only [opt.ir.r_all_loop.body] at more
    split at more
    · rw [bind_eq_ok] at more
      obtain ⟨⟨original, restore⟩, read, more⟩ := more
      change Std.bind (opt.ir.r original aliases) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨replacement, rewrite, more⟩ := more
      change Std.bind (index + 1#usize) _ = _ at more
      rw [bind_eq_ok] at more
      obtain ⟨_, _, more⟩ := more
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
      unfold Slice.index_mut_usize at read
      change Std.bind (current.index_usize index) _ = _ at read
      rw [bind_eq_ok] at read
      obtain ⟨item, fetched, read⟩ := read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
      obtain ⟨inside, atIndex⟩ := sidx_ok _ _ _ fetched
      have lookup : current.val[index.val]? = some item :=
        (List.getElem?_eq_getElem inside).trans (congrArg some atIndex.symm)
      change (current.set index replacement).val.mapM (fun id => value id.val) = some inputs
      rw [Slice.set_val_eq]
      exact replace_defined_arg (fun id => value id.val) lookup
        (fun _ known => production_operand_substitution_read value agrees rewrite known) prior
    · simp at more


/-- Every representable destination reads itself in the production scan's
initial substitution table. -/
theorem production_initial_alias_lookup {count : Std.Usize} {aliases : alloc.vec.Vec ssa.ValId}
    (run : opt.rewrite.identity_subst count = ok aliases)
    {source replacement : ssa.ValId} (read : aliases.val[source.val]? = some replacement) :
    replacement = source := by
  let agrees (values : alloc.vec.Vec ssa.ValId) := ∀ {row current}, row < 2 ^ 32 →
    values.val[row]? = some current → current.val = row
  have initial : agrees (alloc.vec.Vec.with_capacity ssa.ValId count) := by
    intro row current inside read
    simp [alloc.vec.Vec.with_capacity] at read
  unfold opt.rewrite.identity_subst opt.rewrite.identity_subst_loop at run
  have invariant : agrees aliases := by
    refine Extracted.loop_partial _
      (fun (values, index) => values.val.length = index.val ∧ agrees values) agrees
      ?_ _ ⟨rfl, initial⟩ _ run
    rintro ⟨values, index⟩ ⟨length, prior⟩
    constructor
    · intro result done
      simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at done
      split at done
      · simp [bind_eq_ok] at done
      · cases ControlFlow.done.inj (Result.ok_injective done)
        exact prior
    · rintro ⟨next, following⟩ step
      simp only [opt.rewrite.identity_subst_loop.body, lift, bind_ok] at step
      split at step
      · simp only [bind_eq_ok] at step
        obtain ⟨pushed, appended, later, advanced, step⟩ := step
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
        have contents := push_ok _ _ _ appended
        refine ⟨by rw [contents, add1_ok _ _ advanced, List.length_append, length]; rfl, ?_⟩
        intro row current inside read
        by_cases earlier : row < values.val.length
        · exact prior inside (by simpa only [contents, List.getElem?_append_left earlier] using read)
        · rw [contents, List.getElem?_append_right (Nat.le_of_not_gt earlier)] at read
          cases difference : row - values.val.length with
          | zero =>
            have same : row = index.val := by omega
            have identified : UScalar.cast .U32 index = current := by simpa only [difference,
              List.getElem?_cons_zero, Option.some.injEq] using read
            rw [← identified, UScalar.cast_val_eq]
            exact (Nat.mod_eq_of_lt (same ▸ inside)).trans same.symm
          | succ other => simp [difference] at read
      · simp at step
  exact UScalar.eq_of_val_eq (invariant (show source.val < 2 ^ 32 from source.bv.isLt) read)


/-- The replacement chosen by a direct production table lookup. -/
def replacementId (aliases : Slice ssa.ValId) (original : ssa.ValId) : ssa.ValId :=
  aliases.val[original.val]?.getD original

theorem production_operand_replacement {aliases : Slice ssa.ValId} {original replacement : ssa.ValId}
    (run : opt.ir.r original aliases = ok replacement) :
    replacement = replacementId aliases original := by
  simp only [opt.ir.r, lift, bind_ok] at run
  split at run
  · obtain ⟨inside, found⟩ := sidx_ok _ _ _ run
    have lookup := (List.getElem?_eq_getElem inside).trans (congrArg some found.symm)
    have here : aliases.val[original.val]? = some replacement := by simpa only [cast_usize] using lookup
    simp [replacementId, here]
  · rename_i outside
    have beyond : aliases.val.length ≤ original.val := by
      change ¬ (UScalar.cast .Usize original).val < aliases.val.length at outside
      rw [cast_usize] at outside
      exact Nat.le_of_not_gt outside
    have absent := List.getElem?_eq_none_iff.mpr beyond
    cases Result.ok_injective run
    simp [replacementId, absent]

/-- Production rewriting of an operand list performs the same direct
lookup on each original identifier, in order. -/
theorem production_operand_list_replacement {aliases original rewritten : Slice ssa.ValId}
    (run : opt.ir.r_all original aliases = ok rewritten) :
    rewritten.val = original.val.map (replacementId aliases) := by
  let processedOperands (values : Slice ssa.ValId) (index : Nat) := values.val.length = original.val.length ∧
    ∀ row, values.val[row]? = (original.val[row]?).map
      (if row < index then replacementId aliases else id)
  unfold opt.ir.r_all opt.ir.r_all_loop at run
  refine Extracted.loop_partial _ (fun (values, index) => processedOperands values index.val)
    (fun values => values.val = original.val.map (replacementId aliases)) ?_ _ ?_ _ run
  · rintro ⟨values, index⟩ ⟨length, known⟩
    constructor
    · intro result done
      simp only [opt.ir.r_all_loop.body] at done
      split at done
      · rw [bind_eq_ok] at done
        obtain ⟨⟨original, restore⟩, _, done⟩ := done
        change Std.bind (opt.ir.r original aliases) _ = _ at done
        simp [bind_eq_ok] at done
      · rename_i finished
        cases Result.ok_injective done
        have passed : original.val.length ≤ index.val := by
          change ¬ index.val < values.val.length at finished
          exact length ▸ Nat.le_of_not_gt finished
        apply List.ext_getElem?
        intro row
        rw [known, List.getElem?_map]
        by_cases processed : row < index.val
        · rw [ite_eq_left processed]
        · rw [List.getElem?_eq_none_iff.mpr (passed.trans (Nat.le_of_not_gt processed))]
          rfl
    · rintro ⟨next, nextIndex⟩ more
      simp only [opt.ir.r_all_loop.body] at more
      split at more
      · rw [bind_eq_ok] at more
        obtain ⟨⟨item, restore⟩, read, more⟩ := more
        change Std.bind (opt.ir.r item aliases) _ = _ at more
        rw [bind_eq_ok] at more
        obtain ⟨replacement, rewrite, more⟩ := more
        change Std.bind (index + 1#usize) _ = _ at more
        rw [bind_eq_ok] at more
        obtain ⟨_, advanced, more⟩ := more
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective more))
        unfold Slice.index_mut_usize at read
        change Std.bind (values.index_usize index) _ = _ at read
        rw [bind_eq_ok] at read
        obtain ⟨originalId, fetched, read⟩ := read
        obtain ⟨sameId, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
        subst item
        obtain ⟨inside, atRow⟩ := sidx_ok _ _ _ fetched
        have current : values.val[index.val]? = some originalId :=
          (List.getElem?_eq_getElem inside).trans (congrArg some atRow.symm)
        have originalItem : original.val[index.val]? = some originalId := by
          simpa only [Nat.lt_irrefl, ite_false, Option.map_id, id_eq] using (known index.val).symm.trans current
        have later := add1_ok _ _ advanced
        refine ⟨by simpa only [Slice.set_val_eq, List.length_set] using length, ?_⟩
        intro row
        rw [Slice.set_val_eq, later]
        by_cases same : index.val = row
        · subst row
          rw [List.getElem?_set_self inside, originalItem, ite_eq_left (Nat.lt_succ_self _),
            Option.map_some, production_operand_replacement rewrite]
        · rw [List.getElem?_set_ne same, known]
          have changed : row < index.val + 1 ↔ row < index.val := by omega
          simp only [changed]
      · simp at more
  · refine ⟨rfl, ?_⟩
    intro row
    simp [UScalar.ofNatCore_val_eq]

theorem resolve_path_fixed {s : Slice ssa.ValId} {n steps : Usize} {start finish : ssa.ValId}
    (hfixed : ∀ target, s.val[start.val]? = some target → target = start)
    (run : opt.rewrite.resolve_subst_loop0_loop0 s n start steps = ok finish) :
    finish = start := by
  unfold opt.rewrite.resolve_subst_loop0_loop0 at run
  refine Extracted.loop_partial _ (fun state : ssa.ValId × Usize => state.1 = start)
    (fun result => result = start) ?_ (start, steps) rfl finish run
  rintro ⟨current, used⟩ hcur
  dsimp only at hcur
  subst current
  have stepCase : ∀ result, opt.rewrite.resolve_subst_loop0_loop0.body s n start used = ok result →
      match result with
      | .done value => value = start
      | .cont (value, _) => value = start := by
    intro result step
    simp only [opt.rewrite.resolve_subst_loop0_loop0.body, lift, bind_ok] at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨allowed, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases allowed <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
      · cases Result.ok_injective step; rfl
      · split at step
        · obtain ⟨replacement, read, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
          obtain ⟨_, readAt⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
          have entry : s.val[(UScalar.cast .Usize start).val]? = some replacement := by simp [readAt]
          rw [cast_usize] at entry
          exact hfixed replacement entry
        · cases Result.ok_injective step; rfl
    · cases Result.ok_injective step; rfl
  exact ⟨fun x h => stepCase (.done x) h, fun x h => stepCase (.cont x) h⟩

/-- A table whose targets are fixed points resolves to itself. -/
theorem resolve_subst_idempotent {table resolved : Slice ssa.ValId}
    (hidem : ∀ (i : Nat) (x : ssa.ValId), table.val[i]? = some x →
      ∀ y, table.val[x.val]? = some y → y = x)
    (run : opt.rewrite.resolve_subst table = ok resolved) :
    resolved = table := by
  unfold opt.rewrite.resolve_subst opt.rewrite.resolve_subst_loop0 at run
  refine Extracted.loop_partial _ (fun state : Slice ssa.ValId × Usize => state.1 = table)
    (fun result => result = table) ?_ _ rfl resolved run
  rintro ⟨current, i⟩ hcur
  dsimp only at hcur
  subst current
  constructor
  · intro result stopped
    simp only [opt.rewrite.resolve_subst_loop0.body] at stopped
    split at stopped
    · simp [bind_eq_ok] at stopped
    · cases Result.ok_injective stopped; rfl
  · intro next advance
    simp only [opt.rewrite.resolve_subst_loop0.body] at advance
    split at advance
    · obtain ⟨start, read, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨finish, follow, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨updated, update, advance⟩ := (bind_eq_ok _ _ _).mp advance
      obtain ⟨_, _, advance⟩ := (bind_eq_ok _ _ _).mp advance
      cases Result.ok_injective advance
      obtain ⟨inside, selected⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
      have hstartAt : table.val[i.val]? = some start := by
        rw [List.getElem?_eq_getElem inside, selected]
      have hfinEq : finish = start :=
        resolve_path_fixed (hidem i.val start hstartAt) follow
      obtain ⟨newTable, stored, set⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp
        (Slice.update_spec table i finish inside)
      have sameTable : updated = table.set i finish :=
        (Result.ok_injective (update.symm.trans stored)).trans set
      rw [sameTable, hfinEq]
      dsimp only
      have hval : (table.set i start).val = table.val := by
        rw [Slice.set_val_eq]
        simp [selected]
      ext : 1
      exact hval
    · cases Result.ok_injective advance

end BeamcProofs.Opt.FullPassSound.Gvn
